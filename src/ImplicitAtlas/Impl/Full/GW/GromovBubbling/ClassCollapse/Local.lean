import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassBiholo.Basic

/-! A local biholomorphism carries a local orientation class to a local orientation class. -/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.AN.SingHom
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassBiholo
open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapse

theorem class_eq_of_eq {Y : Type} [TopologicalSpace Y] {A : Set Y} {σ τ : Simplex 2 Y}
    (e : σ = τ) (h : Finsupp.single σ (1 : ℤ) ∈ relCycles A 2)
    (h' : Finsupp.single τ (1 : ℤ) ∈ relCycles A 2) :
    relClass (Finsupp.single σ 1) h = relClass (Finsupp.single τ 1) h' := by
  subst e
  rfl

set_option maxHeartbeats 1600000 in
theorem local_class {S' S : NormalizingSurface} {C : Type} [TopologicalSpace C]
    (ψ : C(S'.carrier, C)) (ν : C(S.carrier, C))
    (h : PartialHomeomorph S'.carrier S.carrier)
    (hh : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h h.source)
    (hh' : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h.symm h.target)
    (hψ : ∀ y ∈ h.source, ψ y = ν (h y))
    (z : S'.carrier) (hz : z ∈ h.source) (w : S.carrier) (hw : h z = w) (x : C)
    (hψx : ∀ y ∈ ({z}ᶜ : Set S'.carrier), ψ y ∈ ({x}ᶜ : Set C))
    (hνx : ∀ y ∈ ({w}ᶜ : Set S.carrier), ν y ∈ ({x}ᶜ : Set C))
    {γ : relHomology 2 S'.carrier ({z}ᶜ : Set S'.carrier)}
    (hγ : γ ∈ localOrientationClasses S' z) :
    ∃ γ' ∈ localOrientationClasses S w, relMap ψ hψx 2 γ = relMap ν hνx 2 γ' := by
  obtain ⟨σ, a, b, c', hcyc, hpos, hint, htar, hσ, hγ⟩ := hγ
  rw [hγ]
  obtain ⟨e, he⟩ : ∃ e : PartialHomeomorph S'.carrier ℂ, e = chartAt ℂ z := ⟨_, rfl⟩
  obtain ⟨e', he'⟩ : ∃ e' : PartialHomeomorph S.carrier ℂ, e' = chartAt ℂ w := ⟨_, rfl⟩
  rw [← he] at hint htar hσ
  have hzs : z ∈ e.source := by
    rw [he]
    exact mem_chart_source ℂ z
  have hws : w ∈ e'.source := by
    rw [he']
    exact mem_chart_source ℂ w
  obtain ⟨α, hα⟩ : ∃ α : ℂ, α = e z := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℂ, β = e' w := ⟨_, rfl⟩
  rw [← hα] at hint
  have hαt : α ∈ e.target := by
    rw [hα]
    exact e.map_source hzs
  have hβt : β ∈ e'.target := by
    rw [hβ]
    exact e'.map_source hws
  have hαz : e.symm α = z := by
    rw [hα]
    exact e.left_inv hzs
  have hβw : e'.symm β = w := by
    rw [hβ]
    exact e'.left_inv hws
  obtain ⟨f, hf⟩ : ∃ f : ℂ → ℂ, ∀ x, f x = e' (h (e.symm x)) := ⟨_, fun _ => rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Set ℂ, V = (e.target ∩ e.symm ⁻¹' h.source) ∩
      (fun x => h (e.symm x)) ⁻¹' e'.source := ⟨_, rfl⟩
  have hVo : IsOpen V := by
    rw [hV]
    refine (h.continuousOn.comp (e.continuousOn_symm.mono inter_subset_left)
      fun x hx => hx.2).isOpen_inter_preimage ?_ e'.open_source
    exact e.continuousOn_symm.isOpen_inter_preimage e.open_target h.open_source
  have hVm : ∀ x ∈ V, x ∈ e.target ∧ e.symm x ∈ h.source ∧ h (e.symm x) ∈ e'.source :=
    fun x hx => by
      rw [hV] at hx
      exact ⟨hx.1.1, hx.1.2, hx.2⟩
  have hαV : α ∈ V := by
    rw [hV]
    refine ⟨⟨hαt, ?_⟩, ?_⟩
    · show e.symm α ∈ h.source
      rw [hαz]
      exact hz
    · show h (e.symm α) ∈ e'.source
      rw [hαz, hw]
      exact hws
  have hfd : ∀ x ∈ V, DifferentiableAt ℂ f x := by
    intro x hx
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm x := by
      rw [he]
      refine (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := ω) (x := z)).contMDiffAt
        ((chartAt ℂ z).open_target.mem_nhds ?_)
      rw [← he]
      exact (hVm x hx).1
    have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e' (h (e.symm x)) := by
      rw [he']
      refine (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (n := ω) (x := w)).contMDiffAt
        ((chartAt ℂ w).open_source.mem_nhds ?_)
      rw [← he']
      exact (hVm x hx).2.2
    have h5 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h (e.symm x) :=
      hh.contMDiffAt (h.open_source.mem_nhds (hVm x hx).2.1)
    have h3 := h2.comp x (h5.comp x h1)
    have h4 := (contMDiffAt_iff_contDiffAt.1 h3).differentiableAt le_top
    have ef : f = fun x => e' (h (e.symm x)) := funext hf
    rw [ef]
    exact h4
  have hfα : f α = β := by rw [hf, hαz, hw, hβ]
  have hwt : w ∈ h.target := by
    rw [← hw]
    exact h.map_source hz
  have hsw : h.symm w = z := by
    rw [← hw]
    exact h.left_inv hz
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, ∀ y, g y = e (h.symm (e'.symm y)) := ⟨_, fun _ => rfl⟩
  have hgd : DifferentiableAt ℂ g β := by
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e'.symm β := by
      rw [he']
      refine (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := ω) (x := w)).contMDiffAt
        ((chartAt ℂ w).open_target.mem_nhds ?_)
      rw [← he']
      exact hβt
    have h5 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h.symm (e'.symm β) := by
      rw [hβw]
      exact hh'.contMDiffAt (h.open_target.mem_nhds hwt)
    have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e (h.symm (e'.symm β)) := by
      rw [he]
      refine (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (n := ω) (x := z)).contMDiffAt
        ((chartAt ℂ z).open_source.mem_nhds ?_)
      rw [← he, hβw, hsw]
      exact hzs
    have h3 := h2.comp β (h5.comp β h1)
    have h4 := (contMDiffAt_iff_contDiffAt.1 h3).differentiableAt le_top
    have eg : g = fun y => e (h.symm (e'.symm y)) := funext hg
    rw [eg]
    exact h4
  obtain ⟨lam, hlam⟩ : ∃ lam : ℂ, lam = deriv f α := ⟨_, rfl⟩
  have hlam0 : lam ≠ 0 := by
    intro h0
    have hgf : (g ∘ f) =ᶠ[𝓝 α] id := by
      filter_upwards [hVo.mem_nhds hαV] with x hx
      show g (f x) = x
      rw [hg, hf, e'.left_inv (hVm x hx).2.2, h.left_inv (hVm x hx).2.1, e.right_inv (hVm x hx).1]
    have hgα : DifferentiableAt ℂ g (f α) := by
      rw [hfα]
      exact hgd
    have hd := hgα.hasDerivAt.comp α (hfd α hαV).hasDerivAt
    have h1 := (hd.congr_of_eventuallyEq hgf.symm).unique (hasDerivAt_id α)
    rw [← hlam, h0, mul_zero] at h1
    exact zero_ne_one h1
  have hlamn : 0 < ‖lam‖ := norm_pos_iff.2 hlam0
  obtain ⟨T, hT⟩ : ∃ T : stdSimplex ℝ (Fin 3) → ℂ, T = triangleMap a b c' := ⟨_, rfl⟩
  have hTc : Continuous T := by
    rw [hT]
    exact continuous_triangleMap a b c'
  have hTr : ∀ p, T p ∈ e.target := fun p => by
    rw [hT]
    exact htar p
  have hαr : α ∈ range T := by
    rw [hT]
    exact convexHull_subset_range a b c' (interior_subset hint)
  have hTconv : Convex ℝ (range T) := by
    rw [hT]
    exact convex_range_triangle a b c'
  have hrange : ∀ p, ∀ l : ℝ, 0 ≤ l → l ≤ 1 → α + l • (T p - α) ∈ e.target := by
    intro p l hl0 hl1
    have h1 := hTconv (mem_range_self p) hαr hl0 (sub_nonneg.2 hl1) (by ring)
    obtain ⟨q, hq⟩ := h1
    have e1 : α + l • (T p - α) = l • T p + (1 - l) • α := by module
    rw [e1, ← hq]
    exact hTr q
  have hTne : ∀ p (k : Fin 3), p.1 k = 0 → T p - α ≠ 0 := fun p k hk => by
    rw [hT]
    exact sub_ne_zero.2 (triangle_ne hpos hint p k hk)
  have : CompactSpace (stdSimplex ℝ (Fin 3)) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex (Fin 3))
  obtain ⟨D, hD0, hD⟩ := (isCompact_range (hTc.sub (continuous_const (y := α)))).isBounded
    |>.exists_pos_norm_le
  have hDp : ∀ p, ‖T p - α‖ ≤ D := fun p => hD _ ⟨p, rfl⟩
  have ho : ∀ᶠ k in 𝓝 (0 : ℂ), ‖f (α + k) - β - lam * k‖ ≤ ‖lam‖ / 2 * ‖k‖ ∧ α + k ∈ V := by
    have h1 := (hasDerivAt_iff_isLittleO_nhds_zero.1 (hfd α hαV).hasDerivAt).def
      (show 0 < ‖lam‖ / 2 by positivity)
    have h2 : ∀ᶠ k in 𝓝 (0 : ℂ), α + k ∈ V := by
      have hc : Continuous fun k : ℂ => α + k := continuous_const.add continuous_id
      exact hc.continuousAt.preimage_mem_nhds (hVo.mem_nhds (by simpa using hαV))
    filter_upwards [h1, h2] with k hk1 hk2
    refine ⟨?_, hk2⟩
    rw [← hlam, hfα, smul_eq_mul, mul_comm k lam] at hk1
    exact hk1
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.1 ho
  obtain ⟨ρ, hρ, hρt⟩ := Metric.isOpen_iff.1 e'.open_target β hβt
  obtain ⟨ε, hε, hε1, hεδ, hερ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε * D < δ ∧ 2 * ‖lam‖ * (ε * D) < ρ := by
    refine ⟨min 1 (min (δ / (2 * D)) (ρ / (4 * ‖lam‖ * D))),
      lt_min one_pos (lt_min (by positivity) (by positivity)), min_le_left _ _, ?_, ?_⟩
    · have h1 := (min_le_right (1 : ℝ) (min (δ / (2 * D)) (ρ / (4 * ‖lam‖ * D)))).trans
        (min_le_left _ _)
      have h2 := mul_le_mul_of_nonneg_right h1 hD0.le
      have h3 : δ / (2 * D) * D = δ / 2 := by
        field_simp
        ring
      linarith
    · have h1 := (min_le_right (1 : ℝ) (min (δ / (2 * D)) (ρ / (4 * ‖lam‖ * D)))).trans
        (min_le_right _ _)
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hD0.le)
        (show 0 ≤ 2 * ‖lam‖ by positivity)
      have h3 : 2 * ‖lam‖ * (ρ / (4 * ‖lam‖ * D) * D) = ρ / 2 := by
        obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ‖lam‖ := ⟨_, rfl⟩
        have hn0 : n ≠ 0 := hn ▸ hlamn.ne'
        have hDne : D ≠ 0 := hD0.ne'
        rw [← hn]
        field_simp
        ring
      linarith
  obtain ⟨k, hk⟩ : ∃ k : stdSimplex ℝ (Fin 3) → ℂ, ∀ p, k p = ε • (T p - α) :=
    ⟨_, fun _ => rfl⟩
  have hkc : Continuous k := by
    have e1 : k = fun p => ε • (T p - α) := funext hk
    rw [e1]
    exact (hTc.sub continuous_const).const_smul ε
  have hkn : ∀ p, ‖k p‖ ≤ ε * D := fun p => by
    rw [hk, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left (hDp p) hε.le
  have hkδ : ∀ p, ‖f (α + k p) - β - lam * k p‖ ≤ ‖lam‖ / 2 * ‖k p‖ ∧ α + k p ∈ V := fun p =>
    hsmall (by
      rw [dist_zero_right]
      exact (hkn p).trans_lt hεδ)
  have hk0 : ∀ p (i : Fin 3), p.1 i = 0 → 0 < ‖k p‖ := fun p i hi => by
    rw [hk, norm_pos_iff]
    exact smul_ne_zero hε.ne' (hTne p i hi)
  -- first homotopy: shrink the triangle towards `α`
  have hl : ∀ s : unitInterval, ε ≤ 1 - (s : ℝ) * (1 - ε) ∧ 1 - (s : ℝ) * (1 - ε) ≤ 1 := by
    intro s
    have h0 := s.2.1
    have h1 := s.2.2
    constructor <;> nlinarith
  have hm1 : ∀ (s : unitInterval) p,
      α + (1 - (s : ℝ) * (1 - ε)) • (T p - α) ∈ e.target := fun s p =>
    hrange p _ (hε.le.trans (hl s).1) (hl s).2
  have hc1 : Continuous fun q : unitInterval × stdSimplex ℝ (Fin 3) =>
      α + (1 - (q.1 : ℝ) * (1 - ε)) • (T q.2 - α) :=
    continuous_const.add ((continuous_const.sub
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).smul
      ((hTc.comp continuous_snd).sub continuous_const))
  obtain ⟨H1, hH1⟩ : ∃ H1 : C(unitInterval × stdSimplex ℝ (Fin 3), S'.carrier),
      ∀ q, H1 q = e.symm (α + (1 - (q.1 : ℝ) * (1 - ε)) • (T q.2 - α)) :=
    ⟨⟨_, e.continuousOn_symm.comp_continuous hc1 fun q => hm1 q.1 q.2⟩, fun _ => rfl⟩
  have hA1 : ∀ s p (i : Fin 3), p.1 i = 0 → H1 (s, p) ∈ ({z}ᶜ : Set S'.carrier) := by
    intro s p i hi h
    rw [mem_singleton_iff, hH1] at h
    have h2 := congrArg e h
    rw [e.right_inv (hm1 s p), ← hα, add_right_eq_self] at h2
    rcases smul_eq_zero.1 h2 with h3 | h3
    · linarith [(hl s).1]
    · exact hTne p i hi h3
  obtain ⟨σε, hσε⟩ : ∃ σε : Simplex 2 S'.carrier, ∀ p, σε p = H1 (1, p) :=
    ⟨⟨fun p => H1 (1, p), H1.continuous.comp (continuous_const.prod_mk continuous_id)⟩,
      fun _ => rfl⟩
  have hσε' : ∀ p, σε p = e.symm (α + k p) := fun p => by
    rw [hσε, hH1, hk]
    have : (1 - ((1 : unitInterval) : ℝ) * (1 - ε)) = ε := by
      rw [Set.Icc.coe_one]
      ring
    rw [this]
  have cε : Finsupp.single σε (1 : ℤ) ∈ relCycles ({z}ᶜ : Set S'.carrier) 2 :=
    mem_relCycles_of_boundary σε fun p i hi => by
      rw [hσε]
      exact hA1 1 p i hi
  have step1 : relClass (Finsupp.single σ (1 : ℤ)) hcyc = relClass (Finsupp.single σε 1) cε := by
    refine class_eq_of_homotopy H1 hA1 σ σε (fun p => ?_) hσε hcyc cε
    rw [hH1, hσ, ← hT]
    have : α + (1 - ((0 : unitInterval) : ℝ) * (1 - ε)) • (T p - α) = T p := by
      rw [Set.Icc.coe_zero, zero_mul, sub_zero, one_smul, add_sub_cancel]
    rw [this]
  -- second homotopy: push the triangle to `S` and replace it by its linearisation
  have hsrc : ∀ p, σε p ∈ h.source := fun p => by
    rw [hσε']
    exact (hVm _ (hkδ p).2).2.1
  obtain ⟨σh, hσh⟩ : ∃ σh : Simplex 2 S.carrier, ∀ p, σh p = h (σε p) :=
    ⟨⟨fun p => h (σε p), h.continuousOn.comp_continuous σε.continuous hsrc⟩, fun _ => rfl⟩
  have hbdε : ∀ (p : stdSimplex ℝ (Fin 3)) (i : Fin 3), p.1 i = 0 →
      σε p ∈ ({z}ᶜ : Set S'.carrier) := fun p i hi => by
    rw [hσε]
    exact hA1 1 p i hi
  have cσh : Finsupp.single σh (1 : ℤ) ∈ relCycles ({w}ᶜ : Set S.carrier) 2 :=
    mem_relCycles_of_boundary σh fun p i hi hmem => by
      rw [mem_singleton_iff, hσh] at hmem
      refine hbdε p i hi (h.injOn (hsrc p) hz ?_)
      rw [hmem, hw]
  have cψ : Finsupp.single (ψ.comp σε) (1 : ℤ) ∈ relCycles ({x}ᶜ : Set C) 2 :=
    mem_relCycles_of_boundary _ fun p i hi => hψx _ (hbdε p i hi)
  have ecomp : ψ.comp σε = ν.comp σh := by
    refine ContinuousMap.ext fun p => ?_
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, hσh, hψ _ (hsrc p)]
  have cν : Finsupp.single (ν.comp σh) (1 : ℤ) ∈ relCycles ({x}ᶜ : Set C) 2 := ecomp ▸ cψ
  have push : relMap ψ hψx 2 (relClass (Finsupp.single σε 1) cε) =
      relMap ν hνx 2 (relClass (Finsupp.single σh 1) cσh) := by
    rw [relMap_single ψ hψx σε cε cψ, relMap_single ν hνx σh cσh cν]
    exact class_eq_of_eq ecomp cψ cν
  rw [step1, push]
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, ∀ x, G x = β + lam * (ε • (x - α)) := ⟨_, fun _ => rfl⟩
  have hsum : ∀ p : stdSimplex ℝ (Fin 3), ((p.1 0 : ℂ) + p.1 1 + p.1 2) = 1 := fun p => by
    have := p.2.2
    rw [Fin.sum_univ_three] at this
    exact_mod_cast this
  have key : ∀ p, β + lam * k p = triangleMap (G a) (G b) (G c') p := by
    intro p
    rw [hk, hT]
    simp only [hG, triangleMap, Complex.real_smul]
    linear_combination (-(β - lam * ε * α)) * hsum p
  have hgk : ∀ (s : unitInterval) p,
      (β + lam * k p) + (1 - (s : ℝ)) • (f (α + k p) - β - lam * k p) ∈ e'.target := by
    intro s p
    refine hρt ?_
    rw [mem_ball, dist_eq_norm]
    have e1 : β + lam * k p + (1 - (s : ℝ)) • (f (α + k p) - β - lam * k p) - β =
        lam * k p + (1 - (s : ℝ)) • (f (α + k p) - β - lam * k p) := by ring
    rw [e1]
    refine (norm_add_le _ _).trans_lt ?_
    have h0 := s.2.1
    have h1 := s.2.2
    have h2 : ‖(1 - (s : ℝ)) • (f (α + k p) - β - lam * k p)‖ ≤ ‖lam‖ * ‖k p‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans ((hkδ p).1.trans ?_)
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    rw [norm_mul]
    have h3 := mul_le_mul_of_nonneg_left (hkn p) (show 0 ≤ 2 * ‖lam‖ by positivity)
    linarith
  have hc2 : Continuous fun q : unitInterval × stdSimplex ℝ (Fin 3) =>
      (β + lam * k q.2) + (1 - (q.1 : ℝ)) • (f (α + k q.2) - β - lam * k q.2) := by
    have h1 : Continuous fun q : unitInterval × stdSimplex ℝ (Fin 3) => k q.2 :=
      hkc.comp continuous_snd
    have h2 : Continuous fun q : unitInterval × stdSimplex ℝ (Fin 3) => f (α + k q.2) := by
      have hfc : ContinuousOn f V := fun x hx => (hfd x hx).continuousAt.continuousWithinAt
      exact hfc.comp_continuous (continuous_const.add h1) fun q => (hkδ q.2).2
    exact (continuous_const.add (continuous_const.mul h1)).add
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        ((h2.sub continuous_const).sub (continuous_const.mul h1)))
  obtain ⟨H2, hH2⟩ : ∃ H2 : C(unitInterval × stdSimplex ℝ (Fin 3), S.carrier),
      ∀ q, H2 q = e'.symm ((β + lam * k q.2) +
        (1 - (q.1 : ℝ)) • (f (α + k q.2) - β - lam * k q.2)) :=
    ⟨⟨_, e'.continuousOn_symm.comp_continuous hc2 fun q => hgk q.1 q.2⟩, fun _ => rfl⟩
  have hA2 : ∀ s p (i : Fin 3), p.1 i = 0 → H2 (s, p) ∈ ({w}ᶜ : Set S.carrier) := by
    intro s p i hi h
    rw [mem_singleton_iff, hH2] at h
    have h2 := congrArg e' h
    rw [e'.right_inv (hgk s p), ← hβ] at h2
    have h3 : lam * k p = -((1 - (s : ℝ)) • (f (α + k p) - β - lam * k p)) := by
      linear_combination h2
    have h4 := congrArg norm h3
    rw [norm_neg, norm_mul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [s.2.2])] at h4
    have h5 : (1 - (s : ℝ)) * ‖f (α + k p) - β - lam * k p‖ ≤ ‖lam‖ / 2 * ‖k p‖ :=
      (mul_le_of_le_one_left (norm_nonneg _) (by linarith [s.2.1])).trans (hkδ p).1
    have h6 := mul_pos hlamn (hk0 p i hi)
    linarith
  obtain ⟨σ', hσ'⟩ : ∃ σ' : Simplex 2 S.carrier, ∀ p, σ' p = H2 (1, p) :=
    ⟨⟨fun p => H2 (1, p), H2.continuous.comp (continuous_const.prod_mk continuous_id)⟩,
      fun _ => rfl⟩
  have cσ : Finsupp.single σ' (1 : ℤ) ∈ relCycles ({w}ᶜ : Set S.carrier) 2 :=
    mem_relCycles_of_boundary σ' fun p i hi => by
      rw [hσ']
      exact hA2 1 p i hi
  have step2 : relClass (Finsupp.single σh (1 : ℤ)) cσh =
      relClass (Finsupp.single σ' 1) cσ := by
    refine class_eq_of_homotopy H2 hA2 σh σ' (fun p => ?_) hσ' cσh cσ
    rw [hσh, hσε', hH2]
    have : (β + lam * k p) + (1 - ((0 : unitInterval) : ℝ)) • (f (α + k p) - β - lam * k p) =
        f (α + k p) := by
      rw [Set.Icc.coe_zero, sub_zero, one_smul]
      ring
    rw [this, hf, e'.left_inv (hVm _ (hkδ p).2).2.2]
  have hσ'' : ∀ p, σ' p = e'.symm (triangleMap (G a) (G b) (G c') p) := fun p => by
    rw [hσ', hH2, ← key]
    have : (β + lam * k p) + (1 - ((1 : unitInterval) : ℝ)) • (f (α + k p) - β - lam * k p) =
        β + lam * k p := by
      rw [Set.Icc.coe_one, sub_self, zero_smul, add_zero]
    rw [this]
  have hlε : lam * (ε : ℂ) ≠ 0 := mul_ne_zero hlam0 (by exact_mod_cast hε.ne')
  have hpos' : IsPositiveTriangle (G a) (G b) (G c') := by
    have d : ∀ x y, G x - G y = (lam * ε) * (x - y) := fun x y => by
      rw [hG, hG, Complex.real_smul, Complex.real_smul]
      ring
    have e1 : (starRingEnd ℂ) (G b - G a) * (G c' - G a) =
        (Complex.normSq (lam * ε) : ℂ) * ((starRingEnd ℂ) (b - a) * (c' - a)) := by
      rw [d, d, map_mul, Complex.normSq_eq_conj_mul_self]
      ring
    unfold IsPositiveTriangle
    rw [e1, Complex.im_ofReal_mul]
    exact mul_pos (Complex.normSq_pos.2 hlε) hpos
  have hint' : β ∈ interior (convexHull ℝ {G a, G b, G c'}) := by
    obtain ⟨Gh, hGh⟩ : ∃ Gh : ℂ ≃ₜ ℂ, ∀ x, Gh x = G x := by
      refine ⟨(Homeomorph.mulLeft₀ (lam * ε) hlε).trans
        (Homeomorph.addRight (β - lam * ε * α)), fun x => ?_⟩
      show lam * ε * x + (β - lam * ε * α) = G x
      rw [hG, Complex.real_smul]
      ring
    obtain ⟨Ga, hGa⟩ : ∃ Ga : ℂ →ᵃ[ℝ] ℂ, ∀ x, Ga x = G x := by
      refine ⟨⟨G, LinearMap.mulLeft ℝ (lam * ε), fun p v => ?_⟩, fun _ => rfl⟩
      show G (v + p) = lam * ε * v + G p
      rw [hG, hG, Complex.real_smul, Complex.real_smul]
      ring
    have h1 : Gh α ∈ Gh '' interior (convexHull ℝ {a, b, c'}) := mem_image_of_mem _ hint
    rw [Gh.image_interior] at h1
    have h2 : Gh '' convexHull ℝ {a, b, c'} = convexHull ℝ {G a, G b, G c'} := by
      have e1 : (Gh : ℂ → ℂ) = Ga := funext fun x => (hGh x).trans (hGa x).symm
      rw [e1, AffineMap.image_convexHull, image_insert_eq, image_insert_eq, image_singleton,
        hGa, hGa, hGa]
    have h3 : Gh α = β := by rw [hGh, hG, sub_self, smul_zero, mul_zero, add_zero]
    rwa [h2, h3] at h1
  refine ⟨relClass (Finsupp.single σ' 1) cσ, ?_, by rw [step2]⟩
  refine ⟨σ', G a, G b, G c', cσ, hpos', ?_, fun p => ?_, fun p => ?_, rfl⟩
  · rw [← he', ← hβ]
    exact hint'
  · rw [← he', ← key]
    have := hgk 1 p
    have e1 : (β + lam * k p) + (1 - ((1 : unitInterval) : ℝ)) • (f (α + k p) - β - lam * k p) =
        β + lam * k p := by
      rw [Set.Icc.coe_one, sub_self, zero_smul, add_zero]
    rwa [e1] at this
  · rw [← he']
    exact hσ'' p

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapse

end
