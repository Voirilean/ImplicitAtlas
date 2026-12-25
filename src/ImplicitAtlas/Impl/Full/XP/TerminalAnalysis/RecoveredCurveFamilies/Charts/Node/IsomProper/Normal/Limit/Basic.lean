import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.MontelDisc.Basic

/-!
# Holomorphic limits of fibre isomorphisms from equicontinuity

Deligne–Mumford 1969, §1, Theorem (1.11).  Let `Ψ j (·) a` be holomorphic discs in the smooth
locus of the fibre over `a`, and let `e k` be isomorphisms between the fibres over `a k` and `c k`,
both tending to `b`.  The discs lift holomorphically to the normalisation
(`lift_holomorphic`), so `e k` read on the discs is a sequence of holomorphic maps into the total
space.  If these are uniformly equicontinuous, then finitely many charts around the compact fibre
over `b` and Montel's theorem give a common subsequence converging to holomorphic maps into that
fibre.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Limit

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper

/-- A holomorphic disc in the smooth locus of a fibre lifts holomorphically to the
normalisation of the fibre. -/
theorem lift_holomorphic (g n : ℕ) (F : CurveFamilyData g n) (a : F.B) (Φ : ℂ → F.T)
    (σ : ℂ → (F.geom.norm a).surface.carrier) (U : Set ℂ) (hU : IsOpen U)
    (hΦ : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω Φ U)
    (hs : ∀ w ∈ U, Φ w ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n))
    (hσ : ∀ w ∈ U, ((F.geom.norm a).ν (σ w)).val = Φ w) :
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω σ U := by
  haveI := F.geom.total_hausdorff
  intro w₀ hw₀
  refine ContMDiffAt.contMDiffWithinAt ?_
  set ν : (F.geom.norm a).surface.carrier → F.T := fun s => ((F.geom.norm a).ν s).val with hν
  have hνh : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω ν := F.holNorm a
  have hcont : ∀ w₁ ∈ U, ContinuousAt σ w₁ := by
    intro w₁ hw₁
    refine tendsto_nhds.2 fun O hO hmem => ?_
    have hC : IsClosed (ν '' Oᶜ) :=
      (hO.isClosed_compl.isCompact.image hνh.continuous).isClosed
    have hnot : Φ w₁ ∉ ν '' Oᶜ := by
      rintro ⟨s, hsO, hse⟩
      have h1 : ((F.geom.norm a).ν (σ w₁)).val ∈
          F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) := by
        rw [hσ w₁ hw₁]
        exact hs w₁ hw₁
      have h2 : (F.geom.norm a).ν (σ w₁) = (F.geom.norm a).ν s := Subtype.ext ((hσ w₁ hw₁).trans hse.symm)
      have h3 : σ w₁ = s := (F.geom.norm a).unique_lift _ _ h1 h2
      exact hsO (h3 ▸ hmem)
    have hΦc : ContinuousAt Φ w₁ := hΦ.continuousOn.continuousAt (hU.mem_nhds hw₁)
    filter_upwards [hU.mem_nhds hw₁, hΦc.preimage_mem_nhds (hC.isOpen_compl.mem_nhds hnot)]
      with w hwU hw
    by_contra h
    exact hw ⟨σ w, h, hσ w hwU⟩
  set s₀ := σ w₀ with hs₀
  set κ := chartAt ℂ s₀ with hκ
  set χ := chartAt (TotalModel g n) (Φ w₀) with hχ
  have hν₀ : ν s₀ = Φ w₀ := hσ w₀ hw₀
  set t₀ := κ s₀ with ht₀
  set P : ℂ → TotalModel g n := fun t => χ (ν (κ.symm t)) with hP
  have hPc : ContDiffAt ℂ ω P t₀ := by
    have h1 := (contMDiffAt_iff.1 (hνh.contMDiffAt (x := s₀))).2
    simp only [extChartAt, PartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl, modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h1
    rw [hν₀] at h1
    exact h1
  have hreal : fderiv ℝ P t₀ = (fderiv ℂ P t₀).restrictScalars ℝ :=
    (hPc.differentiableAt le_top).fderiv_restrictScalars ℝ
  have himm : Function.Injective (fderiv ℝ P t₀) := by
    have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) ν s₀ :=
      (F.geom.norm a).smooth.mdifferentiableAt (by exact_mod_cast le_top)
    have h1 : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) ν s₀) :=
      (F.geom.norm a).immersion s₀
    have h2 := hmd.mfderiv
    simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
      range_id, fderivWithin_univ] at h2
    rw [h2, hν₀] at h1
    exact h1
  have hD : fderiv ℂ P t₀ 1 ≠ 0 := by
    intro h0
    have h1 : fderiv ℝ P t₀ 1 = fderiv ℝ P t₀ 0 := by
      rw [map_zero, hreal]
      exact h0
    exact one_ne_zero (himm h1)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hD
  set f : ℂ → ℂ := fun t => P t i with hf
  have hfc : ContDiffAt ℂ ω f t₀ := (contDiffAt_pi.1 hPc) i
  have hfd : HasDerivAt f (fderiv ℂ P t₀ 1 i) t₀ :=
    hasDerivAt_pi.1 (hPc.differentiableAt le_top).hasFDerivAt.hasDerivAt i
  have hi' : fderiv ℂ P t₀ 1 i ≠ 0 := hi
  have hfd' := hfd.hasFDerivAt_equiv hi'
  set R := hfc.localInverse hfd' le_top with hR
  have hRc : ContDiffAt ℂ ω R (f t₀) := hfc.to_localInverse hfd' le_top
  have hleft : ∀ᶠ t in 𝓝 t₀, R (f t) = t :=
    (hfc.hasStrictFDerivAt' hfd' le_top).eventually_left_inverse
  have hσc := hcont w₀ hw₀
  have hsrc : ∀ᶠ w in 𝓝 w₀, σ w ∈ κ.source :=
    hσc.preimage_mem_nhds (κ.open_source.mem_nhds (mem_chart_source ℂ s₀))
  have hκσ : Tendsto (fun w => κ (σ w)) (𝓝 w₀) (𝓝 t₀) :=
    (κ.continuousAt (mem_chart_source ℂ s₀)).tendsto.comp hσc
  have hev : σ =ᶠ[𝓝 w₀] fun w => κ.symm (R (χ (Φ w) i)) := by
    filter_upwards [hU.mem_nhds hw₀, hsrc, hκσ.eventually hleft] with w hwU hws hw
    have h1 : f (κ (σ w)) = χ (Φ w) i := by
      change χ (ν (κ.symm (κ (σ w)))) i = χ (Φ w) i
      rw [κ.left_inv hws]
      exact congrArg (fun p => χ p i) (hσ w hwU)
    rw [← h1, hw, κ.left_inv hws]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
  have hΦat : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω Φ w₀ :=
    hΦ.contMDiffAt (hU.mem_nhds hw₀)
  have hχat : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω χ (Φ w₀) :=
    contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, TotalModel g n)) (n := ω) (Φ w₀))
      (mem_chart_source _ _)
  have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w => χ (Φ w) i) w₀ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (3 * g + n - 3 + 1) => ℂ)
      i).contMDiff.contMDiffAt.comp w₀ (hχat.comp w₀ hΦat)
  have hft : f t₀ = χ (Φ w₀) i := by
    change χ (ν (κ.symm (κ s₀))) i = χ (Φ w₀) i
    rw [κ.left_inv (mem_chart_source ℂ s₀), hν₀]
  have h3 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω R (χ (Φ w₀) i) := by
    rw [← hft]
    exact hRc.contMDiffAt
  have h4 : R (χ (Φ w₀) i) = t₀ := by
    rw [← hft]
    exact hleft.self_of_nhds
  have h5 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω κ.symm (R (χ (Φ w₀) i)) := by
    rw [h4]
    exact contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) (n := ω) s₀)
      (κ.map_source (mem_chart_source ℂ s₀))
  exact h5.comp w₀ (h3.comp w₀ h2)

/-- Finitely many uniformly bounded sequences of holomorphic functions on discs have a common
subsequence converging locally uniformly to holomorphic limits. -/
theorem montel_finset {ι : Type*} (s : Finset ι) (z : ι → ℂ) (r : ℝ) (hr : 0 < r)
    (C : ι → ℝ) (hC : ∀ q, 0 ≤ C q) (f : ι → ℕ → ℂ → ℂ)
    (hf : ∀ q ∈ s, ∀ k, DifferentiableOn ℂ (f q k) (ball (z q) r))
    (hb : ∀ q ∈ s, ∀ k, ∀ w ∈ ball (z q) r, ‖f q k w‖ ≤ C q) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ q ∈ s, ∃ A : ℂ → ℂ, DifferentiableOn ℂ A (ball (z q) r) ∧
      TendstoLocallyUniformlyOn (fun k => f q (φ k)) A atTop (ball (z q) r) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, fun q hq => absurd hq (Finset.not_mem_empty q)⟩
  | @insert p s _ ih =>
    obtain ⟨φ, hφ, h⟩ := ih (fun q hq => hf q (Finset.mem_insert_of_mem hq))
      (fun q hq => hb q (Finset.mem_insert_of_mem hq))
    obtain ⟨χ, A, hχ, hA, hlim⟩ := MontelDisc.montel_ball (z p) r (C p) hr (hC p)
      (fun k => f p (φ k)) (fun k => hf p (Finset.mem_insert_self _ _) _)
      (fun k => hb p (Finset.mem_insert_self _ _) _)
    refine ⟨fun k => φ (χ k), hφ.comp hχ, fun q hq => ?_⟩
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact ⟨A, hA, hlim⟩
    · obtain ⟨B, hB, hBlim⟩ := h q hq
      refine ⟨B, hB, fun u hu x hx => ?_⟩
      obtain ⟨t, ht, hev⟩ := hBlim u hu x hx
      exact ⟨t, ht, hχ.tendsto_atTop.eventually hev⟩

/-- **Normal limits of fibre isomorphisms from equicontinuity.** -/
theorem normal_limit_of_equicontinuity :
    ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B)
    (V : Set F.B) (m : ℕ) (Ψ : Fin m → ℂ → F.B → F.T), IsOpen V → b ∈ V →
      (∀ j, ContinuousOn (fun q : ℂ × F.B => Ψ j q.1 q.2) (ball (0 : ℂ) 4 ×ˢ V)) →
      (∀ j, ∀ a ∈ V, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (fun w => Ψ j w a)
        (ball (0 : ℂ) 4)) →
      (∀ j, ∀ a ∈ V, InjOn (fun w => Ψ j w a) (ball (0 : ℂ) 4)) →
      (∀ j, ∀ a ∈ V, ∀ w ∈ ball (0 : ℂ) 4, F.F.proj (Ψ j w a) = a ∧
        Ψ j w a ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)) →
      ∀ (a c : ℕ → F.B), (∀ k, a k ∈ V) → Tendsto a atTop (𝓝 b) → Tendsto c atTop (𝓝 b) →
      ∀ e : ∀ k, MarkedCurve.Iso (F.obj (a k)).val (F.obj (c k)).val,
      (∀ U : F.T → Set F.T, (∀ z, IsOpen (U z)) → (∀ z, z ∈ U z) →
        ∃ r > (0 : ℝ), ∀ᶠ k in atTop, ∀ j, ∀ a₀ : ℂ, ‖a₀‖ ≤ 2 →
          ∃ z : F.T, F.F.proj z = b ∧ ∀ w ∈ ball a₀ r, ∀ x : (F.obj (a k)).val.curve.C,
            (F.realise (a k) x).val = Ψ j w (a k) →
              (F.realise (c k) ((e k).hom x)).val ∈ U z) →
      ∃ (φ : ℕ → ℕ) (h : Fin m → ℂ → F.T), StrictMono φ ∧
        (∀ j, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (h j) (ball (0 : ℂ) 2)) ∧
        (∀ j, ∀ w ∈ ball (0 : ℂ) 2, F.F.proj (h j w) = b) ∧
        (∀ j (w : ℕ → ℂ) (w₀ : ℂ), w₀ ∈ ball (0 : ℂ) 2 → Tendsto w atTop (𝓝 w₀) →
          ∀ x : ∀ k, (F.obj (a (φ k))).val.curve.C,
            (∀ᶠ k in atTop, (F.realise (a (φ k)) (x k)).val = Ψ j (w k) (a (φ k))) →
            Tendsto (fun k => (F.realise (c (φ k)) ((e (φ k)).hom (x k))).val)
              atTop (𝓝 (h j w₀))) := by
  intro g n _ F b V m Ψ _ _ _ hΨh _ hΨp a c haV _ hcb e heq
  classical
  haveI := F.geom.total_hausdorff
  haveI := F.geom.base_hausdorff
  have : Nonempty F.T :=
    ⟨((F.geom.norm b).ν (Classical.choice (F.geom.norm b).surface.nonempty)).val⟩
  -- The lift of the discs to the normalisation.
  have hmemfib : ∀ (k : ℕ) (j : Fin m) (w : ℂ), w ∈ ball (0 : ℂ) 4 →
      Ψ j w (a k) ∈ F.F.fibre (a k) := fun k j w hw => (hΨp j (a k) (haV k) w hw).1
  have hex : ∀ (k : ℕ) (j : Fin m), ∃ σ : ℂ → (F.geom.norm (a k)).surface.carrier,
      ∀ w ∈ ball (0 : ℂ) 4, ((F.geom.norm (a k)).ν (σ w)).val = Ψ j w (a k) := by
    intro k j
    have hpt : ∀ w : ℂ, ∃ s : (F.geom.norm (a k)).surface.carrier,
        w ∈ ball (0 : ℂ) 4 → ((F.geom.norm (a k)).ν s).val = Ψ j w (a k) := by
      intro w
      by_cases hw : w ∈ ball (0 : ℂ) 4
      · obtain ⟨s, hs⟩ := (F.geom.norm (a k)).onto ⟨_, hmemfib k j w hw⟩
        exact ⟨s, fun _ => congrArg Subtype.val hs⟩
      · exact ⟨Classical.choice (F.geom.norm (a k)).surface.nonempty, fun h => absurd h hw⟩
    choose σ hσ using hpt
    exact ⟨σ, hσ⟩
  choose σ hσ using hex
  -- The isomorphisms read on the discs.
  set G : ℕ → Fin m → ℂ → F.T := fun k j w =>
    (F.realise (c k) ((F.obj (c k)).val.curve.ν
      ((e k).lift ((F.norm (a k)).symm (σ k j w))))).val with hG
  have hμ : ∀ x : F.B, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω
      (fun z => (F.realise x ((F.obj x).val.curve.ν z)).val) := by
    intro x
    have h : (fun z => (F.realise x ((F.obj x).val.curve.ν z)).val) =
        (fun s => ((F.geom.norm x).ν s).val) ∘ F.norm x :=
      funext fun z => congrArg Subtype.val (F.descent x z)
    rw [h]
    exact (F.holNorm x).comp (F.norm x).contMDiff
  have hGh : ∀ k j, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (G k j) (ball (0 : ℂ) 4) := by
    intro k j
    have hσh := lift_holomorphic g n F (a k) (fun w => Ψ j w (a k)) (σ k j) (ball (0 : ℂ) 4)
      isOpen_ball (hΨh j (a k) (haV k)) (fun w hw => (hΨp j (a k) (haV k) w hw).2) (hσ k j)
    exact (hμ (c k)).comp_contMDiffOn
      ((e k).lift.contMDiff.comp_contMDiffOn ((F.norm (a k)).symm.contMDiff.comp_contMDiffOn hσh))
  have hGp : ∀ k j w, F.F.proj (G k j w) = c k := fun k j w => (F.realise (c k) _).property
  have hGx : ∀ (k : ℕ) (j : Fin m) (w : ℂ), w ∈ ball (0 : ℂ) 4 →
      ∀ x : (F.obj (a k)).val.curve.C, (F.realise (a k) x).val = Ψ j w (a k) →
      (F.realise (c k) ((e k).hom x)).val = G k j w := by
    intro k j w hw x hx
    have hx' : x = (F.obj (a k)).val.curve.ν ((F.norm (a k)).symm (σ k j w)) := by
      apply (F.realise (a k)).injective
      apply Subtype.ext
      rw [hx, F.descent]
      erw [(F.norm (a k)).apply_symm_apply]
      exact (hσ k j w hw).symm
    change (F.realise (c k) ((e k).hom x)).val = (F.realise (c k) ((F.obj (c k)).val.curve.ν
      ((e k).lift ((F.norm (a k)).symm (σ k j w))))).val
    rw [← (e k).hom_ν, ← hx']
  have hxex : ∀ (k : ℕ) (j : Fin m) (w : ℂ), w ∈ ball (0 : ℂ) 4 →
      ∃ x : (F.obj (a k)).val.curve.C, (F.realise (a k) x).val = Ψ j w (a k) := by
    intro k j w hw
    exact ⟨(F.realise (a k)).symm ⟨_, hmemfib k j w hw⟩, by rw [Homeomorph.apply_symm_apply]⟩
  -- Finitely many charts cover the fibre over `b`.
  have hK : IsCompact (F.F.proj ⁻¹' {b}) := F.proper {b} isCompact_singleton
  have hρ : ∀ p : F.T, ∃ ρ > (0 : ℝ),
      closedBall (chartAt (TotalModel g n) p p) ρ ⊆ (chartAt (TotalModel g n) p).target := by
    intro p
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 (chartAt (TotalModel g n) p).open_target _
      (mem_chart_target (TotalModel g n) p)
    exact ⟨ρ / 2, half_pos hρ, (closedBall_subset_ball (half_lt_self hρ)).trans hsub⟩
  choose ρ hρ0 hρsub using hρ
  set W : F.T → Set F.T := fun p => (chartAt (TotalModel g n) p).source ∩
    chartAt (TotalModel g n) p ⁻¹' ball (chartAt (TotalModel g n) p p) (ρ p) with hW
  have hWo : ∀ p, IsOpen (W p) := fun p =>
    (chartAt (TotalModel g n) p).isOpen_inter_preimage isOpen_ball
  have hWm : ∀ p, p ∈ W p := fun p => ⟨mem_chart_source _ _, mem_ball_self (hρ0 p)⟩
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover W fun p _ => (hWo p).mem_nhds (hWm p)
  set U : F.T → Set F.T := fun z => if h : ∃ p ∈ t, z ∈ W p then W h.choose else univ with hU
  have hUo : ∀ z, IsOpen (U z) := by
    intro z
    simp only [hU]
    split_ifs
    · exact hWo _
    · exact isOpen_univ
  have hUm : ∀ z, z ∈ U z := by
    intro z
    simp only [hU]
    split_ifs with h
    · exact h.choose_spec.2
    · exact mem_univ z
  obtain ⟨r₀, hr₀, hev⟩ := heq U hUo hUm
  set r := min r₀ 1 with hr
  have hr0 : 0 < r := lt_min hr₀ one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  -- A finite net of the closed disc of radius two.
  obtain ⟨S, hS, hSf, hScov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : ℂ) 2)
    (half_pos hr0)
  have : Fintype S := hSf.fintype
  have hsub4 : ∀ q : S, ball (q : ℂ) r ⊆ ball (0 : ℂ) 4 := by
    intro q w hw
    have h1 := mem_closedBall_zero_iff.1 (hS q.2)
    have h2 := mem_ball_iff_norm.1 hw
    have h3 := norm_le_norm_add_norm_sub' w (q : ℂ)
    rw [mem_ball_zero_iff]
    linarith
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 hev
  have hpick : ∀ (k : ℕ) (jq : Fin m × S), ∃ p : t,
      ∀ w ∈ ball (jq.2 : ℂ) r, G (k + K₀) jq.1 w ∈ W p := by
    intro k jq
    obtain ⟨z, hz, hzU⟩ := hK₀ (k + K₀) (Nat.le_add_left _ _) jq.1 jq.2
      (mem_closedBall_zero_iff.1 (hS jq.2.2))
    have hz' : ∃ p ∈ t, z ∈ W p := by
      obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 (ht (show z ∈ F.F.proj ⁻¹' {b} from hz))
      exact ⟨p, hp, hzp⟩
    refine ⟨⟨hz'.choose, hz'.choose_spec.1⟩, fun w hw => ?_⟩
    have hw4 := hsub4 jq.2 hw
    obtain ⟨x, hx⟩ := hxex (k + K₀) jq.1 w hw4
    have h1 := hzU w (ball_subset_ball (min_le_left _ _) hw) x hx
    rw [hGx (k + K₀) jq.1 w hw4 x hx] at h1
    simp only [hU, dif_pos hz'] at h1
    exact h1
  choose P hP using hpick
  obtain ⟨Q, hQ⟩ := Finite.exists_infinite_fiber P
  have hfreq : ∃ᶠ k in atTop, P k = Q := by
    rw [Nat.frequently_atTop_iff_infinite]
    exact Set.infinite_coe_iff.1 hQ
  obtain ⟨φ₁, hφ₁, hQφ⟩ := extraction_of_frequently_atTop hfreq
  have hWQ : ∀ (k : ℕ) (jq : Fin m × S), ∀ w ∈ ball (jq.2 : ℂ) r,
      G (φ₁ k + K₀) jq.1 w ∈ W (Q jq) := by
    intro k jq w hw
    have h := hP (φ₁ k) jq w hw
    rwa [hQφ k] at h
  -- Montel's theorem in the chosen charts.
  set χ : Fin m × S → PartialHomeomorph F.T (TotalModel g n) := fun jq =>
    chartAt (TotalModel g n) (Q jq : F.T) with hχ
  have hχG : ∀ (k : ℕ) (jq : Fin m × S),
      DifferentiableOn ℂ (fun w => χ jq (G (φ₁ k + K₀) jq.1 w)) (ball (jq.2 : ℂ) r) := by
    intro k jq
    have h1 : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω (χ jq) (χ jq).source :=
      contMDiffOn_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, TotalModel g n)) (n := ω) _)
    have h2 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω
        (fun w => χ jq (G (φ₁ k + K₀) jq.1 w)) (ball (jq.2 : ℂ) r) :=
      h1.comp ((hGh _ _).mono (hsub4 jq.2)) fun w hw => (hWQ k jq w hw).1
    exact (contMDiffOn_iff_contDiffOn.1 h2).differentiableOn le_top
  obtain ⟨φ₂, hφ₂, hA⟩ := montel_finset (ι := (Fin m × S) × Fin (3 * g + n - 3 + 1))
    Finset.univ (fun q => (q.1.2 : ℂ)) r hr0
    (fun q => ‖χ q.1 (Q q.1 : F.T)‖ + ρ (Q q.1 : F.T))
    (fun q => add_nonneg (norm_nonneg _) (hρ0 _).le)
    (fun q k w => χ q.1 (G (φ₁ k + K₀) q.1.1 w) q.2)
    (fun q _ k => (differentiableOn_pi.1 (hχG k q.1)) q.2)
    (fun q _ k w hw => by
      have h1 := mem_ball_iff_norm.1 (hWQ k q.1 w hw).2
      have h2 := norm_le_norm_add_norm_sub' (χ q.1 (G (φ₁ k + K₀) q.1.1 w)) (χ q.1 (Q q.1 : F.T))
      exact (norm_le_pi_norm _ q.2).trans (h2.trans (by
        simp only [hχ] at h1 ⊢
        linarith)))
  choose A hAd hAlim using fun q => hA q (Finset.mem_univ q)
  set φ : ℕ → ℕ := fun k => φ₁ (φ₂ k) + K₀ with hφ
  have hφm : StrictMono φ := fun x y h => Nat.add_lt_add_right (hφ₁ (hφ₂ h)) K₀
  set L : Fin m × S → ℂ → TotalModel g n := fun jq w i => A (jq, i) w with hL
  have hLd : ∀ jq : Fin m × S, DifferentiableOn ℂ (L jq) (ball (jq.2 : ℂ) r) := fun jq =>
    differentiableOn_pi.2 fun i => hAd (jq, i)
  have hLt : ∀ (jq : Fin m × S) (w : ℕ → ℂ) (w₁ : ℂ), w₁ ∈ ball (jq.2 : ℂ) r →
      Tendsto w atTop (𝓝 w₁) →
      Tendsto (fun k => χ jq (G (φ k) jq.1 (w k))) atTop (𝓝 (L jq w₁)) := by
    intro jq w w₁ hw₁ hw
    refine tendsto_pi_nhds.2 fun i => ?_
    refine (hAlim (jq, i)).tendsto_comp
      ((hAd (jq, i)).continuousOn.continuousWithinAt hw₁) hw₁ ?_
    exact tendsto_nhdsWithin_iff.2 ⟨hw, hw.eventually (isOpen_ball.mem_nhds hw₁)⟩
  have hLmem : ∀ (jq : Fin m × S), ∀ w ∈ ball (jq.2 : ℂ) r, L jq w ∈ (χ jq).target := by
    intro jq w hw
    refine hρsub (Q jq : F.T) ?_
    refine isClosed_ball.mem_of_tendsto (hLt jq (fun _ => w) w hw tendsto_const_nhds)
      (Eventually.of_forall fun k => ?_)
    exact ball_subset_closedBall (hWQ (φ₂ k) jq w hw).2
  have hGlim : ∀ (jq : Fin m × S) (w : ℕ → ℂ) (w₁ : ℂ), w₁ ∈ ball (jq.2 : ℂ) r →
      Tendsto w atTop (𝓝 w₁) →
      Tendsto (fun k => G (φ k) jq.1 (w k)) atTop (𝓝 ((χ jq).symm (L jq w₁))) := by
    intro jq w w₁ hw₁ hw
    have h1 := ((χ jq).continuousAt_symm (hLmem jq w₁ hw₁)).tendsto.comp
      (hLt jq w w₁ hw₁ hw)
    refine h1.congr' ?_
    filter_upwards [hw.eventually (isOpen_ball.mem_nhds hw₁)] with k hk
    exact (χ jq).left_inv (hWQ (φ₂ k) jq (w k) hk).1
  set h : Fin m → ℂ → F.T := fun j w => limUnder atTop (fun k => G (φ k) j w) with hh
  have hval : ∀ (jq : Fin m × S), ∀ w ∈ ball (jq.2 : ℂ) r,
      h jq.1 w = (χ jq).symm (L jq w) := fun jq w hw =>
    (hGlim jq (fun _ => w) w hw tendsto_const_nhds).limUnder_eq
  have hnet : ∀ w ∈ ball (0 : ℂ) 2, ∃ q : S, w ∈ ball (q : ℂ) r := by
    intro w hw
    obtain ⟨q, hq, hwq⟩ := mem_iUnion₂.1 (hScov (ball_subset_closedBall hw))
    exact ⟨⟨q, hq⟩, ball_subset_ball (half_le_self hr0.le) hwq⟩
  refine ⟨φ, h, hφm, ?_, ?_, ?_⟩
  · intro j w₀ hw₀
    obtain ⟨q, hq⟩ := hnet w₀ hw₀
    refine ContMDiffAt.contMDiffWithinAt ?_
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (L (j, q)) w₀ :=
      (((hLd (j, q)).analyticAt (isOpen_ball.mem_nhds hq)).contDiffAt).contMDiffAt
    have h2 : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω (χ (j, q)).symm
        (L (j, q) w₀) :=
      contMDiffAt_symm_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, TotalModel g n)) (n := ω) _)
        (hLmem (j, q) w₀ hq)
    refine (h2.comp w₀ h1).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hq] with w hw
    exact hval (j, q) w hw
  · intro j w₀ hw₀
    obtain ⟨q, hq⟩ := hnet w₀ hw₀
    have h1 : Tendsto (fun k => G (φ k) j w₀) atTop (𝓝 (h j w₀)) := by
      rw [hval (j, q) w₀ hq]
      exact hGlim (j, q) (fun _ => w₀) w₀ hq tendsto_const_nhds
    have h2 := (F.F.proj_continuous.tendsto _).comp h1
    have h3 : Tendsto (fun k => F.F.proj (G (φ k) j w₀)) atTop (𝓝 b) :=
      (hcb.comp hφm.tendsto_atTop).congr fun k => (hGp _ _ _).symm
    exact tendsto_nhds_unique h2 h3
  · intro j w w₀ hw₀ hw x hx
    obtain ⟨q, hq⟩ := hnet w₀ hw₀
    have h1 : Tendsto (fun k => G (φ k) j (w k)) atTop (𝓝 (h j w₀)) := by
      rw [hval (j, q) w₀ hq]
      exact hGlim (j, q) w w₀ hq hw
    refine h1.congr' ?_
    filter_upwards [hx, hw.eventually (isOpen_ball.mem_nhds hq)] with k hk hwk
    exact (hGx (φ k) j (w k) (hsub4 q hwk) (x k) hk).symm

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Limit

end
