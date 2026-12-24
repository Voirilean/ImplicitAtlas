import ImplicitAtlas.Impl.Full.DM.AutomorphismFlow.Atlas
import ImplicitAtlas.Impl.Full.DM.AutomorphismFlow.Homology

/-!
# Equicontinuity of automorphisms fixing a stabilising set

On a compact connected Riemann surface with at least three marked points, or with
nonzero first homology, the automorphisms fixing the marked points are
equicontinuous.  Consequently an infinite such group has nontrivial elements
arbitrarily close to the identity.
-/

noncomputable section
open Set Metric MeasureTheory Complex ImplicitAtlas.Full.DM.Impl.TerminalAnalysis
open scoped Manifold ContDiff Topology ENNReal Real

namespace ImplicitAtlas.Full.DM.Impl.AutomorphismFlow

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace ℂ N]
  [IsManifold 𝓘(ℂ, ℂ) ω N]

lemma finset_separated (T : Finset ℂ) : ∃ d > (0:ℝ), ∀ x ∈ T, ∀ y ∈ T, ‖x - y‖ < d → x = y := by
  classical
  obtain ⟨D, hDdef⟩ : ∃ D : Finset ℝ, D = T.offDiag.image (fun p => ‖p.1 - p.2‖) := ⟨_, rfl⟩
  by_cases hD : D.Nonempty
  · refine ⟨D.min' hD, ?_, fun x hx y hy h => ?_⟩
    · have hm := D.min'_mem hD
      generalize D.min' hD = m at hm ⊢
      rw [hDdef] at hm
      obtain ⟨p, hp, e⟩ := Finset.mem_image.mp hm
      rw [← e]
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_offDiag.mp hp).2.2)
    · by_contra hne
      have hm : ‖x - y‖ ∈ D := by
        rw [hDdef]
        exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hne⟩, rfl⟩
      exact absurd h (not_lt.mpr (D.min'_le _ hm))
  · refine ⟨1, one_pos, fun x hx y hy _ => ?_⟩
    by_contra hne
    refine hD ⟨‖x - y‖, ?_⟩
    rw [hDdef]
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hne⟩, rfl⟩

lemma mem_ball_four {c w : ℂ} {r : ℝ} (hc : ‖c‖ ≤ 2) (hr : r ≤ 1) (hw : w ∈ closedBall c r) :
    w ∈ ball (0:ℂ) 4 := by
  rw [mem_closedBall, dist_eq_norm] at hw
  rw [mem_ball_zero_iff]
  have := norm_le_norm_add_norm_sub' w c
  linarith

/-- A small coordinate disc contains at most one marked point. -/
lemma disc_separation (A : DiscAtlas N) (S : Finset N) : ∃ d > (0:ℝ), d ≤ 1 ∧
    ∀ j (c : ℂ), ‖c‖ ≤ 2 → ∀ s ∈ S, ∀ t ∈ S, s ∈ A.ψ j '' closedBall c d →
      t ∈ A.ψ j '' closedBall c d → s = t := by
  classical
  obtain ⟨d, hd, hsep⟩ := finset_separated (Finset.univ.biUnion (fun j => S.image (A.κ j)))
  refine ⟨min 1 (d/3), lt_min one_pos (by linarith), min_le_left _ _, ?_⟩
  rintro j c hc s hs t ht ⟨w, hw, hws⟩ ⟨w', hw', hwt⟩
  have h4 : ∀ v ∈ closedBall c (min 1 (d/3)), v ∈ ball (0:ℂ) 4 := fun v hv =>
    mem_ball_four hc (min_le_left _ _) hv
  have e1 : A.κ j s = w := by rw [← hws, A.κψ j w (h4 w hw)]
  have e2 : A.κ j t = w' := by rw [← hwt, A.κψ j w' (h4 w' hw')]
  have hww : w = w' := by
    have hm : ∀ u ∈ S, A.κ j u ∈ Finset.univ.biUnion (fun j => S.image (A.κ j)) := fun u hu =>
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image_of_mem _ hu⟩
    rw [← e1, ← e2]
    apply hsep _ (hm s hs) _ (hm t ht)
    rw [e1, e2, ← dist_eq_norm]
    have h1 := (mem_closedBall.mp hw).trans (min_le_right 1 (d/3))
    have h2 := (mem_closedBall.mp hw').trans (min_le_right 1 (d/3))
    have := dist_triangle_right w w' c
    linarith
  rw [← hws, ← hwt, hww]

/-- Coordinate discs are contractible. -/
lemma contractible_disc (A : DiscAtlas N) (j : A.J) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (h : ball c r ⊆ ball (0:ℂ) 4) : ContractibleSpace (A.ψ j '' ball c r) := by
  let f : ball c r → A.ψ j '' ball c r := fun w => ⟨A.ψ j w.1, w.1, w.2, rfl⟩
  have hb : Function.Bijective f := by
    constructor
    · intro a b e
      exact Subtype.ext (A.injOn j (h a.2) (h b.2) (congrArg Subtype.val e))
    · rintro ⟨y, w, hw, e⟩
      exact ⟨⟨w, hw⟩, Subtype.ext e⟩
  have hc : Continuous f := Continuous.subtype_mk
    ((A.cont j).comp_continuous continuous_subtype_val (fun w => h w.2)) _
  have ho : IsOpenMap f := by
    intro U hU
    have hU' : IsOpen (Subtype.val '' U) := isOpen_ball.isOpenMap_subtype_val U hU
    have e : f '' U = Subtype.val ⁻¹' (A.ψ j '' (Subtype.val '' U)) := by
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w.1, ⟨w, hw, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, e⟩
        exact ⟨w, hw, Subtype.ext e⟩
    rw [e]
    refine (A.openImage j _ hU' ?_).preimage continuous_subtype_val
    rintro _ ⟨w, -, rfl⟩
    exact h w.2
  haveI := (convex_ball c r).contractibleSpace (nonempty_ball.mpr hr)
  exact (Homeomorph.homeomorphOfContinuousOpen (Equiv.ofBijective f hb) hc ho).symm.contractibleSpace

lemma annulus_preconnected (c : ℂ) (r1 r2 : ℝ) (h : 0 ≤ r1) :
    IsPreconnected (ball c r2 \ closedBall c r1) := by
  have e : ball c r2 \ closedBall c r1 =
      (fun p : ℝ × ℝ => c + (p.1:ℂ) * exp ((p.2:ℂ) * I)) '' (Ioo r1 r2 ×ˢ univ) := by
    ext w
    constructor
    · rintro ⟨h2, h1⟩
      rw [mem_ball, dist_eq_norm] at h2
      rw [mem_closedBall, dist_eq_norm, not_le] at h1
      refine ⟨(‖w - c‖, arg (w - c)), ⟨⟨h1, h2⟩, mem_univ _⟩, ?_⟩
      dsimp only
      rw [Complex.norm_eq_abs, abs_mul_exp_arg_mul_I]
      ring
    · rintro ⟨⟨ρ, θ⟩, ⟨hρ, -⟩, rfl⟩
      have hn : ‖c + (ρ:ℂ) * exp ((θ:ℂ) * I) - c‖ = ρ := by
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
          mul_one, Real.norm_of_nonneg (h.trans hρ.1.le)]
      constructor
      · rw [mem_ball, dist_eq_norm, hn]
        exact hρ.2
      · rw [mem_closedBall, dist_eq_norm, hn, not_le]
        exact hρ.1
  rw [e]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop : Continuous _).continuousOn

variable [ConnectedSpace N]

/-- A disc whose boundary lands in a small disc is mapped into that small disc. -/
lemma image_disc_subset (A : DiscAtlas N) (S : Finset N)
    (hS : 3 ≤ S.card ∨ Module.finrank ℚ (VFC.HQ 1 N) ≠ 0)
    (φ : N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ N) (hφ : ∀ s ∈ S, φ s = s)
    (d : ℝ) (hsep : ∀ j (c : ℂ), ‖c‖ ≤ 2 → ∀ s ∈ S, ∀ t ∈ S, s ∈ A.ψ j '' closedBall c d →
      t ∈ A.ψ j '' closedBall c d → s = t) (hd1 : d ≤ 1)
    (j i : A.J) (a z0 : ℂ) (ha : ‖a‖ ≤ 2) (hz0 : z0 ∈ ball (0:ℂ) 1)
    (r η : ℝ) (hr : 0 < r) (hrd : r ≤ d) (hη : 0 < η) (hηd : η ≤ d) (hη8 : η ≤ 1/8)
    (hsph : ∀ w ∈ sphere a r, φ (A.ψ j w) ∈ A.ψ i '' closedBall z0 η) :
    ∀ w ∈ ball a r, φ (A.ψ j w) ∈ A.ψ i '' closedBall z0 η := by
  haveI : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace ℂ N
  haveI : LocPathConnectedSpace N := ChartedSpace.locPathConnectedSpace ℂ N
  have hz01 : ‖z0‖ < 1 := mem_ball_zero_iff.mp hz0
  have hz02 : ‖z0‖ ≤ 2 := by linarith
  have har : closedBall a r ⊆ ball (0:ℂ) 4 := fun w hw => mem_ball_four ha (hrd.trans hd1) hw
  have hη' : ball z0 (2 * η) ⊆ ball (0:ℂ) 4 := fun w hw =>
    mem_ball_four hz02 (by linarith : 2 * η ≤ 1) (ball_subset_closedBall hw)
  have hηcl : closedBall z0 η ⊆ ball z0 (2 * η) := closedBall_subset_ball (by linarith)
  obtain ⟨B, hBdef⟩ : ∃ B, B = A.ψ i '' closedBall z0 η := ⟨_, rfl⟩
  obtain ⟨O, hOdef⟩ : ∃ O, O = φ '' (A.ψ j '' ball a r) := ⟨_, rfl⟩
  have hBc : IsClosed B := by
    rw [hBdef]
    exact (A.isCompact_image i (isCompact_closedBall _ _) (hηcl.trans hη')).isClosed
  have hOo : IsOpen O := by
    rw [hOdef]
    exact φ.toHomeomorph.isOpenMap _
      (A.openImage j _ isOpen_ball (ball_subset_closedBall.trans har))
  suffices hsub : O ⊆ B by
    intro w hw
    rw [← hBdef]
    exact hsub (hOdef ▸ ⟨_, ⟨w, hw, rfl⟩, rfl⟩)
  by_contra hcon
  obtain ⟨x0, hx0O, hx0B⟩ := not_subset.mp hcon
  have hcl : closure O ⊆ O ∪ B := by
    have hc : IsClosed (φ '' (A.ψ j '' closedBall a r)) :=
      ((A.isCompact_image j (isCompact_closedBall _ _) har).image φ.continuous).isClosed
    rw [hOdef]
    refine (closure_minimal (image_mono (image_mono ball_subset_closedBall)) hc).trans ?_
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rw [← ball_union_sphere] at hw
    rcases hw with hw | hw
    · exact Or.inl ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    · exact Or.inr (hBdef ▸ hsph w hw)
  have hBcO : Bᶜ ⊆ O := by
    have hpre : IsPreconnected Bᶜ := by
      have h := A.isPreconnected_diff_disc i z0 hz0 η hη.le (by linarith)
      rwa [PreconnectedSpace.connectedComponent_eq_univ, ← compl_eq_univ_diff, ← hBdef] at h
    refine hpre.subset_left_of_subset_union hOo isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) (fun y hy => ?_) ⟨x0, hx0B, hx0O⟩
    by_cases h : y ∈ closure O
    · exact Or.inl ((hcl h).resolve_right hy)
    · exact Or.inr h
  rcases hS with hS | hS
  · classical
    have h1 : (S.filter (fun s => s ∈ B)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun s hs t ht => ?_
      rw [Finset.mem_filter, hBdef] at hs ht
      exact hsep i z0 hz02 s hs.1 t ht.1 (image_mono (closedBall_subset_closedBall hηd) hs.2)
        (image_mono (closedBall_subset_closedBall hηd) ht.2)
    have h2 : 1 < (S.filter (fun s => s ∉ B)).card := by
      have := Finset.filter_card_add_filter_neg_card_eq_card (s := S) (fun s => s ∈ B)
      omega
    obtain ⟨s, hs, t, ht, hst⟩ := Finset.one_lt_card.mp h2
    have key : ∀ u ∈ S.filter (fun s => s ∉ B), u ∈ A.ψ j '' closedBall a d := by
      intro u hu
      rw [Finset.mem_filter] at hu
      have huO := hBcO hu.2
      rw [hOdef] at huO
      obtain ⟨y, hy, e⟩ := huO
      have hyu : y = u := φ.injective (e.trans (hφ u hu.1).symm)
      rw [← hyu]
      exact image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall hrd)) hy
    exact hst (hsep j a ha s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1
      (key s hs) (key t ht))
  · apply hS
    obtain ⟨V, hVdef⟩ : ∃ V, V = A.ψ i '' ball z0 (2 * η) := ⟨_, rfl⟩
    have hVo : IsOpen V := by
      rw [hVdef]
      exact A.openImage i _ isOpen_ball hη'
    have hBV : B ⊆ V := by
      rw [hBdef, hVdef]
      exact image_mono hηcl
    have hcov : O ∪ V = univ := by
      refine eq_univ_of_forall fun y => ?_
      by_cases h : y ∈ B
      · exact Or.inr (hBV h)
      · exact Or.inl (hBcO h)
    haveI : ContractibleSpace O := by
      haveI := contractible_disc A j a r hr (ball_subset_closedBall.trans har)
      rw [hOdef]
      exact (φ.toHomeomorph.image (A.ψ j '' ball a r)).symm.contractibleSpace
    haveI : ContractibleSpace V := by
      rw [hVdef]
      exact contractible_disc A i z0 (2 * η) (by linarith) hη'
    have hOpre : IsPreconnected O := by
      rw [hOdef]
      exact ((A.isPreconnected_image j (convex_ball _ _).isPreconnected
        (ball_subset_closedBall.trans har)).image _ φ.continuous.continuousOn)
    have hW : IsOpen (O ∩ V) := hOo.inter hVo
    have hann : IsPreconnected (V \ B) := by
      have e : V \ B = A.ψ i '' (ball z0 (2 * η) \ closedBall z0 η) := by
        rw [hVdef, hBdef]
        exact (((A.injOn i).mono hη').image_diff_subset hηcl).symm
      rw [e]
      exact A.isPreconnected_image i (annulus_preconnected _ _ _ hη.le)
        (diff_subset.trans hη')
    have hannW : V \ B ⊆ O ∩ V := fun y hy => ⟨hBcO hy.2, hy.1⟩
    obtain ⟨p0, hp0⟩ : (V \ B).Nonempty := by
      have hm : z0 + ((3/2 * η : ℝ) : ℂ) ∈ ball z0 (2 * η) \ closedBall z0 η := by
        have hn : ‖((3/2 * η : ℝ) : ℂ)‖ = 3/2 * η := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        constructor
        · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hn]
          linarith
        · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hn, not_le]
          linarith
      refine ⟨A.ψ i (z0 + ((3/2 * η : ℝ) : ℂ)), ?_, ?_⟩
      · rw [hVdef]
        exact ⟨_, hm.1, rfl⟩
      · rw [hBdef]
        rintro ⟨w, hw, e⟩
        have := A.injOn i (hη' (hηcl hw)) (hη' hm.1) e
        exact hm.2 (this ▸ hw)
    have hconn : O ∩ V ⊆ connectedComponentIn (O ∩ V) p0 := by
      intro y hy
      by_contra hyc
      obtain ⟨Z, hZdef⟩ : ∃ Z, Z = connectedComponentIn (O ∩ V) y := ⟨_, rfl⟩
      have hyZ : y ∈ Z := by
        rw [hZdef]
        exact mem_connectedComponentIn hy
      have hZW : Z ⊆ O ∩ V := by
        rw [hZdef]
        exact connectedComponentIn_subset _ _
      have hZB : Z ⊆ B := by
        intro q hq
        by_contra hqB
        have hqV : q ∈ V \ B := ⟨(hZW hq).2, hqB⟩
        have h1 : q ∈ connectedComponentIn (O ∩ V) p0 :=
          hann.subset_connectedComponentIn hp0 hannW hqV
        rw [hZdef] at hq
        have h2 := connectedComponentIn_eq h1
        have h3 := connectedComponentIn_eq hq
        apply hyc
        rw [h2, ← h3, ← hZdef]
        exact hyZ
      have hZo : IsOpen Z := by
        rw [hZdef]
        exact hW.connectedComponentIn
      have hZcl : closure Z ∩ O ⊆ Z := by
        rintro q ⟨hq, hqO⟩
        have hqV : q ∈ V := hBV (closure_minimal hZB hBc hq)
        have hpre : IsPreconnected (insert q Z) := by
          have hZpre : IsPreconnected Z := by
            rw [hZdef]
            exact isPreconnected_connectedComponentIn
          exact hZpre.subset_closure (subset_insert _ _) (insert_subset hq subset_closure)
        have h := hpre.subset_connectedComponentIn (F := O ∩ V) (mem_insert_of_mem _ hyZ)
          (insert_subset ⟨hqO, hqV⟩ hZW)
        rw [← hZdef] at h
        exact h (mem_insert _ _)
      have hOZ : O ⊆ Z := by
        refine hOpre.subset_left_of_subset_union hZo isClosed_closure.isOpen_compl
          (disjoint_compl_right.mono_left subset_closure) (fun q hq => ?_)
          ⟨y, (hZW hyZ).1, hyZ⟩
        by_cases h : q ∈ closure Z
        · exact Or.inl (hZcl ⟨h, hq⟩)
        · exact Or.inr h
      exact hx0B (hZB (hOZ hx0O))
    have hpc : IsPathConnected (O ∩ V) := by
      have e : O ∩ V = connectedComponentIn (O ∩ V) p0 :=
        Subset.antisymm hconn (connectedComponentIn_subset _ _)
      refine hW.isConnected_iff_isPathConnected.mp ⟨⟨p0, hannW hp0⟩, ?_⟩
      rw [e]
      exact isPreconnected_connectedComponentIn
    exact finrank_HQ_one_of_cover O V hOo hVo hcov hpc

/-- Automorphisms fixing the marked points are uniformly equicontinuous. -/
theorem equicontinuity (A : DiscAtlas N) (S : Finset N)
    (hS : 3 ≤ S.card ∨ Module.finrank ℚ (VFC.HQ 1 N) ≠ 0) (η : ℝ) (hη : 0 < η) :
    ∃ r > (0:ℝ), r ≤ 1 ∧ ∀ φ : N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ N, (∀ s ∈ S, φ s = s) →
      ∀ j (a : ℂ), ‖a‖ ≤ 2 → ∃ i, ∃ z0 ∈ ball (0:ℂ) 1,
        ∀ w ∈ ball a r, φ (A.ψ j w) ∈ A.ψ i '' closedBall z0 η := by
  obtain ⟨d, hd, hd1, hsep⟩ := disc_separation A S
  set η1 : ℝ := min η (min d (1/16)) with hη1
  have hη10 : 0 < η1 := lt_min hη (lt_min hd (by norm_num))
  have hη1d : η1 ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hη116 : η1 ≤ 1/16 := (min_le_right _ _).trans (min_le_right _ _)
  set r2 : ℝ := min d (1/16) with hr2
  have hr20 : 0 < r2 := lt_min hd (by norm_num)
  have hr2d : r2 ≤ d := min_le_left _ _
  have hr216 : r2 ≤ 1/16 := min_le_right _ _
  set ε0 : ℝ := η1 / 4 with hε0
  have hε00 : 0 < ε0 := by positivity
  set T : ℝ≥0∞ := (Fintype.card A.J : ℝ≥0∞) * volume (ball (0:ℂ) 4) with hT
  have hTtop : T ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_lt_top.ne
  set s2 : ℝ := Real.log r2 with hs2
  set s1 : ℝ := s2 - (T.toReal + 1) / ε0 ^ 2 with hs1
  set r1 : ℝ := Real.exp s1 with hr1
  have hr10 : 0 < r1 := Real.exp_pos _
  have hr12 : r1 ≤ r2 := by
    have : 0 ≤ (T.toReal + 1) / ε0 ^ 2 := div_nonneg (by positivity) (by positivity)
    calc r1 ≤ Real.exp s2 := Real.exp_le_exp.mpr (sub_le_self s2 this)
      _ = r2 := Real.exp_log hr20
  refine ⟨r1, hr10, hr12.trans (hr216.trans (by norm_num)), fun φ hφ j a ha => ?_⟩
  have hL : T < ENNReal.ofReal (ε0 ^ 2 * (s2 - s1)) := by
    have e : ε0 ^ 2 * (s2 - s1) = T.toReal + 1 := by
      rw [hs1]
      field_simp
    rw [e]
    conv_lhs => rw [← ENNReal.ofReal_toReal hTtop]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one _)
  obtain ⟨s, hs, hI⟩ := A.exists_short_circle φ j a s1 s2 ε0 hε00 hL
  set r : ℝ := Real.exp s with hr
  have hr1r : r1 < r := Real.exp_lt_exp.mpr hs.1
  have hrr2 : r < r2 := by
    rw [hr, ← Real.exp_log hr20]
    exact Real.exp_lt_exp.mpr hs.2
  have hr0 : 0 < r := Real.exp_pos _
  have hcirc : ∀ θ : ℝ, a + exp ((s:ℂ) + (θ:ℂ) * I) ∈ ball (0:ℂ) 4 := by
    intro θ
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    have e : ‖exp ((s:ℂ) + (θ:ℂ) * I)‖ = r := by
      rw [Complex.norm_eq_abs, abs_exp]
      simp [hr]
    rw [e]
    linarith
  obtain ⟨i, z0, hz0, h0⟩ := A.cover (φ (A.ψ j (a + exp ((s:ℂ) + ((0:ℝ):ℂ) * I))))
  have h4ε : 4 * ε0 = η1 := by rw [hε0]; ring
  have hloop := A.loop_mem φ j a s ε0 hε00 (by rw [h4ε]; linarith) hcirc hI i z0 hz0 h0.symm
  rw [h4ε] at hloop
  have hsph : ∀ w ∈ sphere a r, φ (A.ψ j w) ∈ A.ψ i '' closedBall z0 η1 := by
    intro w hw
    rw [mem_sphere, dist_eq_norm] at hw
    have h := hloop (arg (w - a)) ⟨(neg_pi_lt_arg _).le, arg_le_pi _⟩
    have e : a + exp ((s:ℂ) + (arg (w - a) : ℂ) * I) = w := by
      have e1 : exp (s:ℂ) = (Complex.abs (w - a) : ℂ) := by
        rw [← Complex.ofReal_exp, ← Complex.norm_eq_abs, hw]
      rw [exp_add, e1, abs_mul_exp_arg_mul_I]
      ring
    rwa [e] at h
  have hmain := image_disc_subset A S hS φ hφ d hsep hd1 j i a z0 ha hz0 r η1 hr0
    (hrr2.le.trans hr2d) hη10 hη1d (hη116.trans (by norm_num)) hsph
  refine ⟨i, z0, hz0, fun w hw => ?_⟩
  exact image_mono (closedBall_subset_closedBall (min_le_left _ _))
    (hmain w (ball_subset_ball hr1r.le hw))

/-- Equicontinuity measured in any coordinate disc containing the image. -/
theorem equicontinuity_coord (A : DiscAtlas N) (S : Finset N)
    (hS : 3 ≤ S.card ∨ Module.finrank ℚ (VFC.HQ 1 N) ≠ 0) (τ : ℝ) (hτ : 0 < τ) :
    ∃ r > (0:ℝ), r ≤ 1 ∧ ∀ φ : N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ N, (∀ s ∈ S, φ s = s) →
      ∀ j l (a a' : ℂ), ‖a‖ ≤ 2 → ‖a' - a‖ < r → φ (A.ψ j a) ∈ A.ψ l '' closedBall 0 3 →
        φ (A.ψ j a') ∈ A.ψ l '' ball 0 4 ∧
          ‖A.κ l (φ (A.ψ j a')) - A.κ l (φ (A.ψ j a))‖ ≤ τ := by
  obtain ⟨δ, hδ, C, hC, htr⟩ := A.transition
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC
  set η : ℝ := min (δ/2) (min (τ / (2 * C)) (1/2)) with hη
  have hη0 : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hηδ : η ≤ δ/2 := min_le_left _ _
  have hητ : η ≤ τ / (2 * C) := (min_le_right _ _).trans (min_le_left _ _)
  have hη2 : η ≤ 1/2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨r, hr, hr1, h⟩ := equicontinuity A S hS η hη0
  refine ⟨r, hr, hr1, fun φ hφ j l a a' ha haa h3 => ?_⟩
  obtain ⟨i, z0, hz0, hm⟩ := h φ hφ j a ha
  obtain ⟨w1, hw1, e1⟩ := hm a (mem_ball_self hr)
  obtain ⟨w2, hw2, e2⟩ := hm a' (by rwa [mem_ball, dist_eq_norm])
  have hz01 : ‖z0‖ < 1 := mem_ball_zero_iff.mp hz0
  have hw13 : ‖w1‖ ≤ 3 := by
    rw [mem_closedBall, dist_eq_norm] at hw1
    have := norm_le_norm_add_norm_sub' w1 z0
    linarith
  have h12 : ‖w2 - w1‖ ≤ 2 * η := by
    rw [← dist_eq_norm]
    have := dist_triangle_right w2 w1 z0
    have h1 := mem_closedBall.mp hw1
    have h2 := mem_closedBall.mp hw2
    linarith
  have h := htr i l w1 w2 hw13 (by linarith) (e1 ▸ h3)
  rw [e1, e2] at h
  refine ⟨h.1, h.2.trans ?_⟩
  calc C * ‖w2 - w1‖ ≤ C * (2 * (τ / (2 * C))) :=
        mul_le_mul_of_nonneg_left (h12.trans (by linarith)) hC0.le
    _ = τ := by
        field_simp
        ring

/-- An infinite group of automorphisms fixing the marks has nontrivial elements
arbitrarily close to the identity. -/
theorem exists_near_id (A : DiscAtlas N) (S : Finset N)
    (hS : 3 ≤ S.card ∨ Module.finrank ℚ (VFC.HQ 1 N) ≠ 0)
    (hinf : Set.Infinite {e : N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ N | ∀ s ∈ S, e s = s})
    (τ : ℝ) (hτ : 0 < τ) :
    ∃ g : N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ N, (∀ s ∈ S, g s = s) ∧ (∃ x, g x ≠ x) ∧
      ∀ j, ∀ a ∈ closedBall (0:ℂ) 2,
        g (A.ψ j a) ∈ A.ψ j '' ball 0 4 ∧ ‖A.κ j (g (A.ψ j a)) - a‖ ≤ τ := by
  classical
  obtain ⟨r, hr, hr1, hE⟩ := equicontinuity_coord A S hS τ hτ
  obtain ⟨r0, hr0, hr01, hE0⟩ := equicontinuity_coord A S hS (r/8) (by positivity)
  obtain ⟨F, hF, hFfin, hFcov⟩ :=
    finite_cover_balls_of_compact (isCompact_closedBall (0:ℂ) 2) hr0
  obtain ⟨G, -, hGfin, hGcov⟩ :=
    finite_cover_balls_of_compact (isCompact_closedBall (0:ℂ) 1) (by positivity : 0 < r/8)
  haveI := hFfin.fintype
  haveI := hGfin.fintype
  have hcode : ∀ φ : N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ N, ∀ p : A.J × F, ∃ q : A.J × G, ∃ w : ℂ,
      ‖w‖ < 1 ∧ A.ψ q.1 w = φ (A.ψ p.1 p.2.1) ∧ w ∈ ball (q.2.1) (r/8) := by
    intro φ p
    obtain ⟨l, w, hw, e⟩ := A.cover (φ (A.ψ p.1 p.2.1))
    obtain ⟨g, hg, hwg⟩ := mem_iUnion₂.mp (hGcov (ball_subset_closedBall hw))
    exact ⟨(l, ⟨g, hg⟩), w, mem_ball_zero_iff.mp hw, e, hwg⟩
  choose code w hw1 hwe hwg using hcode
  obtain ⟨φ, hφ, φ', hφ', hne, heq⟩ := hinf.exists_ne_map_eq_of_mapsTo (f := code)
    (mapsTo_univ _ _) finite_univ
  have hsymm : ∀ s ∈ S, φ.symm s = s := by
    intro s hs
    conv_lhs => rw [← hφ s hs]
    exact φ.symm_apply_apply s
  refine ⟨φ'.trans φ.symm, ?_, ?_, ?_⟩
  · intro s hs
    change φ.symm (φ' s) = s
    rw [hφ' s hs, hsymm s hs]
  · by_contra h
    push_neg at h
    apply hne
    refine Diffeomorph.ext fun x => ?_
    have hx : φ.symm (φ' x) = x := h x
    calc φ x = φ (φ.symm (φ' x)) := by rw [hx]
      _ = φ' x := φ.apply_symm_apply _
  · intro j a ha
    have ha2 : ‖a‖ ≤ 2 := mem_closedBall_zero_iff.mp ha
    obtain ⟨b, hb, hab⟩ := mem_iUnion₂.mp (hFcov ha)
    have hb2 : ‖b‖ ≤ 2 := mem_closedBall_zero_iff.mp (hF hb)
    have hab' : ‖a - b‖ < r0 := by rwa [mem_ball, dist_eq_norm] at hab
    set p : A.J × F := (j, ⟨b, hb⟩) with hp
    have hc : code φ p = code φ' p := congrFun heq p
    set l := (code φ p).1 with hl
    set w0 := w φ p with hw0
    set w0' := w φ' p with hw0'
    have e0 : A.ψ l w0 = φ (A.ψ j b) := hwe φ p
    have e0' : A.ψ l w0' = φ' (A.ψ j b) := by
      rw [hl, hc]
      exact hwe φ' p
    have hn0 : ‖w0‖ < 1 := hw1 φ p
    have hn0' : ‖w0'‖ < 1 := hw1 φ' p
    have hww : ‖w0' - w0‖ ≤ r/4 := by
      have h1 := mem_ball.mp (hwg φ p)
      have h2 := mem_ball.mp (hwg φ' p)
      rw [← hc] at h2
      have := dist_triangle_right w0' w0 ((code φ p).2.1)
      rw [← dist_eq_norm]
      linarith
    have h3 : ∀ u : ℂ, ‖u‖ < 1 → A.ψ l u ∈ A.ψ l '' closedBall 0 3 := fun u hu =>
      ⟨u, mem_closedBall_zero_iff.mpr (by linarith), rfl⟩
    have h4 : ∀ u : ℂ, ‖u‖ < 1 → A.κ l (A.ψ l u) = u := fun u hu =>
      A.κψ l u (mem_ball_zero_iff.mpr (by linarith))
    obtain ⟨m1, n1⟩ := hE0 φ hφ j l b a hb2 hab' (e0 ▸ h3 w0 hn0)
    obtain ⟨m2, n2⟩ := hE0 φ' hφ' j l b a hb2 hab' (e0' ▸ h3 w0' hn0')
    rw [← e0, h4 w0 hn0] at n1
    rw [← e0', h4 w0' hn0'] at n2
    obtain ⟨u, hu⟩ : ∃ u, u = A.κ l (φ (A.ψ j a)) := ⟨_, rfl⟩
    obtain ⟨u', hu'⟩ : ∃ u', u' = A.κ l (φ' (A.ψ j a)) := ⟨_, rfl⟩
    have eu : A.ψ l u = φ (A.ψ j a) := by rw [hu]; exact (A.eq_ψ_κ m1).2
    have eu' : A.ψ l u' = φ' (A.ψ j a) := by rw [hu']; exact (A.eq_ψ_κ m2).2
    rw [← hu] at n1
    rw [← hu'] at n2
    have hu2 : ‖u‖ ≤ 2 := by
      have := norm_le_norm_add_norm_sub' u w0
      linarith
    have huu : ‖u' - u‖ < r := by
      have e : u' - u = (u' - w0') + (w0' - w0) - (u - w0) := by ring
      rw [e]
      have h5 := norm_sub_le ((u' - w0') + (w0' - w0)) (u - w0)
      have h6 := norm_add_le (u' - w0') (w0' - w0)
      linarith
    have hback : φ.symm (A.ψ l u) = A.ψ j a := by
      rw [eu]
      exact φ.symm_apply_apply _
    have ha4 : a ∈ ball (0:ℂ) 4 := mem_ball_zero_iff.mpr (by linarith)
    obtain ⟨m3, n3⟩ := hE φ.symm hsymm l j u u' hu2 huu
      (hback ▸ ⟨a, mem_closedBall_zero_iff.mpr (by linarith), rfl⟩)
    have eg : (φ'.trans φ.symm) (A.ψ j a) = φ.symm (A.ψ l u') := by
      rw [eu']
      rfl
    rw [hback, A.κψ j a ha4] at n3
    rw [eg]
    exact ⟨m3, n3⟩

end ImplicitAtlas.Full.DM.Impl.AutomorphismFlow
