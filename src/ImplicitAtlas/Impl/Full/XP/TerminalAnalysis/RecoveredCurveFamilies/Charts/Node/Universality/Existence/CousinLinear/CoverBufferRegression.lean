import Mathlib
import ImplicitAtlas.Impl.Full.GW.MarkedNodes.Topology
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear.Datum
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear.Lift
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin.Lift

/-!
# Cover and buffer regressions for the nodal linearised Cousin problem

This file provides machine-checked negative and positive regressions for
`FIX_DM_NODE_COUSIN_COVER_BUFFER`:

1. **Negative regression (`old_nodalCover_empty_of_node`, `old_smooth_halfdisc_cover_false`)**:
   Whenever the central fibre of a curve family has a node, the legacy covering axiom `hcov`—asking
   finitely many product chart half-discs `ψ i (ball 0 (1/2)) b` to cover the entire smooth locus
   of the central fibre—is unsatisfiable (`→ False`), because the finite union of compact images of
   `closedBall 0 (1/2)` lies in `smoothLocus` and is closed in `F.T`, so it cannot contain a
   sequence of smooth points on a branch converging to a node.

2. **Positive geometric regression (`repaired_buffered_cover_exists`)**:
   For every stable curve family `(F, b)` with nonempty node set, there exists a genuine geometric
   `NodalLinear.BufferedCover F b` (`BufferedCousin.WorkingCover F b`) satisfying `0 < δr < δrPlus`,
   true normalization cover `hcov` (product half-discs + inner nodal discs of radius `δr / 2`),
   pairwise disjoint `Oplus j`, marks outside `Oplus j`, and holomorphic local inverse `Z j` on the
   closed working bidisc `‖x‖ ≤ δr, ‖y‖ ≤ δr`.

3. **Positive analytic buffer regression (`repaired_closed_annulus_covered`,
   `repaired_solution_auto_bounded`)**:
   On any `D : NodalLinear.BufferedCover F b`, every point of the closed outer branch annulus
   `δr / 2 ≤ ‖ζ‖ ≤ δr` is covered by a product chart half-disc, and every admissible solution
   `x = (v, w, u, uy)` of compatible data `z = (θ, θx, θy, s)` bounded by `M` is automatically
   bounded on the full working domains `ball (0 : ℂ) D.r` and `ball (0 : ℂ) D.δr`, transferring
   boundary norms back to fixed compact interior cores (ruling out boundary coordinate blowup and
   supplying the Banach-space membership step for the Closed Graph Theorem in `SOLVE`).

Deligne–Mumford 1969 §1; Kodaira–Spencer, Acta Math. 100 (1958).
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear.CoverBufferRegression

open NodalLinear

variable {g n : ℕ}

/-! ## Shared analytic continuity helpers -/

private theorem analyticAt_deriv_continuousAt {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    ContinuousAt (deriv f) z := by
  have heq : deriv f = fun w => fderiv ℂ f w (1 : ℂ) := by
    funext w; rfl
  rw [heq]
  exact ContinuousAt.comp (g := ContinuousLinearMap.apply ℂ ℂ (1 : ℂ))
    (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).continuous.continuousAt hf.fderiv.continuousAt

private theorem fderiv_slice_continuousAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ × E → ℂ} {z : ℂ} {s0 : E} (hf : AnalyticAt ℂ f (z, s0)) (v : E) :
    ContinuousAt (fun q : ℂ => fderiv ℂ f (q, s0) ((0 : ℂ), v)) z := by
  have h1 : ContinuousAt (fun q : ℂ => fderiv ℂ f (q, s0)) z :=
    ContinuousAt.comp (g := fderiv ℂ f) hf.fderiv.continuousAt
      (continuousAt_id.prod continuousAt_const)
  exact ContinuousAt.comp (g := ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), v))
    (ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), v)).continuous.continuousAt h1

/-! ## 1. Negative regression: the legacy smooth-locus half-disc cover is impossible at any node -/

/-- Direct statement-level refutation: finitely many product chart half-discs cannot cover the
entire smooth locus of a central fibre that has a node. -/
theorem old_smooth_halfdisc_cover_false {F : CurveFamilyData g n} {b : F.B}
    {p₀ : F.T} (hp₀_proj : F.F.proj p₀ = b)
    (hp₀_ns : p₀ ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n))
    {O₀ : Set F.T} (hO₀ : IsOpen O₀) (hp₀O : p₀ ∈ O₀)
    (hiso : ∀ y ∈ O₀, F.F.proj y = b →
      y ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) → y = p₀)
    {m : ℕ} {V : Set F.B} {W : Fin m → Set F.T}
    {φ : Fin m → F.T → ℂ} {ψ : Fin m → ℂ → F.B → F.T}
    (hV : IsOpen V) (hbV : b ∈ V)
    (hW : ∀ i, IsOpen (W i) ∧ W i ⊆ F.F.proj ⁻¹' V ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (φ i) (W i) ∧
      ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
        (fun p : ℂ × F.B => ψ i p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V,
        ψ i z t ∈ W i ∧ F.F.proj (ψ i z t) = t ∧ φ i (ψ i z t) = z) ∧
      (∀ y ∈ W i, φ i y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ i (φ i y) (F.F.proj y) = y))
    (hcov : ∀ y : F.T, F.F.proj y = b →
      y ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
      ∃ i, ∃ z ∈ Metric.ball (0 : ℂ) (1/2), ψ i z b = y) : False := by
  letI : T2Space F.T := F.geom.total_hausdorff
  -- Every product chart point lies in the smooth locus (proj has a smooth local right inverse).
  have hsmooth_psi : ∀ (i : Fin m) {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 →
      ψ i z b ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) := by
    intro i z hz
    have hψ_sm : ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
        (fun p : ℂ × F.B => ψ i p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V) := (hW i).2.2.2.1
    have hsec : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) ω (fun t => ψ i z t) V := by
      have h1 : ContMDiffOn 𝓘(ℂ, BaseModel g n) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) ω
          (fun t : F.B => (z, t)) V := contMDiffOn_const.prod_mk contMDiffOn_id
      exact hψ_sm.comp h1 (fun t ht => ⟨hz, ht⟩)
    have hmdC : MDifferentiableAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (fun t => ψ i z t) b :=
      (hsec.contMDiffAt (hV.mem_nhds hbV)).mdifferentiableAt le_top
    have hmdR : MDifferentiableAt 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) (fun t => ψ i z t) b :=
      (hasMFDerivAt_restrict hmdC).mdifferentiableAt
    have hprojR : MDifferentiableAt 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, BaseModel g n) F.F.proj (ψ i z b) :=
      (hasMFDerivAt_restrict ((F.hol _).mdifferentiableAt le_top)).mdifferentiableAt
    have hcomp := hprojR.hasMFDerivAt.comp b hmdR.hasMFDerivAt
    have hev : id =ᶠ[𝓝 b] (F.F.proj ∘ fun t => ψ i z t) := by
      filter_upwards [hV.mem_nhds hbV] with t ht
      exact ((hW i).2.2.2.2.1 z hz t ht).2.1.symm
    have hmf := (hcomp.congr_of_eventuallyEq hev).mfderiv
    rw [mfderiv_id] at hmf
    intro v
    refine ⟨mfderiv 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) (fun t => ψ i z t) b v, ?_⟩
    exact (DFunLike.congr_fun hmf v).symm
  -- The union K of compact half-disc images is closed in F.T and misses p₀.
  have hpsi_cont : ∀ i, ContinuousOn (fun z => ψ i z b) (Metric.ball (0 : ℂ) 1) := by
    intro i
    have h1 : ContMDiffOn 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) ω
        (fun z : ℂ => (z, b)) (Metric.ball (0 : ℂ) 1) :=
      contMDiffOn_id.prod_mk contMDiffOn_const
    exact ((hW i).2.2.2.1.comp h1 (fun z hz => ⟨hz, hbV⟩)).continuousOn
  have hhalf_sub : Metric.closedBall (0 : ℂ) (1/2) ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball (by norm_num)
  let K : Set F.T := ⋃ i : Fin m, (fun z => ψ i z b) '' Metric.closedBall (0 : ℂ) (1/2)
  have hK_compact : IsCompact K :=
    isCompact_iUnion fun i =>
      (isCompact_closedBall (0 : ℂ) (1/2)).image_of_continuousOn ((hpsi_cont i).mono hhalf_sub)
  have hK_closed : IsClosed K := hK_compact.isClosed
  have hp₀_not_K : p₀ ∉ K := by
    rintro ⟨_, ⟨i, rfl⟩, z, hz, hzeq⟩
    dsimp only at hzeq
    exact hp₀_ns (hzeq ▸ hsmooth_psi i (hhalf_sub hz))
  -- Pick a branch preimage a₀ of p₀ on the normalization and approach it along the branch.
  obtain ⟨a₀, a₁, ha_ne, ha_iff⟩ := (F.geom.norm b).two_lifts ⟨p₀, hp₀_proj⟩ hp₀_ns
  have ha₀_eq : ν0 F b a₀ = p₀ := congrArg Subtype.val ((ha_iff a₀).2 (Or.inl rfl))
  set e := chartAt ℂ a₀
  set w₀ : ℂ := e a₀
  have ha₀_src : a₀ ∈ e.source := mem_chart_source ℂ a₀
  have hw₀_tgt : w₀ ∈ e.target := e.map_source ha₀_src
  have he_symm_w₀ : e.symm w₀ = a₀ := e.left_inv ha₀_src
  have hcont_symm : ContinuousAt e.symm w₀ := e.continuousAt_symm hw₀_tgt
  have hcont_ν : ContinuousAt (fun w => ν0 F b (e.symm w)) w₀ :=
    (ν0_smooth F b).continuous.continuousAt.comp hcont_symm
  have hnhds : ∀ᶠ w in 𝓝 w₀,
      w ∈ e.target ∧ e.symm w ≠ a₁ ∧ ν0 F b (e.symm w) ∈ O₀ ∧ ν0 F b (e.symm w) ∉ K := by
    have h1 : e.target ∈ 𝓝 w₀ := e.open_target.mem_nhds hw₀_tgt
    have h2 : e.symm ⁻¹' {a₁}ᶜ ∈ 𝓝 w₀ :=
      hcont_symm.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds (by rwa [he_symm_w₀]))
    have h3 : (fun w => ν0 F b (e.symm w)) ⁻¹' O₀ ∈ 𝓝 w₀ :=
      hcont_ν.preimage_mem_nhds (hO₀.mem_nhds (by simp [he_symm_w₀, ha₀_eq, hp₀O]))
    have h4 : (fun w => ν0 F b (e.symm w)) ⁻¹' Kᶜ ∈ 𝓝 w₀ :=
      hcont_ν.preimage_mem_nhds (hK_closed.isOpen_compl.mem_nhds (by simp [he_symm_w₀, ha₀_eq, hp₀_not_K]))
    filter_upwards [h1, h2, h3, h4] with w hw1 hw2 hw3 hw4
    exact ⟨hw1, hw2, hw3, hw4⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hnhds
  set w : ℂ := w₀ + ((ε / 2 : ℝ) : ℂ)
  have hw_dist : dist w w₀ < ε := by
    rw [dist_eq_norm, show w - w₀ = ((ε / 2 : ℝ) : ℂ) by simp [w],
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  obtain ⟨hw_tgt, hne_a₁, hmem_O₀, hnot_K⟩ := hball hw_dist
  have hne_a₀ : e.symm w ≠ a₀ := by
    intro h
    have h1 := congrArg e h
    rw [e.right_inv hw_tgt] at h1
    have h2 : ((ε / 2 : ℝ) : ℂ) = 0 := by
      have : w - w₀ = 0 := sub_eq_zero.2 h1
      simpa [w] using this
    have h3 : ε / 2 = 0 := Complex.ofReal_eq_zero.1 h2
    linarith
  have hne_p₀ : ν0 F b (e.symm w) ≠ p₀ := by
    intro h
    have hsub : (F.geom.norm b).ν (e.symm w) = ⟨p₀, hp₀_proj⟩ := Subtype.ext h
    rcases (ha_iff (e.symm w)).1 hsub with h0 | h1
    · exact hne_a₀ h0
    · exact hne_a₁ h1
  have hsm_w : ν0 F b (e.symm w) ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) := by
    by_contra hns
    exact hne_p₀ (hiso _ hmem_O₀ (ν0_proj _) hns)
  obtain ⟨i, z, hz, hψ⟩ := hcov _ (ν0_proj _) hsm_w
  exact hnot_K (mem_iUnion.2 ⟨i, z, Metric.ball_subset_closedBall hz, hψ⟩)

/-- **Negative regression:** the legacy `NodalLinear.NodalCover F b` is empty whenever the central
fibre has at least one node. -/
theorem old_nodalCover_empty_of_node {F : CurveFamilyData g n} {b : F.B}
    (D : NodalCover F b) (hne : (F.obj b).val.curve.nodes.Nonempty) : False := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨j, rfl⟩ := D.hq_all x₀ hx₀
  have hp₀_proj : F.F.proj (F.realise b (D.q j)).val = b := (F.realise b (D.q j)).2
  have hp₀_ns : (F.realise b (D.q j)).val ∉
      F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) :=
    (D.hns j _ (D.hpO j)).2 ⟨D.hX0 j, D.hY0 j⟩
  have hiso : ∀ y ∈ D.O j, F.F.proj y = b →
      y ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
      y = (F.realise b (D.q j)).val := by
    intro y hyO hyp hns
    obtain ⟨hX, hY⟩ := (D.hns j y hyO).1 hns
    exact D.hinj j y hyO _ (D.hpO j) (hyp.trans hp₀_proj.symm)
      (hX.trans (D.hX0 j).symm) (hY.trans (D.hY0 j).symm)
  exact old_smooth_halfdisc_cover_false hp₀_proj hp₀_ns (D.hO j) (D.hpO j) hiso
    D.hV D.hbV D.hW D.hcov

/-! ## 2. Positive geometric regression: existence of a repaired buffered cover -/

/-- **Positive regression:** every stable nodal curve family `(F, b)` admits a genuine geometric
`BufferedCover F b` with strict radius buffer `0 < δr < δrPlus`, true normalization cover `hcov`,
pairwise disjoint `Oplus j`, marks disjoint from `Oplus j`, and holomorphic inverse `Z j` defined
on the closed working bidisc. -/
theorem repaired_buffered_cover_exists (hg : stableRange g n)
    (F : CurveFamilyData g n) (b : F.B) (hne : (F.obj b).val.curve.nodes.Nonempty) :
    ∃ D : BufferedCover F b,
      0 < D.δr ∧ D.δr < D.δrPlus ∧ D.V ⊆ D.Vn ∧
      (∀ y, F.F.proj y = b →
        (∃ i, ∃ z ∈ Metric.ball (0 : ℂ) (1/2), D.ψ i z b = y) ∨
          ∃ j, y ∈ D.O j ∧ ‖D.X j y‖ < D.δr / 2 ∧ ‖D.Y j y‖ < D.δr / 2) ∧
      (∀ j j', j ≠ j' → Disjoint (D.Oplus j) (D.Oplus j')) ∧
      (∀ j k, F.F.mark k b ∉ D.Oplus j) ∧
      (∀ j a, a ∈ D.Vn → ∀ x y : ℂ, ‖x‖ ≤ D.δr → ‖y‖ ≤ D.δr → x * y = D.τ j a →
        D.Z j a x y ∈ D.Oplus j ∧ F.F.proj (D.Z j a x y) = a ∧
          D.X j (D.Z j a x y) = x ∧ D.Y j (D.Z j a x y) = y) := by
  obtain ⟨B, hδr, hlt, hVVn, hcov, hZcl⟩ :=
    BufferedCousin.exists_buffered_nodal_cover g n hg F b hne F b
      (MarkedCurve.Iso.refl (F.obj b).val)
  refine ⟨{ toBufferedNodalCover := B, r := 3/4, r_lo := le_refl _, r_hi := by norm_num },
    hδr, hlt, hVVn, hcov, B.hdisj, B.hmark_node, hZcl⟩

/-! ## 3. Positive analytic buffer regression: core-to-boundary norm transfer -/

/-- On a repaired buffered cover, every point of the closed outer branch annulus
`δr / 2 ≤ ‖ζ‖ ≤ δr` (including the boundary `‖ζ‖ = δr`) is covered by a product chart half-disc. -/
theorem repaired_closed_annulus_covered {F : CurveFamilyData g n} {b : F.B}
    (D : BufferedCover F b) (j : Fin D.δ) {ζ : ℂ} (hlo : D.δr / 2 ≤ ‖ζ‖) (hhi : ‖ζ‖ ≤ D.δr) :
    (∃ i, ∃ z ∈ Metric.ball (0 : ℂ) (1/2), D.ψ i z b = D.Z j b ζ 0) ∧
    (∃ i, ∃ z ∈ Metric.ball (0 : ℂ) (1/2), D.ψ i z b = D.Z j b 0 ζ) := by
  have h0lt : ‖(0 : ℂ)‖ < D.δrPlus := by rw [norm_zero]; exact D.hδr.trans D.hδr_lt
  have hζlt : ‖ζ‖ < D.δrPlus := lt_of_le_of_lt hhi D.hδr_lt
  constructor
  · obtain ⟨hmem, hproj, hX, _⟩ := D.hinverse j b D.hbVn ζ 0 hζlt h0lt (by rw [mul_zero, D.hτb])
    rcases D.hcov (D.Z j b ζ 0) hproj with hdisc | ⟨j', hj'O, hj'X, _⟩
    · exact hdisc
    · by_cases hjj' : j' = j
      · subst hjj'; rw [hX] at hj'X; linarith
      · exact absurd (D.O_subset j' hj'O)
          (Set.disjoint_left.1 (D.hdisj j j' (Ne.symm hjj')) hmem)
  · obtain ⟨hmem, hproj, _, hY⟩ := D.hinverse j b D.hbVn 0 ζ h0lt hζlt (by rw [zero_mul, D.hτb])
    rcases D.hcov (D.Z j b 0 ζ) hproj with hdisc | ⟨j', hj'O, _, hj'Y⟩
    · exact hdisc
    · by_cases hjj' : j' = j
      · subst hjj'; rw [hY] at hj'Y; linarith
      · exact absurd (D.O_subset j' hj'O)
          (Set.disjoint_left.1 (D.hdisj j j' (Ne.symm hjj')) hmem)

/-- Helper: holomorphic chart change `G i k` has nonzero derivative on `ball 0 1 ∩ ψ i⁻¹ W k`. -/
private theorem G_analytic_and_deriv_ne {F : CurveFamilyData g n} {b : F.B}
    (D : BufferedCover F b) (i k : Fin D.m) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hW : D.ψ i z b ∈ D.W k) :
    AnalyticAt ℂ (D.Φ i k) (z, D.s0) ∧
    AnalyticAt ℂ (D.G i k) z ∧
    deriv (D.G i k) z ≠ 0 ∧
    (∀ v : BaseModel g n,
      D.KS i k v z = fderiv ℂ (D.Φ i k) (z, D.s0) (0, v) / deriv (D.G i k) z) := by
  have hΦ : AnalyticAt ℂ (D.Φ i k) (z, D.s0) :=
    D.analytic_comp (D.hW k).1 (D.hW k).2.2.1 i hz hW
  have hG : AnalyticAt ℂ (D.G i k) z := by
    have h1 : AnalyticAt ℂ (fun w : ℂ => (w, D.s0)) z := analyticAt_id.prod analyticAt_const
    have h2 : AnalyticAt ℂ (fun w => D.Φ i k (w, D.s0)) z := AnalyticAt.comp (g := D.Φ i k) hΦ h1
    exact h2.congr (Eventually.of_forall fun w => D.Φ_s0 i k w)
  have hGk_mem : D.G i k z ∈ Metric.ball (0 : ℂ) 1 := (D.chart_mem k hW).1
  have hψk_eq : D.ψ k (D.G i k z) b = D.ψ i z b := by
    have h := (D.chart_mem k hW).2
    rw [(D.psi_mem i hz).2.1] at h
    exact h
  have hGinv : AnalyticAt ℂ (D.G k i) (D.G i k z) := by
    have hΦ' : AnalyticAt ℂ (D.Φ k i) (D.G i k z, D.s0) :=
      D.analytic_comp (D.hW i).1 (D.hW i).2.2.1 k hGk_mem (hψk_eq.symm ▸ (D.psi_mem i hz).1)
    have h1 : AnalyticAt ℂ (fun w : ℂ => (w, D.s0)) (D.G i k z) := analyticAt_id.prod analyticAt_const
    have h2 : AnalyticAt ℂ (fun w => D.Φ k i (w, D.s0)) (D.G i k z) :=
      AnalyticAt.comp (g := D.Φ k i) hΦ' h1
    exact h2.congr (Eventually.of_forall fun w => D.Φ_s0 k i w)
  have hev : ∀ᶠ w in 𝓝 z, D.G k i (D.G i k w) = w := by
    have h1 : Metric.ball (0 : ℂ) 1 ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hz
    have h2 : (fun w => D.ψ i w b) ⁻¹' D.W k ∈ 𝓝 z :=
      ((D.psi_cont i).continuousAt (Metric.isOpen_ball.mem_nhds hz)).preimage_mem_nhds
        ((D.hW k).1.mem_nhds hW)
    filter_upwards [h1, h2] with w hw1 hwW
    have hc := (D.chart_mem k hwW).2
    rw [(D.psi_mem i hw1).2.1] at hc
    show D.φ i (D.ψ k (D.φ k (D.ψ i w b)) b) = w
    rw [hc, (D.psi_mem i hw1).2.2]
  have hne : deriv (D.G i k) z ≠ 0 :=
    BufferedCousin.deriv_ne_of_left_inverse hG.differentiableAt hGinv.differentiableAt hev
  refine ⟨hΦ, hG, hne, fun v => ?_⟩
  unfold BufferedCousin.WorkingCover.KS
  have h : (fun s => D.φ k (D.ψ i z s)) =ᶠ[𝓝 b]
      fun s => D.Φ i k (z, chartAt (BaseModel g n) b s) := by
    filter_upwards [(chartAt (BaseModel g n) b).open_source.mem_nhds (mem_chart_source _ b)]
      with s hs
    show D.φ k (D.ψ i z s) =
      D.φ k (D.ψ i z ((chartAt (BaseModel g n) b).symm (chartAt (BaseModel g n) b s)))
    rw [(chartAt (BaseModel g n) b).left_inv hs]
  rw [D.mf_slice hΦ.differentiableAt h v]

/-- Helper: branch coordinate `Xb i j` on `ball 0 1 ∩ ψ i⁻¹ Oplus j` with `X ≠ 0` is analytic,
has nonzero derivative, and its base derivative matches the 2-variable `fderiv`. -/
private theorem Xb_analytic_and_deriv_ne {F : CurveFamilyData g n} {b : F.B}
    (D : BufferedCover F b) (i : Fin D.m) (j : Fin D.δ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hO : D.ψ i z b ∈ D.Oplus j) (hXne : D.X j (D.ψ i z b) ≠ 0) :
    AnalyticAt ℂ (fun p => D.X j (D.Ψ i p)) (z, D.s0) ∧
    AnalyticAt ℂ (D.Xb i j) z ∧
    deriv (D.Xb i j) z ≠ 0 ∧
    (∀ v : BaseModel g n,
      (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun s => D.X j (D.ψ i z s)) b v) =
        fderiv ℂ (fun p => D.X j (D.Ψ i p)) (z, D.s0) (0, v)) := by
  have hΦ : AnalyticAt ℂ (fun p => D.X j (D.Ψ i p)) (z, D.s0) :=
    D.analytic_comp (D.hOplus j) (D.hX j) i hz hO
  have hXb : AnalyticAt ℂ (D.Xb i j) z := by
    have h1 : AnalyticAt ℂ (fun w : ℂ => (w, D.s0)) z := analyticAt_id.prod analyticAt_const
    have h2 : AnalyticAt ℂ (fun w => D.X j (D.Ψ i (w, D.s0))) z :=
      AnalyticAt.comp (g := fun p => D.X j (D.Ψ i p)) hΦ h1
    exact h2.congr (Eventually.of_forall fun w => by
      show D.X j (D.Ψ i (w, D.s0)) = D.X j (D.ψ i w b); rw [D.Ψ_s0])
  have hprod : D.X j (D.ψ i z b) * D.Y j (D.ψ i z b) = 0 := by
    have h := D.hprod j _ hO
    rw [(D.psi_mem i hz).2.1, D.hτb] at h
    exact h
  have hY0 : D.Y j (D.ψ i z b) = 0 := (mul_eq_zero.1 hprod).resolve_left hXne
  have hζlt : ‖D.Xb i j z‖ < D.δrPlus := (D.hbound j _ hO).1
  have hZeq : D.Z j b (D.Xb i j z) 0 = D.ψ i z b := by
    have h0lt : ‖(0 : ℂ)‖ < D.δrPlus := by rw [norm_zero]; exact D.hδr.trans D.hδr_lt
    obtain ⟨hZm, hZp, hZX, hZY⟩ := D.hinverse j b D.hbVn (D.Xb i j z) 0 hζlt h0lt (by rw [mul_zero, D.hτb])
    exact D.hinj j _ hZm _ hO (hZp.trans (D.psi_mem i hz).2.1.symm) hZX (hZY.trans hY0.symm)
  have hinv_an : AnalyticAt ℂ (fun ζ => D.φ i (D.Z j b ζ 0)) (D.Xb i j z) := by
    have hU : IsOpen (Metric.ball (0 : ℂ) D.δrPlus ∩ (fun ζ => D.Z j b ζ 0) ⁻¹' D.W i) :=
      (D.branch_smooth_x j).continuousOn.isOpen_inter_preimage Metric.isOpen_ball (D.hW i).1
    have hc : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun ζ => D.φ i (D.Z j b ζ 0))
        (Metric.ball (0 : ℂ) D.δrPlus ∩ (fun ζ => D.Z j b ζ 0) ⁻¹' D.W i) :=
      (D.hW i).2.2.1.comp ((D.branch_smooth_x j).mono inter_subset_left) (fun _ h => h.2)
    have hcd : ContDiffOn ℂ ω (fun ζ => D.φ i (D.Z j b ζ 0))
        (Metric.ball (0 : ℂ) D.δrPlus ∩ (fun ζ => D.Z j b ζ 0) ⁻¹' D.W i) :=
      contMDiffOn_iff_contDiffOn.1 hc
    refine (hcd.contDiffAt (hU.mem_nhds ⟨mem_ball_zero_iff.2 hζlt, ?_⟩)).analyticAt
    rw [mem_preimage, hZeq]
    exact (D.psi_mem i hz).1
  have hev : ∀ᶠ w in 𝓝 z, D.φ i (D.Z j b (D.Xb i j w) 0) = w := by
    have h1 : Metric.ball (0 : ℂ) 1 ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hz
    have h2 : (fun w => D.ψ i w b) ⁻¹' D.Oplus j ∈ 𝓝 z :=
      ((D.psi_cont i).continuousAt (Metric.isOpen_ball.mem_nhds hz)).preimage_mem_nhds
        ((D.hOplus j).mem_nhds hO)
    have h3 : ∀ᶠ w in 𝓝 z, D.Xb i j w ≠ 0 := hXb.continuousAt.eventually_ne hXne
    filter_upwards [h1, h2, h3] with w hw1 hwO hwne
    have hpw : D.X j (D.ψ i w b) * D.Y j (D.ψ i w b) = 0 := by
      have h := D.hprod j _ hwO; rw [(D.psi_mem i hw1).2.1, D.hτb] at h; exact h
    have hYw : D.Y j (D.ψ i w b) = 0 := (mul_eq_zero.1 hpw).resolve_left hwne
    have h0lt : ‖(0 : ℂ)‖ < D.δrPlus := by rw [norm_zero]; exact D.hδr.trans D.hδr_lt
    obtain ⟨hZm, hZp, hZX, hZY⟩ :=
      D.hinverse j b D.hbVn (D.Xb i j w) 0 (D.hbound j _ hwO).1 h0lt (by rw [mul_zero, D.hτb])
    have heq : D.Z j b (D.Xb i j w) 0 = D.ψ i w b :=
      D.hinj j _ hZm _ hwO (hZp.trans (D.psi_mem i hw1).2.1.symm) hZX (hZY.trans hYw.symm)
    rw [heq, (D.psi_mem i hw1).2.2]
  have hne : deriv (D.Xb i j) z ≠ 0 :=
    BufferedCousin.deriv_ne_of_left_inverse hXb.differentiableAt hinv_an.differentiableAt hev
  refine ⟨hΦ, hXb, hne, fun v => ?_⟩
  have h : (fun s => D.X j (D.ψ i z s)) =ᶠ[𝓝 b]
      fun s => D.X j (D.Ψ i (z, chartAt (BaseModel g n) b s)) := by
    filter_upwards [(chartAt (BaseModel g n) b).open_source.mem_nhds (mem_chart_source _ b)]
      with s hs
    show D.X j (D.ψ i z s) =
      D.X j (D.ψ i z ((chartAt (BaseModel g n) b).symm (chartAt (BaseModel g n) b s)))
    rw [(chartAt (BaseModel g n) b).left_inv hs]
  exact D.mf_slice hΦ.differentiableAt h v

/-- Symmetric helper for the `Y`-branch coordinate `Yb i j`. -/
private theorem Yb_analytic_and_deriv_ne {F : CurveFamilyData g n} {b : F.B}
    (D : BufferedCover F b) (i : Fin D.m) (j : Fin D.δ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hO : D.ψ i z b ∈ D.Oplus j) (hYne : D.Y j (D.ψ i z b) ≠ 0) :
    AnalyticAt ℂ (fun p => D.Y j (D.Ψ i p)) (z, D.s0) ∧
    AnalyticAt ℂ (D.Yb i j) z ∧
    deriv (D.Yb i j) z ≠ 0 ∧
    (∀ v : BaseModel g n,
      (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun s => D.Y j (D.ψ i z s)) b v) =
        fderiv ℂ (fun p => D.Y j (D.Ψ i p)) (z, D.s0) (0, v)) := by
  have hΦ : AnalyticAt ℂ (fun p => D.Y j (D.Ψ i p)) (z, D.s0) :=
    D.analytic_comp (D.hOplus j) (D.hY j) i hz hO
  have hYb : AnalyticAt ℂ (D.Yb i j) z := by
    have h1 : AnalyticAt ℂ (fun w : ℂ => (w, D.s0)) z := analyticAt_id.prod analyticAt_const
    have h2 : AnalyticAt ℂ (fun w => D.Y j (D.Ψ i (w, D.s0))) z :=
      AnalyticAt.comp (g := fun p => D.Y j (D.Ψ i p)) hΦ h1
    exact h2.congr (Eventually.of_forall fun w => by
      show D.Y j (D.Ψ i (w, D.s0)) = D.Y j (D.ψ i w b); rw [D.Ψ_s0])
  have hprod : D.X j (D.ψ i z b) * D.Y j (D.ψ i z b) = 0 := by
    have h := D.hprod j _ hO
    rw [(D.psi_mem i hz).2.1, D.hτb] at h
    exact h
  have hX0 : D.X j (D.ψ i z b) = 0 := (mul_eq_zero.1 hprod).resolve_right hYne
  have hζlt : ‖D.Yb i j z‖ < D.δrPlus := (D.hbound j _ hO).2
  have hZeq : D.Z j b 0 (D.Yb i j z) = D.ψ i z b := by
    have h0lt : ‖(0 : ℂ)‖ < D.δrPlus := by rw [norm_zero]; exact D.hδr.trans D.hδr_lt
    obtain ⟨hZm, hZp, hZX, hZY⟩ := D.hinverse j b D.hbVn 0 (D.Yb i j z) h0lt hζlt (by rw [zero_mul, D.hτb])
    exact D.hinj j _ hZm _ hO (hZp.trans (D.psi_mem i hz).2.1.symm) (hZX.trans hX0.symm) hZY
  have hinv_an : AnalyticAt ℂ (fun ζ => D.φ i (D.Z j b 0 ζ)) (D.Yb i j z) := by
    have hU : IsOpen (Metric.ball (0 : ℂ) D.δrPlus ∩ (fun ζ => D.Z j b 0 ζ) ⁻¹' D.W i) :=
      (D.branch_smooth_y j).continuousOn.isOpen_inter_preimage Metric.isOpen_ball (D.hW i).1
    have hc : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun ζ => D.φ i (D.Z j b 0 ζ))
        (Metric.ball (0 : ℂ) D.δrPlus ∩ (fun ζ => D.Z j b 0 ζ) ⁻¹' D.W i) :=
      (D.hW i).2.2.1.comp ((D.branch_smooth_y j).mono inter_subset_left) (fun _ h => h.2)
    have hcd : ContDiffOn ℂ ω (fun ζ => D.φ i (D.Z j b 0 ζ))
        (Metric.ball (0 : ℂ) D.δrPlus ∩ (fun ζ => D.Z j b 0 ζ) ⁻¹' D.W i) :=
      contMDiffOn_iff_contDiffOn.1 hc
    refine (hcd.contDiffAt (hU.mem_nhds ⟨mem_ball_zero_iff.2 hζlt, ?_⟩)).analyticAt
    rw [mem_preimage, hZeq]
    exact (D.psi_mem i hz).1
  have hev : ∀ᶠ w in 𝓝 z, D.φ i (D.Z j b 0 (D.Yb i j w)) = w := by
    have h1 : Metric.ball (0 : ℂ) 1 ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hz
    have h2 : (fun w => D.ψ i w b) ⁻¹' D.Oplus j ∈ 𝓝 z :=
      ((D.psi_cont i).continuousAt (Metric.isOpen_ball.mem_nhds hz)).preimage_mem_nhds
        ((D.hOplus j).mem_nhds hO)
    have h3 : ∀ᶠ w in 𝓝 z, D.Yb i j w ≠ 0 := hYb.continuousAt.eventually_ne hYne
    filter_upwards [h1, h2, h3] with w hw1 hwO hwne
    have hpw : D.X j (D.ψ i w b) * D.Y j (D.ψ i w b) = 0 := by
      have h := D.hprod j _ hwO; rw [(D.psi_mem i hw1).2.1, D.hτb] at h; exact h
    have hXw : D.X j (D.ψ i w b) = 0 := (mul_eq_zero.1 hpw).resolve_right hwne
    have h0lt : ‖(0 : ℂ)‖ < D.δrPlus := by rw [norm_zero]; exact D.hδr.trans D.hδr_lt
    obtain ⟨hZm, hZp, hZX, hZY⟩ :=
      D.hinverse j b D.hbVn 0 (D.Yb i j w) h0lt (D.hbound j _ hwO).2 (by rw [zero_mul, D.hτb])
    have heq : D.Z j b 0 (D.Yb i j w) = D.ψ i w b :=
      D.hinj j _ hZm _ hwO (hZp.trans (D.psi_mem i hw1).2.1.symm) (hZX.trans hXw.symm) hZY
    rw [heq, (D.psi_mem i hw1).2.2]
  have hne : deriv (D.Yb i j) z ≠ 0 :=
    BufferedCousin.deriv_ne_of_left_inverse hYb.differentiableAt hinv_an.differentiableAt hev
  refine ⟨hΦ, hYb, hne, fun v => ?_⟩
  have h : (fun s => D.Y j (D.ψ i z s)) =ᶠ[𝓝 b]
      fun s => D.Y j (D.Ψ i (z, chartAt (BaseModel g n) b s)) := by
    filter_upwards [(chartAt (BaseModel g n) b).open_source.mem_nhds (mem_chart_source _ b)]
      with s hs
    show D.Y j (D.ψ i z s) =
      D.Y j (D.ψ i z ((chartAt (BaseModel g n) b).symm (chartAt (BaseModel g n) b s)))
    rw [(chartAt (BaseModel g n) b).left_inv hs]
  exact D.mf_slice hΦ.differentiableAt h v

/-- **Positive analytic regression:** On any repaired buffered cover `D : BufferedCover F b`, every
admissible solution `x = (v, w, u, uy)` of bounded data `z = (θ, θx, θy, s)` is automatically
bounded on the full working discs `ball (0 : ℂ) D.r` and `ball (0 : ℂ) D.δr`. -/
theorem repaired_solution_auto_bounded {F : CurveFamilyData g n} {b : F.B}
    (D : BufferedCover F b) {M : ℝ} {z : BufferedDat D} {x : BufferedSol D}
    (hadm : D.Adm x) (hsol : D.Solves x z)
    (hθ : ∀ i j, ∀ z' ∈ D.Ov i j, ‖z.θ i j z'‖ ≤ M)
    (hθx : ∀ i j, ∀ z' ∈ D.Ax i j, ‖z.θx i j z'‖ ≤ M)
    (hθy : ∀ i j, ∀ z' ∈ D.Ay i j, ‖z.θy i j z'‖ ≤ M) :
    (∀ i, ∃ B : ℝ, ∀ z' ∈ Metric.ball (0 : ℂ) D.r, ‖x.w i z'‖ ≤ B) ∧
    (∀ j, ∃ B : ℝ, ∀ ζ ∈ Metric.ball (0 : ℂ) D.δr, ‖x.u j ζ‖ ≤ B ∧ ‖x.uy j ζ‖ ≤ B) := by
  letI : T2Space F.T := F.geom.total_hausdorff
  have hhalf_r : Metric.closedBall (0 : ℂ) (1/2) ⊆ Metric.ball (0 : ℂ) D.r :=
    Metric.closedBall_subset_ball (by linarith [D.r_lo])
  have hhalf_1 : Metric.closedBall (0 : ℂ) (1/2) ⊆ Metric.ball (0 : ℂ) 1 :=
    hhalf_r.trans D.ball_sub
  have hcl_r : Metric.closedBall (0 : ℂ) D.r ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball D.r_hi
  have hhalf_δ : Metric.closedBall (0 : ℂ) (D.δr / 2) ⊆ Metric.ball (0 : ℂ) D.δr :=
    Metric.closedBall_subset_ball (by linarith [D.hδr])
  have hcl_δ : Metric.closedBall (0 : ℂ) D.δr ⊆ Metric.ball (0 : ℂ) D.δrPlus :=
    Metric.closedBall_subset_ball D.hδr_lt
  have hhalf_δPlus : Metric.closedBall (0 : ℂ) (D.δr / 2) ⊆ Metric.ball (0 : ℂ) D.δrPlus :=
    hhalf_δ.trans (Metric.ball_subset_ball D.hδr_lt.le)
  have h0lt : ‖(0 : ℂ)‖ < D.δrPlus := by rw [norm_zero]; exact D.hδr.trans D.hδr_lt
  constructor
  · -- Part 1: every w i is bounded on ball 0 D.r via compact core pieces Kd, Kx, Ky
    intro i
    let Kd : Fin D.m → Set ℂ := fun k => Metric.closedBall (0 : ℂ) D.r ∩
      (fun z' => D.ψ i z' b) ⁻¹' ((fun z' => D.ψ k z' b) '' Metric.closedBall (0 : ℂ) (1/2))
    let Kx : Fin D.δ → Set ℂ := fun j => Metric.closedBall (0 : ℂ) D.r ∩
      (fun z' => D.ψ i z' b) ⁻¹' ((fun ζ => D.Z j b ζ 0) '' Metric.closedBall (0 : ℂ) (D.δr / 2))
    let Ky : Fin D.δ → Set ℂ := fun j => Metric.closedBall (0 : ℂ) D.r ∩
      (fun z' => D.ψ i z' b) ⁻¹' ((fun ζ => D.Z j b 0 ζ) '' Metric.closedBall (0 : ℂ) (D.δr / 2))
    have hKdc : ∀ k, IsCompact (Kd k) := fun k =>
      (isCompact_closedBall (0 : ℂ) D.r).of_isClosed_subset
        (((D.psi_cont i).mono hcl_r).preimage_isClosed_of_isClosed Metric.isClosed_ball
          ((isCompact_closedBall (0 : ℂ) (1/2)).image_of_continuousOn
            ((D.psi_cont k).mono hhalf_1)).isClosed)
        inter_subset_left
    have hKxc : ∀ j, IsCompact (Kx j) := fun j =>
      (isCompact_closedBall (0 : ℂ) D.r).of_isClosed_subset
        (((D.psi_cont i).mono hcl_r).preimage_isClosed_of_isClosed Metric.isClosed_ball
          ((isCompact_closedBall (0 : ℂ) (D.δr / 2)).image_of_continuousOn
            ((D.branch_smooth_x j).continuousOn.mono hhalf_δPlus)).isClosed)
        inter_subset_left
    have hKyc : ∀ j, IsCompact (Ky j) := fun j =>
      (isCompact_closedBall (0 : ℂ) D.r).of_isClosed_subset
        (((D.psi_cont i).mono hcl_r).preimage_isClosed_of_isClosed Metric.isClosed_ball
          ((isCompact_closedBall (0 : ℂ) (D.δr / 2)).image_of_continuousOn
            ((D.branch_smooth_y j).continuousOn.mono hhalf_δPlus)).isClosed)
        inter_subset_left
    have hBd : ∀ k, ∃ C : ℝ, ∀ z' ∈ Kd k,
        ‖D.KS i k x.v z' + x.w k (D.G i k z') / deriv (D.G i k) z'‖ ≤ C := by
      intro k
      refine (hKdc k).exists_bound_of_continuousOn fun z' hz' => ContinuousAt.continuousWithinAt ?_
      obtain ⟨hzcl, w', hw'cl, he⟩ := hz'
      dsimp only at he
      have hW : D.ψ i z' b ∈ D.W k := he ▸ (D.psi_mem k (hhalf_1 hw'cl)).1
      have hGmem : D.G i k z' ∈ Metric.ball (0 : ℂ) D.r := by
        show D.φ k (D.ψ i z' b) ∈ _
        rw [← he, (D.psi_mem k (hhalf_1 hw'cl)).2.2]
        exact hhalf_r hw'cl
      obtain ⟨hΦ, hG, hne, _⟩ := G_analytic_and_deriv_ne D i k (hcl_r hzcl) hW
      have hdG : ContinuousAt (deriv (D.G i k)) z' := analyticAt_deriv_continuousAt hG
      have hKS_cont : ContinuousAt (fun q => D.KS i k x.v q) z' := by
        refine ((fderiv_slice_continuousAt hΦ x.v).div hdG hne).congr ?_
        have hopen1 : Metric.ball (0 : ℂ) 1 ∈ 𝓝 z' := Metric.isOpen_ball.mem_nhds (hcl_r hzcl)
        have hopen2 : (fun q => D.ψ i q b) ⁻¹' D.W k ∈ 𝓝 z' :=
          ((D.psi_cont i).continuousAt (Metric.isOpen_ball.mem_nhds (hcl_r hzcl))).preimage_mem_nhds
            ((D.hW k).1.mem_nhds hW)
        filter_upwards [hopen1, hopen2] with q hq1 hqW
        exact ((G_analytic_and_deriv_ne D i k hq1 hqW).2.2.2 x.v).symm
      have hw_cont : ContinuousAt (fun q => x.w k (D.G i k q)) z' :=
        ContinuousAt.comp (g := x.w k)
          ((hadm.1.1 k).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hGmem))
          hG.continuousAt
      exact hKS_cont.add (hw_cont.div hdG hne)
    have hBx : ∀ j, ∃ C : ℝ, ∀ z' ∈ Kx j,
        ‖D.KSx i j x.v z' + x.u j (D.Xb i j z') / deriv (D.Xb i j) z'‖ ≤ C := by
      intro j
      refine (hKxc j).exists_bound_of_continuousOn fun z' hz' => ContinuousAt.continuousWithinAt ?_
      obtain ⟨hzcl, ζ, hζcl, he⟩ := hz'
      dsimp only at he
      obtain ⟨hZm, _, hZX, hZY⟩ :=
        D.hinverse j b D.hbVn ζ 0 (mem_ball_zero_iff.1 (hhalf_δPlus hζcl)) h0lt (by rw [mul_zero, D.hτb])
      have hO : D.ψ i z' b ∈ D.Oplus j := he ▸ hZm
      have hXeq : D.Xb i j z' = ζ := by show D.X j (D.ψ i z' b) = ζ; rw [← he, hZX]
      have hXne : D.X j (D.ψ i z' b) ≠ 0 := by
        intro h0
        have hY0 : D.Y j (D.ψ i z' b) = 0 := by rw [← he, hZY]
        exact (D.hns j _ hO).2 ⟨h0, hY0⟩ (D.smooth_psi i (hcl_r hzcl))
      obtain ⟨hΦ, hXb, hne, _⟩ := Xb_analytic_and_deriv_ne D i j (hcl_r hzcl) hO hXne
      have hdXb : ContinuousAt (deriv (D.Xb i j)) z' := analyticAt_deriv_continuousAt hXb
      have hKS_cont : ContinuousAt (fun q => D.KSx i j x.v q) z' := by
        refine ((fderiv_slice_continuousAt hΦ x.v).div hdXb hne).congr ?_
        have hopen1 : Metric.ball (0 : ℂ) 1 ∈ 𝓝 z' := Metric.isOpen_ball.mem_nhds (hcl_r hzcl)
        have hopen2 : (fun q => D.ψ i q b) ⁻¹' D.Oplus j ∈ 𝓝 z' :=
          ((D.psi_cont i).continuousAt (Metric.isOpen_ball.mem_nhds (hcl_r hzcl))).preimage_mem_nhds
            ((D.hOplus j).mem_nhds hO)
        have hopen3 : ∀ᶠ q in 𝓝 z', D.X j (D.ψ i q b) ≠ 0 := hXb.continuousAt.eventually_ne hXne
        filter_upwards [hopen1, hopen2, hopen3] with q hq1 hqO hqne
        unfold BufferedCousin.WorkingCover.KSx
        rw [(Xb_analytic_and_deriv_ne D i j hq1 hqO hqne).2.2.2 x.v]
        rfl
      have hu_cont : ContinuousAt (fun q => x.u j (D.Xb i j q)) z' :=
        ContinuousAt.comp (g := x.u j)
          ((hadm.2.1 j).1.continuousOn.continuousAt
            (Metric.isOpen_ball.mem_nhds (hXeq ▸ hhalf_δ hζcl)))
          hXb.continuousAt
      exact hKS_cont.add (hu_cont.div hdXb hne)
    have hBy : ∀ j, ∃ C : ℝ, ∀ z' ∈ Ky j,
        ‖D.KSy i j x.v z' + x.uy j (D.Yb i j z') / deriv (D.Yb i j) z'‖ ≤ C := by
      intro j
      refine (hKyc j).exists_bound_of_continuousOn fun z' hz' => ContinuousAt.continuousWithinAt ?_
      obtain ⟨hzcl, ζ, hζcl, he⟩ := hz'
      dsimp only at he
      obtain ⟨hZm, _, hZX, hZY⟩ :=
        D.hinverse j b D.hbVn 0 ζ h0lt (mem_ball_zero_iff.1 (hhalf_δPlus hζcl)) (by rw [zero_mul, D.hτb])
      have hO : D.ψ i z' b ∈ D.Oplus j := he ▸ hZm
      have hYeq : D.Yb i j z' = ζ := by show D.Y j (D.ψ i z' b) = ζ; rw [← he, hZY]
      have hYne : D.Y j (D.ψ i z' b) ≠ 0 := by
        intro h0
        have hX0 : D.X j (D.ψ i z' b) = 0 := by rw [← he, hZX]
        exact (D.hns j _ hO).2 ⟨hX0, h0⟩ (D.smooth_psi i (hcl_r hzcl))
      obtain ⟨hΦ, hYb, hne, _⟩ := Yb_analytic_and_deriv_ne D i j (hcl_r hzcl) hO hYne
      have hdYb : ContinuousAt (deriv (D.Yb i j)) z' := analyticAt_deriv_continuousAt hYb
      have hKS_cont : ContinuousAt (fun q => D.KSy i j x.v q) z' := by
        refine ((fderiv_slice_continuousAt hΦ x.v).div hdYb hne).congr ?_
        have hopen1 : Metric.ball (0 : ℂ) 1 ∈ 𝓝 z' := Metric.isOpen_ball.mem_nhds (hcl_r hzcl)
        have hopen2 : (fun q => D.ψ i q b) ⁻¹' D.Oplus j ∈ 𝓝 z' :=
          ((D.psi_cont i).continuousAt (Metric.isOpen_ball.mem_nhds (hcl_r hzcl))).preimage_mem_nhds
            ((D.hOplus j).mem_nhds hO)
        have hopen3 : ∀ᶠ q in 𝓝 z', D.Y j (D.ψ i q b) ≠ 0 := hYb.continuousAt.eventually_ne hYne
        filter_upwards [hopen1, hopen2, hopen3] with q hq1 hqO hqne
        unfold BufferedCousin.WorkingCover.KSy
        rw [(Yb_analytic_and_deriv_ne D i j hq1 hqO hqne).2.2.2 x.v]
        rfl
      have hu_cont : ContinuousAt (fun q => x.uy j (D.Yb i j q)) z' :=
        ContinuousAt.comp (g := x.uy j)
          ((hadm.2.2 j).1.continuousOn.continuousAt
            (Metric.isOpen_ball.mem_nhds (hYeq ▸ hhalf_δ hζcl)))
          hYb.continuousAt
      exact hKS_cont.add (hu_cont.div hdYb hne)
    choose Cd hCd using hBd
    choose Cx hCx using hBx
    choose Cy hCy using hBy
    refine ⟨(∑ k, |Cd k|) + (∑ j, |Cx j|) + (∑ j, |Cy j|) + M, fun z' hz' => ?_⟩
    have hz1 := D.ball_sub hz'
    rcases D.hcov (D.ψ i z' b) (D.psi_mem i hz1).2.1 with ⟨k, w', hw', he⟩ | ⟨j, hjO, hjX, hjY⟩
    · have hzK : z' ∈ Kd k := ⟨Metric.ball_subset_closedBall hz', w', Metric.ball_subset_closedBall hw', he⟩
      have hzO : z' ∈ D.Ov i k := ⟨hz', w', hhalf_r (Metric.ball_subset_closedBall hw'), he⟩
      have h1 := hsol.1 i k z' hzO
      unfold BufferedCousin.WorkingCover.δw at h1
      have h2 : x.w i z' = (D.KS i k x.v z' + x.w k (D.G i k z') / deriv (D.G i k) z') - z.θ i k z' := by
        linear_combination h1
      rw [h2]
      have hsum1 : |Cd k| ≤ ∑ k', |Cd k'| :=
        Finset.single_le_sum (f := fun k' => |Cd k'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
      have hnonneg2 : 0 ≤ ∑ j', |Cx j'| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hnonneg3 : 0 ≤ ∑ j', |Cy j'| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hb1 : ‖D.KS i k x.v z' + x.w k (D.G i k z') / deriv (D.G i k) z'‖ ≤ |Cd k| :=
        (hCd k z' hzK).trans (le_abs_self _)
      have hb2 : ‖z.θ i k z'‖ ≤ M := hθ i k z' hzO
      exact (norm_sub_le _ _).trans (by linarith)
    · have hprod : D.X j (D.ψ i z' b) * D.Y j (D.ψ i z' b) = 0 := by
        have h := D.hprod j _ (D.O_subset j hjO)
        rw [(D.psi_mem i hz1).2.1, D.hτb] at h
        exact h
      by_cases hX0 : D.X j (D.ψ i z' b) = 0
      · have hYne : D.Y j (D.ψ i z' b) ≠ 0 := fun hY0 =>
          (D.hns j _ (D.O_subset j hjO)).2 ⟨hX0, hY0⟩ (D.smooth_psi i hz1)
        have hA : z' ∈ D.Ay i j := ⟨hz', hjO, hYne⟩
        have hZeq : D.Z j b 0 (D.Y j (D.ψ i z' b)) = D.ψ i z' b := by
          obtain ⟨hZm, hZp, hZX, hZY⟩ := D.hinverse j b D.hbVn 0 (D.Y j (D.ψ i z' b)) h0lt
            (D.hbound j _ (D.O_subset j hjO)).2 (by rw [zero_mul, D.hτb])
          exact D.hinj j _ hZm _ (D.O_subset j hjO)
            (hZp.trans (D.psi_mem i hz1).2.1.symm) (hZX.trans hX0.symm) hZY
        have hzK : z' ∈ Ky j :=
          ⟨Metric.ball_subset_closedBall hz', D.Y j (D.ψ i z' b),
            mem_closedBall_zero_iff.2 hjY.le, hZeq⟩
        have h1 := hsol.2.2.1 i j z' hA
        unfold BufferedCousin.WorkingCover.δy at h1
        have h2 : x.w i z' = (D.KSy i j x.v z' + x.uy j (D.Yb i j z') / deriv (D.Yb i j) z') - z.θy i j z' := by
          linear_combination h1
        rw [h2]
        have hnonneg1 : 0 ≤ ∑ k', |Cd k'| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        have hnonneg2 : 0 ≤ ∑ j', |Cx j'| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        have hsum3 : |Cy j| ≤ ∑ j', |Cy j'| :=
          Finset.single_le_sum (f := fun j' => |Cy j'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
        have hb1 : ‖D.KSy i j x.v z' + x.uy j (D.Yb i j z') / deriv (D.Yb i j) z'‖ ≤ |Cy j| :=
          (hCy j z' hzK).trans (le_abs_self _)
        have hb2 : ‖z.θy i j z'‖ ≤ M := hθy i j z' hA
        exact (norm_sub_le _ _).trans (by linarith)
      · have hY0 : D.Y j (D.ψ i z' b) = 0 := (mul_eq_zero.1 hprod).resolve_left hX0
        have hA : z' ∈ D.Ax i j := ⟨hz', hjO, hX0⟩
        have hZeq : D.Z j b (D.X j (D.ψ i z' b)) 0 = D.ψ i z' b := by
          obtain ⟨hZm, hZp, hZX, hZY⟩ := D.hinverse j b D.hbVn (D.X j (D.ψ i z' b)) 0
            (D.hbound j _ (D.O_subset j hjO)).1 h0lt (by rw [mul_zero, D.hτb])
          exact D.hinj j _ hZm _ (D.O_subset j hjO)
            (hZp.trans (D.psi_mem i hz1).2.1.symm) hZX (hZY.trans hY0.symm)
        have hzK : z' ∈ Kx j :=
          ⟨Metric.ball_subset_closedBall hz', D.X j (D.ψ i z' b),
            mem_closedBall_zero_iff.2 hjX.le, hZeq⟩
        have h1 := hsol.2.1 i j z' hA
        unfold BufferedCousin.WorkingCover.δx at h1
        have h2 : x.w i z' = (D.KSx i j x.v z' + x.u j (D.Xb i j z') / deriv (D.Xb i j) z') - z.θx i j z' := by
          linear_combination h1
        rw [h2]
        have hnonneg1 : 0 ≤ ∑ k', |Cd k'| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        have hsum2 : |Cx j| ≤ ∑ j', |Cx j'| :=
          Finset.single_le_sum (f := fun j' => |Cx j'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
        have hnonneg3 : 0 ≤ ∑ j', |Cy j'| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        have hb1 : ‖D.KSx i j x.v z' + x.u j (D.Xb i j z') / deriv (D.Xb i j) z'‖ ≤ |Cx j| :=
          (hCx j z' hzK).trans (le_abs_self _)
        have hb2 : ‖z.θx i j z'‖ ≤ M := hθx i j z' hA
        exact (norm_sub_le _ _).trans (by linarith)
  · -- Part 2: every u j and uy j is bounded on ball 0 D.δr using the buffer δr < δrPlus
    intro j
    let Ann : Set ℂ := Metric.closedBall (0 : ℂ) D.δr \ Metric.ball (0 : ℂ) (D.δr / 2)
    have hAnn_c : IsCompact Ann := (isCompact_closedBall (0 : ℂ) D.δr).diff Metric.isOpen_ball
    have hAnn_sub : Ann ⊆ Metric.ball (0 : ℂ) D.δrPlus := fun ζ hζ => hcl_δ hζ.1
    obtain ⟨Cu0, hCu0⟩ := (isCompact_closedBall (0 : ℂ) (D.δr / 2)).exists_bound_of_continuousOn
      ((hadm.2.1 j).1.continuousOn.mono hhalf_δ)
    obtain ⟨Cuy0, hCuy0⟩ := (isCompact_closedBall (0 : ℂ) (D.δr / 2)).exists_bound_of_continuousOn
      ((hadm.2.2 j).1.continuousOn.mono hhalf_δ)
    let AxAnn : Fin D.m → Set ℂ := fun i => Ann ∩
      (fun ζ => D.Z j b ζ 0) ⁻¹' ((fun z' => D.ψ i z' b) '' Metric.closedBall (0 : ℂ) (1/2))
    let AyAnn : Fin D.m → Set ℂ := fun i => Ann ∩
      (fun ζ => D.Z j b 0 ζ) ⁻¹' ((fun z' => D.ψ i z' b) '' Metric.closedBall (0 : ℂ) (1/2))
    have hAx_c : ∀ i, IsCompact (AxAnn i) := fun i =>
      hAnn_c.of_isClosed_subset
        (((D.branch_smooth_x j).continuousOn.mono hAnn_sub).preimage_isClosed_of_isClosed
          ((Metric.isClosed_ball (x := (0 : ℂ)) (ε := D.δr)).sdiff Metric.isOpen_ball)
          ((isCompact_closedBall (0 : ℂ) (1/2)).image_of_continuousOn
            ((D.psi_cont i).mono hhalf_1)).isClosed)
        inter_subset_left
    have hAy_c : ∀ i, IsCompact (AyAnn i) := fun i =>
      hAnn_c.of_isClosed_subset
        (((D.branch_smooth_y j).continuousOn.mono hAnn_sub).preimage_isClosed_of_isClosed
          ((Metric.isClosed_ball (x := (0 : ℂ)) (ε := D.δr)).sdiff Metric.isOpen_ball)
          ((isCompact_closedBall (0 : ℂ) (1/2)).image_of_continuousOn
            ((D.psi_cont i).mono hhalf_1)).isClosed)
        inter_subset_left
    have hBxAnn : ∀ i, ∃ B₁ B₂ : ℝ, ∀ ζ ∈ AxAnn i,
        ‖deriv (D.Xb i j) (D.φ i (D.Z j b ζ 0))‖ ≤ B₁ ∧
        ‖deriv (D.Xb i j) (D.φ i (D.Z j b ζ 0)) * x.w i (D.φ i (D.Z j b ζ 0)) -
          (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ)
            (fun s => D.X j (D.ψ i (D.φ i (D.Z j b ζ 0)) s)) b x.v)‖ ≤ B₂ := by
      intro i
      have hcont_h : ∀ ζ ∈ AxAnn i,
          ContinuousAt (fun ζ' => D.φ i (D.Z j b ζ' 0)) ζ ∧
          D.φ i (D.Z j b ζ 0) ∈ Metric.closedBall (0 : ℂ) (1/2) ∧
          D.ψ i (D.φ i (D.Z j b ζ 0)) b = D.Z j b ζ 0 ∧
          D.ψ i (D.φ i (D.Z j b ζ 0)) b ∈ D.Oplus j ∧
          D.X j (D.ψ i (D.φ i (D.Z j b ζ 0)) b) ≠ 0 := by
        rintro ζ ⟨⟨hζhi, hζlo⟩, z', hz'cl, he⟩
        dsimp only at he
        have hζlt : ‖ζ‖ < D.δrPlus := lt_of_le_of_lt (mem_closedBall_zero_iff.1 hζhi) D.hδr_lt
        have hζne : ζ ≠ 0 := by
          intro h0; subst h0; rw [mem_ball_zero_iff, norm_zero] at hζlo; exact hζlo (by linarith [D.hδr])
        obtain ⟨hZm, _, hZX, _⟩ := D.hinverse j b D.hbVn ζ 0 hζlt h0lt (by rw [mul_zero, D.hτb])
        have hφeq : D.φ i (D.Z j b ζ 0) = z' := by rw [← he, (D.psi_mem i (hhalf_1 hz'cl)).2.2]
        have hψeq : D.ψ i (D.φ i (D.Z j b ζ 0)) b = D.Z j b ζ 0 := by rw [hφeq, he]
        have hch : ContinuousAt (fun ζ' => D.φ i (D.Z j b ζ' 0)) ζ := by
          have hZcont : ContinuousAt (fun ζ' => D.Z j b ζ' 0) ζ :=
            (D.branch_smooth_x j).continuousOn.continuousAt
              (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hζlt))
          have hφcont : ContinuousAt (D.φ i) (D.Z j b ζ 0) :=
            (D.hW i).2.2.1.continuousOn.continuousAt
              ((D.hW i).1.mem_nhds (he ▸ (D.psi_mem i (hhalf_1 hz'cl)).1))
          exact ContinuousAt.comp (g := D.φ i) hφcont hZcont
        refine ⟨hch, by rw [hφeq]; exact hz'cl, hψeq, by rw [hψeq]; exact hZm,
          by rw [hψeq, hZX]; exact hζne⟩
      obtain ⟨B₁, hB₁⟩ := (hAx_c i).exists_bound_of_continuousOn fun ζ hζ => by
        obtain ⟨hch, hzcl, _, hO, hXne⟩ := hcont_h ζ hζ
        obtain ⟨_, hXb, _, _⟩ := Xb_analytic_and_deriv_ne D i j (hhalf_1 hzcl) hO hXne
        exact (ContinuousAt.comp (g := deriv (D.Xb i j)) (f := fun ζ' => D.φ i (D.Z j b ζ' 0))
          (analyticAt_deriv_continuousAt hXb) hch).continuousWithinAt
      obtain ⟨B₂, hB₂⟩ := (hAx_c i).exists_bound_of_continuousOn fun ζ hζ => by
        obtain ⟨hch, hzcl, _, hO, hXne⟩ := hcont_h ζ hζ
        obtain ⟨hΦ, hXb, _, _⟩ := Xb_analytic_and_deriv_ne D i j (hhalf_1 hzcl) hO hXne
        have h1 : ContinuousAt (fun ζ' => deriv (D.Xb i j) (D.φ i (D.Z j b ζ' 0))) ζ :=
          ContinuousAt.comp (g := deriv (D.Xb i j)) (f := fun ζ' => D.φ i (D.Z j b ζ' 0))
            (analyticAt_deriv_continuousAt hXb) hch
        have h2 : ContinuousAt (fun ζ' => x.w i (D.φ i (D.Z j b ζ' 0))) ζ :=
          ContinuousAt.comp (g := x.w i) (f := fun ζ' => D.φ i (D.Z j b ζ' 0))
            ((hadm.1.1 i).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (hhalf_r hzcl))) hch
        have h3 : ContinuousAt
            (fun ζ' => (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ)
              (fun s => D.X j (D.ψ i (D.φ i (D.Z j b ζ' 0)) s)) b x.v)) ζ := by
          have hf := fderiv_slice_continuousAt hΦ x.v
          refine (ContinuousAt.comp (g := fun q => fderiv ℂ (fun p => D.X j (D.Ψ i p)) (q, D.s0) (0, x.v))
            (f := fun ζ' => D.φ i (D.Z j b ζ' 0)) hf hch).congr ?_
          have hopen1 : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (D.φ i (D.Z j b ζ 0)) :=
            Metric.isOpen_ball.mem_nhds (hhalf_1 hzcl)
          have hopen2 : (fun q => D.ψ i q b) ⁻¹' D.Oplus j ∈ 𝓝 (D.φ i (D.Z j b ζ 0)) :=
            ((D.psi_cont i).continuousAt hopen1).preimage_mem_nhds ((D.hOplus j).mem_nhds hO)
          have hopen3 : ∀ᶠ q in 𝓝 (D.φ i (D.Z j b ζ 0)), D.X j (D.ψ i q b) ≠ 0 :=
            hXb.continuousAt.eventually_ne hXne
          filter_upwards [hch.preimage_mem_nhds hopen1, hch.preimage_mem_nhds hopen2,
            hch.eventually hopen3] with ζ' hq1 hqO hqne
          exact ((Xb_analytic_and_deriv_ne D i j hq1 hqO hqne).2.2.2 x.v).symm
        exact ((h1.mul h2).sub h3).continuousWithinAt
      exact ⟨B₁, B₂, fun ζ hζ => ⟨hB₁ ζ hζ, hB₂ ζ hζ⟩⟩
    have hByAnn : ∀ i, ∃ B₁ B₂ : ℝ, ∀ ζ ∈ AyAnn i,
        ‖deriv (D.Yb i j) (D.φ i (D.Z j b 0 ζ))‖ ≤ B₁ ∧
        ‖deriv (D.Yb i j) (D.φ i (D.Z j b 0 ζ)) * x.w i (D.φ i (D.Z j b 0 ζ)) -
          (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ)
            (fun s => D.Y j (D.ψ i (D.φ i (D.Z j b 0 ζ)) s)) b x.v)‖ ≤ B₂ := by
      intro i
      have hcont_h : ∀ ζ ∈ AyAnn i,
          ContinuousAt (fun ζ' => D.φ i (D.Z j b 0 ζ')) ζ ∧
          D.φ i (D.Z j b 0 ζ) ∈ Metric.closedBall (0 : ℂ) (1/2) ∧
          D.ψ i (D.φ i (D.Z j b 0 ζ)) b = D.Z j b 0 ζ ∧
          D.ψ i (D.φ i (D.Z j b 0 ζ)) b ∈ D.Oplus j ∧
          D.Y j (D.ψ i (D.φ i (D.Z j b 0 ζ)) b) ≠ 0 := by
        rintro ζ ⟨⟨hζhi, hζlo⟩, z', hz'cl, he⟩
        dsimp only at he
        have hζlt : ‖ζ‖ < D.δrPlus := lt_of_le_of_lt (mem_closedBall_zero_iff.1 hζhi) D.hδr_lt
        have hζne : ζ ≠ 0 := by
          intro h0; subst h0; rw [mem_ball_zero_iff, norm_zero] at hζlo; exact hζlo (by linarith [D.hδr])
        obtain ⟨hZm, _, _, hZY⟩ := D.hinverse j b D.hbVn 0 ζ h0lt hζlt (by rw [zero_mul, D.hτb])
        have hφeq : D.φ i (D.Z j b 0 ζ) = z' := by rw [← he, (D.psi_mem i (hhalf_1 hz'cl)).2.2]
        have hψeq : D.ψ i (D.φ i (D.Z j b 0 ζ)) b = D.Z j b 0 ζ := by rw [hφeq, he]
        have hch : ContinuousAt (fun ζ' => D.φ i (D.Z j b 0 ζ')) ζ := by
          have hZcont : ContinuousAt (fun ζ' => D.Z j b 0 ζ') ζ :=
            (D.branch_smooth_y j).continuousOn.continuousAt
              (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hζlt))
          have hφcont : ContinuousAt (D.φ i) (D.Z j b 0 ζ) :=
            (D.hW i).2.2.1.continuousOn.continuousAt
              ((D.hW i).1.mem_nhds (he ▸ (D.psi_mem i (hhalf_1 hz'cl)).1))
          exact ContinuousAt.comp (g := D.φ i) hφcont hZcont
        refine ⟨hch, by rw [hφeq]; exact hz'cl, hψeq, by rw [hψeq]; exact hZm,
          by rw [hψeq, hZY]; exact hζne⟩
      obtain ⟨B₁, hB₁⟩ := (hAy_c i).exists_bound_of_continuousOn fun ζ hζ => by
        obtain ⟨hch, hzcl, _, hO, hYne⟩ := hcont_h ζ hζ
        obtain ⟨_, hYb, _, _⟩ := Yb_analytic_and_deriv_ne D i j (hhalf_1 hzcl) hO hYne
        exact (ContinuousAt.comp (g := deriv (D.Yb i j)) (f := fun ζ' => D.φ i (D.Z j b 0 ζ'))
          (analyticAt_deriv_continuousAt hYb) hch).continuousWithinAt
      obtain ⟨B₂, hB₂⟩ := (hAy_c i).exists_bound_of_continuousOn fun ζ hζ => by
        obtain ⟨hch, hzcl, _, hO, hYne⟩ := hcont_h ζ hζ
        obtain ⟨hΦ, hYb, _, _⟩ := Yb_analytic_and_deriv_ne D i j (hhalf_1 hzcl) hO hYne
        have h1 : ContinuousAt (fun ζ' => deriv (D.Yb i j) (D.φ i (D.Z j b 0 ζ'))) ζ :=
          ContinuousAt.comp (g := deriv (D.Yb i j)) (f := fun ζ' => D.φ i (D.Z j b 0 ζ'))
            (analyticAt_deriv_continuousAt hYb) hch
        have h2 : ContinuousAt (fun ζ' => x.w i (D.φ i (D.Z j b 0 ζ'))) ζ :=
          ContinuousAt.comp (g := x.w i) (f := fun ζ' => D.φ i (D.Z j b 0 ζ'))
            ((hadm.1.1 i).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (hhalf_r hzcl))) hch
        have h3 : ContinuousAt
            (fun ζ' => (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ)
              (fun s => D.Y j (D.ψ i (D.φ i (D.Z j b 0 ζ')) s)) b x.v)) ζ := by
          have hf := fderiv_slice_continuousAt hΦ x.v
          refine (ContinuousAt.comp (g := fun q => fderiv ℂ (fun p => D.Y j (D.Ψ i p)) (q, D.s0) (0, x.v))
            (f := fun ζ' => D.φ i (D.Z j b 0 ζ')) hf hch).congr ?_
          have hopen1 : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (D.φ i (D.Z j b 0 ζ)) :=
            Metric.isOpen_ball.mem_nhds (hhalf_1 hzcl)
          have hopen2 : (fun q => D.ψ i q b) ⁻¹' D.Oplus j ∈ 𝓝 (D.φ i (D.Z j b 0 ζ)) :=
            ((D.psi_cont i).continuousAt hopen1).preimage_mem_nhds ((D.hOplus j).mem_nhds hO)
          have hopen3 : ∀ᶠ q in 𝓝 (D.φ i (D.Z j b 0 ζ)), D.Y j (D.ψ i q b) ≠ 0 :=
            hYb.continuousAt.eventually_ne hYne
          filter_upwards [hch.preimage_mem_nhds hopen1, hch.preimage_mem_nhds hopen2,
            hch.eventually hopen3] with ζ' hq1 hqO hqne
          exact ((Yb_analytic_and_deriv_ne D i j hq1 hqO hqne).2.2.2 x.v).symm
        exact ((h1.mul h2).sub h3).continuousWithinAt
      exact ⟨B₁, B₂, fun ζ hζ => ⟨hB₁ ζ hζ, hB₂ ζ hζ⟩⟩
    choose Bx1 Bx2 hBx using hBxAnn
    choose By1 By2 hBy using hByAnn
    have hB_nonneg_x : ∀ i, 0 ≤ |Bx1 i| * |M| + |Bx2 i| := fun i => by positivity
    have hB_nonneg_y : ∀ i, 0 ≤ |By1 i| * |M| + |By2 i| := fun i => by positivity
    refine ⟨|Cu0| + |Cuy0| +
      (∑ i, (|Bx1 i| * |M| + |Bx2 i|)) + (∑ i, (|By1 i| * |M| + |By2 i|)), fun ζ hζ => ?_⟩
    have hζ_norm : ‖ζ‖ < D.δr := mem_ball_zero_iff.1 hζ
    have hsx0 : 0 ≤ ∑ i, (|Bx1 i| * |M| + |Bx2 i|) := Finset.sum_nonneg fun i _ => hB_nonneg_x i
    have hsy0 : 0 ≤ ∑ i, (|By1 i| * |M| + |By2 i|) := Finset.sum_nonneg fun i _ => hB_nonneg_y i
    by_cases hsmall : ‖ζ‖ < D.δr / 2
    · have hcl : ζ ∈ Metric.closedBall (0 : ℂ) (D.δr / 2) := mem_closedBall_zero_iff.2 hsmall.le
      have h1 : ‖x.u j ζ‖ ≤ |Cu0| := (hCu0 ζ hcl).trans (le_abs_self _)
      have h2 : ‖x.uy j ζ‖ ≤ |Cuy0| := (hCuy0 ζ hcl).trans (le_abs_self _)
      exact ⟨by linarith [abs_nonneg Cu0, abs_nonneg Cuy0],
        by linarith [abs_nonneg Cu0, abs_nonneg Cuy0]⟩
    · have hlo : D.δr / 2 ≤ ‖ζ‖ := not_lt.1 hsmall
      have hζAnn : ζ ∈ Ann := ⟨Metric.ball_subset_closedBall hζ, by rwa [mem_ball_zero_iff]⟩
      have hζne : ζ ≠ 0 := by intro h0; subst h0; rw [norm_zero] at hlo; linarith [D.hδr]
      obtain ⟨⟨ix, zx, hzx, hψx⟩, ⟨iy, zy, hzy, hψy⟩⟩ :=
        repaired_closed_annulus_covered D j hlo hζ_norm.le
      constructor
      · have hζAx : ζ ∈ AxAnn ix := ⟨hζAnn, zx, Metric.ball_subset_closedBall hzx, hψx⟩
        obtain ⟨hB1, hB2⟩ := hBx ix ζ hζAx
        have hzx1 := hhalf_1 (Metric.ball_subset_closedBall hzx)
        have hzx_r := hhalf_r (Metric.ball_subset_closedBall hzx)
        have hφeq : D.φ ix (D.Z j b ζ 0) = zx := by rw [← hψx, (D.psi_mem ix hzx1).2.2]
        obtain ⟨hZm, _, hZX, _⟩ := D.work_inverse j b D.hbVn ζ 0 hζ_norm (by rw [norm_zero]; exact D.hδr)
          (by rw [mul_zero, D.hτb])
        have hA : zx ∈ D.Ax ix j := ⟨hzx_r, hψx.symm ▸ hZm, by rw [hψx, hZX]; exact hζne⟩
        have hXeq : D.Xb ix j zx = ζ := by show D.X j (D.ψ ix zx b) = ζ; rw [hψx, hZX]
        have hne_d : deriv (D.Xb ix j) zx ≠ 0 :=
          (Xb_analytic_and_deriv_ne D ix j hzx1 (D.O_subset j (hψx.symm ▸ hZm))
            (by rw [hψx, hZX]; exact hζne)).2.2.1
        have heq := hsol.2.1 ix j zx hA
        unfold BufferedCousin.WorkingCover.KSx BufferedCousin.WorkingCover.δx at heq
        rw [hXeq] at heq
        have hsolve_u : x.u j ζ = deriv (D.Xb ix j) zx * z.θx ix j zx +
            (deriv (D.Xb ix j) zx * x.w ix zx -
              (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun s => D.X j (D.ψ ix zx s)) b x.v)) := by
          have hm := congrArg (fun t => deriv (D.Xb ix j) zx * t) heq
          dsimp only at hm
          rw [mul_add, mul_sub, mul_div_cancel₀ _ hne_d, mul_div_cancel₀ _ hne_d] at hm
          linear_combination -hm
        rw [hφeq] at hB1 hB2
        have hθ_bd : ‖z.θx ix j zx‖ ≤ |M| := (hθx ix j zx hA).trans (le_abs_self M)
        have hterm1 : ‖deriv (D.Xb ix j) zx * z.θx ix j zx‖ ≤ |Bx1 ix| * |M| := by
          rw [norm_mul]
          exact mul_le_mul (hB1.trans (le_abs_self _)) hθ_bd (norm_nonneg _) (abs_nonneg _)
        have hterm2 : ‖deriv (D.Xb ix j) zx * x.w ix zx -
            (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun s => D.X j (D.ψ ix zx s)) b x.v)‖ ≤ |Bx2 ix| :=
          hB2.trans (le_abs_self _)
        have hsum_x : |Bx1 ix| * |M| + |Bx2 ix| ≤ ∑ i, (|Bx1 i| * |M| + |Bx2 i|) :=
          Finset.single_le_sum (fun i _ => hB_nonneg_x i) (Finset.mem_univ ix)
        rw [hsolve_u]
        have htri := norm_add_le (deriv (D.Xb ix j) zx * z.θx ix j zx)
          (deriv (D.Xb ix j) zx * x.w ix zx -
            (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun s => D.X j (D.ψ ix zx s)) b x.v))
        exact htri.trans (by linarith [abs_nonneg Cu0, abs_nonneg Cuy0])
      · have hζAy : ζ ∈ AyAnn iy := ⟨hζAnn, zy, Metric.ball_subset_closedBall hzy, hψy⟩
        obtain ⟨hB1, hB2⟩ := hBy iy ζ hζAy
        have hzy1 := hhalf_1 (Metric.ball_subset_closedBall hzy)
        have hzy_r := hhalf_r (Metric.ball_subset_closedBall hzy)
        have hφeq : D.φ iy (D.Z j b 0 ζ) = zy := by rw [← hψy, (D.psi_mem iy hzy1).2.2]
        obtain ⟨hZm, _, _, hZY⟩ := D.work_inverse j b D.hbVn 0 ζ (by rw [norm_zero]; exact D.hδr) hζ_norm
          (by rw [zero_mul, D.hτb])
        have hA : zy ∈ D.Ay iy j := ⟨hzy_r, hψy.symm ▸ hZm, by rw [hψy, hZY]; exact hζne⟩
        have hYeq : D.Yb iy j zy = ζ := by show D.Y j (D.ψ iy zy b) = ζ; rw [hψy, hZY]
        have hne_d : deriv (D.Yb iy j) zy ≠ 0 :=
          (Yb_analytic_and_deriv_ne D iy j hzy1 (D.O_subset j (hψy.symm ▸ hZm))
            (by rw [hψy, hZY]; exact hζne)).2.2.1
        have heq := hsol.2.2.1 iy j zy hA
        unfold BufferedCousin.WorkingCover.KSy BufferedCousin.WorkingCover.δy at heq
        rw [hYeq] at heq
        have hsolve_uy : x.uy j ζ = deriv (D.Yb iy j) zy * z.θy iy j zy +
            (deriv (D.Yb iy j) zy * x.w iy zy -
              (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun s => D.Y j (D.ψ iy zy s)) b x.v)) := by
          have hm := congrArg (fun t => deriv (D.Yb iy j) zy * t) heq
          dsimp only at hm
          rw [mul_add, mul_sub, mul_div_cancel₀ _ hne_d, mul_div_cancel₀ _ hne_d] at hm
          linear_combination -hm
        rw [hφeq] at hB1 hB2
        have hθ_bd : ‖z.θy iy j zy‖ ≤ |M| := (hθy iy j zy hA).trans (le_abs_self M)
        have hterm1 : ‖deriv (D.Yb iy j) zy * z.θy iy j zy‖ ≤ |By1 iy| * |M| := by
          rw [norm_mul]
          exact mul_le_mul (hB1.trans (le_abs_self _)) hθ_bd (norm_nonneg _) (abs_nonneg _)
        have hterm2 : ‖deriv (D.Yb iy j) zy * x.w iy zy -
            (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun s => D.Y j (D.ψ iy zy s)) b x.v)‖ ≤ |By2 iy| :=
          hB2.trans (le_abs_self _)
        have hsum_y : |By1 iy| * |M| + |By2 iy| ≤ ∑ i, (|By1 i| * |M| + |By2 i|) :=
          Finset.single_le_sum (fun i _ => hB_nonneg_y i) (Finset.mem_univ iy)
        rw [hsolve_uy]
        have htri := norm_add_le (deriv (D.Yb iy j) zy * z.θy iy j zy)
          (deriv (D.Yb iy j) zy * x.w iy zy -
            (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun s => D.Y j (D.ψ iy zy s)) b x.v))
        exact htri.trans (by linarith [abs_nonneg Cu0, abs_nonneg Cuy0])

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear.CoverBufferRegression

end
