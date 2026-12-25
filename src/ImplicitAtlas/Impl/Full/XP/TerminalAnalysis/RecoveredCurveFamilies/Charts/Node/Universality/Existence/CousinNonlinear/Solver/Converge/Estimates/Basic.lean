import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinNonlinear.Solver.SetupDefs
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse.Core.Univalent

/-!
# Uniform analytic estimates for a nodal Cousin datum

All constants needed by the majorant-series iteration for the nonlinear nodal Cousin problem:
uniform power series expansions of the transition functions and node coordinates of the first
family, uniform bounds for the second family on a thickening, bounds for the smoothing parameters,
non-vanishing of the derivatives of the central transition functions and node coordinates, and
bounds for the derivatives in the base direction.

Each requirement holds for every sufficiently large constant `c`, so one constant serves all.

Kodaira–Spencer, Acta Math. 100 (1958), completeness theorem; Manetti, arXiv:math/0507286,
Thm. I.50.
-/

noncomputable section
open scoped Manifold ContDiff Topology ENNReal NNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinNonlinear.Solver

namespace NodalDatum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {m δ : ℕ}

/-- Uniform power series expansions near the central fibre over a compact set. -/
private theorem eventually_expansion {F : ℂ × E → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hF : ∀ z ∈ K, AnalyticAt ℂ F (z, 0)) :
    ∀ᶠ c : ℝ in atTop, ∀ z ∈ K, ∃ (x0 : ℂ × E) (p : FormalMultilinearSeries ℂ (ℂ × E) ℂ)
      (R : ℝ), c⁻¹ ≤ R ∧ HasFPowerSeriesOnBall F p x0 (ENNReal.ofReal R) ∧
        (∀ k, ‖p k‖ ≤ c / R ^ k) ∧ ‖((z, 0) : ℂ × E) - x0‖ ≤ R / 4 := by
  refine hK.induction_on (p := fun s => ∀ᶠ c : ℝ in atTop, ∀ z ∈ s,
    ∃ (x0 : ℂ × E) (p : FormalMultilinearSeries ℂ (ℂ × E) ℂ) (R : ℝ), c⁻¹ ≤ R ∧
      HasFPowerSeriesOnBall F p x0 (ENNReal.ofReal R) ∧
        (∀ k, ‖p k‖ ≤ c / R ^ k) ∧ ‖((z, 0) : ℂ × E) - x0‖ ≤ R / 4) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun c z hz => hz.elim
  · intro s t hst h
    exact h.mono fun c hc z hz => hc z (hst hz)
  · intro s t hs ht
    filter_upwards [hs, ht] with c h1 h2 z hz
    rcases hz with hz | hz
    exacts [h1 z hz, h2 z hz]
  · intro z0 hz0
    obtain ⟨p, ρ, hf⟩ := hF z0 hz0
    obtain ⟨R', hR'0, hR'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hf.r_pos
    have hR'pos : (0 : ℝ) < R' := by exact_mod_cast hR'0
    obtain ⟨C, _, hb⟩ := p.norm_mul_pow_le_of_lt_radius (r := R') (hR'.trans_le hf.r_le)
    refine ⟨ball z0 ((R' : ℝ) / 4),
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by positivity)), ?_⟩
    filter_upwards [eventually_ge_atTop C, eventually_ge_atTop (R' : ℝ)⁻¹] with c h1 h2 z hz
    refine ⟨(z0, 0), p, R', inv_le_of_inv_le₀ hR'pos h2, ?_, fun k => ?_, ?_⟩
    · rw [ENNReal.ofReal_coe_nnreal]
      exact hf.mono hR'0 hR'.le
    · rw [le_div_iff₀ (pow_pos hR'pos _)]
      exact (hb k).trans h1
    · rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
      exact (mem_ball_iff_norm.1 hz).le

/-- Uniform analyticity and bounds on a thickening of a compact set of the central fibre. -/
private theorem eventually_thick {F : ℂ × E → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hF : ∀ z ∈ K, AnalyticAt ℂ F (z, 0)) :
    ∀ᶠ c : ℝ in atTop, ∀ z ∈ K, ∀ s : E, ‖s‖ ≤ c⁻¹ →
      AnalyticAt ℂ F (z, s) ∧ ‖F (z, s)‖ ≤ c := by
  have hK' : IsCompact ((fun z : ℂ => (z, (0 : E))) '' K) :=
    hK.image (continuous_id.prod_mk continuous_const)
  have hsub : (fun z : ℂ => (z, (0 : E))) '' K ⊆ {x : ℂ × E | AnalyticAt ℂ F x} := by
    rintro _ ⟨z, hz, rfl⟩
    exact hF z hz
  obtain ⟨d, hd, hth⟩ := hK'.exists_cthickening_subset_open (isOpen_analyticAt ℂ F) hsub
  obtain ⟨M, hM⟩ := (hK'.cthickening (r := d)).exists_bound_of_continuousOn
    (f := F) fun x hx => (hth hx).continuousAt.continuousWithinAt
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop d⁻¹] with c h1 h2 z hz s hs
  have hs' : ‖s‖ ≤ d := hs.trans (inv_le_of_inv_le₀ hd h2)
  have hmem : ((z, s) : ℂ × E) ∈ cthickening d ((fun z : ℂ => (z, (0 : E))) '' K) := by
    refine mem_cthickening_of_dist_le _ ((z, 0) : ℂ × E) d _ (mem_image_of_mem _ hz) ?_
    rw [dist_eq_norm, Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_mk, norm_zero,
      max_eq_right (norm_nonneg _)]
    exact hs'
  exact ⟨hth hmem, (hM _ hmem).trans h1⟩

private theorem eventually_bdd {X F : Type*} [TopologicalSpace X] [SeminormedAddCommGroup F]
    {f : X → F} {K : Set X} (hK : IsCompact K) (hf : ContinuousOn f K) :
    ∀ᶠ c : ℝ in atTop, ∀ x ∈ K, ‖f x‖ ≤ c := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf
  filter_upwards [eventually_ge_atTop M] with c hc x hx
  exact (hM x hx).trans hc

/-- Bounds for the derivative in the base direction along the central fibre. -/
private theorem eventually_base {F : ℂ × E → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hF : ∀ z ∈ K, AnalyticAt ℂ F (z, 0)) :
    ∀ᶠ c : ℝ in atTop, ∀ z ∈ K,
      ‖(fderiv ℂ F (z, 0)).comp (ContinuousLinearMap.inr ℂ ℂ E)‖ ≤ c := by
  refine eventually_bdd (f := fun z : ℂ =>
    (fderiv ℂ F (z, 0)).comp (ContinuousLinearMap.inr ℂ ℂ E)) hK fun z hz => ?_
  have h1 : ContinuousAt (fun w : ℂ => fderiv ℂ F (w, (0 : E))) z :=
    ((hF z hz).fderiv.continuousAt).comp (f := fun w : ℂ => (w, (0 : E)))
      (continuous_id.prod_mk continuous_const).continuousAt
  exact (((ContinuousLinearMap.compL ℂ E (ℂ × E) ℂ).flip
    (ContinuousLinearMap.inr ℂ ℂ E)).continuous.continuousAt.comp h1).continuousWithinAt

private theorem eventually_param {f : E → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∀ᶠ c : ℝ in atTop, ∀ s : E, ‖s‖ ≤ c⁻¹ → ‖f s‖ ≤ c := by
  have h1 : ∀ᶠ s in 𝓝 (0 : E), ‖f s‖ < ‖f 0‖ + 1 :=
    hf.continuousAt.norm.eventually (Iio_mem_nhds (lt_add_one _))
  obtain ⟨d, hd, hb⟩ := Metric.eventually_nhds_iff.1 h1
  filter_upwards [eventually_ge_atTop (‖f 0‖ + 1), eventually_ge_atTop (2 / d)] with c h2 h3 s hs
  have h4 : c⁻¹ ≤ d / 2 := inv_le_of_inv_le₀ (by positivity) (by rwa [inv_div])
  refine (hb ?_).le.trans h2
  rw [dist_zero_right]
  linarith

/-- The central transition functions are local biholomorphisms: the derivative is inverted by the
derivative of the reverse transition function. -/
private theorem deriv_Gc_mul (D : NodalDatum E m δ) (i j : Fin m) {z : ℂ} (hz : z ∈ D.Ω i j) :
    deriv (D.Gc j i) (D.Gc i j z) * deriv (D.Gc i j) z = 1 := by
  obtain ⟨_, h2, _⟩ := D.central i j z hz
  have hcomp : (D.Gc j i ∘ D.Gc i j) =ᶠ[𝓝 z] id := by
    obtain ⟨_, hco⟩ := D.cocycle i j i z hz h2
    have hself := D.self i z (D.subset i j hz)
    have h : ∀ᶠ p : ℂ × E in 𝓝 (z, 0), D.g j i (D.g i j p.1 p.2) p.2 = p.1 := by
      filter_upwards [hco, hself] with p h4 h5
      rw [← h4.1]
      exact h5.1
    have ht : Tendsto (fun w : ℂ => (w, (0 : E))) (𝓝 z) (𝓝 (z, 0)) :=
      (continuous_id.prod_mk continuous_const).continuousAt
    exact ht.eventually h
  have hd1 : HasDerivAt (D.Gc i j) (deriv (D.Gc i j) z) z :=
    (D.analytic_Gc i j hz).differentiableAt.hasDerivAt
  have hd2 : HasDerivAt (D.Gc j i) (deriv (D.Gc j i) (D.Gc i j z)) (D.Gc i j z) :=
    (D.analytic_Gc j i h2).differentiableAt.hasDerivAt
  exact ((hd2.comp z hd1).congr_of_eventuallyEq hcomp.symm).unique (hasDerivAt_id z)

private theorem mem_KΩ_swap (D : NodalDatum E m δ) (r : ℝ) (i j : Fin m) {z : ℂ}
    (hz : z ∈ D.KΩ r i j) : D.Gc i j z ∈ D.KΩ r j i := by
  obtain ⟨h1, h2, h3⟩ := hz
  obtain ⟨_, h4, h5⟩ := D.central i j z h2
  refine ⟨h3, h4, ?_⟩
  show D.g j i (D.g i j z 0) 0 ∈ Metric.closedBall (0 : ℂ) r
  rw [h5]
  exact h1

/-- Away from the node an injective node coordinate has non-vanishing derivative. -/
private theorem deriv_coord_ne {f : ℂ → ℂ} {N : Set ℂ} (hN : IsOpen N) {z : ℂ} (hz : z ∈ N)
    (han : AnalyticAt ℂ f z) (h0 : f z ≠ 0) (hinj : InjOn f {w | w ∈ N ∧ f w ≠ 0}) :
    deriv f z ≠ 0 := by
  have hev : ∀ᶠ w in 𝓝 z, w ∈ N ∧ f w ≠ 0 ∧ AnalyticAt ℂ f w :=
    Filter.Eventually.and (hN.mem_nhds hz)
      (Filter.Eventually.and (han.continuousAt.eventually_ne h0) han.eventually_analyticAt)
  obtain ⟨U, hU, hUo, hzU⟩ := _root_.eventually_nhds_iff.1 hev
  refine IsomProper.NoCollapse.Core.deriv_ne_zero_of_injOn hUo hzU
    (fun w hw => (hU w hw).2.2.differentiableAt.differentiableWithinAt) fun a ha b hb hab => ?_
  exact hinj ⟨(hU a ha).1, (hU a ha).2.1⟩ ⟨(hU b hb).1, (hU b hb).2.1⟩ hab

/-- All uniform analytic constants of a nodal Cousin datum. -/
theorem exists_estimates (D : NodalDatum E m δ) :
    ∃ (K r s0 Mg A : ℝ), 0 ≤ K ∧ 0 < r ∧ 0 < s0 ∧ 0 ≤ Mg ∧ 1 ≤ A ∧
    (∀ i j, ∀ z ∈ D.KΩ (7 / 8) i j,
      ∃ (x0 : ℂ × E) (p : FormalMultilinearSeries ℂ (ℂ × E) ℂ) (R : ℝ),
        r ≤ R ∧ HasFPowerSeriesOnBall (fun q : ℂ × E => D.g i j q.1 q.2) p x0
          (ENNReal.ofReal R) ∧
        (∀ k, ‖p k‖ ≤ K / R ^ k) ∧ ‖((z, 0) : ℂ × E) - x0‖ ≤ R / 4) ∧
    (∀ i j, ∀ z ∈ D.KΩ (7 / 8) i j, ∀ s : E, ‖s‖ ≤ s0 →
      AnalyticAt ℂ (fun q : ℂ × E => D.g' i j q.1 q.2) (z, s) ∧ ‖D.g' i j z s‖ ≤ Mg) ∧
    (∀ i j, ∀ z ∈ D.Nc i j,
      ∃ (x0 : ℂ × E) (p : FormalMultilinearSeries ℂ (ℂ × E) ℂ) (R : ℝ),
        r ≤ R ∧ HasFPowerSeriesOnBall (fun q : ℂ × E => D.x i j q.1 q.2) p x0
          (ENNReal.ofReal R) ∧
        (∀ k, ‖p k‖ ≤ K / R ^ k) ∧ ‖((z, 0) : ℂ × E) - x0‖ ≤ R / 4) ∧
    (∀ i j, ∀ z ∈ D.Nc i j,
      ∃ (x0 : ℂ × E) (p : FormalMultilinearSeries ℂ (ℂ × E) ℂ) (R : ℝ),
        r ≤ R ∧ HasFPowerSeriesOnBall (fun q : ℂ × E => D.y i j q.1 q.2) p x0
          (ENNReal.ofReal R) ∧
        (∀ k, ‖p k‖ ≤ K / R ^ k) ∧ ‖((z, 0) : ℂ × E) - x0‖ ≤ R / 4) ∧
    (∀ i j, ∀ z ∈ D.Nc i j, ∀ s : E, ‖s‖ ≤ s0 →
      AnalyticAt ℂ (fun q : ℂ × E => D.x' i j q.1 q.2) (z, s) ∧ ‖D.x' i j z s‖ ≤ Mg) ∧
    (∀ i j, ∀ z ∈ D.Nc i j, ∀ s : E, ‖s‖ ≤ s0 →
      AnalyticAt ℂ (fun q : ℂ × E => D.y' i j q.1 q.2) (z, s) ∧ ‖D.y' i j z s‖ ≤ Mg) ∧
    (∀ j, ∀ s : E, ‖s‖ ≤ s0 → ‖D.τ j s‖ ≤ Mg ∧ ‖D.τ' j s‖ ≤ Mg) ∧
    (∀ i j, ∀ z ∈ D.KΩ (7 / 8) i j,
      deriv (D.Gc i j) z ≠ 0 ∧ ‖(deriv (D.Gc i j) z)⁻¹‖ ≤ A ∧
      ‖(fderiv ℂ (fun q : ℂ × E => D.g i j q.1 q.2) (z, 0)).comp
          (ContinuousLinearMap.inr ℂ ℂ E)‖ ≤ A) ∧
    (∀ i j, ∀ z ∈ D.Nm i j, ‖z‖ < 7 / 8 → D.x i j z 0 ≠ 0 → deriv (D.xb i j) z ≠ 0) ∧
    (∀ i j, ∀ z ∈ D.Nm i j, ‖z‖ < 7 / 8 → D.y i j z 0 ≠ 0 → deriv (D.yb i j) z ≠ 0) ∧
    (∀ i j, ∀ z ∈ D.Nc i j,
      ‖(fderiv ℂ (fun q : ℂ × E => D.x i j q.1 q.2) (z, 0)).comp
          (ContinuousLinearMap.inr ℂ ℂ E)‖ ≤ A) ∧
    (∀ i j, ∀ z ∈ D.Nc i j,
      ‖(fderiv ℂ (fun q : ℂ × E => D.y i j q.1 q.2) (z, 0)).comp
          (ContinuousLinearMap.inr ℂ ℂ E)‖ ≤ A) := by
  have hK : ∀ i j, IsCompact (D.KΩ (7 / 8) i j) := fun i j =>
    D.isCompact_KΩ (7 / 8) (by norm_num) i j
  have E1 := eventually_all.2 fun i => eventually_all.2 fun j =>
    eventually_expansion (hK i j) fun z hz => D.analytic i j z hz.2.1
  have E2 := eventually_all.2 fun i => eventually_all.2 fun j =>
    eventually_thick (hK i j) fun z hz => D.analytic' i j z hz.2.1
  have E3 := eventually_all.2 fun i => eventually_all.2 fun j =>
    eventually_expansion (D.compact_Nc i j) (D.analytic_x i j)
  have E4 := eventually_all.2 fun i => eventually_all.2 fun j =>
    eventually_expansion (D.compact_Nc i j) (D.analytic_y i j)
  have E5 := eventually_all.2 fun i => eventually_all.2 fun j =>
    eventually_thick (D.compact_Nc i j) (D.analytic_x' i j)
  have E6 := eventually_all.2 fun i => eventually_all.2 fun j =>
    eventually_thick (D.compact_Nc i j) (D.analytic_y' i j)
  have E7 := eventually_all.2 fun j => eventually_param (D.analytic_τ j)
  have E8 := eventually_all.2 fun j => eventually_param (D.analytic_τ' j)
  have E9 := eventually_all.2 fun i => eventually_all.2 fun j =>
    eventually_bdd (f := deriv (D.Gc i j)) (hK i j) fun z hz =>
      ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).continuous.continuousAt.comp
        (D.analytic_Gc i j hz.2.1).fderiv.continuousAt).continuousWithinAt
  have E10 := eventually_all.2 fun i => eventually_all.2 fun j =>
    eventually_base (hK i j) fun z hz => D.analytic i j z hz.2.1
  have E11 := eventually_all.2 fun i => eventually_all.2 fun j =>
    eventually_base (D.compact_Nc i j) (D.analytic_x i j)
  have E12 := eventually_all.2 fun i => eventually_all.2 fun j =>
    eventually_base (D.compact_Nc i j) (D.analytic_y i j)
  obtain ⟨c, hc1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and (E1.and (E2.and (E3.and (E4.and (E5.and (E6.and
      (E7.and (E8.and (E9.and (E10.and (E11.and E12)))))))))))).exists
  have hc0 : 0 < c := lt_of_lt_of_le one_pos hc1
  refine ⟨c, c⁻¹, c⁻¹, c, c, hc0.le, inv_pos.2 hc0, inv_pos.2 hc0, hc0.le, hc1,
    h1, h2, h3, h4, h5, h6, fun j s hs => ⟨h7 j s hs, h8 j s hs⟩, ?_, ?_, ?_, h11, h12⟩
  · intro i j z hz
    have hm := deriv_Gc_mul D i j hz.2.1
    refine ⟨right_ne_zero_of_mul_eq_one hm, ?_, h10 i j z hz⟩
    rw [inv_eq_of_mul_eq_one_left hm]
    exact h9 j i _ (mem_KΩ_swap D _ i j hz)
  · intro i j z hz h78 h0
    have hNc : z ∈ D.Nc i j := D.Nm_sub_Nc i j z hz (h78.trans (by norm_num))
    exact deriv_coord_ne (D.isOpen_Nm i j) hz (D.analytic_xb i j hNc) h0 (D.inj_x i j)
  · intro i j z hz h78 h0
    have hNc : z ∈ D.Nc i j := D.Nm_sub_Nc i j z hz (h78.trans (by norm_num))
    exact deriv_coord_ne (D.isOpen_Nm i j) hz (D.analytic_yb i j hNc) h0 (D.inj_y i j)

end NodalDatum

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinNonlinear.Solver

end
