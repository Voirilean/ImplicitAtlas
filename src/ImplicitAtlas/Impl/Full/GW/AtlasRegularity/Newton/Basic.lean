import ImplicitAtlas.Specs.Full.GW.AtlasRegularityStages

/-! Pardon B.8–9 for one fixed family of moving Banach spaces. -/

noncomputable section
open Filter Topology
open ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.GW.AtlasRegularityStages.Neck

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Newton.Basic

variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- B.8.2 implies B.8.1 by the mean value inequality on a ball containing
the segment. Its radius is bounded by the sum of the endpoint norms. -/
private theorem quadratic_of_differential (F : W → Y) (R C : ℝ) (hC : 0 < C)
    (hd : ∀ x, ‖x‖ ≤ R → DifferentiableAt ℝ F x ∧
      ‖fderiv ℝ F x - fderiv ℝ F 0‖ ≤ C * ‖x‖) :
    quadraticBound F R C := by
  intro x y hx hy
  let D := fderiv ℝ F 0
  let r := min R (‖x‖ + ‖y‖)
  have hx' : x ∈ Metric.closedBall (0 : W) r := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_min hx (le_add_of_nonneg_right (norm_nonneg _))
  have hy' : y ∈ Metric.closedBall (0 : W) r := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_min hy (le_add_of_nonneg_left (norm_nonneg _))
  have hb : ∀ z ∈ Metric.closedBall (0 : W) r, ‖z‖ ≤ R ∧ ‖z‖ ≤ ‖x‖ + ‖y‖ := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact le_min_iff.mp hz
  have hder : ∀ z ∈ Metric.closedBall (0 : W) r,
      HasFDerivWithinAt (fun w => D w - F w) (D - fderiv ℝ F z) (Metric.closedBall 0 r) z :=
    fun z hz => (D.hasFDerivAt.sub (hd z (hb z hz).1).1.hasFDerivAt).hasFDerivWithinAt
  have hbound : ∀ z ∈ Metric.closedBall (0 : W) r,
      ‖D - fderiv ℝ F z‖ ≤ C * (‖x‖ + ‖y‖) := by
    intro z hz
    rw [norm_sub_rev]
    exact (hd z (hb z hz).1).2.trans (mul_le_mul_of_nonneg_left (hb z hz).2 hC.le)
  calc
    _ = ‖(D x - F x) - (D y - F y)‖ := by rw [map_sub]; dsimp [D]; congr 1; abel
    _ ≤ C * (‖x‖ + ‖y‖) * ‖x - y‖ :=
      (convex_closedBall (0 : W) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
        hder hbound hy' hx'
    _ = _ := by ring

/-- On the slice of B.9.8 the distance to the fixed point is bounded
by twice the initial displacement. -/
private theorem solution_bound (F : W → Y) (Q : Y →L[ℝ] W) (a : W) (r C : ℝ)
    (hc : ImageContraction F Q r) (hn : NewtonConclusion F Q a r) (hq : ‖Q‖ ≤ C) :
    ‖newtonCorrection F Q a‖ ≤ ‖a‖ + 2 * (C * ‖F a‖) := by
  let z := newtonCorrection F Q a
  have hz : z ∈ smallSolutions F Q a r := hn.2.2.2.1
  have h := hc z a hz.1 hz.2.1 hn.1.2
  simp only [newtonStep, hz.2.2, map_zero, sub_zero] at h
  have ht := norm_sub_le (z - (a - Q (F a))) (Q (F a))
  rw [show z - (a - Q (F a)) - Q (F a) = z - a by abel] at ht
  have he := (Q.le_opNorm (F a)).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
  have hza : ‖z - a‖ ≤ 2 * (C * ‖F a‖) := by linarith
  have hs := norm_add_le (z - a) a
  rw [sub_add_cancel] at hs
  exact hs.trans (by rw [add_comm]; exact add_le_add le_rfl hza)

variable {B : Type 1} [TopologicalSpace B] {Z : Type}

private theorem uniform_quadratic (s : Family B Z) (hd : s.Differential) :
    UniformQuadraticEstimate (𝓝 0) s.f s.dom := by
  obtain ⟨R, C, hR, hC, h⟩ := hd
  refine ⟨R, C, hR, hC, ?_⟩
  filter_upwards [h] with p hp
  exact ⟨fun x hx => (hp x hx).1,
    quadratic_of_differential _ R C hC (fun x hx => (hp x hx).2)⟩

/-- Uniform Newton iteration and joint smallness for the given candidate T. -/
theorem proved : Newton := by
  intro B _ Z _ _ _ s S H π x d m hInput T hRight
  obtain ⟨hcomp, _, _, _, _, hpre, hrate, hsmall, _, _, _, hd, _, _⟩ := hInput
  have hi := hRight.2.2.1
  have hu := uniform_quadratic s hd
  have herr := residual_tendsto (𝓝 0) s.f s.dom (s.f 0).F s.pre s.rate hrate hpre hu hsmall
  have hn := uniformNewton_of_estimates (𝓝 0) s.f s.dom (s.f 0).F s.pre T s.eval
    hcomp hu hi hsmall herr
  refine ⟨hu, hn, ?_⟩
  obtain ⟨r, _, hc, hs⟩ := hn
  obtain ⟨C, _, hC⟩ := hi
  have hQ : ∀ᶠ p in 𝓝 (0 : s.P), ‖iterationInverse s.f T p‖ ≤ C := by
    filter_upwards [hC] with p hp
    obtain ⟨hconv, hb, _⟩ := hp
    unfold iterationInverse
    rw [dif_pos hconv]
    exact hb
  have hf : Tendsto Prod.fst (𝓝 (0 : s.P) ×ˢ 𝓝 (0 : s.K)) (𝓝 0) := tendsto_fst
  unfold PregluedSmall at hsmall
  have hupp := hsmall.add ((herr.const_mul C).const_mul 2)
  simp only [mul_zero, add_zero] at hupp
  rw [show 𝓝 (0 : s.Q) = 𝓝 (0 : s.P) ×ˢ 𝓝 (0 : s.K) from nhds_prod_eq]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp
  · exact Eventually.of_forall fun _ => norm_nonneg _
  · filter_upwards [hf.eventually hc, hs, hf.eventually hQ] with q hq hsol hb
    exact solution_bound _ _ _ r C hq.2.2 hsol hb

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Newton.Basic
