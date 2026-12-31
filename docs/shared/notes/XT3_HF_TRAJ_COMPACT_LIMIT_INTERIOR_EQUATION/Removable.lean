import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation.DiscHolo

/-!
# Unified Removable Singularity Lemma

Removes an isolated singularity of `LS.lift` at any point `x₀ : AN.RiemannSphere` given a local
holomorphic chart `(φ, χ)` around `x₀` on which `LS.lift` is continuous at `x₀`, satisfies
`CRAt GT.J_big` on the punctured ball, and has finite punctured `GT.J_big`-energy.
-/

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 300000

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Set Filter MeasureTheory

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit
open ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.TrajCompactLimitSplit

section Removable

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n}

/-- Unified removable singularity on `AN.RiemannSphere` using a holomorphic chart pair `(φ, χ)`. -/
theorem crAt_of_punctured_finite_energy (GT : FloerGraphTarget σ)
    {g : AN.RiemannSphere → GT.X_big} {x₀ : AN.RiemannSphere}
    {w₀ : ℂ} {r : ℝ} (hr : 0 < r)
    {φ : ℂ → AN.RiemannSphere} {χ : AN.RiemannSphere → ℂ}
    (hφ_hol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω φ (Metric.ball w₀ r))
    (hφ0 : φ w₀ = x₀)
    (hχ_hol : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω χ x₀)
    (hχ0 : χ x₀ = w₀)
    (hinv : ∀ᶠ y in 𝓝 x₀, φ (χ y) = y)
    (hcr : ∀ w ∈ Metric.ball w₀ r \ {w₀}, CRAt GT.J_big g (φ w))
    (hcont : ContinuousAt g x₀)
    (hen : GW.localEnergy GT.J_big (g ∘ φ) (Metric.ball w₀ r \ {w₀}) < ⊤) :
    CRAt GT.J_big g x₀ := by
  haveI := GT.M_big.compact
  haveI := GT.M_big.hausdorff
  have hJ : GW.LocalFacts GT.J_big := GW.GromovLocal.Basic.proved GT.M_big GT.J_big
  set h : ℂ → GT.X_big := g ∘ φ
  have hΔo : IsOpen (Metric.ball w₀ r \ {w₀}) := Metric.isOpen_ball.sdiff isClosed_singleton
  have hholo : GW.HolomorphicOn GT.J_big h (Metric.ball w₀ r \ {w₀}) :=
    holomorphicOn_comp_at GT.J_big hΔo (hφ_hol.mono diff_subset) hcr
  let τ : ℂ → ℂ := fun w => w₀ + (r : ℂ) * w
  have hτd : ∀ w, HasDerivAt τ (r : ℂ) w := fun w => by
    simpa using ((hasDerivAt_id w).const_mul (r : ℂ)).const_add w₀
  have hτ : ContDiff ℂ ω τ := contDiff_const.add (contDiff_const.mul contDiff_id)
  have hτdist : ∀ w, dist (τ w) w₀ = r * ‖w‖ := fun w => by
    rw [dist_eq_norm]
    show ‖w₀ + (r : ℂ) * w - w₀‖ = r * ‖w‖
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hτmaps : MapsTo τ (Metric.ball (0 : ℂ) 1 \ {0}) (Metric.ball w₀ r \ {w₀}) := by
    intro w hw
    have h1 : ‖w‖ < 1 := by simpa using hw.1
    have h2 : 0 < ‖w‖ := norm_pos_iff.2 hw.2
    refine ⟨?_, fun h0 => ?_⟩
    · rw [Metric.mem_ball, hτdist]; nlinarith
    · have h3 := hτdist w
      rw [mem_singleton_iff.1 h0, dist_self] at h3
      have := mul_pos hr h2
      linarith
  have hpo : IsOpen (Metric.ball (0 : ℂ) 1 \ {0}) := Metric.isOpen_ball.sdiff isClosed_singleton
  have hholo' : GW.HolomorphicOn GT.J_big (h ∘ τ) (Metric.ball (0 : ℂ) 1 \ {0}) :=
    holomorphicOn_of_crAt GT.J_big fun w hw =>
      crAt_comp GT.J_big hΔo hholo (contMDiffAt_iff_contDiffAt.mpr hτ.contDiffAt) (hτmaps hw)
        EventuallyEq.rfl
  have hen' : GW.localEnergy GT.J_big (h ∘ τ) (Metric.ball (0 : ℂ) 1 \ {0}) < ⊤ := by
    let L : ℂ →L[ℝ] ℂ :=
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (r : ℂ)).restrictScalars ℝ
    have hfd : ∀ w ∈ Metric.ball (0 : ℂ) 1 \ {0},
        HasFDerivWithinAt τ L (Metric.ball (0 : ℂ) 1 \ {0}) w := fun w _ =>
      ((hτd w).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    have hinj : InjOn τ (Metric.ball (0 : ℂ) 1 \ {0}) := by
      intro a _ b _ hab
      exact mul_left_cancel₀ (by exact_mod_cast hr.ne') (add_left_cancel hab)
    have hdet : |L.det| = Complex.normSq (r : ℂ) := by
      have hd : L.det = Complex.normSq (r : ℂ) := by
        have e : ((L : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ (r : ℂ) := by
          refine LinearMap.ext fun z => ?_
          show z • (r : ℂ) = (r : ℂ) * z
          rw [smul_eq_mul, mul_comm]
        unfold ContinuousLinearMap.det
        rw [e, ← Algebra.norm_apply, Algebra.norm_complex_apply]
      rw [hd, abs_of_nonneg (Complex.normSq_nonneg _)]
    have he : GW.localEnergy GT.J_big (h ∘ τ) (Metric.ball (0 : ℂ) 1 \ {0}) =
        GW.localEnergy GT.J_big h (τ '' (Metric.ball (0 : ℂ) 1 \ {0})) := by
      unfold GW.localEnergy
      rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hpo.measurableSet hfd hinj]
      refine setLIntegral_congr_fun hpo.measurableSet (ae_of_all _ fun w hw => ?_)
      have hwt := hτmaps hw
      have h1 := energyDensity_comp GT.J_big (F := h) (hτd w)
        ((hholo.1.contMDiffAt (hΔo.mem_nhds hwt)).mdifferentiableAt (by simp)) (hholo.2 _ hwt)
      rw [hdet, ← ENNReal.ofReal_mul (Complex.normSq_nonneg _), ← h1]
    rw [he]
    exact lt_of_le_of_lt (lintegral_mono_set hτmaps.image_subset) hen
  obtain ⟨v, hv, hveq⟩ := hJ.removable _ hholo' hen'
  have h00 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hτ0 : τ 0 = w₀ := by simp [τ]
  have hcont0 : ContinuousAt (h ∘ τ) 0 := by
    have hφc : ContinuousAt φ w₀ :=
      hφ_hol.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
    have hhc : ContinuousAt h (τ 0) := by
      rw [hτ0]
      exact (hφ0 ▸ hcont).comp hφc
    exact hhc.comp hτ.continuous.continuousAt
  have hv0 : v 0 = (h ∘ τ) 0 := by
    have h1 : Tendsto v (𝓝[≠] 0) (𝓝 (v 0)) :=
      (hv.1.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds h00)).mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto v (𝓝[≠] 0) (𝓝 ((h ∘ τ) 0)) := by
      refine (hcont0.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with w hw1 hw2
      exact (hveq ⟨hw2, hw1⟩).symm
    exact tendsto_nhds_unique h1 h2
  have heq : EqOn (h ∘ τ) v (Metric.ball (0 : ℂ) 1) := by
    intro w hw
    by_cases h0 : w = 0
    · rw [h0, hv0]
    · exact (hveq ⟨hw, h0⟩).symm
  have hfull := holomorphicOn_congr GT.J_big hv Metric.isOpen_ball heq
  have hχ' : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun y => (χ y - w₀) / (r : ℂ)) x₀ := by
    have h2 : ContDiff ℂ ω (fun z : ℂ => (z - w₀) / (r : ℂ)) :=
      (contDiff_id.sub contDiff_const).div_const _
    exact h2.contMDiff.contMDiffAt.comp x₀ hχ_hol
  refine crAt_comp GT.J_big Metric.isOpen_ball hfull hχ' ?_ ?_
  · show (χ x₀ - w₀) / (r : ℂ) ∈ Metric.ball (0 : ℂ) 1
    rw [hχ0, sub_self, zero_div]
    exact h00
  · filter_upwards [hinv] with y hy
    show g y = g (φ (w₀ + (r : ℂ) * ((χ y - w₀) / (r : ℂ))))
    rw [mul_div_cancel₀ _ (show (r : ℂ) ≠ 0 by exact_mod_cast hr.ne'), add_sub_cancel, hy]

/-- Exhaust a punctured ball `Metric.ball w₀ r \ {w₀}` by compact annuli to deduce finite
`localEnergy` from a uniform compact energy bound. -/
theorem localEnergy_punctured_lt_top (GT : FloerGraphTarget σ)
    {h : ℂ → GT.X_big} {w₀ : ℂ} {r : ℝ} (hr : 0 < r) {C : ℝ≥0∞} (hC : C < ⊤)
    (hbound : ∀ K : Set ℂ, IsCompact K → K ⊆ Metric.ball w₀ r \ {w₀} →
      GW.localEnergy GT.J_big h K ≤ C) :
    GW.localEnergy GT.J_big h (Metric.ball w₀ r \ {w₀}) < ⊤ := by
  let Kn : ℕ → Set ℂ := fun m =>
    Metric.closedBall w₀ (r - r / (m + 3)) ∩ {w | r / (m + 3) ≤ dist w w₀}
  have hpos : ∀ m : ℕ, (0 : ℝ) < r / (m + 3) := fun m => by positivity
  have hmono : Monotone Kn := by
    intro a b hab w hw
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    have hd : r / ((b : ℝ) + 3) ≤ r / ((a : ℝ) + 3) :=
      div_le_div_of_nonneg_left hr.le (by positivity) (by linarith)
    exact ⟨Metric.closedBall_subset_closedBall (by linarith) hw.1, le_trans hd hw.2⟩
  have hKsub : ∀ m, Kn m ⊆ Metric.ball w₀ r \ {w₀} := by
    intro m w hw
    refine ⟨Metric.closedBall_subset_ball (by linarith [hpos m]) hw.1, fun h0 => ?_⟩
    have h1 : r / (m + 3) ≤ dist w w₀ := hw.2
    rw [mem_singleton_iff.1 h0, dist_self] at h1
    linarith [hpos m]
  have hunion : ⋃ m, Kn m = Metric.ball w₀ r \ {w₀} := by
    refine Subset.antisymm (iUnion_subset hKsub) fun w hw => ?_
    have h1 : dist w w₀ < r := hw.1
    have h2 : 0 < dist w w₀ := dist_pos.2 hw.2
    have h3 : 0 < min (dist w w₀) (r - dist w w₀) := lt_min h2 (by linarith)
    obtain ⟨m, hm⟩ := exists_nat_gt (r / min (dist w w₀) (r - dist w w₀))
    have h4 : r / (m + 3) ≤ min (dist w w₀) (r - dist w w₀) := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ h3] at hm
      nlinarith
    refine mem_iUnion.2 ⟨m, ?_, le_trans h4 (min_le_left _ _)⟩
    rw [Metric.mem_closedBall]
    linarith [le_trans h4 (min_le_right _ _)]
  have hKc : ∀ m, IsCompact (Kn m) := fun m =>
    (isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const (continuous_id.dist continuous_const))
  let ν : Measure ℂ := volume.withDensity fun w => ENNReal.ofReal (GW.energyDensity GT.J_big h w)
  have hν : ∀ s, MeasurableSet s → GW.localEnergy GT.J_big h s = ν s := fun s hs =>
    (withDensity_apply _ hs).symm
  have hΔo : IsOpen (Metric.ball w₀ r \ {w₀}) := Metric.isOpen_ball.sdiff isClosed_singleton
  have hle : GW.localEnergy GT.J_big h (Metric.ball w₀ r \ {w₀}) ≤ C := by
    rw [hν _ hΔo.measurableSet, ← hunion, hmono.measure_iUnion]
    refine iSup_le fun m => ?_
    rw [← hν _ (hKc m).isClosed.measurableSet]
    exact hbound (Kn m) (hKc m) (hKsub m)
  exact lt_of_le_of_lt hle hC

end Removable

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation
end
