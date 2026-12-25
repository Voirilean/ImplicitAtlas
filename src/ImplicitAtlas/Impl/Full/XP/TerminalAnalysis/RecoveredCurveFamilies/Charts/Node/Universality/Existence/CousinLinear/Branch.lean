import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear.Datum

/-!
# Branch coordinates of a node

On the `X`-branch of a node chart the second coordinate vanishes and the first one is an injective
holomorphic function of the product chart coordinate, hence has nonvanishing derivative; and each
branch of each node is met by some central disc.

Deligne–Mumford 1969, §1.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear

namespace NodalLinear

/-- An injective holomorphic function on an open set has a nonvanishing derivative. -/
theorem deriv_ne_zero_of_injOn {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) {z0 : ℂ} (hz0 : z0 ∈ U) :
    deriv f z0 ≠ 0 := by
  intro hd
  have han : AnalyticAt ℂ f z0 := hf.analyticAt (hU.mem_nhds hz0)
  have hg : AnalyticAt ℂ (fun z => f z - f z0) z0 := han.sub analyticAt_const
  have hne : ¬ ∀ᶠ z in 𝓝 z0, f z - f z0 = 0 := by
    intro h
    have h1 : ∀ᶠ z in 𝓝[≠] z0, (z ∈ U ∧ f z - f z0 = 0) ∧ z ≠ z0 :=
      (((hU.eventually_mem hz0).and h).filter_mono nhdsWithin_le_nhds).and
        (eventually_mem_nhdsWithin.mono fun _ h => h)
    obtain ⟨z, ⟨hzU, hz⟩, hzne⟩ := h1.exists
    exact hzne (hinj hzU hz0 (sub_eq_zero.1 hz))
  obtain ⟨k, h, hh, hh0, heq⟩ := hg.exists_eventuallyEq_pow_smul_nonzero_iff.2 hne
  have hk0 : k ≠ 0 := by
    intro hk
    have := heq.self_of_nhds
    simp only [hk, pow_zero, one_smul, sub_self] at this
    exact hh0 this.symm
  have hk1 : k ≠ 1 := by
    intro hk
    have h1 : HasDerivAt (fun z => (z - z0) * h z) (h z0) z0 := by
      have := ((hasDerivAt_id z0).sub_const z0).mul hh.differentiableAt.hasDerivAt
      simpa using this
    have h2 : (fun z => f z - f z0) =ᶠ[𝓝 z0] fun z => (z - z0) * h z := by
      filter_upwards [heq] with z hz
      rw [hz, hk, pow_one, smul_eq_mul]
    have h3 := (h1.congr_of_eventuallyEq h2).deriv
    rw [deriv_sub_const, hd] at h3
    exact hh0 h3.symm
  have hk2 : 1 < k := by omega
  set c : ℂ := h z0 ^ ((k : ℂ)⁻¹) with hc
  have hck : c ^ k = h z0 := Complex.cpow_nat_inv_pow _ hk0
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_pow hk0] at hck
    exact hh0 hck.symm
  set q : ℂ → ℂ := fun z => c * (h z / h z0) ^ ((k : ℂ)⁻¹) with hq
  have hsl : h z0 / h z0 ∈ Complex.slitPlane := by
    rw [div_self hh0]
    exact Complex.one_mem_slitPlane
  have hhs : HasStrictDerivAt h (deriv h z0) z0 := hh.hasStrictFDerivAt.hasStrictDerivAt
  have hqs : HasStrictDerivAt q
      (c * ((k : ℂ)⁻¹ * (h z0 / h z0) ^ ((k : ℂ)⁻¹ - 1) * (deriv h z0 / h z0))) z0 :=
    ((hhs.div_const (h z0)).cpow_const (c := (k : ℂ)⁻¹) hsl).const_mul c
  have hlin : HasStrictDerivAt (fun z : ℂ => z - z0) 1 z0 := by
    simpa using (hasStrictDerivAt_id z0).sub (hasStrictDerivAt_const z0 z0)
  have hq0 : q z0 = c := by
    simp only [hq, div_self hh0, Complex.one_cpow, mul_one]
  have hmap : Filter.map (fun z => (z - z0) * q z) (𝓝 z0) = 𝓝 0 := by
    have h1 : HasStrictDerivAt (fun z => (z - z0) * q z) c z0 := by
      have h0 := hlin.mul hqs
      rw [sub_self, zero_mul, add_zero, one_mul, hq0] at h0
      exact h0
    have h2 := h1.map_nhds_eq hc0
    simpa only [sub_self, zero_mul] using h2
  have hpow : ∀ z, ((z - z0) * q z) ^ k = (z - z0) ^ k * h z := by
    intro z
    rw [mul_pow, hq]
    simp only [mul_pow]
    rw [hck, Complex.cpow_nat_inv_pow _ hk0, mul_div_cancel₀ _ hh0]
  have hS : {z | z ∈ U ∧ f z - f z0 = (z - z0) ^ k • h z} ∈ 𝓝 z0 :=
    (hU.eventually_mem hz0).and heq
  have himg : (fun z => (z - z0) * q z) '' {z | z ∈ U ∧ f z - f z0 = (z - z0) ^ k • h z} ∈
      𝓝 (0 : ℂ) := by
    rw [← hmap]
    exact Filter.image_mem_map hS
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 himg
  have hζ := Complex.isPrimitiveRoot_exp k hk0
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / k)
  have hζn : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hk0
  set w : ℂ := ((ε / 2 : ℝ) : ℂ) with hw
  have hwn : ‖w‖ = ε / 2 := by
    rw [hw, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hw0 : w ≠ 0 := by
    rw [← norm_pos_iff, hwn]
    positivity
  have hw1 : w ∈ Metric.ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff, hwn]
    linarith
  have hw2 : ζ * w ∈ Metric.ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff, norm_mul, hζn, one_mul, hwn]
    linarith
  obtain ⟨z1, ⟨hz1U, hz1⟩, e1⟩ := hball hw1
  obtain ⟨z2, ⟨hz2U, hz2⟩, e2⟩ := hball hw2
  have e1' : (z1 - z0) * q z1 = w := e1
  have e2' : (z2 - z0) * q z2 = ζ * w := e2
  have hf12 : f z1 = f z2 := by
    have h1 : f z1 - f z0 = w ^ k := by rw [hz1, smul_eq_mul, ← hpow, e1']
    have h2 : f z2 - f z0 = w ^ k := by
      rw [hz2, smul_eq_mul, ← hpow, e2', mul_pow, hζ.pow_eq_one, one_mul]
    exact sub_left_inj.1 (h1.trans h2.symm)
  have h12 := hinj hz1U hz2U hf12
  have hww : w = ζ * w := by
    have h3 : (z1 - z0) * q z1 = (z2 - z0) * q z2 := by rw [h12]
    rwa [e1', e2'] at h3
  have : (ζ - 1) * w = 0 := by rw [sub_mul, one_mul, ← hww, sub_self]
  rcases mul_eq_zero.1 this with h | h
  · exact hζ.ne_one hk2 (sub_eq_zero.1 h)
  · exact hw0 h

namespace NodalCover

variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : NodalCover F b)

theorem Yb_eq_zero_of_Ax {i : Fin D.m} {j : Fin D.δ} {z : ℂ} (hz : z ∈ D.Ax i j) :
    D.Yb i j z = 0 :=
  (mul_eq_zero.1 (D.Xb_mul_Yb (D.Ax_sub i j hz))).resolve_left hz.2.2

theorem Xb_eq_zero_of_Ay {i : Fin D.m} {j : Fin D.δ} {z : ℂ} (hz : z ∈ D.Ay i j) :
    D.Xb i j z = 0 :=
  (mul_eq_zero.1 (D.Xb_mul_Yb (D.Ay_sub i j hz))).resolve_right hz.2.2

theorem Xb_injOn (i : Fin D.m) (j : Fin D.δ) : InjOn (D.Xb i j) (D.Ax i j) := by
  intro z1 h1 z2 h2 h
  have hz1 := D.ball_sub h1.1
  have hz2 := D.ball_sub h2.1
  have key := D.hinj j _ h1.2.1 _ h2.2.1
    (by rw [(D.psi_mem i hz1).2.1, (D.psi_mem i hz2).2.1]) h
    (show D.Yb i j z1 = D.Yb i j z2 by rw [D.Yb_eq_zero_of_Ax h1, D.Yb_eq_zero_of_Ax h2])
  rw [← (D.psi_mem i hz1).2.2, ← (D.psi_mem i hz2).2.2, key]

theorem Yb_injOn (i : Fin D.m) (j : Fin D.δ) : InjOn (D.Yb i j) (D.Ay i j) := by
  intro z1 h1 z2 h2 h
  have hz1 := D.ball_sub h1.1
  have hz2 := D.ball_sub h2.1
  have key := D.hinj j _ h1.2.1 _ h2.2.1
    (by rw [(D.psi_mem i hz1).2.1, (D.psi_mem i hz2).2.1])
    (show D.Xb i j z1 = D.Xb i j z2 by rw [D.Xb_eq_zero_of_Ay h1, D.Xb_eq_zero_of_Ay h2]) h
  rw [← (D.psi_mem i hz1).2.2, ← (D.psi_mem i hz2).2.2, key]

theorem Xb_deriv_ne {i : Fin D.m} {j : Fin D.δ} {z : ℂ} (hz : z ∈ D.Ax i j) :
    deriv (D.Xb i j) z ≠ 0 :=
  deriv_ne_zero_of_injOn (D.isOpen_Ax i j) ((D.Xb_differentiableOn i j).mono (D.Ax_sub i j))
    (D.Xb_injOn i j) hz

theorem Yb_deriv_ne {i : Fin D.m} {j : Fin D.δ} {z : ℂ} (hz : z ∈ D.Ay i j) :
    deriv (D.Yb i j) z ≠ 0 :=
  deriv_ne_zero_of_injOn (D.isOpen_Ay i j) ((D.Yb_differentiableOn i j).mono (D.Ay_sub i j))
    (D.Yb_injOn i j) hz

/-- A smooth point of the central fibre lies in a central disc of radius `r`. -/
theorem exists_disc {y : F.T} (hy : F.F.proj y = b)
    (hs : y ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)) :
    ∃ i, ∃ z ∈ Metric.ball (0 : ℂ) D.r, D.ψ i z b = y := by
  obtain ⟨i, z, hz, h⟩ := D.hcov y hy hs
  exact ⟨i, z, Metric.ball_subset_ball (by linarith [D.r_lo]) hz, h⟩

theorem half_radius : ‖((D.δr / 2 : ℝ) : ℂ)‖ < D.δr ∧ ((D.δr / 2 : ℝ) : ℂ) ≠ 0 := by
  have h := D.hδr
  constructor
  · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  · exact_mod_cast (by positivity : (D.δr / 2 : ℝ) ≠ 0)

theorem Ax_nonempty (j : Fin D.δ) : ∃ i, (D.Ax i j).Nonempty := by
  obtain ⟨hζ, hζ0⟩ := D.half_radius
  obtain ⟨y, hy, hproj, hX, -⟩ := D.hsurj j b D.hbVn _ 0 hζ (by simpa using D.hδr)
    (by rw [mul_zero, D.hτb])
  have hs : y ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) := by
    by_contra hns
    exact hζ0 (hX.symm.trans ((D.hns j y hy).1 hns).1)
  obtain ⟨i, z, hz, h⟩ := D.exists_disc hproj hs
  refine ⟨i, z, hz, ?_, ?_⟩
  · rw [h]; exact hy
  · rw [h, hX]; exact hζ0

theorem Ay_nonempty (j : Fin D.δ) : ∃ i, (D.Ay i j).Nonempty := by
  obtain ⟨hζ, hζ0⟩ := D.half_radius
  obtain ⟨y, hy, hproj, -, hY⟩ := D.hsurj j b D.hbVn 0 _ (by simpa using D.hδr) hζ
    (by rw [zero_mul, D.hτb])
  have hs : y ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) := by
    by_contra hns
    exact hζ0 (hY.symm.trans ((D.hns j y hy).1 hns).2)
  obtain ⟨i, z, hz, h⟩ := D.exists_disc hproj hs
  refine ⟨i, z, hz, ?_, ?_⟩
  · rw [h]; exact hy
  · rw [h, hY]; exact hζ0

end NodalCover

variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B}

/-- Coordinate division on the branches, and nonemptiness of both branches. -/
theorem branch_facts (D : NodalCover F b) :
    (∀ i j, ∀ z' ∈ D.Ax i j, deriv (D.Xb i j) z' ≠ 0 ∧ D.Yb i j z' = 0) ∧
    (∀ i j, ∀ z' ∈ D.Ay i j, deriv (D.Yb i j) z' ≠ 0 ∧ D.Xb i j z' = 0) ∧
    (∀ j, (∃ i, (D.Ax i j).Nonempty) ∧ (∃ i, (D.Ay i j).Nonempty)) :=
  ⟨fun _ _ _ hz => ⟨D.Xb_deriv_ne hz, D.Yb_eq_zero_of_Ax hz⟩,
    fun _ _ _ hz => ⟨D.Yb_deriv_ne hz, D.Xb_eq_zero_of_Ay hz⟩,
    fun j => ⟨D.Ax_nonempty j, D.Ay_nonempty j⟩⟩

end NodalLinear

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear

end
