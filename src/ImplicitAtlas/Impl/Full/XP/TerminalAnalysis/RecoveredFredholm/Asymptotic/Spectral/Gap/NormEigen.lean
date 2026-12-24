import Mathlib
import ImplicitAtlas.Specs.Full.EL.EndSpectrum

/-! Pardon C.11.1: a nonzero compact symmetric operator on a real Hilbert space has an
eigenvalue whose absolute value is its norm. The proof is by a maximizing sequence and
an equality argument for the Cauchy–Schwarz / operator norm estimates. -/
noncomputable section
open Filter
open scoped RealInnerProductSpace Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (T : H →L[ℝ] H)

private lemma opnorm_pos (hT : T ≠ 0) : 0 < ‖T‖ := by
  by_contra! h
  apply hT
  apply ContinuousLinearMap.ext
  intro x
  change T x = 0
  have hx := T.le_opNorm x
  have hh : ‖T‖ * ‖x‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg _)
  exact norm_eq_zero.mp (le_antisymm (hx.trans hh) (norm_nonneg _))

private lemma near_opnorm (ε : ℝ) (hε : 0 < ε) : ∃ x : H, ‖x‖ ≤ 1 ∧ ‖T‖ - ε < ‖T x‖ := by
  by_contra! h
  have hnonneg : 0 ≤ ‖T‖ - ε := by
    have h0 := h 0 (by simp)
    simpa using h0
  have hb : ∀ y : H, ‖T y‖ ≤ (‖T‖ - ε) * ‖y‖ := by
    intro y
    by_cases hy : y = 0
    · simp [hy]
    · have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hx : ‖‖y‖⁻¹ • y‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hypos), inv_mul_cancel₀ (ne_of_gt hypos)]
      have h' := h (‖y‖⁻¹ • y) hx
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hypos)] at h'
      have h'' := mul_le_mul_of_nonneg_left h' hypos.le
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hypos), one_mul] at h''
      simpa only [mul_comm] using h''
  have hbound := T.opNorm_le_bound hnonneg hb
  linarith

private lemma norm_max_vector (hT : T ≠ 0)
    (hSym : ∀ y z : H, ⟪T y, z⟫ = ⟪y, T z⟫)
    (hCompact : ∀ f : ℕ → H, (∀ n, ‖f n‖ ≤ 1) →
      ∃ (y : H) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun n => T (f (φ n))) atTop (𝓝 y)) :
    ∃ z : H, ‖z‖ = ‖T‖ ∧ ‖T z‖ = ‖T‖ ^ 2 := by
  have hM : 0 < ‖T‖ := opnorm_pos T hT
  let ε : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hε : ∀ n, 0 < ε n := fun n => inv_pos.mpr (by positivity)
  choose f hf hmax using fun n : ℕ => near_opnorm T (ε n) (hε n)
  obtain ⟨z,φ,hφ,hz⟩ := hCompact f hf
  have hlim : Tendsto (fun n => ‖T (f (φ n))‖) atTop (𝓝 ‖z‖) := hz.norm
  have htε : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat
  have hlo : Tendsto (fun n => ‖T‖ - ε (φ n)) atTop (𝓝 ‖T‖) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (htε.comp hφ.tendsto_atTop)
  have hlower : ‖T‖ ≤ ‖z‖ := le_of_tendsto_of_tendsto' hlo hlim (fun n => (hmax (φ n)).le)
  have hupper : ‖z‖ ≤ ‖T‖ := le_of_tendsto' hlim (fun n => by
    calc
      ‖T (f (φ n))‖ ≤ ‖T‖ * ‖f (φ n)‖ := T.le_opNorm _
      _ ≤ ‖T‖ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hf (φ n)) hM.le)
  have hzn : ‖z‖ = ‖T‖ := le_antisymm hupper hlower
  have hI : Tendsto (fun n => ⟪T z, f (φ n)⟫) atTop (𝓝 (‖T‖ ^ 2)) := by
    have h' : Tendsto (fun n => ⟪z, T (f (φ n))⟫) atTop (𝓝 ⟪z,z⟫) :=
      tendsto_const_nhds.inner hz
    rw [real_inner_self_eq_norm_sq, hzn] at h'
    exact h'.congr' (Eventually.of_forall fun n => (hSym z (f (φ n))).symm)
  have hTZlower : ‖T‖ ^ 2 ≤ ‖T z‖ := le_of_tendsto' hI (fun n => by
    calc
      ⟪T z, f (φ n)⟫ ≤ ‖T z‖ * ‖f (φ n)‖ := real_inner_le_norm _ _
      _ ≤ ‖T z‖ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hf (φ n)) (norm_nonneg _))
  have hTZupper : ‖T z‖ ≤ ‖T‖ ^ 2 := by
    calc
      ‖T z‖ ≤ ‖T‖ * ‖z‖ := T.le_opNorm z
      _ = ‖T‖ ^ 2 := by rw [hzn, pow_two]
  exact ⟨z,hzn,le_antisymm hTZupper hTZlower⟩

private lemma square_eigen_at (hSym : ∀ y z : H, ⟪T y, z⟫ = ⟪y, T z⟫)
    (z : H) (hzn : ‖z‖ = ‖T‖) (hTZ : ‖T z‖ = ‖T‖ ^ 2) :
    T (T z) = (‖T‖ ^ 2) • z := by
  have hM : 0 ≤ ‖T‖ := T.opNorm_nonneg
  have hbound : ‖T (T z)‖ ≤ ‖T‖ ^ 3 := by
    calc
      ‖T (T z)‖ ≤ ‖T‖ * ‖T z‖ := T.le_opNorm _
      _ = ‖T‖ ^ 3 := by rw [hTZ]; ring
  have hbound2 : ‖T (T z)‖ ^ 2 ≤ (‖T‖ ^ 3) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (pow_nonneg hM _)).mpr hbound
  have hinner : ⟪T (T z), z⟫ = ‖T‖ ^ 4 := by
    rw [hSym, real_inner_self_eq_norm_sq, hTZ]
    ring
  have hw : ‖(‖T‖ ^ 2) • z‖ = ‖T‖ ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖T‖), hzn]
    ring
  have hinner' : ⟪T (T z), (‖T‖ ^ 2) • z⟫ = ‖T‖ ^ 6 := by
    rw [real_inner_smul_right, hinner]
    ring
  have hh := norm_sub_sq_real (T (T z)) ((‖T‖ ^ 2) • z)
  rw [hinner', hw] at hh
  have hzero : ‖T (T z) - (‖T‖ ^ 2) • z‖ = 0 := by
    have hsq : ‖T (T z) - (‖T‖ ^ 2) • z‖ ^ 2 ≤ 0 := by nlinarith
    have hn := norm_nonneg (T (T z) - (‖T‖ ^ 2) • z)
    nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- The spectral value is attained, not merely approached; either sign of the norm is allowed. -/
theorem compactSymmetricNormEigen {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : H →L[ℝ] H) (hSym : ∀ y z : H, ⟪T y, z⟫ = ⟪y, T z⟫) (hT : T ≠ 0)
    (hCompact : ∀ f : ℕ → H, (∀ n, ‖f n‖ ≤ 1) →
      ∃ (y : H) (φ : ℕ → ℕ), StrictMono φ ∧
        Filter.Tendsto (fun n => T (f (φ n))) Filter.atTop (𝓝 y)) :
    ∃ (μ : ℝ) (v : H), v ≠ 0 ∧ T v = μ • v ∧ |μ| = ‖T‖ := by
  have hM : 0 < ‖T‖ := opnorm_pos T hT
  obtain ⟨z,hzn,hTz⟩ := norm_max_vector T hT hSym hCompact
  have hz : z ≠ 0 := by
    intro e
    rw [e, norm_zero] at hzn
    linarith
  have hT2 := square_eigen_at T hSym z hzn hTz
  let v := T z + ‖T‖ • z
  by_cases hv : v = 0
  · refine ⟨-‖T‖,z,hz,?_,by rw [abs_neg, abs_of_pos hM]⟩
    have hh : T z + ‖T‖ • z = 0 := hv
    have hh' : T z = -(‖T‖ • z) := eq_neg_of_add_eq_zero_left hh
    rw [hh', neg_smul]
  · refine ⟨‖T‖,v,hv,?_,abs_of_pos hM⟩
    change T (T z + ‖T‖ • z) = ‖T‖ • (T z + ‖T‖ • z)
    rw [map_add, map_smul, hT2, smul_add, smul_smul, pow_two, add_comm]

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral
