import Mathlib
import ImplicitAtlas.Specs.Full.EL.EllipticLocal

/-!
# PR_ANALYSIS_EL2-ELL-LOC-REG-SYM · uniform lower bound for the principal symbol

Pardon, Appendix B.5.2, (B.5.8). On a compact set `K ⊆ U` the principal symbol
`σ(x, ξ) = ∑ d, ξ d • A(x, d)` of a smoothly elliptic first-order chart operator
is uniformly elliptic: there is `c > 0` with
`c ‖ξ‖² ∑ i, w i ^ 2 ≤ ∑ i, (σ(x, ξ) w) i ^ 2` for all `x ∈ K`, `ξ` and `w`.

Proof. The quadratic form is continuous on the compact product of `K` with the two
unit spheres, it is strictly positive there because `σ(x, ξ)` is bijective for
`ξ ≠ 0`, and it is homogeneous of degree two in `(ξ, w)` jointly.
-/

open MeasureTheory
open ImplicitAtlas.Full.EL

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Symbol

/-- The sum of squares is at most the cardinality times the sup-norm squared. -/
theorem sum_sq_le_card {ι : Type} [Fintype ι] (v : ι → ℝ) :
    ∑ i, v i ^ 2 ≤ (Fintype.card ι : ℝ) * ‖v‖ ^ 2 := by
  have h1 : ∀ i : ι, v i ^ 2 ≤ ‖v‖ ^ 2 := by
    intro i
    have h : ‖v i‖ ≤ ‖v‖ := by
      first
      | exact Pi.norm_le v i
      | exact norm_le_pi_norm v i
      | exact (pi_norm_le_iff (norm_nonneg v)).mp le_rfl i
    have hs : v i ^ 2 = ‖v i‖ ^ 2 := by
      rw [Real.norm_eq_abs]
      first
      | rw [sq_abs]
      | rw [← sq_abs]
    rw [hs]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have h2 : ∑ i : ι, (‖v‖ ^ 2 : ℝ) = (Fintype.card ι : ℝ) * ‖v‖ ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  exact (Finset.sum_le_sum fun i _ => h1 i).trans_eq h2

/-- A nonzero vector has strictly positive sum of squares. -/
theorem sum_sq_pos {ι : Type} [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) : 0 < ∑ i, v i ^ 2 := by
  by_contra h
  have h0 : ∑ i, v i ^ 2 = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hall :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (v i)).mp h0
  exact hv (funext fun i => sq_eq_zero_iff.mp (hall i (Finset.mem_univ i)))

/-- The symbol is homogeneous of degree one in the covector. -/
theorem symbol_smul {ι : Type} [Fintype ι] (D : ChartFirstOrder ι) (x : PlaneCoord)
    (ξ : PlaneCoord) (a : ℝ) : D.symbol x (a • ξ) = a • D.symbol x ξ := by
  refine Matrix.ext fun i j => ?_
  simp only [ChartFirstOrder.symbol, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  show (a * ξ d) * D.A x d i j = a * (ξ d * D.A x d i j)
  rw [mul_assoc]

/-- Scaling the matrix and the vector scales the product. -/
theorem smul_mulVec_smul {ι : Type} [Fintype ι] (M : Matrix ι ι ℝ) (w : ι → ℝ) (a b : ℝ) :
    (a • M).mulVec (b • w) = (a * b) • M.mulVec w := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.smul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **PR_ANALYSIS_EL2-ELL-LOC-REG-SYM** · Pardon B.5.2 (B.5.8): uniform lower bound for the
principal symbol on a compact subset of the elliptic region. -/
theorem symbolUniformLowerBound {ι : Type} [Fintype ι] (D : ChartFirstOrder ι)
    {U : Set PlaneCoord} (hU : IsOpen U) (hD : D.SmoothEllipticOn U) {K : Set PlaneCoord}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ ξ : PlaneCoord, ∀ w : ι → ℝ,
      c * ‖ξ‖ ^ 2 * ∑ i, w i ^ 2 ≤ ∑ i, ((D.symbol x ξ).mulVec w i) ^ 2 := by
  classical
  rcases Set.eq_empty_or_nonempty K with hKe | hKne
  · subst hKe
    exact ⟨1, one_pos, fun x hx => absurd hx (by simp)⟩
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hcard | hcard
  · have hu : (Finset.univ : Finset ι) = ∅ :=
      Finset.card_eq_zero.mp (by rw [Finset.card_univ]; exact hcard)
    refine ⟨1, one_pos, fun x _ ξ w => ?_⟩
    rw [hu]
    simp
  · -- The entries of `A` are continuous on `U`.
    haveI : Nonempty ι := Fintype.card_pos_iff.mp hcard
    have hAcont : ∀ d i j, ContinuousOn (fun x => D.A x d i j) U :=
      fun d i j => (hD.1 d i j 0).continuousOn
    have ha : ∀ d i j, ContinuousOn (fun p : PlaneCoord × PlaneCoord × (ι → ℝ) => D.A p.1 d i j)
        (U ×ˢ ((Set.univ : Set PlaneCoord) ×ˢ (Set.univ : Set (ι → ℝ)))) :=
      fun d i j => (hAcont d i j).comp continuousOn_fst fun p hp => hp.1
    -- The quadratic form is continuous on `U × univ × univ`.
    have hG : ContinuousOn
        (fun p : PlaneCoord × PlaneCoord × (ι → ℝ) => ∑ i, ((D.symbol p.1 p.2.1).mulVec p.2.2 i) ^ 2)
        (U ×ˢ ((Set.univ : Set PlaneCoord) ×ˢ (Set.univ : Set (ι → ℝ)))) := by
      simp only [ChartFirstOrder.symbol, Matrix.mulVec, dotProduct, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul]
      refine continuousOn_finset_sum Finset.univ fun i _ => ?_
      refine ContinuousOn.pow ?_ 2
      refine continuousOn_finset_sum Finset.univ fun j _ => ?_
      refine ContinuousOn.mul ?_
        ((continuous_apply j).comp (continuous_snd.comp continuous_snd)).continuousOn
      refine continuousOn_finset_sum Finset.univ fun d _ => ?_
      exact ContinuousOn.mul
        ((continuous_apply d).comp (continuous_fst.comp continuous_snd)).continuousOn (ha d i j)
    -- Compactness of `K ×` (unit sphere in `ξ`) `×` (unit sphere in `w`).
    have hSc : IsCompact
        (K ×ˢ (Metric.sphere (0 : PlaneCoord) 1 ×ˢ Metric.sphere (0 : ι → ℝ) 1)) :=
      hK.prod ((isCompact_sphere (0 : PlaneCoord) 1).prod (isCompact_sphere (0 : ι → ℝ) 1))
    have hSsub : (K ×ˢ (Metric.sphere (0 : PlaneCoord) 1 ×ˢ Metric.sphere (0 : ι → ℝ) 1)) ⊆
        (U ×ˢ ((Set.univ : Set PlaneCoord) ×ˢ (Set.univ : Set (ι → ℝ)))) :=
      fun p hp => ⟨hKU hp.1, ⟨Set.mem_univ _, Set.mem_univ _⟩⟩
    have hSne : (K ×ˢ (Metric.sphere (0 : PlaneCoord) 1 ×ˢ Metric.sphere (0 : ι → ℝ) 1)).Nonempty :=
      ⟨(hKne.some, EuclideanSpace.single 0 1, (1 : ι → ℝ)),
        ⟨hKne.some_mem, by simp [EuclideanSpace.norm_single], by simp⟩⟩
    obtain ⟨p₀, hp₀, hmin⟩ := hSc.exists_isMinOn hSne (hG.mono hSsub)
    change ∀ q ∈ (K ×ˢ (Metric.sphere (0 : PlaneCoord) 1 ×ˢ Metric.sphere (0 : ι → ℝ) 1)),
      (∑ i, ((D.symbol p₀.1 p₀.2.1).mulVec p₀.2.2 i) ^ 2) ≤
        (∑ i, ((D.symbol q.1 q.2.1).mulVec q.2.2 i) ^ 2) at hmin
    -- The minimum is taken on unit vectors, hence it is strictly positive.
    have hξ₁ : ‖p₀.2.1‖ = 1 := by
      have := Metric.mem_sphere.mp hp₀.2.1
      rwa [dist_zero_right] at this
    have hξ₀ : p₀.2.1 ≠ 0 := by
      intro h
      simp [h] at hξ₁
    have hw₁ : ‖p₀.2.2‖ = 1 := by
      have := Metric.mem_sphere.mp hp₀.2.2
      rwa [dist_zero_right] at this
    have hw₀ : p₀.2.2 ≠ 0 := by
      intro h
      simp [h] at hw₁
    have hbij := hD.2.2 p₀.1 (hKU hp₀.1) p₀.2.1 hξ₀
    have hv₀ : (D.symbol p₀.1 p₀.2.1).mulVec p₀.2.2 ≠ 0 := fun h =>
      hw₀ (hbij.1 (by rw [h, Matrix.mulVec_zero]))
    have hμpos : 0 < ∑ i, ((D.symbol p₀.1 p₀.2.1).mulVec p₀.2.2 i) ^ 2 := sum_sq_pos hv₀
    set μ := ∑ i, ((D.symbol p₀.1 p₀.2.1).mulVec p₀.2.2 i) ^ 2 with hμdef
    -- Homogeneity in `(ξ, w)`.
    have homog : ∀ (x : PlaneCoord) (ξ : PlaneCoord) (w : ι → ℝ) (a b : ℝ),
        ∑ i, ((D.symbol x (a • ξ)).mulVec (b • w) i) ^ 2 =
          (a * b) ^ 2 * ∑ i, ((D.symbol x ξ).mulVec w i) ^ 2 := by
      intro x ξ w a b
      rw [symbol_smul, smul_mulVec_smul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
    have hne : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.2 hcard)
    refine ⟨μ / (Fintype.card ι : ℝ), div_pos hμpos (Nat.cast_pos.2 hcard), ?_⟩
    intro x hx ξ w
    rcases eq_or_ne ξ 0 with hξ | hξ
    · simp [hξ]
      positivity
    rcases eq_or_ne w 0 with hw | hw
    · simp [hw]
    · have hr : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hs : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hnξ : ‖ξ‖ ≠ 0 := ne_of_gt hr
      have hnw : ‖w‖ ≠ 0 := ne_of_gt hs
      have hsphξ : ‖(‖ξ‖⁻¹ : ℝ) • ξ‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), inv_mul_cancel₀ hnξ]
      have hsphw : ‖(‖w‖⁻¹ : ℝ) • w‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs), inv_mul_cancel₀ hnw]
      have hmemξ : (‖ξ‖⁻¹ : ℝ) • ξ ∈ Metric.sphere (0 : PlaneCoord) (1 : ℝ) := by
        rw [Metric.mem_sphere, dist_zero_right]
        exact hsphξ
      have hmemw : (‖w‖⁻¹ : ℝ) • w ∈ Metric.sphere (0 : ι → ℝ) (1 : ℝ) := by
        rw [Metric.mem_sphere, dist_zero_right]
        exact hsphw
      have hmem : (x, (‖ξ‖⁻¹ : ℝ) • ξ, (‖w‖⁻¹ : ℝ) • w) ∈
          (K ×ˢ (Metric.sphere (0 : PlaneCoord) 1 ×ˢ Metric.sphere (0 : ι → ℝ) 1)) :=
        ⟨hx, hmemξ, hmemw⟩
      have hle := hmin _ hmem
      rw [homog] at hle
      have hida : (‖ξ‖⁻¹ * ‖w‖⁻¹) * (‖ξ‖ * ‖w‖) = 1 := by field_simp
      have key : μ * (‖ξ‖ * ‖w‖) ^ 2 ≤ ∑ i, ((D.symbol x ξ).mulVec w i) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_right hle (sq_nonneg (‖ξ‖ * ‖w‖))
        rw [mul_right_comm, ← mul_pow, hida, one_pow, one_mul] at h1
        exact h1
      have e1 : μ / (Fintype.card ι : ℝ) * ‖ξ‖ ^ 2 * ∑ i, w i ^ 2
          ≤ μ / (Fintype.card ι : ℝ) * ‖ξ‖ ^ 2 * ((Fintype.card ι : ℝ) * ‖w‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_sq_le_card w)
          (mul_nonneg (div_pos hμpos (Nat.cast_pos.2 hcard)).le (sq_nonneg _))
      have e2 : μ / (Fintype.card ι : ℝ) * ‖ξ‖ ^ 2 * ((Fintype.card ι : ℝ) * ‖w‖ ^ 2)
          = μ * (‖ξ‖ * ‖w‖) ^ 2 :=
        by linear_combination (‖ξ‖ ^ 2 * ‖w‖ ^ 2) * div_mul_cancel₀ μ hne
      exact (e1.trans_eq e2).trans key

/-- Constant-coefficient version: a family `A` of matrices whose every nonzero symbol is
bijective satisfies the same uniform bound. -/
theorem symbolLowerBoundConst {ι : Type} [Fintype ι] (A : Fin 2 → Matrix ι ι ℝ)
    (hA : ∀ ξ : PlaneCoord, ξ ≠ 0 → Function.Bijective (∑ d, ξ d • A d).mulVec) :
    ∃ c : ℝ, 0 < c ∧ ∀ ξ : PlaneCoord, ∀ w : ι → ℝ,
      c * ‖ξ‖ ^ 2 * ∑ i, w i ^ 2 ≤ ∑ i, ((∑ d, ξ d • A d).mulVec w i) ^ 2 := by
  let D : ChartFirstOrder ι := ⟨fun _ d => A d, 0⟩
  have hD : D.SmoothEllipticOn (Set.univ : Set PlaneCoord) := by
    refine ⟨fun d i j m => ?_, fun i j m => contDiffOn_const, fun x _ ξ hξ => hA ξ hξ⟩
    show ContDiffOn ℝ m (fun _ : PlaneCoord => A d i j) Set.univ
    exact contDiffOn_const
  have h0 : (0 : PlaneCoord) ∈ ({0} : Set PlaneCoord) := Set.mem_singleton 0
  obtain ⟨c, hc, h⟩ :=
    symbolUniformLowerBound D isOpen_univ hD isCompact_singleton (Set.subset_univ {0})
  refine ⟨c, hc, fun ξ w => ?_⟩
  show c * ‖ξ‖ ^ 2 * ∑ i, w i ^ 2 ≤ ∑ i, ((∑ d, ξ d • A d).mulVec w i) ^ 2
  exact h 0 h0 ξ w

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Symbol
