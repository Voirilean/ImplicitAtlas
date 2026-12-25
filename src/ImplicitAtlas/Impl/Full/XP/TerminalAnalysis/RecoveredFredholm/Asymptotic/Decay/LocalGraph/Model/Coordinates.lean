import Mathlib
import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
noncomputable section
open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Manifold RealInnerProductSpace Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
/-- Fixed anisotropically scaled continuous linear coordinates; the actual
first fibre of the larger ball stays in the coefficient domain. -/
structure GraphCoordinates {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] (δ : ℝ) where
  n : ℕ
  L : (PlaneCoord × (V × V)) ≃L[ℝ] BallModel n
  η : ℝ
  ηpos : 0 < η
  fibreBound : ∀ z : BallModel n, ‖z‖ < (3/2 : ℝ) → ‖(L.symm z).2.1‖ < δ
  graphBound : ∀ q ∈ localSquare, ∀ v : V, ‖v‖ < η →
    ‖L (q - localCentre, v, 0)‖ < 1

private def scaleLE (X : Type) [AddCommGroup X] [Module ℝ X]
    (a : ℝ) (ha : a ≠ 0) : X ≃ₗ[ℝ] X where
  toFun x := a • x
  invFun x := a⁻¹ • x
  left_inv x := by
    change a⁻¹ • (a • x) = x
    rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
  right_inv x := by
    change a • (a⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ ha, one_smul]
  map_add' x y := smul_add a x y
  map_smul' r x := by
    change a • (r • x) = r • (a • x)
    rw [smul_smul, smul_smul, mul_comm a r]

private theorem square_centre_norm (q : PlaneCoord) (hq : q ∈ localSquare) :
    ‖q - localCentre‖ ≤ 1 := by
  have h0 : |(q - localCentre) 0| ≤ 1/2 := by
    change |q 0 - 1/2| ≤ 1/2
    exact abs_le.mpr ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
  have h1 : |(q - localCentre) 1| ≤ 1/2 := by
    change |q 1 - 1/2| ≤ 1/2
    exact abs_le.mpr ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs]
  exact ⟨by norm_num, by nlinarith [abs_nonneg ((q-localCentre) 0), abs_nonneg ((q-localCentre) 1)]⟩

theorem graphCoordinates {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] (δ : ℝ) (hδ : 0 < δ) :
    Nonempty (GraphCoordinates (V := V) δ) := by
  let W := PlaneCoord × (V × V)
  let n := 1 + Module.finrank ℝ V
  have hn : Module.finrank ℝ W = Module.finrank ℝ (BallModel n) := by
    simp [W, n, PlaneCoord, Module.finrank_prod, finrank_euclideanSpace]
    omega
  let L₀ : W ≃L[ℝ] BallModel n := (LinearEquiv.ofFinrankEq W (BallModel n) hn).toContinuousLinearEquiv
  let A := ‖L₀.toContinuousLinearMap‖ + 1
  let B := ‖L₀.symm.toContinuousLinearMap‖ + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  let α := (4 * A)⁻¹
  let β := 2 * B / δ
  have hα : 0 < α := by dsimp [α]; positivity
  have hβ : 0 < β := by dsimp [β]; positivity
  let S : W ≃ₗ[ℝ] W := (scaleLE PlaneCoord α hα.ne').prod
    ((scaleLE V β hβ.ne').prod (scaleLE V β hβ.ne'))
  let L := S.toContinuousLinearEquiv.trans L₀
  refine ⟨⟨n,L,α/β,div_pos hα hβ,?_,?_⟩⟩
  · intro z hz
    change ‖β⁻¹ • (L₀.symm z).2.1‖ < δ
    have h₁ : ‖(L₀.symm z).2.1‖ ≤ ‖L₀.symm z‖ := by
      rw [Prod.norm_def, Prod.norm_def]
      exact (le_sup_left).trans le_sup_right
    have h₂ : ‖L₀.symm z‖ ≤ ‖L₀.symm.toContinuousLinearMap‖ * ‖z‖ :=
      L₀.symm.toContinuousLinearMap.le_opNorm z
    have h₃ : ‖(L₀.symm z).2.1‖ < 2 * B := calc
      _ ≤ ‖L₀.symm.toContinuousLinearMap‖ * ‖z‖ := h₁.trans h₂
      _ ≤ B * ‖z‖ := mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (norm_nonneg z)
      _ < B * (3/2) := mul_lt_mul_of_pos_left hz hB
      _ < 2 * B := by
        rw [mul_comm 2 B]
        exact mul_lt_mul_of_pos_left (by norm_num) hB
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hβ)]
    calc
      β⁻¹ * ‖(L₀.symm z).2.1‖ < β⁻¹ * (2*B) := mul_lt_mul_of_pos_left h₃ (inv_pos.mpr hβ)
      _ = δ := by dsimp [β]; field_simp
  · intro q hq v hv
    change ‖L₀ (α • (q - localCentre), β • v, β • (0 : V))‖ < 1
    have hb1 : ‖α • (q-localCentre)‖ ≤ α := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα]
      simpa using mul_le_mul_of_nonneg_left (square_centre_norm q hq) hα.le
    have hb2 : ‖β • v‖ ≤ α := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hβ]
      exact (mul_comm β ‖v‖ ▸ (lt_div_iff₀ hβ).mp hv).le
    have hb3 : ‖((α • (q-localCentre),β • v,β • (0 : V)) : W)‖ ≤ α := by
      rw [Prod.norm_def, Prod.norm_def, smul_zero, norm_zero]
      exact sup_le hb1 (sup_le hb2 hα.le)
    calc
      _ ≤ ‖L₀.toContinuousLinearMap‖ * ‖((α • (q-localCentre),β • v,β • (0 : V)) : W)‖ := L₀.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖L₀.toContinuousLinearMap‖ * α := mul_le_mul_of_nonneg_left hb3 (norm_nonneg L₀.toContinuousLinearMap)
      _ ≤ A * α := mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) hα.le
      _ = 1/4 := by dsimp [α]; field_simp; ring
      _ < 1 := by norm_num

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
