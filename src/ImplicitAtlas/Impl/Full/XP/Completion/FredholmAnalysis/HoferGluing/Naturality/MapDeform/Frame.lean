import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.LinearAlgebra
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction.Basic

/-!
# A common complement for both ends of a map deformation

Compare the two orthogonal projections of pregluing in a single reference kernel.
Their coordinate changes are close to the identity, so linear interpolation is
invertible in this frame. No connectivity assumption on arbitrary kernel maps
is used.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

section Projection

variable {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def proj (A : V →L[ℝ] Y) (Q : Y →L[ℝ] V) : V →L[ℝ] V :=
  project A (correct A Q)

theorem proj_mem {A : V →L[ℝ] Y} {Q : Y →L[ℝ] V} (h : CanCorrect A Q) (v : V) :
    A (proj A Q v) = 0 := h.split.project_mem _

theorem proj_fix {A : V →L[ℝ] Y} (Q : Y →L[ℝ] V) {v : V} (hv : A v = 0) :
    proj A Q v = v := project_fix hv

theorem proj_kill {A : V →L[ℝ] Y} {Q : Y →L[ℝ] V} (h : CanCorrect A Q) (y : Y) :
    proj A Q (Q y) = 0 := by
  unfold proj
  rw [project_apply, h.recover, sub_self]

theorem proj_absorb {A : V →L[ℝ] Y} {Q : Y →L[ℝ] V} (h : CanCorrect A Q)
    (B : V →L[ℝ] Y) (v : V) : proj A Q (proj B Q v) = proj A Q v := by
  change proj A Q (v - Q ((B.comp Q).inverse (B v))) = _
  rw [map_sub, proj_kill h, sub_zero]

theorem proj_continuous [CompleteSpace Y] {A : unitInterval → V →L[ℝ] Y}
    {Q : Y →L[ℝ] V} (hA : Continuous A) (h : ∀ t, CanCorrect (A t) Q) :
    Continuous fun t => proj (A t) Q :=
  continuousOn_project.comp_continuous (hA.prod_mk continuous_const) h

theorem proj_error {A : V →L[ℝ] Y} {Q : Y →L[ℝ] V} (h : CanCorrect A Q)
    (hsmall : ‖A.comp Q - ContinuousLinearMap.id ℝ Y‖ ≤ (1 / 2 : ℝ)) (v : V) :
    ‖v - proj A Q v‖ ≤ 2 * ‖Q‖ * ‖A v‖ := by
  let y := (A.comp Q).inverse (A v)
  have he : v - proj A Q v = Q y := sub_sub_cancel _ _
  have hAy : A (Q y) = A v := by rw [← he, map_sub, proj_mem h, sub_zero]
  have hb : ‖A v - y‖ ≤ 1 / 2 * ‖y‖ := by
    have := ((A.comp Q - ContinuousLinearMap.id ℝ Y).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right hsmall (norm_nonneg y))
    change ‖A (Q y) - y‖ ≤ _ at this
    rwa [hAy] at this
  have hy : ‖y‖ ≤ 2 * ‖A v‖ := by
    have htri := norm_sub_le (A v) (A v - y)
    rw [sub_sub_cancel] at htri
    linarith
  rw [he]
  exact (Q.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hy (norm_nonneg Q)).trans_eq (by ring))

/-- The kernel at any other parameter is obtained by projection parallel to the same range. -/
def changeKernel {A B : V →L[ℝ] Y} {Q : Y →L[ℝ] V}
    (ha : CanCorrect A Q) (hb : CanCorrect B Q) : operatorKernel A ≃ₗ[ℝ] operatorKernel B :=
  kernelChange ha hb

end Projection

open Metric in
def metricT2 (α : Type*) [MetricSpace α] : T2Space α :=
  ⟨fun x y hxy => by
    have hpos : 0 < dist x y := dist_pos.mpr hxy
    refine ⟨ball x (dist x y / 2), ball y (dist x y / 2), isOpen_ball, isOpen_ball,
      mem_ball_self (half_pos hpos), mem_ball_self (half_pos hpos), ?_⟩
    rw [Set.disjoint_left]
    intro z hzx hzy
    have h1 := dist_triangle x z y
    rw [mem_ball, dist_comm] at hzx
    rw [mem_ball] at hzy
    linarith⟩

section Comparison

variable {V Y K : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup K] [NormedSpace ℝ K]
  [FiniteDimensional ℝ K]

/-- At one endpoint compare the actual orthogonal projection of the moving
pregluing with the oblique projection of the reference pregluing. -/
theorem endpoint_frame
    {A : V →L[ℝ] Y} {Q : Y →L[ℝ] V} (ha : CanCorrect A Q)
    (g : K →ₗ[ℝ] V) (u : K → V) (κ : K ≃ₗ[ℝ] operatorKernel A)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsym : ∀ v w, B v w = B w v) (hnn : ∀ v, 0 ≤ B v v)
    (hortho : ∀ x (w : operatorKernel A), B (u x - (κ x).1) w.1 = 0)
    {c : ℝ} (hc : 0 < c)
    (hlower : ∀ x, c * ‖x‖ ≤ Real.sqrt (B (g x) (g x)))
    (hpert : ∀ x, Real.sqrt (B (g x - u x) (g x - u x)) ≤ c / 16 * ‖x‖)
    (herr : ∀ x, Real.sqrt (B (g x - proj A Q (g x)) (g x - proj A Q (g x))) ≤
      c / 16 * ‖x‖) :
    ∃ R : K →L[ℝ] K, (∀ x, ‖R x - x‖ ≤ 1 / 2 * ‖x‖) ∧
      (∀ x, proj A Q (g (R x)) = (κ x).1) ∧
      Function.Bijective (fun x : K => (⟨proj A Q (g x), proj_mem ha _⟩ : operatorKernel A)) := by
  let Z : K →ₗ[ℝ] operatorKernel A :=
    ((proj A Q).toLinearMap.comp g).codRestrict _ (fun x => proj_mem ha _)
  have hlow (x : K) : (c / 2) * ‖x‖ ≤ Real.sqrt (B (Z x).1 (Z x).1) := by
    have h := bilin_sqrt_add_le B hsym hnn (Z x).1 (g x - (Z x).1)
    rw [add_sub_cancel] at h
    have he : Real.sqrt (B (g x - (Z x).1) (g x - (Z x).1)) ≤ c / 16 * ‖x‖ := herr x
    linarith only [h, he, hlower x, mul_nonneg hc.le (norm_nonneg x)]
  have hinj : Function.Injective Z := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hl := hlow x
    rw [hx, Submodule.coe_zero, map_zero, Real.sqrt_zero] at hl
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hl (by positivity))
  letI : FiniteDimensional ℝ (operatorKernel A) := LinearEquiv.finiteDimensional κ
  have hsurj : Function.Surjective Z :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank κ.finrank_eq).mp hinj
  let e := LinearEquiv.ofBijective Z ⟨hinj, hsurj⟩
  letI : T2Space K := metricT2 K
  let R := (κ.trans e.symm).toLinearMap.toContinuousLinearMap
  have heq (x : K) : Z (R x) = κ x := e.apply_symm_apply (κ x)
  refine ⟨R, fun x => ?_, fun x => congrArg Subtype.val (heq x), hinj, hsurj⟩
  have hneg (a b : V) : B (a - b) (a - b) = B (b - a) (b - a) := by
    rw [← neg_sub b a, map_neg B, LinearMap.neg_apply, map_neg, neg_neg]
  have htri := bilin_sqrt_add_le B hsym hnn (u x - g x) (g x - (Z x).1)
  rw [sub_add_sub_cancel, hneg (u x) (g x)] at htri
  have he : Real.sqrt (B (g x - (Z x).1) (g x - (Z x).1)) ≤ c / 16 * ‖x‖ := herr x
  have hmin := Real.sqrt_le_sqrt (bilin_ortho_proj_min B hsym hnn (κ x).2 (Z x).2
    (g := u x) (fun w hw => hortho x ⟨w, hw⟩))
  have hd := bilin_sqrt_add_le B hsym hnn ((κ x).1 - u x) (u x - (Z x).1)
  rw [sub_add_sub_cancel, hneg (κ x).1 (u x)] at hd
  have hl := hlow (R x - x)
  rw [map_sub, heq, Submodule.coe_sub] at hl
  apply le_of_mul_le_mul_left _ (show 0 < c / 2 by positivity)
  linarith only [hl, hd, hmin, htri, he, hpert x]

end Comparison

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
