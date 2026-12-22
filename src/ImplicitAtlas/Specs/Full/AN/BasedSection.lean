import Mathlib
import ImplicitAtlas.Specs.Full.AN.LocalSectionMap
import ImplicitAtlas.Specs.Full.AN.LinearizationRegularity

/-! # Based sections at the base point, joint regularity and the linearization (Pardon B.5.10, C.5.9)

Pardon, arXiv:1309.2370v6, p. 146 (GW theory, (B.5.10)) and p. 175 (Floer theory, (C.5.9)).

* **The based kernel `K = ker D₀`**: `basedKernel F = {v | D₀ v = 0}` where `D₀ = fderiv ℝ F 0` is the
  derivative of the local section map `F` at the base point `(ξ, e) = (0, 0)` (the linearized
  operator (B.5.2), (C.5.3) evaluated at the base point).
* **Regularity (B.5.10), (C.5.9)**: the base point is regular iff `D₀` is onto and `K → E/E'` is
  onto under the projection `pr` of the perturbation coefficients.  As observed in the paper, the two
  conditions together are the *joint* surjectivity of `v ↦ (D₀ v, pr v)`; we take this as the
  definition `jointRegular F pr` (together with the differentiability of `F` at `0`, which makes
  `D₀` the linearization) and prove `jointRegular_iff_linearizationRegular`: it is the
  `LinearizationRegular D₀ pr` of AN4-B, i.e. the conjunction of the two conditions of the paper.
* The bridge to AN4-A (`Impl/Full/AN/BasedSection/Regularity.lean`): `basedKernel Fw` is the kernel of
  `linearizedOperator F k δb δm R Fw` (`= fderiv ℝ Fw 0`), and `HasLinearizationFormula` (Lemma
  B.5.1 / C.5.1) supplies the differentiability hypothesis of `jointRegular_iff_linearizationRegular`.
-/

namespace ImplicitAtlas.Full.AN

noncomputable section

section Based

variable {W Y Z : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- **(B.5.10), (C.5.9)**: the kernel `K = ker D₀` of the linearization `D₀ = dF(0)` at the base
point `0`: the based section `v` lies in `basedKernel F` iff `D₀ v = 0`. -/
def basedKernel (F : W → Y) : Set W := {v | (fderiv ℝ F 0) v = 0}

/-- **(B.5.10), (C.5.9)**: the base point is regular: `F` is differentiable at the base point `0`
(so that `D₀ = dF(0)` is the linearization) and the map `v ↦ (D₀ v, pr v)` is surjective, i.e. `D₀`
is onto and `K = ker D₀` maps onto `E/E'` under the projection `pr` of the perturbation
coefficients. -/
def jointRegular (F : W → Y) (pr : W →L[ℝ] Z) : Prop :=
  DifferentiableAt ℝ F 0 ∧ Function.Surjective (fun v : W => ((fderiv ℝ F 0) v, pr v))

theorem mem_basedKernel {F : W → Y} {v : W} : v ∈ basedKernel F ↔ (fderiv ℝ F 0) v = 0 :=
  Iff.rfl

/-- `basedKernel` is the kernel of `D₀` as a submodule. -/
theorem basedKernel_eq_ker (F : W → Y) :
    basedKernel F = (LinearMap.ker (fderiv ℝ F 0).toLinearMap : Set W) := by
  ext v
  simp [basedKernel]

/-- The surjectivity of `K → E/E'` is the surjectivity of `pr` restricted to the based kernel. -/
theorem kernelProjectionSurjective_iff_based (F : W → Y) (pr : W →L[ℝ] Z) :
    KernelProjectionSurjective (fderiv ℝ F 0) pr ↔
      Function.Surjective (fun v : basedKernel F => pr (v : W)) := by
  constructor
  · rintro h z
    obtain ⟨k, hk⟩ := h z
    exact ⟨⟨(k : W), mem_basedKernel.mpr (LinearMap.mem_ker.mp k.2)⟩, hk⟩
  · rintro h z
    obtain ⟨k, hk⟩ := h z
    exact ⟨⟨(k : W), LinearMap.mem_ker.mpr (mem_basedKernel.mp k.2)⟩, hk⟩

/-- Joint regularity gives differentiability at the base point. -/
theorem jointRegular.differentiableAt {F : W → Y} {pr : W →L[ℝ] Z} (h : jointRegular F pr) :
    DifferentiableAt ℝ F 0 :=
  h.1

/-- Joint regularity implies the two conditions of (B.5.10), (C.5.9) for `D₀ = fderiv ℝ F 0`. -/
theorem jointRegular.linearizationRegular {F : W → Y} {pr : W →L[ℝ] Z} (h : jointRegular F pr) :
    LinearizationRegular (fderiv ℝ F 0) pr :=
  (surjective_pair_iff (fderiv ℝ F 0) pr).mp h.2

/-- **(B.5.10), (C.5.9)**: for `F` differentiable at the base point, the base point is regular in
the sense of the paper — `D₀` onto and `K = ker D₀ ↠ E/E'` — iff `v ↦ (D₀ v, pr v)` is jointly
surjective: the `LinearizationRegular D₀ pr` of AN4-B is the `jointRegular` of the parent card. -/
theorem jointRegular_iff_linearizationRegular (F : W → Y) (pr : W →L[ℝ] Z)
    (h : DifferentiableAt ℝ F 0) :
    jointRegular F pr ↔ LinearizationRegular (fderiv ℝ F 0) pr := by
  constructor
  · intro hreg
    exact (surjective_pair_iff (fderiv ℝ F 0) pr).mp hreg.2
  · intro hreg
    exact ⟨h, (surjective_pair_iff (fderiv ℝ F 0) pr).mpr hreg⟩

/-- **(B.5.10), (C.5.9)**, three-clause form: for `F` differentiable at the base point, the base
point is regular iff `D₀` is onto and `pr` is surjective on the based kernel `K = ker D₀`. -/
theorem jointRegular_iff_of_differentiable {F : W → Y} {pr : W →L[ℝ] Z}
    (h : DifferentiableAt ℝ F 0) :
    jointRegular F pr ↔ Function.Surjective (fderiv ℝ F 0) ∧
      Function.Surjective (fun v : basedKernel F => pr (v : W)) := by
  rw [jointRegular_iff_linearizationRegular F pr h]
  unfold LinearizationRegular
  rw [kernelProjectionSurjective_iff_based]

end Based

end

end ImplicitAtlas.Full.AN
