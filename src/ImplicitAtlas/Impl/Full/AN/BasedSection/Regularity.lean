import Mathlib
import ImplicitAtlas.Specs.Full.AN.BasedSection

/-! # Regularity of the weighted extension: bridges between the based kernel / joint regularity and
the linearized operator of AN4-A (Pardon B.5.2, B.5.10; C.5.3, C.5.9)

Pardon, arXiv:1309.2370v6, p. 146 (GW theory) and p. 175 (Floer theory).

For a local section map `F` (`LocalSectionMap` of AN4-A), a weighted Banach realization `R`
(AN03) and the weighted extension `Fw : R.Xs × F.P → R.Xt`:

* `basedKernel Fw` is the kernel of the linearized operator `D_{α,y} = linearizedOperator F k δb δm R Fw`
  (B.5.2), (C.5.3), which is `fderiv ℝ Fw 0` by definition;
* under the linearization formula (Lemma B.5.1 (B.5.3) / Lemma C.5.1 (C.5.4)–(C.5.8)) `Fw` is
  differentiable at the origin, so the base point is regular (`jointRegular` of the parent card)
  iff `D_{α,y}` is onto and `ker D_{α,y} ↠ E/E'` under `pr` (`LinearizationRegular` of AN4-B).
-/

namespace ImplicitAtlas.Full.AN

noncomputable section

section Linearization

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The based kernel of the weighted extension `Fw` of a local section map is the kernel of the
linearized operator `D_{α,y}` (B.5.2), (C.5.3) of AN4-A, `linearizedOperator = fderiv ℝ Fw 0`. -/
theorem basedKernel_eq_linearizedOperator (F : LocalSectionMap ι) (k : ℕ) (δb δm : ℝ)
    (R : WeightedBanachRealization F.X k δb δm) (Fw : R.Xs × F.P → R.Xt) :
    basedKernel Fw = (LinearMap.ker (linearizedOperator F k δb δm R Fw).toLinearMap :
      Set (R.Xs × F.P)) :=
  basedKernel_eq_ker Fw

/-- Membership form: `ξ` is a based kernel vector iff `D_{α,y} ξ = 0`. -/
theorem mem_basedKernel_linearizedOperator (F : LocalSectionMap ι) (k : ℕ) (δb δm : ℝ)
    (R : WeightedBanachRealization F.X k δb δm) (Fw : R.Xs × F.P → R.Xt) (ξ : R.Xs × F.P) :
    ξ ∈ basedKernel Fw ↔ linearizedOperator F k δb δm R Fw ξ = 0 :=
  Iff.rfl

/-- The kernel projection of AN4-B is the restriction of `pr` to the based kernel of `Fw`. -/
theorem kernelProjectionSurjective_iff_based_linearizedOperator (F : LocalSectionMap ι) (k : ℕ)
    (δb δm : ℝ) (R : WeightedBanachRealization F.X k δb δm) (Fw : R.Xs × F.P → R.Xt)
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (pr : R.Xs × F.P →L[ℝ] Z) :
    KernelProjectionSurjective (linearizedOperator F k δb δm R Fw) pr ↔
      Function.Surjective (fun v : basedKernel Fw => pr (v : R.Xs × F.P)) :=
  kernelProjectionSurjective_iff_based Fw pr

/-- Under the linearization formula (Lemma B.5.1 (B.5.3) / Lemma C.5.1 (C.5.4)–(C.5.8)), `Fw` is
differentiable at the origin, so the base point is regular iff the linearized operator
`D_{α,y}` is onto and its kernel maps onto `E/E'` under `pr`. -/
theorem hasLinearizationFormula_jointRegular_iff (F : LocalSectionMap ι) (k : ℕ) (δb δm : ℝ)
    (R : WeightedBanachRealization F.X k δb δm) (Fw : R.Xs × F.P → R.Xt)
    (L : LinearizationTerms F k δb δm R) {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (pr : R.Xs × F.P →L[ℝ] Z) (h : HasLinearizationFormula F k δb δm R Fw L) :
    jointRegular Fw pr ↔ LinearizationRegular (linearizedOperator F k δb δm R Fw) pr :=
  jointRegular_iff_linearizationRegular Fw pr h.1

/-- Three-clause form for the weighted extension: `D_{α,y}` onto and `pr` surjective on the based
kernel of `Fw`. -/
theorem hasLinearizationFormula_jointRegular_iff' (F : LocalSectionMap ι) (k : ℕ) (δb δm : ℝ)
    (R : WeightedBanachRealization F.X k δb δm) (Fw : R.Xs × F.P → R.Xt)
    (L : LinearizationTerms F k δb δm R) {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (pr : R.Xs × F.P →L[ℝ] Z) (h : HasLinearizationFormula F k δb δm R Fw L) :
    jointRegular Fw pr ↔ Function.Surjective (linearizedOperator F k δb δm R Fw) ∧
      Function.Surjective (fun v : basedKernel Fw => pr (v : R.Xs × F.P)) :=
  jointRegular_iff_of_differentiable h.1

end Linearization

end

end ImplicitAtlas.Full.AN
