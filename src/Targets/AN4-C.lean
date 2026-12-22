import Mathlib
import ImplicitAtlas.Specs.Full.AN.RegularityStatements

open ImplicitAtlas.Full.EL in
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL in
example {ι : Type} [Fintype ι] [DecidableEq ι] (F : LocalSectionMap ι) (k : ℕ) (δb δm : ℝ)
    (R : WeightedBanachRealization F.X k δb δm) (L : LinearizationTerms F k δb δm R) :
    WeightedPrincipalPartFredholm F k δb δm R L ↔ fredholmCondition L.connection := Iff.rfl

open ImplicitAtlas.Full.EL in
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL in
example {ι : Type} [Fintype ι] [DecidableEq ι] (F : LocalSectionMap ι) (k : ℕ) (δb δm : ℝ)
    (R : WeightedBanachRealization F.X k δb δm) (Fw : R.Xs × F.P → R.Xt) {W Y : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : W →L[ℝ] Y) (i : W →L[ℝ] R.Xs × F.P) (j : Y →L[ℝ] R.Xt)
    (h : ∀ x, linearizedOperator F k δb δm R Fw (i x) = j (D x))
    (hL : LocalLinearizationLemma F k δb δm R Fw D i j h) :
    fredholmCondition (linearizedOperator F k δb δm R Fw) ∧
      operatorIndex D = operatorIndex (linearizedOperator F k δb δm R Fw) :=
  ⟨hL.2.1, hL.2.2.2.2⟩

open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL in
example {W : ℕ → Type*} {Z : Type*} [∀ k, NormedAddCommGroup (W k)] [∀ k, NormedSpace ℝ (W k)]
    [∀ k, CompleteSpace (W k)] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (σ : ∀ k, LocalBanachSection (W k) Z) (k₀ : ℕ) (h : RegularityIndependentOfOrder σ k₀) (k : ℕ)
    (hk : k₀ ≤ k) : (σ k).IsRegularAt ↔ (σ k₀).IsRegularAt := h k k₀ hk le_rfl
