import Mathlib
import ImplicitAtlas.Specs.Full.AN.LocalSectionMap

open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL in
example {ι : Type} [Fintype ι] [DecidableEq ι] (F : LocalSectionMap ι) (ξ : WSrc F.X × F.P) :
    F.toFun ξ = ptSection F.E F.u ξ.1
      (F.dbar (expSection F.E F.u ξ.1) + F.pert (F.e₀ + ξ.2) (F.x ξ) (expSection F.E F.u ξ.1)) :=
  rfl

open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL in
example {ι : Type} [Fintype ι] [DecidableEq ι] (F : LocalSectionMap ι) (k : ℕ) (δb δm : ℝ)
    (R : WeightedBanachRealization F.X k δb δm) (Fw : R.Xs × F.P → R.Xt)
    (L : LinearizationTerms F k δb δm R) (h : HasLinearizationFormula F k δb δm R Fw L) :
    DifferentiableAt ℝ Fw 0 ∧ ∀ ξ, fderiv ℝ Fw 0 ξ =
      L.connection ξ + L.torsion ξ + L.hamiltonian ξ + L.intersection ξ + L.covariant ξ +
        L.perturbation ξ :=
  ⟨h.1, h.2⟩

open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL in
example {ι : Type} [Fintype ι] [DecidableEq ι] (F : LocalSectionMap ι) {X' : WeightedCurveData ι}
    (s : WSrc X') {J : Type} (q : J → MarkedPoint X'.S) (T : J → Submodule ℝ (ι → ℝ))
    (h : satisfiesTangentConditions s q T) (j : J) : SatisfiesTangentCondition X'.S s.1 (q j) (T j) :=
  h j
