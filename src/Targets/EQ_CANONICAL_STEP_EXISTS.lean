import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepExistence.Main
import ImplicitAtlas.Specs.Full.EQ.LocalizationStatement

noncomputable section
open CategoryTheory Set
open scoped TensorProduct Classical

namespace Verify_EQ_CANONICAL_STEP_EXISTS

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
attribute [local instance] ImplicitAtlas.Full.FA.IndexLabel.group
  ImplicitAtlas.Full.FA.IndexLabel.finiteGroup ImplicitAtlas.Full.FA.IndexLabel.normed
  ImplicitAtlas.Full.FA.IndexLabel.normedSpace

/-- The step is compatible with the group actions on source and target: the seeds are cycles,
the actions preserve the subspaces, and every element of the target group is covered by an element
of the source group together with seed-preserving linear maps of the new obstruction spaces. -/
def StepSymm {R : Type} [CommRing R] {I I' : Type} {Y : MFSet I} {Y' : MFSet I'} {A A' X V : Type}
    [TopologicalSpace X] [TopologicalSpace V] {T : Set X} {U : Set V}
    {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
    (L : GA.Labels.{0,0} ι) (L' : GA.Labels.{0,0} κ) {New : Type} [Fintype New]
    (σ : GA.Gamma L Finset.univ → C(X, X)) (σ' : GA.Gamma L' Finset.univ → C(V, V))
    (step : StepData R Y Y' A A' X V T U (CellSteps.obsSpace L) (CellSteps.obsSpace L') New) :
    Prop :=
  (∀ g, MapsTo (σ g) T T) ∧ (∀ g', MapsTo (σ' g') U U) ∧
  (∀ c, TensorProduct.map
      (((HA.singularPair R ({0}ᶜ : Set (step.seed c).obs.V)).d (step.seed c).obs.dim
        ((step.seed c).obs.dim - 1)).hom) LinearMap.id (step.seed c).val = 0) ∧
  ∀ g' : GA.Gamma L' Finset.univ, ∃ (g : GA.Gamma L Finset.univ)
      (ρ : ∀ c, (step.seed c).obs.V ≃L[ℝ] (step.seed c).obs.V),
    (∀ c, topCast R _ _ (ρ c) (step.seed c).val = (step.seed c).val) ∧
    (∀ (x : X) (v : ∀ c, (step.seed c).obs.V),
      step.g (σ g x, fun c => ρ c (v c)) = σ' g' (step.g (x, v))) ∧
    (∀ (u : GA.E L Finset.univ) (v : ∀ c, (step.seed c).obs.V),
      step.obsEquiv (GA.rhoMap L Finset.univ g u, fun c => ρ c (v c)) =
        GA.rhoMap L' Finset.univ g' (step.obsEquiv (u, v)))

/-- The product analogue of `StepSymm`. -/
def StepSymmProd {R : Type} [CommRing R] {I I' : Type} {Y : MFSet I} {Y' : MFSet I'}
    {A A' X1 X2 V : Type} [TopologicalSpace X1] [TopologicalSpace X2] [TopologicalSpace V]
    {T1 : Set X1} {T2 : Set X2} {U : Set V}
    {ι1 ι2 κ : Type} [DecidableEq ι1] [Fintype ι1] [DecidableEq ι2] [Fintype ι2]
    [DecidableEq κ] [Fintype κ]
    (L1 : GA.Labels.{0,0} ι1) (L2 : GA.Labels.{0,0} ι2) (L' : GA.Labels.{0,0} κ)
    {New : Type} [Fintype New]
    (σ1 : GA.Gamma L1 Finset.univ → C(X1, X1)) (σ2 : GA.Gamma L2 Finset.univ → C(X2, X2))
    (σ' : GA.Gamma L' Finset.univ → C(V, V))
    (step : StepData R Y Y' A A' (X1 × X2) V (prodSub T1 T2) U
      ((CellSteps.obsSpace L1).prod (CellSteps.obsSpace L2)) (CellSteps.obsSpace L') New) : Prop :=
  (∀ g, MapsTo (σ1 g) T1 T1) ∧ (∀ g, MapsTo (σ2 g) T2 T2) ∧ (∀ g', MapsTo (σ' g') U U) ∧
  (∀ c, TensorProduct.map
      (((HA.singularPair R ({0}ᶜ : Set (step.seed c).obs.V)).d (step.seed c).obs.dim
        ((step.seed c).obs.dim - 1)).hom) LinearMap.id (step.seed c).val = 0) ∧
  ∀ g' : GA.Gamma L' Finset.univ, ∃ (g1 : GA.Gamma L1 Finset.univ) (g2 : GA.Gamma L2 Finset.univ)
      (ρ : ∀ c, (step.seed c).obs.V ≃L[ℝ] (step.seed c).obs.V),
    (∀ c, topCast R _ _ (ρ c) (step.seed c).val = (step.seed c).val) ∧
    (∀ (x : X1 × X2) (v : ∀ c, (step.seed c).obs.V),
      step.g ((σ1 g1 x.1, σ2 g2 x.2), fun c => ρ c (v c)) = σ' g' (step.g (x, v))) ∧
    (∀ (u : GA.E L1 Finset.univ × GA.E L2 Finset.univ) (v : ∀ c, (step.seed c).obs.V),
      step.obsEquiv ((GA.rhoMap L1 Finset.univ g1 u.1, GA.rhoMap L2 Finset.univ g2 u.2),
        fun c => ρ c (v c)) = GA.rhoMap L' Finset.univ g' (step.obsEquiv (u, v)))

def Stmt_FIXED : Prop :=
  ∀ (R : Type) [CommRing R] {I I' : Type} {Y : MFSet I} {Y' : MFSet I'} {A A' : Type}
    {X V : Type} [TopologicalSpace X] [TopologicalSpace V] {T : Set X} {U : Set V}
    {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
    (L : GA.Labels.{0,0} ι) (L' : GA.Labels.{0,0} κ) {New : Type} [Fintype New]
    (step : StepData R Y Y' A A' X V T U (CellSteps.obsSpace L) (CellSteps.obsSpace L') New)
    (M : MFPairModel Y A T R) (N : MFPairModel Y' A' U R)
    (act : GA.Gamma L Finset.univ → (M.C ⟶ M.C)) (act' : GA.Gamma L' Finset.univ → (N.C ⟶ N.C))
    (σ : GA.Gamma L Finset.univ → C(X, X)) (σ' : GA.Gamma L' Finset.univ → C(V, V)),
    StepSymm L L' σ σ' step →
    (∀ g, M.Induced M (σ g) (act g)) → (∀ g, N.Induced N (σ' g) (act' g)) →
    ∀ (δ col col' : ℤ), col' = col + δ + (step.degree : ℤ) →
      Nonempty (FixedStepFormula δ L L' step M N act act' col col')

def Stmt_PROD : Prop :=
  ∀ (R : Type) [CommRing R] {I1 I2 I3 : Type} {Y1 : MFSet I1} {Y2 : MFSet I2} {Y3 : MFSet I3}
    {A1 A2 A3 X1 X2 X3 : Type} [TopologicalSpace X1] [TopologicalSpace X2] [TopologicalSpace X3]
    {T1 : Set X1} {T2 : Set X2} {T3 : Set X3}
    {ι1 ι2 ι3 : Type} [DecidableEq ι1] [Fintype ι1] [DecidableEq ι2] [Fintype ι2]
    [DecidableEq ι3] [Fintype ι3]
    (μ : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Y3.toFaceIndex) (hμ : μ.Valid)
    (L1 : GA.Labels.{0,0} ι1) (L2 : GA.Labels.{0,0} ι2) (L3 : GA.Labels.{0,0} ι3)
    {New : Type} [Fintype New]
    (step : StepData R Y3 Y3 (A1 ⊕ₗ A2) A3 (X1 × X2) X3 (prodSub T1 T2) T3
      ((CellSteps.obsSpace L1).prod (CellSteps.obsSpace L2)) (CellSteps.obsSpace L3) New)
    (M1 : MFPairModel Y1 A1 T1 R) (M2 : MFPairModel Y2 A2 T2 R) (N : MFPairModel Y3 A3 T3 R)
    (act1 : GA.Gamma L1 Finset.univ → (M1.C ⟶ M1.C))
    (act2 : GA.Gamma L2 Finset.univ → (M2.C ⟶ M2.C))
    (act3 : GA.Gamma L3 Finset.univ → (N.C ⟶ N.C))
    (σ1 : GA.Gamma L1 Finset.univ → C(X1, X1)) (σ2 : GA.Gamma L2 Finset.univ → C(X2, X2))
    (σ3 : GA.Gamma L3 Finset.univ → C(X3, X3)),
    StepSymmProd L1 L2 L3 σ1 σ2 σ3 step →
    (∀ g, M1.Induced M1 (σ1 g) (act1 g)) → (∀ g, M2.Induced M2 (σ2 g) (act2 g)) →
    (∀ g, N.Induced N (σ3 g) (act3 g)) →
    ∀ (col1 col2 col3 : ℤ) (ε : ℕ → R), col3 = col1 + col2 + (step.degree : ℤ) →
      (∀ n, ε (n + 1) = HA.shiftSign R col1 * ε n) →
      Nonempty (ProdStepFormula μ hμ L1 L2 L3 step M1 M2 N act1 act2 act3 col1 col2 col3 ε)

theorem verify_fixed : Stmt_FIXED := @ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepExistence.fixed
theorem verify_prod : Stmt_PROD := @ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepExistence.prod

end Verify_EQ_CANONICAL_STEP_EXISTS

end
