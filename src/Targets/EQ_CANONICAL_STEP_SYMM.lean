import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepSymmetry.Main
import ImplicitAtlas.Specs.Full.EQ.LocalizationStatement

noncomputable section
open CategoryTheory Set
open scoped TensorProduct Classical

namespace Verify_EQ_CANONICAL_STEP_SYMM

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

section Flow
variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {D : FA.FlowCategoryDiagram Z P}
  {Ab : FA.CornerAtlas D} [∀ t, Finite (Ab.index t)] {R : Type} [CommRing R]
  (geom : AugmentationData Ab R)

def Stmt_TRANS : Prop :=
  ∀ (t : FA.FlowTriple P) (s u s' u' : D.X.Strata t) (h : s ≤ u) (i : s' ≤ u') (l : s ≤ s')
    (r : u' ≤ u) (I : Type) (Y : MFSet I) (U V : Finset (FA.cornerIndex D Ab.index t u))
    (hUV : U ⊆ V) (j : FA.cornerIndex D Ab.index t u → FA.cornerIndex D Ab.index t u')
    (hj : Function.Injective j) (hjr : ∀ a, j a = FA.restrIdx Ab.index r a),
    StepSymm (closedA geom t h).lab (closedA geom t i).lab
      (fun g => ⟨deformAct (closedA geom t h) U V g, continuous_deformAct _ U V g⟩)
      (fun g => ⟨deformAct (closedA geom t i) (U.map ⟨j, hj⟩) (V.map ⟨j, hj⟩) g,
        continuous_deformAct _ _ _ g⟩)
      (CellSteps.transStep geom h i l r Y U V hUV j hj hjr)

theorem verify_trans : Stmt_TRANS geom := ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepSymmetry.trans geom

def Stmt_TOP : Prop :=
  ∀ (t : FA.FlowTriple P) (s u s' u' : D.X.Strata t) (h : s ≤ u) (i : s' ≤ u') (lt : s < s')
    (r : u' ≤ u) (I : Type) (Y : MFSet I) (U V : Finset (FA.cornerIndex D Ab.index t u))
    (hUV : U ⊆ V) (j : FA.cornerIndex D Ab.index t u → FA.cornerIndex D Ab.index t u')
    (hj : Function.Injective j) (hjr : ∀ a, j a = FA.restrIdx Ab.index r a),
    StepSymm (closedA geom t h).lab (closedA geom t i).lab
      (fun g => ⟨deformAct (closedA geom t h) U V g, continuous_deformAct _ U V g⟩)
      (fun g => boundaryAct (closedA geom t i) (U.map ⟨j, hj⟩) (V.map ⟨j, hj⟩) g)
      (CellSteps.topStep geom h i lt r Y U V hUV j hj hjr)

theorem verify_top : Stmt_TOP geom := ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepSymmetry.top geom

def Stmt_TRANSOBS : Prop :=
  ∀ (t : FA.FlowTriple P) (s u s' u' : D.X.Strata t) (h : s ≤ u) (i : s' ≤ u') (l : s ≤ s')
    (r : u' ≤ u) (I : Type) (Y : MFSet I),
    StepSymm (Ab.atlas t u).atlas.lab (Ab.atlas t u').atlas.lab
      (fun g => GA.rhoMap (Ab.atlas t u).atlas.lab Finset.univ g)
      (fun g => GA.rhoMap (Ab.atlas t u').atlas.lab Finset.univ g)
      (CellSteps.transObsStep geom h i l r Y)

theorem verify_transObs : Stmt_TRANSOBS geom := ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepSymmetry.transObs geom

def Stmt_FACE : Prop :=
  ∀ (T X : FA.FlowTriple P) (d : FA.FaceDatum T X) (s u : D.X.Strata X) (h : s ≤ u)
    (I I' : Type) (Y : MFSet I) (Y' : MFSet I') (φY : Y.toFaceIndex.Hom Y'.toFaceIndex)
    (hφY : φY.Valid) (U V : Finset (FA.cornerIndex D Ab.index X u)) (hUV : U ⊆ V)
    (j : FA.cornerIndex D Ab.index X u →
      FA.cornerIndex D Ab.index T (FA.faceStratum D.X d u))
    (hj : Function.Injective j) (hjf : ∀ a, j a = FA.faceIdx Ab.index d u a),
    StepSymm (closedA geom X h).lab (closedA geom T (FA.faceStratum_mono D.X d h)).lab
      (fun g => ⟨deformAct (closedA geom X h) U V g, continuous_deformAct _ U V g⟩)
      (fun g => ⟨deformAct (closedA geom T (FA.faceStratum_mono D.X d h)) (U.map ⟨j, hj⟩)
        (V.map ⟨j, hj⟩) g, continuous_deformAct _ _ _ g⟩)
      (CellSteps.faceStep geom d h Y Y' φY hφY U V hUV j hj hjf)

theorem verify_face : Stmt_FACE geom := ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepSymmetry.face geom

def Stmt_FACEOBS : Prop :=
  ∀ (T X : FA.FlowTriple P) (d : FA.FaceDatum T X) (u : D.X.Strata X)
    (I I' : Type) (Y : MFSet I) (Y' : MFSet I') (φY : Y.toFaceIndex.Hom Y'.toFaceIndex)
    (hφY : φY.Valid),
    StepSymm (Ab.atlas X u).atlas.lab (Ab.atlas T (FA.faceStratum D.X d u)).atlas.lab
      (fun g => GA.rhoMap (Ab.atlas X u).atlas.lab Finset.univ g)
      (fun g => GA.rhoMap (Ab.atlas T (FA.faceStratum D.X d u)).atlas.lab Finset.univ g)
      (CellSteps.faceObsStep geom d u Y Y' φY hφY)

theorem verify_faceObs : Stmt_FACEOBS geom := ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepSymmetry.faceObs geom

end Flow

section Product
variable {N : ℕ} {P : FA.Generators.{0,0} (FA.SemiBase.stdSimplex N)}
  {D : FA.FlowCategoryDiagram (FA.SemiBase.stdSimplex N) P}
  {Ab : FA.CornerAtlas D} [∀ t, Finite (Ab.index t)] {R : Type} [CommRing R]
  {geom : AugmentationData Ab R} {T X Y : FA.FlowTriple P} {d : FA.ProdDatum T X Y}
  (pin : ProductInput geom d)

def Stmt_PRODSTEP : Prop :=
  ∀ (sX uX : D.X.Strata X) (sY uY : D.X.Strata Y) (hX : sX ≤ uX) (hY : sY ≤ uY)
    (I : Type) (M : MFSet I) (U₁ V₁ : Finset (FA.cornerIndex D Ab.index X uX))
    (U₂ V₂ : Finset (FA.cornerIndex D Ab.index Y uY)) (h₁ : U₁ ⊆ V₁) (h₂ : U₂ ⊆ V₂)
    (j : FA.cornerIndex D Ab.index X uX ⊕ FA.cornerIndex D Ab.index Y uY →
      FA.cornerIndex D Ab.index T (FA.prodStratum D.X d uX uY))
    (hj : Function.Injective j) (hjp : ∀ a, j a = FA.prodIdx Ab.index d uX uY a),
    StepSymmProd (closedA geom X hX).lab (closedA geom Y hY).lab
      (closedA geom T (FA.prodStratum_mono D.X d hX hY)).lab
      (fun g => ⟨deformAct (closedA geom X hX) U₁ V₁ g, continuous_deformAct _ U₁ V₁ g⟩)
      (fun g => ⟨deformAct (closedA geom Y hY) U₂ V₂ g, continuous_deformAct _ U₂ V₂ g⟩)
      (fun g => ⟨deformAct (closedA geom T (FA.prodStratum_mono D.X d hX hY))
        ((productIndex U₁ U₂).map ⟨j, hj⟩) ((productIndex V₁ V₂).map ⟨j, hj⟩) g,
        continuous_deformAct _ _ _ g⟩)
      (CellSteps.prodStep pin hX hY M U₁ V₁ U₂ V₂ h₁ h₂ j hj hjp)

theorem verify_prodStep : Stmt_PRODSTEP pin := ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepSymmetry.prodStep pin

def Stmt_PRODOBS : Prop :=
  ∀ (uX : D.X.Strata X) (uY : D.X.Strata Y) (I : Type) (M : MFSet I),
    StepSymmProd (Ab.atlas X uX).atlas.lab (Ab.atlas Y uY).atlas.lab
      (Ab.atlas T (FA.prodStratum D.X d uX uY)).atlas.lab
      (fun g => GA.rhoMap (Ab.atlas X uX).atlas.lab Finset.univ g)
      (fun g => GA.rhoMap (Ab.atlas Y uY).atlas.lab Finset.univ g)
      (fun g => GA.rhoMap (Ab.atlas T (FA.prodStratum D.X d uX uY)).atlas.lab Finset.univ g)
      (CellSteps.prodObsStep pin uX uY M)

theorem verify_prodObs : Stmt_PRODOBS pin := ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepSymmetry.prodObs pin

end Product


end Verify_EQ_CANONICAL_STEP_SYMM

end
