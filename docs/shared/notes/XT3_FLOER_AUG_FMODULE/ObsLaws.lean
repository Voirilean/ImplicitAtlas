import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.ObsAt
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.ObsMixed
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.CompareAssoc

noncomputable section

open CategoryTheory MonoidalCategory
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FM
open AugmentedFlow ResolutionPinning

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  {data : AugmentationData A R}
open ResolutionPullback.Atlas FaceObs ActObs ProdNatural VA
open scoped Classical
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 500000


open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator

variable (coh : ∀ t, Coherent data t) (oc : ∀ t, ObsCoherent data t)
    (pc : ∀ t, PushCoherent data t)
    (faces : ∀ {T X : FlowTriple P} (d : FaceDatum T X), FaceData data coh oc pc d)
    (prods : ∀ {T U V : FlowTriple P} (d : ProdDatum T U V), ProdData data coh oc pc d)


variable {T T₁ T₂ A₁ B C : FlowTriple P} (d₁ : ProdDatum T₁ A₁ B)
  (d₂ : ProdDatum T T₁ C) (d₃ : ProdDatum T₂ B C) (d₄ : ProdDatum T A₁ T₂)

theorem tripleProd :
    HA.tensorMap (obsProd (prods d₁).obs (oc A₁) (oc B) (oc T₁) (prods d₁).ezObs) (𝟙 _) ≫
        obsProd (prods d₂).obs (oc T₁) (oc C) (oc T) (prods d₂).ezObs =
      (assocIso (obs oc A₁) (obs oc B) (obs oc C)).hom ≫
        HA.tensorMap (𝟙 _) (obsProd (prods d₃).obs (oc B) (oc C) (oc T₂) (prods d₃).ezObs) ≫
        obsProd (prods d₄).obs (oc A₁) (oc T₂) (oc T) (prods d₄).ezObs := by
  refine ezTriple (obsDiag (oc A₁)) (obsDiag (oc B)) (obsDiag (oc C)) (obsDiag (oc T₁))
    (obsDiag (oc T₂)) (obsDiag (oc T))
    (fun q => prodStratum D.X d₁ q.1 q.2) (prodStratum_strictMono d₁)
    (fun q => prodStratum D.X d₂ q.1 q.2) (prodStratum_strictMono d₂)
    (fun q => prodStratum D.X d₃ q.1 q.2) (prodStratum_strictMono d₃)
    (fun q => prodStratum D.X d₄ q.1 q.2) (prodStratum_strictMono d₄)
    (obsProdHom (prods d₁).obs (oc A₁) (oc B) (oc T₁))
    (obsProdHom (prods d₂).obs (oc T₁) (oc C) (oc T))
    (obsProdHom (prods d₃).obs (oc B) (oc C) (oc T₂))
    (obsProdHom (prods d₄).obs (oc A₁) (oc T₂) (oc T))
    (prods d₁).ezObs (prods d₂).ezObs (prods d₃).ezObs (prods d₄).ezObs
    (prodStratum_assoc D.X d₁ d₂ d₃ d₄) ?_
  intro x s y t z u h₁ h₂ h₃
  dsimp only [obsProdHom, tensorDiagramHom, obsDiag]
  exact tripleApp d₁ d₂ d₃ d₄ s t u _ _ _ _

theorem obstruction : obstructionComparisons coh oc pc faces prods := by
  refine ⟨?_,?_,?_,?_⟩
  · intro T T₁ T₂ A₁ B C a b c d
    simp only [op, Category.comp_id]
    exact compareAssociative _ _ _ _ (tripleProd coh oc pc prods a b c d)
  · intro T X Y V a b c d h₁ h₂ h₃
    simp only [ofc, Category.id_comp]
    exact obsFaceFace a b c d h₁ h₂ h₃ oc _ _ _ _
  · intro T X Y Z T' d e d' e' h₁ h₂
    simp only [op, ofc, Category.id_comp, Category.comp_id]
    rw [← tensorHom_id, ← Category.assoc, compareTensor_natural, Category.assoc,
      leftSquare d e d' e' h₁ h₂ oc (prods d).obs (prods d').obs (faces e).obsFace
        (faces e').obsFace (prods d).ezObs (prods d').ezObs, Category.assoc]
  · intro T X Y Z T' d e d' e' h₁ h₂
    simp only [op, ofc, Category.id_comp, Category.comp_id]
    rw [← id_tensorHom, ← Category.assoc, compareTensor_natural, Category.assoc,
      rightSquare d e d' e' h₁ h₂ oc (prods d).obs (prods d').obs (faces e).obsFace
        (faces e').obsFace (prods d).ezObs (prods d').ezObs, Category.assoc]

end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
