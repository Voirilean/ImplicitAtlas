import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.Layers
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.Assembly
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.Raw

/-! Augmented virtual and obstruction modules, Pardon §7.3, (7.3.3)–(7.3.10). -/
noncomputable section
open CategoryTheory MonoidalCategory
namespace ImplicitAtlas.Full.FA.AugmentedCoherence

/-- Assemble the actual augmented structure maps, including their boundary and push maps. -/
theorem exists_fmodules :
    ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
      {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
      (data : AugmentedFlow.AugmentationData A R),
      ∃ (coh : ∀ t, AugmentedFlow.Coherent data t) (oc : ∀ t, AugmentedFlow.ObsCoherent data t)
        (pc : ∀ t, AugmentedFlow.PushCoherent data t)
        (faces : ∀ {T X : FlowTriple P} (d : FaceDatum T X),
          ResolutionPinning.FaceData data coh oc pc d)
        (prods : ∀ {T U V : FlowTriple P} (d : ProdDatum T U V),
          ResolutionPinning.ProdData data coh oc pc d)
        (relF : FModule (SuperComplex R) P)
        (relIso : ∀ t, relF.obj t ≅ AugmentedFlow.shiftCx (-t.vdim) (AugmentedFlow.augRel (coh t)))
        (bdF : FModule (SuperComplex R) P)
        (bdIso : ∀ t, bdF.obj t ≅ AugmentedFlow.shiftCx (-t.vdim) (AugmentedFlow.augBd (coh t)))
        (obsF : FModule (SuperComplex R) P)
        (obsIso : ∀ t, obsF.obj t ≅ AugmentedFlow.augObs (oc t))
        (bdArrow : bdF ⟶ relF) (sS : FModule.Hom relF obsF),
        ResolutionPinning.VirtualPinned data coh oc pc relF relIso bdF bdIso faces prods ∧
        ResolutionPinning.ObstructionPinned data coh oc pc obsF obsIso faces prods ∧
        (∀ t, (bdIso t).inv ≫ bdArrow.app t ≫ (relIso t).hom =
          AugmentedFlow.shiftMap (AugmentedFlow.augArrow (coh t)) (-t.vdim)) ∧
        (∀ t, sS.app t ≫ (obsIso t).hom =
          (relIso t).hom ≫ AugmentedFlow.sStar (pc t) (coh t) (oc t)) ∧
        (∀ t, Cofibrant R (obsF.obj t)) ∧
        (∀ t, relF.Supp t → D.X.Supp t) ∧ (∀ t, obsF.Supp t → D.X.Supp t) ∧
        (∀ t, Finite (FModule.Strata obsF t)) := by
  intro Z P D A hA R hR data
  exact FM.assemble data
    (FM.layers _ _ _ _ _ (FM.raw data (fun d => (FM.products data d).input)))
    (FM.obstruction _ _ _ _ _)

end ImplicitAtlas.Full.FA.AugmentedCoherence
end
