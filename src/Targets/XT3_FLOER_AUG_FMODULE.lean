import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.Main

noncomputable section
open CategoryTheory MonoidalCategory
open ImplicitAtlas.Full.FA

theorem verify_XT3_FLOER_AUG_FMODULE :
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
        (∀ t, Finite (FModule.Strata obsF t)) :=
  @ImplicitAtlas.Full.FA.AugmentedCoherence.exists_fmodules

end
