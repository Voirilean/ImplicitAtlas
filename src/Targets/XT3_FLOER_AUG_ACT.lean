import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Act.Main
import ImplicitAtlas.Specs.Full.FA.ResolutionPinning
import ImplicitAtlas.Specs.Full.FA.ResolutionChainData
import ImplicitAtlas.Specs.Full.FA.MappingCylinderTerm

noncomputable section
open CategoryTheory MonoidalCategory
open ImplicitAtlas.Full ImplicitAtlas.Full.FA

theorem verify_XT3_FLOER_AUG_ACT :
  ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
    {F : EquivariantFlowCategoryDiagram Z P H} (Atl : EquivariantCornerAtlas F)
    (B : ∀ t : FlowTriple P, Set (Atl.index t))
    (_ : ∀ (g : H) (t : FlowTriple P), Atl.barAct g t '' B t = B (F.gen.triple g t))
    (subB : CornerAtlas F.toFlowCategoryDiagram) [∀ t, Finite (subB.index t)]
    (e : ∀ t, subB.index t ≃ ↥(B t))
    (hc : ∀ (t : FlowTriple P) (s : F.X.Strata t)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s)),
      (subB.atlas t s).atlas.charts.space I ≃ₜ
        (Atl.atlas t s).atlas.charts.space (I.image (Resolution.incIdx e t s)))
    (_ : ∀ (t : FlowTriple P) (s : F.X.Strata t),
      IsRestriction (subB.atlas t s).atlas.toPre (Atl.atlas t s).atlas.toPre
        (Resolution.incIdx e t s) (fun x y => x = y) (hc t s))
    (_ : ∀ (t : FlowTriple P) (s : F.X.Strata t)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s))
      (y : (subB.atlas t s).atlas.charts.space I),
      ((subB.atlas t s).chartLevel I y).1 =
        ((Atl.atlas t s).chartLevel _ (hc t s I y)).1)
    {R : Type} [CommRing R] (data : AugmentedFlow.AugmentationData subB R)
    (_ : ∀ (t : FlowTriple P) (s s' : F.X.Strata t) (h : s ≤ s')
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s'))
      (y : (subB.atlas t s').atlas.charts.space I)
      (hy : (subB.atlas t s').chartLevel I y ≤ ⟨s, h⟩)
      (hy' : (Atl.atlas t s').chartLevel _ (hc t s' I y) ≤ ⟨s, h⟩),
      HEq (hc t s _ (data.ident.restr t s s' h I ⟨y, hy⟩))
        (Atl.identification.restr t s s' h _ ⟨hc t s' I y, hy'⟩))
    (_ : ∀ {T U : FlowTriple P} (d : FaceDatum T U) (s : F.X.Strata U)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index U s))
      (y : (subB.atlas U s).atlas.charts.space I),
      HEq (hc T (faceStratum F.X d s) _ (data.ident.face d s I y))
        (Atl.identification.face d s _ (hc U s I y)))
    (_ : ∀ {T U V : FlowTriple P} (d : ProdDatum T U V) (sU : F.X.Strata U) (sV : F.X.Strata V)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index U sU))
      (J : Finset (cornerIndex F.toFlowCategoryDiagram subB.index V sV))
      (y : (subB.atlas U sU).atlas.charts.space I × (subB.atlas V sV).atlas.charts.space J),
      HEq (hc T (prodStratum F.X d sU sV) _ (data.ident.prod d sU sV I J y))
        (Atl.identification.prod d sU sV _ _ (hc U sU I y.1, hc V sV J y.2)))
    (_ : ∀ (g : H) (t : FlowTriple P) (a : subB.index t) (a' : subB.index (F.gen.triple g t)),
      (e _ a').val = Atl.barAct g t (e t a).val →
      data.baseLabel _ a' = data.baseLabel t a ∧ HEq (data.seed _ a').val (data.seed t a).val)
    (coh : ∀ t, AugmentedFlow.Coherent data t) (oc : ∀ t, AugmentedFlow.ObsCoherent data t)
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
    (sS : FModule.Hom relF obsF),
    ResolutionPinning.VirtualPinned data coh oc pc relF relIso bdF bdIso faces prods →
    ResolutionPinning.ObstructionPinned data coh oc pc obsF obsIso faces prods →
    (∀ t, sS.app t ≫ (obsIso t).hom =
      (relIso t).hom ≫ AugmentedFlow.sStar (pc t) (coh t) (oc t)) →
    ∃ (relA : ∀ (g : H) (t : FlowTriple P), relF.obj t ⟶ relF.obj (F.gen.triple g t))
      (obsA : ∀ (g : H) (t : FlowTriple P), obsF.obj t ⟶ obsF.obj (F.gen.triple g t)),
      (∀ g t, ResolutionPinning.IsPinnedAct Atl (Resolution.incIdx e) hc data coh g t
        (relIso t) (relIso (F.gen.triple g t)) (relA g t)) ∧
      (∀ g t, ∃ φ : ResolutionPinning.ChartActFamily data g t,
        ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data g t φ ∧
        ∃ nat : ResolutionPinning.ObsActNatural data φ,
          obsA g t ≫ (obsIso (F.gen.triple g t)).hom =
            (obsIso t).hom ≫ ResolutionPinning.obsActOf Atl data oc φ nat) ∧
      (∀ t, HEq (relA 1 t) (𝟙 (relF.obj t))) ∧
      (∀ g h t, HEq (relA (g * h) t) (relA h t ≫ relA g (F.gen.triple h t))) ∧
      (∀ (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
        (d' : FaceDatum (F.gen.triple g T) (F.gen.triple g U)), d'.k.val = d.k.val →
        relF.toFModuleData.faceMap d ≫ relA g T = relA g U ≫ relF.toFModuleData.faceMap d') ∧
      (∀ (g : H) (T U V : FlowTriple P) (d : ProdDatum T U V)
        (d' : ProdDatum (F.gen.triple g T) (F.gen.triple g U) (F.gen.triple g V)),
        d'.k.val = d.k.val → HEq d'.q (F.gen.act _ g d.q) →
        relF.toFModuleData.prodMap d ≫ relA g T =
          (relA g U ⊗ relA g V) ≫ relF.toFModuleData.prodMap d') ∧
      (∀ t, HEq (obsA 1 t) (𝟙 (obsF.obj t))) ∧
      (∀ g h t, HEq (obsA (g * h) t) (obsA h t ≫ obsA g (F.gen.triple h t))) ∧
      (∀ (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
        (d' : FaceDatum (F.gen.triple g T) (F.gen.triple g U)), d'.k.val = d.k.val →
        obsF.toFModuleData.faceMap d ≫ obsA g T = obsA g U ≫ obsF.toFModuleData.faceMap d') ∧
      (∀ (g : H) (T U V : FlowTriple P) (d : ProdDatum T U V)
        (d' : ProdDatum (F.gen.triple g T) (F.gen.triple g U) (F.gen.triple g V)),
        d'.k.val = d.k.val → HEq d'.q (F.gen.act _ g d.q) →
        obsF.toFModuleData.prodMap d ≫ obsA g T =
          (obsA g U ⊗ obsA g V) ≫ obsF.toFModuleData.prodMap d') ∧
      (∀ g t, sS.app t ≫ obsA g t = relA g t ≫ sS.app (F.gen.triple g t)) :=
  @ImplicitAtlas.Full.FA.AugmentedCoherence.act

end
