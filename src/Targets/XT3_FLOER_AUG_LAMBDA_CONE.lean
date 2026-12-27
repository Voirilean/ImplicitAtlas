import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugCone.Main
import ImplicitAtlas.Specs.Full.FA.ResolutionPinning
import ImplicitAtlas.Specs.Full.FA.ResolutionChainData
import ImplicitAtlas.Specs.Full.FA.MappingCylinderTerm
import ImplicitAtlas.Impl.Full.FA.SystemLift.Main

noncomputable section
open CategoryTheory MonoidalCategory
open ImplicitAtlas.Full ImplicitAtlas.Full.FA

theorem verify_XT3_FLOER_AUG_LAMBDA_CONE :
  ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
    {F : EquivariantFlowCategoryDiagram Z P H} (Atl : EquivariantCornerAtlas F)
    (B : ∀ t : FlowTriple P, Set (Atl.index t))
    (_ : ∀ (g : H) (t : FlowTriple P), Atl.barAct g t '' B t = B (F.gen.triple g t))
    (ω : CornerAtlas.EquivariantCoherentOrientation F Atl)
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
    (relF : FModule (SuperComplex R) P)
    (relIso : ∀ t, relF.obj t ≅ AugmentedFlow.shiftCx (-t.vdim) (AugmentedFlow.augRel (coh t)))
    (bdF : FModule (SuperComplex R) P)
    (bdIso : ∀ t, bdF.obj t ≅ AugmentedFlow.shiftCx (-t.vdim) (AugmentedFlow.augBd (coh t)))
    (bdArrow : bdF ⟶ relF),
    (∀ t, (bdIso t).inv ≫ bdArrow.app t ≫ (relIso t).hom =
      AugmentedFlow.shiftMap (AugmentedFlow.augArrow (coh t)) (-t.vdim)) →
    ∀ (t : FlowTriple P) (h : F.X.Supp t),
      ∃ val : (CochainComplex.mappingCone (bdArrow.app t)).homology (FreeResolution.cochainDegree t) →ₗ[R]
        ↥(GA.coeffSections (ω.O t (FModule.Strata.top F.X t h)) R),
        Function.Bijective val ∧
        ResolutionPinning.ConePinned data
            (FModule.Strata.top F.X t h)
            (Atl.atlas t (FModule.Strata.top F.X t h)).atlas
            (ω.O t (FModule.Strata.top F.X t h))
            (ω.isOrientation t (FModule.Strata.top F.X t h))
            (Resolution.incIdx e t (FModule.Strata.top F.X t h))
            (fun I => ⟨fun y => hc t (FModule.Strata.top F.X t h) I y.val,
              (hc t (FModule.Strata.top F.X t h) I).continuous.comp continuous_subtype_val⟩)
            (bdArrow.app t) (FreeResolution.cochainDegree t)
            (ResolutionPinning.augBdEmbed (coh t) (FModule.Strata.top F.X t h)
              ((FModule.Strata.codim_eq_zero_iff _ t h _).mpr rfl) (bdIso t)
              (FreeResolution.cochainDegree t) rfl)
            (ResolutionPinning.augRelEmbed (coh t) (FModule.Strata.top F.X t h)
              ((FModule.Strata.codim_eq_zero_iff _ t h _).mpr rfl) (relIso t)
              (FreeResolution.cochainDegree t) rfl)
            val ∧
        ∀ val' : (CochainComplex.mappingCone (bdArrow.app t)).homology (FreeResolution.cochainDegree t) →ₗ[R]
        ↥(GA.coeffSections (ω.O t (FModule.Strata.top F.X t h)) R),
          ResolutionPinning.ConePinned data
              (FModule.Strata.top F.X t h)
              (Atl.atlas t (FModule.Strata.top F.X t h)).atlas
              (ω.O t (FModule.Strata.top F.X t h))
              (ω.isOrientation t (FModule.Strata.top F.X t h))
              (Resolution.incIdx e t (FModule.Strata.top F.X t h))
              (fun I => ⟨fun y => hc t (FModule.Strata.top F.X t h) I y.val,
                (hc t (FModule.Strata.top F.X t h) I).continuous.comp continuous_subtype_val⟩)
              (bdArrow.app t) (FreeResolution.cochainDegree t)
              (ResolutionPinning.augBdEmbed (coh t) (FModule.Strata.top F.X t h)
                ((FModule.Strata.codim_eq_zero_iff _ t h _).mpr rfl) (bdIso t)
                (FreeResolution.cochainDegree t) rfl)
              (ResolutionPinning.augRelEmbed (coh t) (FModule.Strata.top F.X t h)
                ((FModule.Strata.codim_eq_zero_iff _ t h _).mpr rfl) (relIso t)
                (FreeResolution.cochainDegree t) rfl)
              val' →
          val' = val :=
  @ImplicitAtlas.Full.FA.AugmentedCoherence.augConePinned

end
