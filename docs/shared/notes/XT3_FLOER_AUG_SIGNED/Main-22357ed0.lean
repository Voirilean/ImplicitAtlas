import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugCone.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugBoundarySigned.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugLambdaInduct.Main

/-!
# The signed augmented chain system (Pardon, Definition 7.5.3(iv))

The same pinned evaluation is used for the extension over a triple and for
transport along the group action. The sign belongs to the represented class,
not to the evaluation map.
-/

noncomputable section
open CategoryTheory MonoidalCategory
open ImplicitAtlas.Full ImplicitAtlas.Full.FA

namespace ImplicitAtlas.Full.FA.AugmentedCoherence

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 1000000 in
/-- Construct the invariant system with cone representative `(-μ, λ)` and
class `(-1)^vdim • oneSection` under the pinned comparison. -/
theorem chainSystemSigned :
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
    (faces : ∀ {T X : FlowTriple P} (d : FaceDatum T X),
      ResolutionPinning.FaceData data coh oc pc d)
    (prods : ∀ {T U V : FlowTriple P} (d : ProdDatum T U V),
      ResolutionPinning.ProdData data coh oc pc d)
    (relF : FModule (SuperComplex R) P)
    (relIso : ∀ t, relF.obj t ≅ AugmentedFlow.shiftCx (-t.vdim) (AugmentedFlow.augRel (coh t)))
    (bdF : FModule (SuperComplex R) P)
    (bdIso : ∀ t, bdF.obj t ≅ AugmentedFlow.shiftCx (-t.vdim) (AugmentedFlow.augBd (coh t)))
    (bdArrow : bdF ⟶ relF)
    (relA : ∀ (g : H) (t : FlowTriple P), relF.obj t ⟶ relF.obj (F.gen.triple g t)),
    ResolutionPinning.VirtualPinned data coh oc pc relF relIso bdF bdIso faces prods →
    (∀ t, (bdIso t).inv ≫ bdArrow.app t ≫ (relIso t).hom =
      AugmentedFlow.shiftMap (AugmentedFlow.augArrow (coh t)) (-t.vdim)) →
    (∀ t, relF.Supp t → F.X.Supp t) →
    (∀ g t, ResolutionPinning.IsPinnedAct Atl (Resolution.incIdx e) hc data coh g t
      (relIso t) (relIso (F.gen.triple g t)) (relA g t)) →
    (∀ t, HEq (relA 1 t) (𝟙 (relF.obj t))) →
    (∀ g h t, HEq (relA (g * h) t) (relA h t ≫ relA g (F.gen.triple h t))) →
    (∀ (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
      (d' : FaceDatum (F.gen.triple g T) (F.gen.triple g U)), d'.k.val = d.k.val →
      relF.toFModuleData.faceMap d ≫ relA g T = relA g U ≫ relF.toFModuleData.faceMap d') →
    (∀ (g : H) (T U V : FlowTriple P) (d : ProdDatum T U V)
      (d' : ProdDatum (F.gen.triple g T) (F.gen.triple g U) (F.gen.triple g V)),
      d'.k.val = d.k.val → HEq d'.q (F.gen.act _ g d.q) →
      relF.toFModuleData.prodMap d ≫ relA g T =
        (relA g U ⊗ relA g V) ≫ relF.toFModuleData.prodMap d') →
    ∃ (c : Resolution.ChainSystemData relF FreeResolution.cochainDegree)
      (mu : ∀ t, (bdF.obj t).X (FreeResolution.cochainDegree t + 1))
      (coneIso : ∀ (t : FlowTriple P) (h : F.X.Supp t),
        (CochainComplex.mappingCone (bdArrow.app t)).homology (FreeResolution.cochainDegree t) ≅
          ModuleCat.of R ↥(GA.coeffSections (ω.O t (FModule.Strata.top F.X t h)) R)),
      (∀ g t, HEq (((relA g t).f (FreeResolution.cochainDegree t)).hom (c.chain t))
        (c.chain (F.gen.triple g t))) ∧
      (∀ t, ((bdF.obj t).d (FreeResolution.cochainDegree t + 1)
        (FreeResolution.cochainDegree t + 1 + 1)).hom (mu t) = 0) ∧
      (∀ t, ((relF.obj t).d (FreeResolution.cochainDegree t)
          (FreeResolution.cochainDegree t + 1)).hom (c.chain t) =
        ((bdArrow.app t).f (FreeResolution.cochainDegree t + 1)).hom (mu t)) ∧
      (∀ (t : FlowTriple P) (h : F.X.Supp t),
        ∃ z : (CochainComplex.mappingCone (bdArrow.app t)).cycles (FreeResolution.cochainDegree t),
          ((CochainComplex.mappingCone (bdArrow.app t)).iCycles
              (FreeResolution.cochainDegree t)).hom z =
            ((CochainComplex.mappingCone.inl (bdArrow.app t)).v (FreeResolution.cochainDegree t + 1)
                (FreeResolution.cochainDegree t) (by omega)).hom (-(mu t)) +
              ((CochainComplex.mappingCone.inr (bdArrow.app t)).f
                (FreeResolution.cochainDegree t)).hom (c.chain t) ∧
          (coneIso t h).hom.hom (((CochainComplex.mappingCone (bdArrow.app t)).homologyπ
              (FreeResolution.cochainDegree t)).hom z) =
            (((t).vdim.negOnePow : ℤˣ) : ℤ) • GA.oneSection (ω.O t (FModule.Strata.top F.X t h)) R (ω.ω t h)
              (ω.ω_section t h)) ∧
      (∀ (t : FlowTriple P) (h : F.X.Supp t),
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
          (coneIso t h).hom.hom) ∧
      (∀ (t : FlowTriple P) (h : F.X.Supp t), (∀ x, ω.ω t h x = 0) → c.chain t = 0) := by
  intro Z P H _ F Atl B hB ω subB _ e hc hres hlevel R _ data hrestr hfaceI hprodI hbar
    coh oc pc faces prods relF relIso bdF bdIso bdArrow relA hvirt harrow hsupp hpinned
    hone hmul hfaceNat hprodNat
  choose val hval using
    (@augConePinned Z P H _ F Atl B hB ω subB _ e hc hres hlevel R _ data hrestr hfaceI
      hprodI hbar coh oc pc relF relIso bdF bdIso bdArrow harrow)
  refine @augLambdaInduct Z P H _ F Atl B hB ω subB _ e hc hres hlevel R _ data hrestr
    hfaceI hprodI hbar coh oc pc faces prods relF relIso bdF bdIso bdArrow relA hvirt
    harrow hsupp hpinned hone hmul hfaceNat hprodNat val hval ?_
  exact @augBoundaryExtendSigned Z P H _ F Atl B hB ω subB _ e hc hres hlevel R _ data
    hrestr hfaceI hprodI hbar coh oc pc faces prods relF relIso bdF bdIso bdArrow hvirt
    harrow hsupp val (fun t h => ⟨(hval t h).1, (hval t h).2.1⟩)

end ImplicitAtlas.Full.FA.AugmentedCoherence

end
