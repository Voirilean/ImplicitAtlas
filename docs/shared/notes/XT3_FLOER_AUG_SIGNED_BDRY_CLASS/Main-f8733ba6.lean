import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugBoundaryClass.Assembly
import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.Main
import ImplicitAtlas.Impl.Full.FA.AugBoundaryFace.Main
import ImplicitAtlas.Impl.Full.FA.AugBoundaryProd.Main

/-! The signed boundary class comparison in the proof of Pardon, Proposition 7.5.5. -/

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence

open CategoryTheory
open scoped DirectSum Classical TensorProduct
open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem augBoundaryClass :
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
      (_ : ∀ {T U V : FlowTriple P} (d : ProdDatum T U V) (sU : F.X.Strata U)
        (sV : F.X.Strata V)
        (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index U sU))
        (J : Finset (cornerIndex F.toFlowCategoryDiagram subB.index V sV))
        (y : (subB.atlas U sU).atlas.charts.space I × (subB.atlas V sV).atlas.charts.space J),
        HEq (hc T (prodStratum F.X d sU sV) _ (data.ident.prod d sU sV I J y))
          (Atl.identification.prod d sU sV _ _ (hc U sU I y.1, hc V sV J y.2)))
      (_ : ∀ (g : H) (t : FlowTriple P) (a : subB.index t)
        (a' : subB.index (F.gen.triple g t)),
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
      (bdArrow : bdF ⟶ relF),
      ResolutionPinning.VirtualPinned data coh oc pc relF relIso bdF bdIso faces prods →
      (∀ t, (bdIso t).inv ≫ bdArrow.app t ≫ (relIso t).hom =
        AugmentedFlow.shiftMap (AugmentedFlow.augArrow (coh t)) (-t.vdim)) →
      (∀ t, relF.Supp t → F.X.Supp t) →
      ∀ (val : ∀ (t : FlowTriple P) (h : F.X.Supp t),
        (CochainComplex.mappingCone (bdArrow.app t)).homology (FreeResolution.cochainDegree t)
          →ₗ[R] ↥(GA.coeffSections (ω.O t (FModule.Strata.top F.X t h)) R)),
      (∀ (t : FlowTriple P) (h : F.X.Supp t), Function.Bijective (val t h) ∧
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
            (val t h)) →
      ∀ (t : FlowTriple P) (h : F.X.Supp t)
        (lam : ∀ s : FlowTriple P, (relF.obj s).X (FreeResolution.cochainDegree s)),
      (∀ s : FlowTriple P, Relation.TransGen
          (fun s u : FlowTriple P => F.X.Supp s ∧
            ((∃ v : FlowTriple P, F.X.Supp v ∧ Nonempty (ProdDatum u s v)) ∨
             (∃ v : FlowTriple P, F.X.Supp v ∧ Nonempty (ProdDatum u v s)) ∨
             Nonempty (FaceDatum u s))) s t →
        ∀ hs : F.X.Supp s,
          SystemLift.dd1 (relF.obj s) (FreeResolution.cochainDegree s) (lam s) =
            SystemLift.bdry relF lam s ∧
          ∃ μ : (bdF.obj s).X (FreeResolution.cochainDegree s + 1),
            SystemLift.dd1 (bdF.obj s) (FreeResolution.cochainDegree s + 1) μ = 0 ∧
            ((bdArrow.app s).f (FreeResolution.cochainDegree s + 1)).hom μ =
              SystemLift.bdry relF lam s ∧
            (∃ z : (CochainComplex.mappingCone (bdArrow.app s)).cycles
                (FreeResolution.cochainDegree s),
              ((CochainComplex.mappingCone (bdArrow.app s)).iCycles
                  (FreeResolution.cochainDegree s)).hom z =
                ((CochainComplex.mappingCone.inl (bdArrow.app s)).v
                    (FreeResolution.cochainDegree s + 1)
                    (FreeResolution.cochainDegree s) (by omega)).hom (-(μ)) +
                  ((CochainComplex.mappingCone.inr (bdArrow.app s)).f
                    (FreeResolution.cochainDegree s)).hom (lam s) ∧
              val s hs (((CochainComplex.mappingCone (bdArrow.app s)).homologyπ
                  (FreeResolution.cochainDegree s)).hom z) =
                (((s).vdim.negOnePow : ℤˣ) : ℤ) •
                  GA.oneSection (ω.O s (FModule.Strata.top F.X s hs)) R (ω.ω s hs)
                    (ω.ω_section s hs))) →
      ∀ (μ : (bdF.obj t).X (FreeResolution.cochainDegree t + 1)),
        SystemLift.dd1 (bdF.obj t) (FreeResolution.cochainDegree t + 1) μ = 0 →
        ((bdArrow.app t).f (FreeResolution.cochainDegree t + 1)).hom μ =
          SystemLift.bdry relF lam t →
      ∀ (z : (CochainComplex.mappingCone (bdArrow.app t)).cycles (FreeResolution.cochainDegree t))
        (μ₀ : (bdF.obj t).X (FreeResolution.cochainDegree t + 1))
        (x₀ : (relF.obj t).X (FreeResolution.cochainDegree t)),
        ((CochainComplex.mappingCone (bdArrow.app t)).iCycles
            (FreeResolution.cochainDegree t)).hom z =
          ((CochainComplex.mappingCone.inl (bdArrow.app t)).v
              (FreeResolution.cochainDegree t + 1)
              (FreeResolution.cochainDegree t) (by omega)).hom (-(μ₀)) +
            ((CochainComplex.mappingCone.inr (bdArrow.app t)).f
              (FreeResolution.cochainDegree t)).hom x₀ →
        val t h (((CochainComplex.mappingCone (bdArrow.app t)).homologyπ
            (FreeResolution.cochainDegree t)).hom z) =
          (((t).vdim.negOnePow : ℤˣ) : ℤ) •
            GA.oneSection (ω.O t (FModule.Strata.top F.X t h)) R (ω.ω t h)
              (ω.ω_section t h) →
        ∃ w : (bdF.obj t).X (FreeResolution.cochainDegree t),
          μ = μ₀ + SystemLift.dd1 (bdF.obj t) (FreeResolution.cochainDegree t) w :=
  @AugBoundaryClass.augBoundaryClass_of ImplicitAtlas.Full.FA.AugBoundaryStratum.proved
    ImplicitAtlas.Full.FA.AugBoundaryFace.proved ImplicitAtlas.Full.FA.AugBoundaryProd.proved

end ImplicitAtlas.Full.FA.AugmentedCoherence

end
