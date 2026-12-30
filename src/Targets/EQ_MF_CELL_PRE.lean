import ImplicitAtlas.Specs.Full.EQ.LocalizationStatement
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.Factor
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.Tensor
import ImplicitAtlas.Impl.Full.EQ.MFCellPre.Basic

open CategoryTheory MonoidalCategory
open scoped Classical
open scoped TensorProduct
open ImplicitAtlas.Full ImplicitAtlas.Full.EQ
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Full.FA.AugmentedCoherence

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

section VerifyStructure
variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {H : Type} [Group H]
  {E : FA.EquivariantFlowCategoryDiagram Z P H} {A : FA.EquivariantCornerAtlas E}
  {ω : FA.CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R] {n : ℕ}
  (ρ : MFAugmentedResolutionCell E A ω R n)

theorem verify_EQ_MF_CELL_PRE_atlas :
    ρ.toPreData.toResolutionAtlasData = ρ.toResolutionAtlasData := rfl

theorem verify_EQ_MF_CELL_PRE_arity (x : MFCellPreData E A ω R n) :
    (⟨x.toResolutionAtlasData,
      x.Y,
      x.Ycirc,
      x.toOrd,
      x.toOrdMem,
      x.support,
      x.supportCircle,
      x.monoOrd,
      x.monoCircle,
      x.subAtlas,
      x.subIndex,
      x.subChart,
      x.subRestr,
      x.geom,
      x.localModel,
      x.obsModel,
      x.localPush,
      x.relStep,
      x.obsStep,
      x.bdTopStep,
      x.relDiag,
      x.bdDiag,
      x.obsDiag,
      x.relTermIso,
      x.bdTermIso,
      x.obsTermIso,
      x.pushNat,
      x.pushNat_eq,
      x.bdNatural,
      x.relPinned,
      x.bdPinned_nonTop,
      x.bdPinned_top,
      x.obsPinned,
      x.bdNatural_pinned_nonTop,
      x.bdNatural_pinned_top,
      x.productInput,
      x.relEZ,
      x.obsEZ,
      x.faceHom,
      x.prodHom,
      x.obsFaceHom,
      x.obsProdHom,
      x.faceMor,
      x.faceMor_spec,
      x.prodMor,
      x.prodMor_spec,
      x.relFaceStep,
      x.faceHom_pinned,
      x.relProdStep,
      x.prodHom_pinned,
      x.obsFaceStep,
      x.obsFaceHom_pinned,
      x.obsProdStep,
      x.obsProdHom_pinned⟩ :
      MFCellPreData E A ω R n) = x := rfl

theorem verify_EQ_MF_CELL_PRE_Y :
    @MFCellPreData.Y _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.Y _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_Ycirc :
    @MFCellPreData.Ycirc _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.Ycirc _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_toOrd :
    @MFCellPreData.toOrd _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.toOrd _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_toOrdMem :
    @MFCellPreData.toOrdMem _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.toOrdMem _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_support :
    @MFCellPreData.support _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.support _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_supportCircle :
    @MFCellPreData.supportCircle _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.supportCircle _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_monoOrd :
    @MFCellPreData.monoOrd _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.monoOrd _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_monoCircle :
    @MFCellPreData.monoCircle _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.monoCircle _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_subAtlas :
    @MFCellPreData.subAtlas _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.subAtlas _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_subIndex :
    @MFCellPreData.subIndex _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.subIndex _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_subFinite :
    @MFCellPreData.subFinite _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.subFinite _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_subChart :
    @MFCellPreData.subChart _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.subChart _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_subRestr :
    @MFCellPreData.subRestr _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.subRestr _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_geom :
    @MFCellPreData.geom _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.geom _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_localModel :
    @MFCellPreData.localModel _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.localModel _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_obsModel :
    @MFCellPreData.obsModel _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.obsModel _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_localPush :
    @MFCellPreData.localPush _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.localPush _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_relStep :
    @MFCellPreData.relStep _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.relStep _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_obsStep :
    @MFCellPreData.obsStep _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.obsStep _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_bdTopStep :
    @MFCellPreData.bdTopStep _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.bdTopStep _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_relDiag :
    @MFCellPreData.relDiag _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.relDiag _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_bdDiag :
    @MFCellPreData.bdDiag _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.bdDiag _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_obsDiag :
    @MFCellPreData.obsDiag _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.obsDiag _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_relTermIso :
    @MFCellPreData.relTermIso _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.relTermIso _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_bdTermIso :
    @MFCellPreData.bdTermIso _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.bdTermIso _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_obsTermIso :
    @MFCellPreData.obsTermIso _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.obsTermIso _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_pushNat :
    @MFCellPreData.pushNat _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.pushNat _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_pushNat_eq :
    @MFCellPreData.pushNat_eq _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.pushNat_eq _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_bdNatural :
    @MFCellPreData.bdNatural _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.bdNatural _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_relPinned :
    @MFCellPreData.relPinned _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.relPinned _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_bdPinned_nonTop :
    @MFCellPreData.bdPinned_nonTop _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.bdPinned_nonTop _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_bdPinned_top :
    @MFCellPreData.bdPinned_top _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.bdPinned_top _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_obsPinned :
    @MFCellPreData.obsPinned _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.obsPinned _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_bdNatural_pinned_nonTop :
    @MFCellPreData.bdNatural_pinned_nonTop _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.bdNatural_pinned_nonTop _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_bdNatural_pinned_top :
    @MFCellPreData.bdNatural_pinned_top _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.bdNatural_pinned_top _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_productInput :
    @MFCellPreData.productInput _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.productInput _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_relEZ :
    @MFCellPreData.relEZ _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.relEZ _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_obsEZ :
    @MFCellPreData.obsEZ _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.obsEZ _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_faceHom :
    @MFCellPreData.faceHom _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.faceHom _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_prodHom :
    @MFCellPreData.prodHom _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.prodHom _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_obsFaceHom :
    @MFCellPreData.obsFaceHom _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.obsFaceHom _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_obsProdHom :
    @MFCellPreData.obsProdHom _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.obsProdHom _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_faceMor :
    @MFCellPreData.faceMor _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.faceMor _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_faceMor_spec :
    @MFCellPreData.faceMor_spec _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.faceMor_spec _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_prodMor :
    @MFCellPreData.prodMor _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.prodMor _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_prodMor_spec :
    @MFCellPreData.prodMor_spec _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.prodMor_spec _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_relFaceStep :
    @MFCellPreData.relFaceStep _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.relFaceStep _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_faceHom_pinned :
    @MFCellPreData.faceHom_pinned _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.faceHom_pinned _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_relProdStep :
    @MFCellPreData.relProdStep _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.relProdStep _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_prodHom_pinned :
    @MFCellPreData.prodHom_pinned _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.prodHom_pinned _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_obsFaceStep :
    @MFCellPreData.obsFaceStep _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.obsFaceStep _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_obsFaceHom_pinned :
    @MFCellPreData.obsFaceHom_pinned _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.obsFaceHom_pinned _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_obsProdStep :
    @MFCellPreData.obsProdStep _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.obsProdStep _ _ _ _ _ _ _ _ _ _ ρ := rfl

theorem verify_EQ_MF_CELL_PRE_obsProdHom_pinned :
    @MFCellPreData.obsProdHom_pinned _ _ _ _ _ _ _ _ _ _ ρ.toPreData =
    @MFAugmentedResolutionCell.obsProdHom_pinned _ _ _ _ _ _ _ _ _ _ ρ := rfl

end VerifyStructure

section VerifyData
variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {H : Type} [Group H]
  {E : FA.EquivariantFlowCategoryDiagram Z P H} {A : FA.EquivariantCornerAtlas E}
  {ω : FA.CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R] {n : ℕ}
  (c : MFCellPreData E A ω R n)

theorem verify_EQ_MF_CELL_PRE_relK (t : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)) :
    c.relK t = FA.AugmentedFlow.shiftCx (-t.vdim) (HA.totalDiagram (c.relDiag t)) := rfl

theorem verify_EQ_MF_CELL_PRE_bdK (t : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)) :
    c.bdK t = FA.AugmentedFlow.shiftCx (-t.vdim) (HA.totalDiagram (c.bdDiag t)) := rfl

theorem verify_EQ_MF_CELL_PRE_obsK (t : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)) :
    c.obsK t = HA.totalDiagram (c.obsDiag t) := rfl

theorem verify_EQ_MF_CELL_PRE_relF {T X : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
    (d : FA.FaceDatum T X) :
    c.relF d =
      FA.ResolutionPinning.shiftedFace (-X.vdim) (-T.vdim)
        (by rw [FA.AugmentedFlow.vdim_face d]; ring)
        (diagramFaceMap (c.relDiag X) (c.bdDiag T)
          (fun s => FA.faceStratum (W := (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).X) d s)
          (FA.AugmentedFlow.faceStratum_strictMono
            (D := (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).toFlowCategoryDiagram) d)
          (c.faceHom d)) := rfl

theorem verify_EQ_MF_CELL_PRE_relP {T X Y : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
    (d : FA.ProdDatum T X Y) :
    c.relP d =
      FM.compareTensor (c.relK X) (c.relK Y) ≫
        FA.ResolutionPinning.shiftedProd (-X.vdim) (-Y.vdim) (-T.vdim)
          (by rw [FA.AugmentedFlow.vdim_prod d]; ring)
          (diagramProdMap (c.relDiag X) (c.relDiag Y) (c.bdDiag T)
            (fun p : (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).X.Strata X ×
                (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).X.Strata Y =>
              FA.prodStratum (W := (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).X) d p.1 p.2)
            (FA.AugmentedFlow.prodStratum_strictMono
              (D := (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).toFlowCategoryDiagram) d)
            (c.prodHom d) (c.relEZ d)) := rfl

theorem verify_EQ_MF_CELL_PRE_relU (t : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)) :
    c.relU t =
      FA.AugmentedFlow.shiftMap (HA.totalMap (c.bdNatural t)) (-t.vdim) := rfl

theorem verify_EQ_MF_CELL_PRE_obsF {T X : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
    (d : FA.FaceDatum T X) :
    c.obsF d =
      diagramObsFace (c.obsDiag X) (c.obsDiag T)
        (fun s => FA.faceStratum (W := (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).X) d s)
        (FA.AugmentedFlow.faceStratum_strictMono
          (D := (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).toFlowCategoryDiagram) d)
        (c.obsFaceHom d) := rfl

theorem verify_EQ_MF_CELL_PRE_obsP {T X Y : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
    (d : FA.ProdDatum T X Y) :
    c.obsP d =
      FM.compareTensor (c.obsK X) (c.obsK Y) ≫
        diagramObsProd (c.obsDiag X) (c.obsDiag Y) (c.obsDiag T)
          (fun p : (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).X.Strata X ×
              (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).X.Strata Y =>
            FA.prodStratum (W := (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).X) d p.1 p.2)
          (FA.AugmentedFlow.prodStratum_strictMono
            (D := (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).toFlowCategoryDiagram) d)
          (c.obsProdHom d) (c.obsEZ d) := rfl

theorem verify_EQ_MF_CELL_PRE_RelCompositions :
    c.RelCompositions ↔ FM.Compositions c.relF c.relP c.relU := Iff.rfl

theorem verify_EQ_MF_CELL_PRE_ObsCompositions :
    c.ObsCompositions ↔ FM.Compositions c.obsF c.obsP (fun _ => 𝟙 _) := Iff.rfl

theorem verify_EQ_MF_CELL_PRE_relF_relU {T X : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
    (d : FA.FaceDatum T X) :
    c.relF d ≫ c.relU T =
      FA.ResolutionPinning.shiftedFace (-X.vdim) (-T.vdim)
        (by rw [FA.AugmentedFlow.vdim_face d]; ring)
        (diagramFacePush (c.relDiag X) (c.bdDiag T) (c.relDiag T)
          (fun s => FA.faceStratum (W := (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).X) d s)
          (FA.AugmentedFlow.faceStratum_strictMono
            (D := (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).toFlowCategoryDiagram) d)
          (c.faceHom d) (c.bdNatural T)) :=
  c.relF_relU d

theorem verify_EQ_MF_CELL_PRE_relP_relU
    {T X Y : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
    (d : FA.ProdDatum T X Y) :
    c.relP d ≫ c.relU T =
      FM.compareTensor (c.relK X) (c.relK Y) ≫
        FA.ResolutionPinning.shiftedProd (-X.vdim) (-Y.vdim) (-T.vdim)
          (by rw [FA.AugmentedFlow.vdim_prod d]; ring)
          (diagramProdPush (c.relDiag X) (c.relDiag Y) (c.bdDiag T) (c.relDiag T)
            (fun p : (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).X.Strata X ×
                (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).X.Strata Y =>
              FA.prodStratum (W := (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).X) d p.1 p.2)
            (FA.AugmentedFlow.prodStratum_strictMono
              (D := (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).toFlowCategoryDiagram) d)
            (c.prodHom d) (c.relEZ d) (c.bdNatural T)) :=
  c.relP_relU d

theorem verify_EQ_MF_CELL_PRE_strat_surjective {M : PLCellsData} (h : M.IsPLCells) :
    Function.Surjective M.strat :=
  h.strat_surjective

theorem verify_EQ_MF_CELL_PRE_hom_ext {I I' : Type} {Y : FaceIndex I}
    {Y' : FaceIndex I'} (hY : Y.Valid) {φ ψ : Y.Hom Y'} (hφ : φ.Valid) (hψ : ψ.Valid)
    (hfun : φ.toFun = ψ.toFun)
    (hcell : ∀ i x, HEq (φ.cellMap i x) (ψ.cellMap i x)) : φ = ψ :=
  FaceIndex.Hom.ext_of_cellMap hY hφ hψ hfun hcell

theorem verify_EQ_MF_CELL_PRE_conclusion_of_compositions
    (hrel : c.RelCompositions) (hobs : c.ObsCompositions) :
  ∃
    (relative :
      FA.FModule (FA.SuperComplex R) (FA.Generators.pullback c.toSemiMap.toHom P))
    (boundary :
      FA.FModule (FA.SuperComplex R) (FA.Generators.pullback c.toSemiMap.toHom P))
    (obstruction :
      FA.FModule (FA.SuperComplex R) (FA.Generators.pullback c.toSemiMap.toHom P))
    (relIso :
      ∀ t, relative.obj t ≅
      FA.AugmentedFlow.shiftCx (-t.vdim) (HA.totalDiagram (c.relDiag t)))
    (bdIso :
      ∀ t, boundary.obj t ≅
      FA.AugmentedFlow.shiftCx (-t.vdim) (HA.totalDiagram (c.bdDiag t)))
    (obsIso :
      ∀ t, obstruction.obj t ≅ HA.totalDiagram (c.obsDiag t))
    (bdArrow :
      boundary ⟶ relative),
    -- bdArrow_eq
    (∀ t, (bdIso t).inv ≫ bdArrow.app t ≫ (relIso t).hom =
      FA.AugmentedFlow.shiftMap (HA.totalMap (c.bdNatural t)) (-t.vdim)) ∧
    -- relFacePinned
    (∀ {T X : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
      (d : FA.FaceDatum T X),
      FA.ResolutionPinning.IsPinnedFace relative relIso d
      (FA.ResolutionPinning.shiftedFace (-X.vdim) (-T.vdim)
      (by rw [FA.AugmentedFlow.vdim_face d]; ring)
      (diagramFacePush (c.relDiag X) (c.bdDiag T) (c.relDiag T)
      (fun s => FA.faceStratum (W := (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).X) d s)
      (FA.AugmentedFlow.faceStratum_strictMono
      (D := (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).toFlowCategoryDiagram) d)
      (c.faceHom d) (c.bdNatural T)))) ∧
    -- bdFacePinned
    (∀ {T X : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
      (d : FA.FaceDatum T X),
      FA.ResolutionPinning.IsPinnedFace boundary bdIso d
      (FA.AugmentedFlow.shiftMap (HA.totalMap (c.bdNatural X)) (-X.vdim) ≫
      FA.ResolutionPinning.shiftedFace (-X.vdim) (-T.vdim)
      (by rw [FA.AugmentedFlow.vdim_face d]; ring)
      (diagramFaceMap (c.relDiag X) (c.bdDiag T)
      (fun s => FA.faceStratum (W := (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).X) d s)
      (FA.AugmentedFlow.faceStratum_strictMono
      (D := (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).toFlowCategoryDiagram) d)
      (c.faceHom d)))) ∧
    -- relProdPinned
    (∀ {T X Y : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
      (d : FA.ProdDatum T X Y),
      FA.ResolutionPinning.IsPinnedProd relative relIso d
      (FA.ResolutionPinning.shiftedProd (-X.vdim) (-Y.vdim) (-T.vdim)
      (by rw [FA.AugmentedFlow.vdim_prod d]; ring)
      (diagramProdPush (c.relDiag X) (c.relDiag Y) (c.bdDiag T) (c.relDiag T)
      (fun p : (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).X.Strata X × (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).X.Strata Y =>
      FA.prodStratum (W := (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).X) d p.1 p.2)
      (FA.AugmentedFlow.prodStratum_strictMono
      (D := (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).toFlowCategoryDiagram) d)
      (c.prodHom d) (c.relEZ d) (c.bdNatural T)))) ∧
    -- bdProdPinned
    (∀ {T X Y : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
      (d : FA.ProdDatum T X Y),
      FA.ResolutionPinning.IsPinnedProd boundary bdIso d
      (HA.tensorMap
      (FA.AugmentedFlow.shiftMap (HA.totalMap (c.bdNatural X)) (-X.vdim))
      (FA.AugmentedFlow.shiftMap (HA.totalMap (c.bdNatural Y)) (-Y.vdim)) ≫
      FA.ResolutionPinning.shiftedProd (-X.vdim) (-Y.vdim) (-T.vdim)
      (by rw [FA.AugmentedFlow.vdim_prod d]; ring)
      (diagramProdMap (c.relDiag X) (c.relDiag Y) (c.bdDiag T)
      (fun p : (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).X.Strata X × (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).X.Strata Y =>
      FA.prodStratum (W := (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).X) d p.1 p.2)
      (FA.AugmentedFlow.prodStratum_strictMono
      (D := (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).toFlowCategoryDiagram) d)
      (c.prodHom d) (c.relEZ d)))) ∧
    -- obsFacePinned
    (∀ {T X : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
      (d : FA.FaceDatum T X),
      FA.ResolutionPinning.IsPinnedFace obstruction obsIso d
      (diagramObsFace (c.obsDiag X) (c.obsDiag T)
      (fun s => FA.faceStratum (W := (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).X) d s)
      (FA.AugmentedFlow.faceStratum_strictMono
      (D := (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).toFlowCategoryDiagram) d)
      (c.obsFaceHom d))) ∧
    -- obsProdPinned
    (∀ {T X Y : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
      (d : FA.ProdDatum T X Y),
      FA.ResolutionPinning.IsPinnedProd obstruction obsIso d
      (diagramObsProd (c.obsDiag X) (c.obsDiag Y) (c.obsDiag T)
      (fun p : (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).X.Strata X × (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).X.Strata Y =>
      FA.prodStratum (W := (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).X) d p.1 p.2)
      (FA.AugmentedFlow.prodStratum_strictMono
      (D := (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).toFlowCategoryDiagram) d)
      (c.obsProdHom d) (c.obsEZ d))) ∧
    -- relSupp
    (∀ t, relative.Supp t → (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).X.Supp t) ∧
    -- obsSupp
    (∀ t, obstruction.Supp t → (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).X.Supp t) :=
  c.conclusion_of_compositions hrel hobs

end VerifyData
