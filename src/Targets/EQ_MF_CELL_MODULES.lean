import ImplicitAtlas.Specs.Full.EQ.LocalizationStatement
import ImplicitAtlas.Impl.Full.EQ.MFCellModules.Basic

open CategoryTheory MonoidalCategory
open scoped Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.EQ

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

section Verify
variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {H : Type} [Group H]
  {E : FA.EquivariantFlowCategoryDiagram Z P H} {A : FA.EquivariantCornerAtlas E}
  {ω : FA.CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R] {n : ℕ}
  (c : MFCellPreData E A ω R n)

theorem verify_EQ_MF_CELL_MODULES :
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
  ImplicitAtlas.Impl.Full.EQ.MFCellModules.cellModules c

theorem verify_EQ_MF_CELL_MODULES_strat_surjective {M : PLCellsData} (h : M.IsPLCells) :
    Function.Surjective M.strat :=
  ImplicitAtlas.Impl.Full.EQ.MFCellModules.strat_surjective h

theorem verify_EQ_MF_CELL_MODULES_hom_ext {I I' : Type} {Y : FaceIndex I}
    {Y' : FaceIndex I'} (hY : Y.Valid) {φ ψ : Y.Hom Y'} (hφ : φ.Valid) (hψ : ψ.Valid)
    (hfun : φ.toFun = ψ.toFun)
    (hcell : ∀ i x, HEq (φ.cellMap i x) (ψ.cellMap i x)) : φ = ψ :=
  ImplicitAtlas.Impl.Full.EQ.MFCellModules.hom_ext hY hφ hψ hfun hcell

end Verify
