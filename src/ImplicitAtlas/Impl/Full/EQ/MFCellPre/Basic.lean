import ImplicitAtlas.Impl.Full.EQ.MFCellPre.Data
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.Pin
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.PL

/-! Pardon, arXiv:1309.2370v6, (7.3.6)--(7.3.8), §8.7.4: the face and product maps of the cell
complexes, the two families of composition laws, and the reduction of the F-modules `relative`,
`boundary`, `obstruction` (with their pins and supports) to these two families. -/
noncomputable section
open CategoryTheory MonoidalCategory
open scoped Classical
namespace ImplicitAtlas.Full.EQ
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000
open scoped TensorProduct
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Full.FA.AugmentedCoherence

section MFCellModules
variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {H : Type} [Group H]
  {E : FA.EquivariantFlowCategoryDiagram Z P H} {A : FA.EquivariantCornerAtlas E}
  {ω : FA.CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R] {n : ℕ}
  (c : MFCellPreData E A ω R n)

/-! ### The data of (7.3.6)--(7.3.8) on the complexes of the cell -/

abbrev MFCellPreData.relK (t : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)) :
    FA.SuperComplex R :=
  FA.AugmentedFlow.shiftCx (-t.vdim) (HA.totalDiagram (c.relDiag t))

abbrev MFCellPreData.bdK (t : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)) :
    FA.SuperComplex R :=
  FA.AugmentedFlow.shiftCx (-t.vdim) (HA.totalDiagram (c.bdDiag t))

abbrev MFCellPreData.obsK (t : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)) :
    FA.SuperComplex R :=
  HA.totalDiagram (c.obsDiag t)

/-- The face maps `relative → boundary`. -/
def MFCellPreData.relF : FM.Faces c.relK c.bdK := fun {T X} d =>
  FA.ResolutionPinning.shiftedFace (-X.vdim) (-T.vdim)
    (by rw [FA.AugmentedFlow.vdim_face d]; ring)
    (diagramFaceMap (c.relDiag X) (c.bdDiag T)
      (fun s => FA.faceStratum (W := (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).X) d s)
      (FA.AugmentedFlow.faceStratum_strictMono
        (D := (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).toFlowCategoryDiagram) d)
      (c.faceHom d))

/-- The product maps `relative ⊗ relative → boundary`. -/
def MFCellPreData.relP : FM.Products c.relK c.bdK := fun {T X Y} d =>
  FM.compareTensor (c.relK X) (c.relK Y) ≫
    FA.ResolutionPinning.shiftedProd (-X.vdim) (-Y.vdim) (-T.vdim)
      (by rw [FA.AugmentedFlow.vdim_prod d]; ring)
      (diagramProdMap (c.relDiag X) (c.relDiag Y) (c.bdDiag T)
        (fun p : (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).X.Strata X ×
            (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).X.Strata Y =>
          FA.prodStratum (W := (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).X) d p.1 p.2)
        (FA.AugmentedFlow.prodStratum_strictMono
          (D := (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).toFlowCategoryDiagram) d)
        (c.prodHom d) (c.relEZ d))

/-- The boundary arrow. -/
def MFCellPreData.relU : ∀ t, c.bdK t ⟶ c.relK t := fun t =>
  FA.AugmentedFlow.shiftMap (HA.totalMap (c.bdNatural t)) (-t.vdim)

/-- The face maps of `obstruction`. -/
def MFCellPreData.obsF : FM.Faces c.obsK c.obsK := fun {T X} d =>
  diagramObsFace (c.obsDiag X) (c.obsDiag T)
    (fun s => FA.faceStratum (W := (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).X) d s)
    (FA.AugmentedFlow.faceStratum_strictMono
      (D := (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).toFlowCategoryDiagram) d)
    (c.obsFaceHom d)

/-- The product maps of `obstruction`. -/
def MFCellPreData.obsP : FM.Products c.obsK c.obsK := fun {T X Y} d =>
  FM.compareTensor (c.obsK X) (c.obsK Y) ≫
    diagramObsProd (c.obsDiag X) (c.obsDiag Y) (c.obsDiag T)
      (fun p : (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).X.Strata X ×
          (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).X.Strata Y =>
        FA.prodStratum (W := (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).X) d p.1 p.2)
      (FA.AugmentedFlow.prodStratum_strictMono
        (D := (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).toFlowCategoryDiagram) d)
      (c.obsProdHom d) (c.obsEZ d)

/-! ### The relative and obstruction laws

`FM.Compositions f p u` is: product associativity, face-face, face × product on the left and on
the right, all compared before the last boundary arrow. -/

def MFCellPreData.RelCompositions : Prop := FM.Compositions c.relF c.relP c.relU

def MFCellPreData.ObsCompositions : Prop := FM.Compositions c.obsF c.obsP (fun _ => 𝟙 _)

/-! ### The maps above are those of the pins -/

theorem MFCellPreData.relF_relU {T X : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
    (d : FA.FaceDatum T X) :
    c.relF d ≫ c.relU T =
      FA.ResolutionPinning.shiftedFace (-X.vdim) (-T.vdim)
        (by rw [FA.AugmentedFlow.vdim_face d]; ring)
        (diagramFacePush (c.relDiag X) (c.bdDiag T) (c.relDiag T)
          (fun s => FA.faceStratum (W := (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).X) d s)
          (FA.AugmentedFlow.faceStratum_strictMono
            (D := (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).toFlowCategoryDiagram) d)
          (c.faceHom d) (c.bdNatural T)) := by
  unfold MFCellPreData.relF MFCellPreData.relU FA.ResolutionPinning.shiftedFace diagramFacePush
  rw [Category.assoc, FM.unshift_natural, ← Category.assoc]
  rfl

theorem MFCellPreData.relP_relU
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
            (c.prodHom d) (c.relEZ d) (c.bdNatural T)) := by
  unfold MFCellPreData.relP MFCellPreData.relU FA.ResolutionPinning.shiftedProd diagramProdPush
  simp only [Category.assoc]
  rw [FM.unshift_natural]
  rfl

/-- The conclusion of 2c: the fields `relative` .. `obsSupp` of
`MFAugmentedResolutionCell`, verbatim. -/
def MFCellPreData.CellModulesConclusion : Prop :=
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
    (∀ t, obstruction.Supp t → (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).X.Supp t)

/-- The conclusion is no stronger than the fields of a resolution cell. -/
theorem MFAugmentedResolutionCell.cellModules (ρ : MFAugmentedResolutionCell E A ω R n) :
    ρ.toPreData.CellModulesConclusion :=
  ⟨ρ.relative, ρ.boundary, ρ.obstruction, ρ.relIso, ρ.bdIso, ρ.obsIso, ρ.bdArrow,
    ρ.bdArrow_eq, ρ.relFacePinned, ρ.bdFacePinned, ρ.relProdPinned, ρ.bdProdPinned,
    ρ.obsFacePinned, ρ.obsProdPinned, ρ.relSupp, ρ.obsSupp⟩

/-- The whole conclusion follows from the two families of composition laws. -/
theorem MFCellPreData.conclusion_of_compositions
    (hrel : c.RelCompositions) (hobs : c.ObsCompositions) : c.CellModulesConclusion := by
  refine ⟨FM.inner c.relF c.relP c.relU hrel, FM.outer c.relF c.relP c.relU hrel,
    FM.inner c.obsF c.obsP (fun _ => 𝟙 _) hobs, fun _ => Iso.refl _, fun _ => Iso.refl _,
    fun _ => Iso.refl _, FM.boundary c.relF c.relP c.relU hrel,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    change 𝟙 _ ≫ c.relU t ≫ 𝟙 _ = c.relU t
    rw [Category.comp_id, Category.id_comp]
  · intro T X d
    unfold FA.ResolutionPinning.IsPinnedFace
    rw [FM.inner_face]
    change (c.relF d ≫ c.relU T) ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [Category.comp_id, Category.id_comp]
    exact c.relF_relU d
  · intro T X d
    unfold FA.ResolutionPinning.IsPinnedFace
    rw [FM.outer_face]
    change (c.relU X ≫ c.relF d) ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [Category.comp_id, Category.id_comp]
    rfl
  · intro T X Y d
    exact FM.pinnedProdRefl _ d _ ((FM.inner_prod _ _ _ hrel d).trans (c.relP_relU d))
  · intro T X Y d
    refine FM.pinnedProdRefl _ d _ ((FM.outer_prod _ _ _ hrel d).trans ?_)
    unfold MFCellPreData.relP
    rw [← Category.assoc, FM.compareTensor_natural, Category.assoc]
    rfl
  · intro T X d
    unfold FA.ResolutionPinning.IsPinnedFace
    rw [FM.inner_face]
    change (c.obsF d ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [Category.comp_id, Category.comp_id, Category.id_comp]
    rfl
  · intro T X Y d
    exact FM.pinnedProdRefl _ d _ ((FM.inner_prod _ _ _ hobs d).trans (Category.comp_id _))
  · exact FM.suppOfZero _ fun t ht => by
      have := FA.AugmentedFlow.isEmpty_strata_of_not_supp ht
      exact FM.shiftedZero _ (FA.AugmentedFlow.isZero_totalDiagram_of_isEmpty _)
  · exact FM.suppOfZero _ fun t ht => by
      have := FA.AugmentedFlow.isEmpty_strata_of_not_supp ht
      exact FA.AugmentedFlow.isZero_totalDiagram_of_isEmpty _

end MFCellModules

end ImplicitAtlas.Full.EQ
