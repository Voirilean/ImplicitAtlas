import ImplicitAtlas.Impl.Full.EQ.MFCellPre.Basic
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.VApp

/-! Pardon, arXiv:1309.2370v6, §7.3: move the virtual-dimension shift of the relative complexes of
an augmented resolution cell inside the stratum diagrams, so that the composition laws become
identities of diagram morphisms. -/
noncomputable section
open CategoryTheory MonoidalCategory
open scoped Classical
namespace ImplicitAtlas.Impl.Full.EQ.MFCellRel

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.ResolutionPinning
open ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex (comapHom)
set_option linter.all false
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {H : Type} [Group H]
  {E : FA.EquivariantFlowCategoryDiagram Z P H} {A : FA.EquivariantCornerAtlas E}
  {ω : FA.CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R] {n : ℕ}
  (c : MFCellPreData E A ω R n)

/-- The pulled-back flow category of the cell. -/
abbrev Dg := (FA.ResolutionPullback.diagram E c.toSemiMap.toHom).toFlowCategoryDiagram

/-- The relative diagram, shifted by the virtual dimension. -/
abbrev rD (t : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)) :=
  shiftDiagram (-t.vdim) (c.relDiag t)

/-- The boundary diagram, shifted by the virtual dimension. -/
abbrev bD (t : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)) :=
  shiftDiagram (-t.vdim) (c.bdDiag t)

/-- The relative complex with the shift inside the diagram. -/
abbrev rK (t : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)) : FA.SuperComplex R :=
  HA.totalDiagram (rD c t)

/-- The boundary complex with the shift inside the diagram. -/
abbrev bK (t : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)) : FA.SuperComplex R :=
  HA.totalDiagram (bD c t)

/-- The boundary arrow as a morphism of shifted diagrams. -/
def uApp (t : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)) :
    HA.DiagramHom (bD c t) (rD c t) :=
  FM.shiftedHom (-t.vdim) (c.bdNatural t)

/-- The face morphism of shifted diagrams. -/
def bF {T X : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)} (d : FA.FaceDatum T X) :
    HA.DiagramHom (rD c X)
      (comapDiagram (FA.faceStratum (W := (Dg c).X) d)
        (faceStratum_strictMono (D := Dg c) d) (bD c T)) :=
  FM.diagFace _ _ (-X.vdim) (-T.vdim) (by rw [vdim_face d]; ring) (c.relDiag X) (c.bdDiag T)
    (c.faceHom d)

/-- The product morphism of shifted diagrams. -/
def bP {T X Y : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
    (d : FA.ProdDatum T X Y) :
    HA.DiagramHom ((rD c X).tensor (rD c Y))
      (comapDiagram (fun z : (Dg c).X.Strata X × (Dg c).X.Strata Y =>
        FA.prodStratum (W := (Dg c).X) d z.1 z.2)
        (prodStratum_strictMono (D := Dg c) d) (bD c T)) :=
  FM.diagProd _ _ (-X.vdim) (-Y.vdim) (-T.vdim) (by rw [vdim_prod d]; ring)
    (c.relDiag X) (c.relDiag Y) (c.bdDiag T) (c.prodHom d)

theorem ezR (X Y : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)) :
    HA.EZCommutes (rD c X) (rD c Y) :=
  ImplicitAtlas.Full.XP.diagram_ez_commutes_proved R _ _ _ _

/-- The face maps of the shifted complexes. -/
def nF : FM.Faces (rK c) (bK c) := fun {T _X} d =>
  HA.totalMap (bF c d) ≫
    reindexTotal (FA.faceStratum (W := (Dg c).X) d) (faceStratum_strictMono (D := Dg c) d) (bD c T)

/-- The product maps of the shifted complexes. -/
def nP : FM.Products (rK c) (bK c) := fun {T X Y} d =>
  FM.compareTensor (rK c X) (rK c Y) ≫ HA.ezArrow (ezR c X Y) ≫
    HA.totalMap (bP c d) ≫
      reindexTotal (fun z : (Dg c).X.Strata X × (Dg c).X.Strata Y =>
        FA.prodStratum (W := (Dg c).X) d z.1 z.2) (prodStratum_strictMono (D := Dg c) d) (bD c T)

/-- The boundary arrows of the shifted complexes. -/
def nU (t : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)) : bK c t ⟶ rK c t :=
  HA.totalMap (uApp c t)

theorem normalized (h : FM.Compositions (nF c) (nP c) (nU c)) : c.RelCompositions := by
  unfold MFCellPreData.RelCompositions
  refine FM.pullLaws c.relF c.relP c.relU (nF c) (nP c) (nU c)
    (fun t => totalUnshift (-t.vdim) (c.relDiag t)) (fun t => totalUnshift (-t.vdim) (c.bdDiag t))
    (fun t => totalShift (-t.vdim) (c.bdDiag t))
    (fun t => FM.unshift_split _ _) ?_ ?_ (fun t => FM.unshift_map _ (c.bdNatural t)) h
  · intro T X d
    exact (FM.diagFace_eq (FA.faceStratum (W := (Dg c).X) d) (faceStratum_strictMono (D := Dg c) d)
      (-X.vdim) (-T.vdim) (by rw [vdim_face d]; ring) (c.relDiag X) (c.bdDiag T)
      (c.faceHom d)).symm
  · intro T X Y d
    unfold MFCellPreData.relP nP
    rw [Category.assoc, ← Category.assoc (totalUnshift (-X.vdim) (c.relDiag X) ⊗
      totalUnshift (-Y.vdim) (c.relDiag Y)), FM.compareTensor_natural, Category.assoc]
    exact congrArg (FM.compareTensor (c.relK X) (c.relK Y) ≫ ·)
      (FM.diagProd_eq (fun z : (Dg c).X.Strata X × (Dg c).X.Strata Y =>
          FA.prodStratum (W := (Dg c).X) d z.1 z.2) (prodStratum_strictMono (D := Dg c) d)
        X.vdim Y.vdim T.vdim (by rw [vdim_prod d]; ring)
        (c.relDiag X) (c.relDiag Y) (c.bdDiag T) (c.prodHom d) (c.relEZ d) (ezR c X Y)).symm

end ImplicitAtlas.Impl.Full.EQ.MFCellRel
end
