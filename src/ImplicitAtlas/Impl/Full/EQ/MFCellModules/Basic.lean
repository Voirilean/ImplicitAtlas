import ImplicitAtlas.Impl.Full.EQ.MFCellPre.Basic
import ImplicitAtlas.Impl.Full.EQ.MFCellObs.Basic
import ImplicitAtlas.Impl.Full.EQ.MFCellRel.Basic

/-! Pardon, arXiv:1309.2370v6, (7.3.6)--(7.3.8) & §8.7.4: assembly of the
`relative`, `boundary`, and `obstruction` F-modules of an augmented resolution
cell from the relative and obstruction composition laws, together with the two
auxiliary PL-cell / MF-morphism lemmas. -/

noncomputable section
open CategoryTheory MonoidalCategory
open scoped Classical
namespace ImplicitAtlas.Impl.Full.EQ.MFCellModules

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

section Assembly
variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {H : Type} [Group H]
  {E : FA.EquivariantFlowCategoryDiagram Z P H} {A : FA.EquivariantCornerAtlas E}
  {ω : FA.CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R] {n : ℕ}

/-- The `relative`, `boundary`, and `obstruction` F-modules of a cell, with
all isomorphisms, boundary arrow, pinning conditions, and support bounds. -/
theorem cellModules (c : MFCellPreData E A ω R n) : c.CellModulesConclusion :=
  c.conclusion_of_compositions
    (ImplicitAtlas.Impl.Full.EQ.MFCellRel.relCompositions c)
    (ImplicitAtlas.Impl.Full.EQ.MFCellObs.obsCompositions c)

end Assembly

/-- The stratification map of a valid PL-cells datum is surjective. -/
theorem strat_surjective {M : PLCellsData} (h : M.IsPLCells) :
    Function.Surjective M.strat :=
  PLCellsData.IsPLCells.strat_surjective h

/-- Two valid morphisms of face indices with equal index maps and cell maps are equal. -/
theorem hom_ext {I I' : Type} {Y : FaceIndex I} {Y' : FaceIndex I'}
    (hY : Y.Valid) {φ ψ : Y.Hom Y'} (hφ : φ.Valid) (hψ : ψ.Valid)
    (hfun : φ.toFun = ψ.toFun)
    (hcell : ∀ i x, HEq (φ.cellMap i x) (ψ.cellMap i x)) : φ = ψ :=
  FaceIndex.Hom.ext_of_cellMap hY hφ hψ hfun hcell

end ImplicitAtlas.Impl.Full.EQ.MFCellModules
end
