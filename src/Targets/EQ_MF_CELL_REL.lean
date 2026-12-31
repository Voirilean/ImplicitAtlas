import ImplicitAtlas.Specs.Full.EQ.LocalizationStatement
import ImplicitAtlas.Impl.Full.EQ.MFCellPre.Basic
import ImplicitAtlas.Impl.Full.EQ.MFCellRel.Basic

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

theorem verify_EQ_MF_CELL_REL : c.RelCompositions :=
  ImplicitAtlas.Impl.Full.EQ.MFCellRel.relCompositions c

end Verify
