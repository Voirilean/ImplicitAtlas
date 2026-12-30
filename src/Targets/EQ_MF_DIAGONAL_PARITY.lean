import ImplicitAtlas.Impl.Full.EQ.FlowLocalization.DiagonalRegular
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Diagram.Basic
import ImplicitAtlas.Impl.Full.FA.ResolutionExistence.Push
import ImplicitAtlas.Impl.Full.EQ.MFDiagonalParity.Main

open CategoryTheory MonoidalCategory
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA
open scoped Classical
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem verify_EQ_MF_DIAGONAL_PARITY :
  (∀ {H : Type} [Group H]
      {X : SimpBase.{0}} {G : Generators.{0,0} X.toSemiBase}
      (E : EquivariantFlowCategoryDiagram X.toSemiBase G H)
      (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A),
    DegenerateDiagonalRegular E A ω →
      (∀ g : H, Even (E.gen.gr g)) ∨ (∀ v, IsEmpty (G.gen v))) ∧
  (∀ {H : Type} [Group H] {R : Type} [CommRing R]
      {X : SimpBase.{0}} {G : Generators.{0,0} X.toSemiBase}
      (E : EquivariantFlowCategoryDiagram X.toSemiBase G H)
      (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
      {n : ℕ} (f : SemiMap (SemiBase.stdSimplex n) X.toSemiBase)
      {W : FModule (SuperComplex R) (Generators.pullback f.toHom G)}
      (c : Resolution.ChainSystemData W FreeResolution.cochainDegree),
    DegenerateDiagonalRegular E A ω →
      (
      (∀ g : H, Even ((ResolutionPullback.diagram E f.toHom).gen.gr g)) ∨
        ((∀ (T U V : FlowTriple (Generators.pullback f.toHom G)), ProdDatum T U V → c.chain U = 0 ∨ c.chain V = 0) ∧
          (∀ (T X : FlowTriple (Generators.pullback f.toHom G)), FaceDatum T X → c.chain X = 0)))) :=
  @ImplicitAtlas.Full.EQ.MFDiagonalParity.proved
