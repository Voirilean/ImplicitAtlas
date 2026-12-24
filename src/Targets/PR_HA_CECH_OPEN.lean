import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.OpenBasics.Proof
open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR
namespace ImplicitAtlas.Full.XP
theorem verify_pr_ha_cech_open :
    ∀ {R X : Type} [CommRing R] [TopologicalSpace X] [T2Space X],
      (∀ [IsEmpty X], EmptyCoverFinalStatement X ∧ EmptySpaceStatement R X) ∧
      (∀ F : OpenModule R X, CechComplexStatement F) ∧
      (∀ [CompactSpace X] (F : OpenModule R X),
          CompactRefinementStatement X ∧ FiniteCoversStatement F ∧ CompactSupportsStatement F) :=
  cech_open_basics
end ImplicitAtlas.Full.XP
