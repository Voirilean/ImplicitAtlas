import ImplicitAtlas.Specs.Full.HF.CappedGeometrySplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Cover.DeckAction

/-!
# Entry point for `XT3_HF_CAP_COVER` (`CoverStep`)

Assembles `ImplicitAtlas.Full.HF.CappedGeometrySplit.CoverStep` (Pardon arXiv:1309.2370v6,
Def. 10.1.1, p. 101): for every closed symplectic manifold `M : GW.ClosedSymplectic E X`,
`CappedLoop.base` is a surjective covering map equipped with a continuous, free, fiber-transitive
deck-transformation action of `sphereGroup D x` characterized by `Recaps` and preserving `orbitODE`.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.CappedGeometrySplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Cover

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Cover.Basic

theorem proved : CoverStep := by
  intro _hCont hST E _ _ _ X _ _ M D x
  haveI : Nonempty X := ⟨x⟩
  have hSI : SphereImageStatement X := (hST X).1
  obtain ⟨R⟩ := exists_diagonalRetract E X M
  refine ⟨isCoveringMap_base hSI D R, projection_onto D, deckAction hSI D x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun a p q => deckAction_eq_iff hSI D x a p q
  · exact fun a => continuous_deckAction hSI D x R a
  · exact fun p => deckAction_zero hSI D x p
  · exact fun a b p => deckAction_add hSI D x a b p
  · exact fun a p h => deckAction_free hSI D x a p h
  · exact fun p q => deckAction_transitive hSI D x p q
  · exact fun H a p => deckAction_orbitODE hSI D x H a p

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Cover.Basic
end
