import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Subatlas.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Shrink.Basic

/-!
# §5.2 lifted invariance: independence of choices, subatlases and shrinkings

Assembly of the three children `Independence`, `Subatlas` and `Shrink`.
-/

open CategoryTheory TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices

theorem proved :
    ∀ (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
      (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R) [CompactSpace ↥A.boundary]
      (I : VirtualInput A R h O), IndependenceStatement I ∧ LiftedSubatlasStatement A R h O ∧
      LiftedShrinkStatement A R h O := by
  intro R _ X _ _ _ ι _ _ d A h O _ I
  exact ⟨Independence.proved.2 R A h O I, Subatlas.proved R A h O I, Shrink.proved R A h O I⟩

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices
