import Mathlib

/-! Pure topology used by the broken-trajectory space; kept free of the geometric imports. -/

namespace ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Topo

/-- A compact space charted on a finite dimensional real normed space is second countable. -/
theorem secondCountable_charted (E X : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [ChartedSpace E X] [CompactSpace X] :
    SecondCountableTopology X := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  exact ChartedSpace.secondCountable_of_sigmaCompact E X

end ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Topo
