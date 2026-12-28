import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Point.Unique
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Point.Inj

/-!
The two point statements of the corner value of the boundary classes (Pardon,
arXiv:1309.2370v6, §4.2 and A.6): values at one interior point determine a class, and the
enlargement of the atlas at a single point is injective.
-/

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Point

open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue

theorem proved : RelValueUniqueStatement ∧ ExtendMapPointInjectiveStatement :=
  ⟨relValueUnique, extendMapPointInjective⟩

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Point
