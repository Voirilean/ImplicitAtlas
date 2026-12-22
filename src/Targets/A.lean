import ImplicitAtlas.Impl.Full.EL.FloerCompactify

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full.AN
namespace ImplicitAtlas.Full.EL

example : ∀ {T : FloerTarget} (p : FloerEnd T), Continuous p.loop := @FloerEnd.continuous_loop

example : ∀ {T : FloerTarget} {p q : FloerEnd T} (U : FloerCylinderMap T p q), Continuous U.compactify :=
  @FloerCylinderMap.continuous_compactify

example (T : FloerTarget) (p : FloerEnd T) : C(FloerTime, T.M) := FloerEnd.toLoopSpacePoint p

example (T : FloerTarget) (p q : FloerEnd T) (U : FloerCylinderMap T p q) :
    Path (q.toLoopSpacePoint) (p.toLoopSpacePoint) := U.toLoopSpacePath

example : ∀ {T : FloerTarget} {p q : FloerEnd T} (U : FloerCylinderMap T p q) (s : unitInterval) (t : FloerTime),
    U.toLoopSpacePath s t = U.compactify (t, 2 * (s : ℝ) - 1) := @FloerCylinderMap.toLoopSpacePath_apply

end ImplicitAtlas.Full.EL
end
