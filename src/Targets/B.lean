import ImplicitAtlas.Impl.Full.EL.FloerGluing

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full.AN
namespace ImplicitAtlas.Full.EL

example : ∀ {T : FloerTarget} {p q r : FloerEnd T}, FloerCylinderMap T p q → FloerCylinderMap T q r →
    FloerCylinderMap T p r := @FloerCylinderMap.glue

example : ∀ {T : FloerTarget} {p q r : FloerEnd T} (U : FloerCylinderMap T p q) (V : FloerCylinderMap T q r)
    (t : FloerTime) {ρ : ℝ}, ρ ∈ Set.Ico (-(1:ℝ)) 1 →
    (U.glue V).compactify (t, ρ) = if ρ ≤ 0 then V.compactify (t, 2 * ρ + 1) else U.compactify (t, 2 * ρ - 1) :=
  @FloerCylinderMap.glue_compactify

example : ∀ {T : FloerTarget} {p q r : FloerEnd T} (U : FloerCylinderMap T p q) (V : FloerCylinderMap T q r),
    (U.glue V).toLoopSpacePath = V.toLoopSpacePath.trans U.toLoopSpacePath :=
  @FloerCylinderMap.glue_toLoopSpacePath

end ImplicitAtlas.Full.EL
end
