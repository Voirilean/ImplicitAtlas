import ImplicitAtlas.Specs.Full.EL.FloerHomotopy

noncomputable section
namespace ImplicitAtlas.Full.EL
open scoped Manifold ContDiff
example : ∀ (T : FloerTarget), FloerEnd T → FloerEnd T → Type := @FloerRelativeClass
example : ∀ {T : FloerTarget} {p q : FloerEnd T}, FloerCylinderMap T p q → FloerRelativeClass T p q := @floerRelativeClass
example : ∀ {T : FloerTarget} {p q r : FloerEnd T}, FloerRelativeClass T p q → FloerRelativeClass T q r → FloerRelativeClass T p r := @composeFloerClass
example : Prop := @FloerRelativeAnalysis
end ImplicitAtlas.Full.EL
end
