import ImplicitAtlas.Specs.Full.EL.FloerWeightedMaps

noncomputable section
namespace ImplicitAtlas.Full.EL
open scoped Manifold ContDiff
example : FloerCylinderInput → Prop := @IsFloerWeightedMap
example : Type 1 := @FloerOperatorDatum
example : FloerOperatorDatum → FloerCylinderInput := @FloerOperatorDatum.raw
example : ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ), TopologicalSpace {x : FloerOperatorDatum // x.raw.target = T ∧ HEq x.raw.p p ∧ HEq x.raw.q q ∧ x.raw.k = k ∧ x.raw.δ = δ} := @FloerOperatorTopology
example : Prop := @FloerMapAnalysis
end ImplicitAtlas.Full.EL
end
