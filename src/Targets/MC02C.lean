import Mathlib
import ImplicitAtlas.Specs.Full.MC.WehrheimStatements

open Filter Topology
namespace ImplicitAtlas.Full.MC

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
    [ChartedSpace E X] {Mc : GW.ClosedSymplectic E X} (J : CompatibleJ Mc) (f : X → ℝ) (n : ℕ)
    (Λ : Type) (F : GradientFlow J f) (p q : X × Λ) : Prop := WehrheimStatement J f n Λ F p q

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
    [ChartedSpace E X] {Mc : GW.ClosedSymplectic E X} (J : CompatibleJ Mc) (f : X → ℝ) (n : ℕ)
    (Λ : Type) (p q : X × Λ) : Prop := BrokenPairStatement J f n Λ p q

example (Y : Type) [TopologicalSpace Y] (m k : ℕ) : Set Y := cornerStratum Y m k

example (Y : Type) [TopologicalSpace Y] (m : ℕ) : Prop := CornerDepthStatement Y m
