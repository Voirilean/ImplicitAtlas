import Mathlib
import ImplicitAtlas.Specs.Full.MC.BrokenGradientLines

open Filter Topology
namespace ImplicitAtlas.Full.MC

example {M : Type} [TopologicalSpace M] (u : ℝ → M) (p q : M) :
    lineEnds u p q ↔ Tendsto u atBot (𝓝 p) ∧ Tendsto u atTop (𝓝 q) := Iff.rfl

example {P M : Type} (l l' : ℝ → P) (u u' : ℝ → M) :
    simultaneousShift l l' u u' ↔ ∃ a : ℝ, ∀ t : ℝ, l t = l' (t + a) ∧ u t = u' (t + a) := Iff.rfl

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
    [ChartedSpace E X] {Mc : GW.ClosedSymplectic E X} (J : CompatibleJ Mc) (f : X → ℝ) (n : ℕ)
    (Λ : Type) (σ : MorseTrajectory J f n Λ) : 0 < σ.k := σ.positive

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
    [ChartedSpace E X] {Mc : GW.ClosedSymplectic E X} (J : CompatibleJ Mc) (f : X → ℝ) (n : ℕ)
    (Λ : Type) (σ τ : MorseTrajectory J f n Λ) (h : TrajectoryIso σ τ) : σ.k = τ.k := h.k_eq

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
    [ChartedSpace E X] {Mc : GW.ClosedSymplectic E X} (J : CompatibleJ Mc) (f : X → ℝ) (n : ℕ)
    (Λ : Type) :
    StabilityStatement J f n Λ =
      (IsMorse E f → ∀ σ : MorseTrajectory J f n Λ, Stable σ ↔ ∀ i, ¬ ConstantPiece σ i) := rfl

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
    [ChartedSpace E X] {Mc : GW.ClosedSymplectic E X} (J : CompatibleJ Mc) (f : X → ℝ) (n : ℕ)
    (Λ : Type) (σ : MorseTrajectory J f n Λ) {i : Fin σ.k} (h : ConstantPiece σ i) :
    ¬ Stable σ := not_stable_of_constantPiece h
