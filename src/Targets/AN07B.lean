import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.AN.WeightedSobolev
import ImplicitAtlas.Specs.Full.AN.GluingChart
import ImplicitAtlas.Specs.Full.AN.NeckDecay

open Filter MeasureTheory Topology
noncomputable section
namespace ImplicitAtlas.Full.AN

example (n : ℕ) (a b : EuclideanSpace ℝ (Fin n)) : Jstd n (a, b) = (-b, a) := rfl
example (n : ℕ) (u : ℝ × ℝ → NeckTarget n) (R : ℝ) : neckBoundaryEnergy n u R =
    (∫ t in Set.Icc 0 1, ‖fderiv ℝ u (-R, t) (0, 1)‖ ^ 2) +
      ∫ t in Set.Icc 0 1, ‖fderiv ℝ u (R, t) (0, 1)‖ ^ 2 := rfl
example (n : ℕ) (J : NeckTarget n → (NeckTarget n →L[ℝ] NeckTarget n)) (ε : ℝ) :
    ACStructureNear n J ε ↔
      (∀ x v, J x (J x v) = -v) ∧ ContDiff ℝ ⊤ J ∧ ∀ x : NeckTarget n, ‖x‖ < 1 →
        ‖J x - Jstd n‖ ≤ ε ∧ ‖iteratedFDeriv ℝ 1 J x‖ ≤ ε ∧ ‖iteratedFDeriv ℝ 2 J x‖ ≤ ε := Iff.rfl
example (n : ℕ) (J : NeckTarget n → (NeckTarget n →L[ℝ] NeckTarget n)) (u : ℝ × ℝ → NeckTarget n) :
    IsHolomorphicNeck n J u ↔ ContDiff ℝ ⊤ u ∧ (∀ s t, u (s, t + 1) = u (s, t)) ∧
      (∀ s t, ‖u (s, t)‖ < 1) ∧
      ∀ s t, fderiv ℝ u (s, t) (0, 1) = J (u (s, t)) (fderiv ℝ u (s, t) (1, 0)) := Iff.rfl
example (n : ℕ) : Prop := NeckDecayStatement n
example : Prop := NeckDecayBridgesConvergence
example : Prop := AsymptoticGapPositive
example {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (J Γ : ℝ → (V →L[ℝ] V)) (ξ : ℝ → V) (t : ℝ) :
    asymptoticOperator J Γ ξ t = J t (deriv ξ t + Γ t (ξ t)) := rfl
example {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (J Γ : ℝ → (V →L[ℝ] V)) :
    NonDegenerate J Γ ↔ ∀ ξ : ℝ → V, PeriodicSmooth ξ → asymptoticOperator J Γ ξ = 0 → ξ = 0 := Iff.rfl
example {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (ξ : ℝ × ℝ → V) (μ δ : ℝ) (k : ℕ) (c N : ℝ) :
    HasIntervalDecay ξ μ δ k c N ↔ ∀ t s : ℝ, 1 ≤ s → s ≤ N - 1 → ‖iteratedFDeriv ℝ k ξ (t, s)‖ ≤
      c * cylinderBound μ δ s N (cylinderL2Norm (fun t' => ξ (t', 0))) (cylinderL2Norm (fun t' => ξ (t', N))) :=
  Iff.rfl
example : Prop := ConnectingCylinderDecay ℝ

end ImplicitAtlas.Full.AN
end
