import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.AN.NewtonPicard
import ImplicitAtlas.Specs.Full.AN.GluingChart

noncomputable section
namespace ImplicitAtlas.Full.AN

example {P M Z : Type} [TopologicalSpace P] [TopologicalSpace M]
    (g : P → M) (p : P) (x : M) (reg : Set M) (a : P → Z) (b : M → Z) :
    projectedChart g p x reg a b ↔
      g p = x ∧ ∃ U : Set P, IsOpen U ∧ p ∈ U ∧ IsOpen (g '' U) ∧ g '' U ⊆ reg ∧
        (∀ t ∈ U, b (g t) = a t) ∧
        ∃ e : ↥U ≃ₜ ↥(g '' U), ∀ t : ↥U, (e t).val = g t.val := Iff.rfl
example (μ gap s N l r : ℝ) : cylinderBound μ gap s N l r =
    Real.exp (-μ * gap * s) * l + Real.exp (-μ * gap * (N - s)) * r := rfl
example {W Y P U E : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E] (f : P → GluingFiber) (F₀ : W → Y)
    (pre : ∀ p, BasedDirections F₀ → (f p).X) (T : ∀ p, (f p).H →L[ℝ] (f p).X)
    (r : GluingReadout f U E) (p : P) (κ : BasedDirections F₀) :
    gluingMap f F₀ pre T r (p, κ) =
      (p, r.exp p (correctedKernelVector f F₀ pre T p κ),
        r.e₀ + r.proj p (correctedKernelVector f F₀ pre T p κ)) := rfl
example {Q M : Type} [TopologicalSpace Q] [TopologicalSpace M] (g : Q → M) (q₀ : Q) (S : Set M) :
    MapsNeighborhoodInto g q₀ S ↔ ∃ O : Set Q, IsOpen O ∧ q₀ ∈ O ∧ ∀ q ∈ O, g q ∈ S := Iff.rfl
example {Q M Z : Type} [TopologicalSpace Q] [TopologicalSpace M] (g : Q → M) (q₀ : Q)
    (reg : Set M) (a : Q → Z) (b : M → Z) :
    GluingChartHypotheses g q₀ reg a b ↔
      (∃ K : Set Q, IsCompact K ∧ q₀ ∈ interior K ∧ ContinuousOn g K ∧ Set.InjOn g K) ∧
      CoversNeighborhoods g q₀ ∧ MapsNeighborhoodInto g q₀ reg ∧
      CommutesWithProjectionOnNeighborhood g q₀ a b := Iff.rfl
example {Q M Z : Type} [TopologicalSpace Q] [TopologicalSpace M] (g : Q → M) (q₀ : Q)
    (reg : Set M) (a : Q → Z) (b : M → Z) (h : GluingChartHypotheses' g q₀ reg a b) :
    InjectiveOnNeighborhood g q₀ := h.2.1

end ImplicitAtlas.Full.AN
end
