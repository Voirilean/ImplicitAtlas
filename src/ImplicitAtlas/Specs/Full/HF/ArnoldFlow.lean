import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.HF.CappedOrbits
/-!
# Pardon Corollary 10.7.3: one-period and globally periodicized flow

The coordinate criterion only compares the derivative of time one at a
fixed point in the *same* chart on source and target.
`periodLoop` is the arg/(2π) parametrization of a global evolution.
`Flow` in HF01 is only constrained on [0,1]; the globally periodicized
representative must be constructed, not assumed to coincide with its
arbitrary negative values. The actual construction and consequences,
including chart invariance, compact isolated fixed points and ordinary
Morse Betti finiteness, are in `Impl/Full/HF/ArnoldFlow`.
-/
noncomputable section
open scoped Classical Manifold Topology ContDiff
namespace ImplicitAtlas.Full.HF

/-- Nondegeneracy of the time-one fixed points in common local coordinates. -/
def timeOneRegular (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M] [ChartedSpace E M]
    (flow : ℝ → M → M) : Prop :=
  ∀ x : M, flow 1 x = x → ∀ v : E,
    fderiv ℝ (fun y : E => chartAt E x (flow 1 ((chartAt E x).symm y))) (chartAt E x x) v = v → v = 0
/-- A circle representative, including negative time when arg is negative. -/
def periodLoop {X : Type} (flow : ℝ → X → X) (x : X) (z : LoopCircle) : X :=
  flow (Complex.arg z.val / (2 * Real.pi)) x
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}

/-- Contract required of the true two-sided Hamiltonian flow. -/
def HF08GlobalExtension {H : Hamiltonian M} (F : Flow H) (flow : ℝ → X → X) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) 1, flow t = F.evolution t) ∧
  ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
    (fun p : ℝ × X => flow p.1 p.2) ∧
  (∀ x t, AN.IsFloerSolutionAt M.symp H.value (fun s => flow s x) t) ∧
  (∀ x t, flow (t+1) x = flow t (F.evolution 1 x)) ∧
  ∀ x, timeOne F x = x → periodLoop flow x = flowLoop F x
/-- Unique extension is a conclusion, not a hypothesis on the original HF01 data. -/
def HF08GlobalFlowStatement (M : GW.ClosedSymplectic E X) : Prop :=
  ∀ (H : Hamiltonian M) (F : Flow H), ∃! flow : ℝ → X → X, HF08GlobalExtension F flow
/-- Total unreduced rational Betti number in degrees zero through dim M. -/
def HF08BettiSum (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Type) [TopologicalSpace X] : ℕ :=
  ∑ k ∈ Finset.range (Module.finrank ℝ E + 1), Module.finrank ℚ (VFC.HQ k X)
/-- Finiteness and high-degree vanishing; not definitionally true of all spaces. -/
def HF08BettiFinite (M : GW.ClosedSymplectic E X) : Prop :=
  (∀ k : ℕ, FiniteDimensional ℚ (VFC.HQ k X)) ∧
  ∀ k : ℕ, Module.finrank ℝ E < k → Subsingleton (VFC.HQ k X)
/-- The intrinsic and same-chart definitions agree; proved in Coordinates.lean. -/
def HF08CoordinateRegularity [FiniteDimensional ℝ E] (M : GW.ClosedSymplectic E X) : Prop :=
  ∀ (H : Hamiltonian M) (F : Flow H), Regular F ↔ timeOneRegular E F.evolution

end ImplicitAtlas.Full.HF
end

