import Mathlib
import ImplicitAtlas.Specs.Full.EL.EndSpectrum
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Gap.Inverse

open MeasureTheory ImplicitAtlas.Full.EL
open scoped RealInnerProductSpace Topology
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral

theorem verify_PR_ANALYSIS_EL2_ASY_GAP_INVERSE {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] (A : OrbitOperator V)
    (hs : OrbitSelfAdjoint A) (hi : Function.Injective A)
    (hcompact : ∀ (u : ℕ → ↥(orbitH1 V)),
      (∃ B : ℝ, ∀ n, ‖(u n).val‖ + ‖A (u n)‖ ≤ B) →
      ∃ (y : OrbitL2 V) (φ : ℕ → ℕ), StrictMono φ ∧
        Filter.Tendsto (fun n => (u (φ n)).val) Filter.atTop (𝓝 y)) : ∃ T : OrbitL2 V →L[ℝ] OrbitL2 V,
    (∀ y : OrbitL2 V, ∃ u : ↥(orbitH1 V), A u = y ∧ u.val = T y) ∧
    (∀ u : ↥(orbitH1 V), T (A u) = u.val) ∧
    (∀ y z : OrbitL2 V, ⟪T y, z⟫ = ⟪y, T z⟫) ∧ T ≠ 0 ∧
    (∀ f : ℕ → OrbitL2 V, (∀ n, ‖f n‖ ≤ 1) →
      ∃ (y : OrbitL2 V) (φ : ℕ → ℕ), StrictMono φ ∧
        Filter.Tendsto (fun n => T (f (φ n))) Filter.atTop (𝓝 y)) :=
  compactInverseOfGraph A hs hi hcompact
