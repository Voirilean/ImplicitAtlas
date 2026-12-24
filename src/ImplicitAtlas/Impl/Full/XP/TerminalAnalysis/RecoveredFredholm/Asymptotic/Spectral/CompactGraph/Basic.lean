import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Angular.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.CompactGraph.DerivativeBound
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.CompactGraph.Rellich

open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic
open scoped ContDiff Manifold RealInnerProductSpace Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral
theorem compactGraphEstimate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [TopologicalSpace F] (I : ModelWithCorners ℝ E F) (hI : Set.range I = Set.univ)
    {M : Type} [TopologicalSpace M] [ChartedSpace F M] [T2Space M] [SecondCountableTopology M]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M} {H : ℝ → M → ℝ}
    {γ : ℝ → M} (G : OrbitFrame σ J H γ V) (hb : ∀ t, Function.Bijective (G.transport t)) : ∀ A : OrbitOperator V, G.isAsymptoticOperator A →
      ∀ (u : ℕ → ↥(orbitH1 V)),
      (∃ B : ℝ, ∀ n, ‖(u n).val‖ + ‖A (u n)‖ ≤ B) →
      ∃ (y : OrbitL2 V) (φ : ℕ → ℕ), StrictMono φ ∧
        Filter.Tendsto (fun n => (u (φ n)).val) Filter.atTop (𝓝 y) := by
  intro A hA u hu
  obtain ⟨C,hC,hDer⟩ := graphDerivativeBound I hI G hb A hA
  obtain ⟨B,hB⟩ := hu
  have hb1 : ∀ n : ℕ, ‖(u n).val‖ ≤ B := fun n =>
    (le_add_of_nonneg_right (norm_nonneg (A (u n)))).trans (hB n)
  have hb2 : ∀ n : ℕ, ‖Angular.der (u n)‖ ≤ C * B := fun n =>
    (hDer (u n)).trans (mul_le_mul_of_nonneg_left (hB n) hC.le)
  exact periodicRellich (fun n => (u n).val) (fun n => Angular.der (u n))
    (fun n => Angular.der_spec (u n)) ⟨B,hb1⟩ ⟨C*B,hb2⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral
