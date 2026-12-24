import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Symplectic.Basic

open MeasureTheory ImplicitAtlas.Full.AN
open scoped ContDiff Manifold RealInnerProductSpace Topology
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral

theorem verify_PR_ANALYSIS_EL2_ASY_SPEC_SYMP {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [TopologicalSpace F] (I : ModelWithCorners ℝ E F) (hI : Set.range I = Set.univ)
    {M : Type} [TopologicalSpace M] [ChartedSpace F M] [T2Space M] [SecondCountableTopology M]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M} {H : ℝ → M → ℝ}
    {γ : ℝ → M} (G : OrbitFrame σ J H γ V) (hb : ∀ t, Function.Bijective (G.transport t)) :
    ∀ t v w, σ.omega (γ t) (G.frame t (G.transport t v)) (G.frame t (G.transport t w)) =
      σ.omega (γ 0) (G.frame 0 v) (G.frame 0 w) :=
  transportSymplectic I hI G hb
