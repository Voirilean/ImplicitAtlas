import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Adjoint.Coefficients

noncomputable section
open MeasureTheory Filter ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic
open scoped ContDiff Manifold RealInnerProductSpace Topology
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral

theorem verify_PR_ANALYSIS_EL2_ASY_SPEC_SELF_COEFF {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [TopologicalSpace F] (I : ModelWithCorners ℝ E F) (hI : Set.range I = Set.univ)
    {M : Type} [TopologicalSpace M] [ChartedSpace F M] [T2Space M] [SecondCountableTopology M]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M} {H : ℝ → M → ℝ}
    {γ : ℝ → M} (G : OrbitFrame σ J H γ V) (hb : ∀ t, Function.Bijective (G.transport t)) :
    let C : ℝ → V →L[ℝ] V := fun t => (G.frame t).symm.toContinuousLinearMap.comp
      ((J.endo (γ t)).comp (G.frame t).toContinuousLinearMap)
    let P : ℝ → V →L[ℝ] V := G.transport
    let K : ℝ → V →L[ℝ] V := fun t => (deriv P t).comp (P t).inverse
    ContDiff ℝ ∞ C ∧ Function.Periodic C 1 ∧ Continuous K ∧
      (∀ t x, C t (C t x) = -x) ∧
      (∀ t x y, ⟪C t x, y⟫ = -⟪x, C t y⟫) ∧
      (∀ t x y, ⟪K t x, C t y⟫ = -⟪x, deriv C t y + C t (K t y)⟫) :=
  adjointCoefficients I hI G hb
