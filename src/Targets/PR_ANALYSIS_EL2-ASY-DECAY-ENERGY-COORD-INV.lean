import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Coordinates.Invariant

noncomputable section
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Manifold
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

/-- Changes to a tangent chart cancel after inverting the vertical derivative. -/
theorem verify_inverse_chart_cancel (D : E ≃L[ℝ] E) (F : V →L[ℝ] E)
    (hF : Function.Bijective F) (w : E) :
    (D.toContinuousLinearMap.comp F).inverse (D w) = F.inverse w := inverse_chart_cancel D F hF w

/-- The leading pulled-back complex structure is invariant under changing the
moving tangent coordinate. No continuity of the coordinate change is needed. -/
theorem verify_invariant_conjugate (D : E ≃L[ℝ] E) (F : V →L[ℝ] E)
    (hF : Function.Bijective F) (J₀ : E →L[ℝ] E) (v : V) :
    (D.toContinuousLinearMap.comp F).inverse
      (((D.toContinuousLinearMap.comp J₀).comp D.symm.toContinuousLinearMap)
        ((D.toContinuousLinearMap.comp F) v)) =
      F.inverse (J₀ (F v)) := invariant_conjugate D F hF J₀ v

/-- The lower-order residual has the same cancellation, including both the
time derivative and the Hamiltonian vector field. -/
theorem verify_invariant_residual (D : E ≃L[ℝ] E) (F : V →L[ℝ] E)
    (hF : Function.Bijective F) (J₀ : E →L[ℝ] E) (t x : E) :
    (D.toContinuousLinearMap.comp F).inverse
      (((D.toContinuousLinearMap.comp J₀).comp D.symm.toContinuousLinearMap) (D t - D x)) =
      F.inverse (J₀ (t-x)) := invariant_residual D F hF J₀ t x

variable {F : Type} [TopologicalSpace F] (I : ModelWithCorners ℝ E F)
    {M : Type} [TopologicalSpace M] [ChartedSpace F M]
    [I.Boundaryless] [IsManifold I ∞ M]

/-- Compare the actual mfderiv in the moving tangent representation with a
fixed chart around its image, by the chain rule. -/
theorem verify_fixedChart_derivative (a : M) (f : V → M) (v : V)
    (hf : MDifferentiableAt 𝓘(ℝ,V) I f v)
    (ha : f v ∈ (extChartAt I a).source) :
    fderiv ℝ (extChartAt I a ∘ f) v =
      (Spectral.chartEquiv I a ha).toContinuousLinearMap.comp (mfderiv 𝓘(ℝ,V) I f v) := fixedChart_derivative I a f v hf ha

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
