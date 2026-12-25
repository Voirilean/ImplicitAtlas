import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Geometry.Basic

/-!
# Coordinate invariance of the pulled-back coefficients

Pardon, arXiv:1309.2370v6, C.11.4.  The coefficient and the residual of the equation written in a
moving tangent chart are pulled back by the inverse of the vertical derivative; a change of the
tangent chart cancels exactly.  The derivative of a map into the manifold read in a fixed chart is
given by the chain rule.  No local constancy of the preferred charts is used.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay

open scoped ContDiff Manifold

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

/-- Changes to a tangent chart cancel after inverting the vertical derivative. -/
theorem inverse_chart_cancel (D : E ≃L[ℝ] E) (F : V →L[ℝ] E)
    (hF : Function.Bijective F) (w : E) :
    (D.toContinuousLinearMap.comp F).inverse (D w) = F.inverse w := by
  let e : V ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (F : V →ₗ[ℝ] E) hF).toContinuousLinearEquiv
  have h1 : F = (e : V →L[ℝ] E) := by
    ext v
    rfl
  have h2 : D.toContinuousLinearMap.comp F = ((e.trans D : V ≃L[ℝ] E) : V →L[ℝ] E) := by
    ext v
    rfl
  rw [h2, h1, ContinuousLinearMap.inverse_equiv, ContinuousLinearMap.inverse_equiv]
  show e.symm (D.symm (D w)) = e.symm w
  rw [D.symm_apply_apply]

/-- The leading pulled-back complex structure is invariant under changing the moving tangent
coordinate.  No continuity of the coordinate change is needed. -/
theorem invariant_conjugate (D : E ≃L[ℝ] E) (F : V →L[ℝ] E)
    (hF : Function.Bijective F) (J₀ : E →L[ℝ] E) (v : V) :
    (D.toContinuousLinearMap.comp F).inverse
      (((D.toContinuousLinearMap.comp J₀).comp D.symm.toContinuousLinearMap)
        ((D.toContinuousLinearMap.comp F) v)) =
      F.inverse (J₀ (F v)) := by
  have h : ((D.toContinuousLinearMap.comp J₀).comp D.symm.toContinuousLinearMap)
      ((D.toContinuousLinearMap.comp F) v) = D (J₀ (F v)) := by
    show D (J₀ (D.symm (D (F v)))) = D (J₀ (F v))
    rw [D.symm_apply_apply]
  rw [h, inverse_chart_cancel D F hF]

/-- The lower-order residual has the same cancellation, including both the time derivative and
the Hamiltonian vector field. -/
theorem invariant_residual (D : E ≃L[ℝ] E) (F : V →L[ℝ] E)
    (hF : Function.Bijective F) (J₀ : E →L[ℝ] E) (t x : E) :
    (D.toContinuousLinearMap.comp F).inverse
      (((D.toContinuousLinearMap.comp J₀).comp D.symm.toContinuousLinearMap) (D t - D x)) =
      F.inverse (J₀ (t - x)) := by
  have h : ((D.toContinuousLinearMap.comp J₀).comp D.symm.toContinuousLinearMap) (D t - D x) =
      D (J₀ (t - x)) := by
    show D (J₀ (D.symm (D t - D x))) = D (J₀ (t - x))
    rw [← map_sub D, D.symm_apply_apply]
  rw [h, inverse_chart_cancel D F hF]

variable {F : Type} [TopologicalSpace F] (I : ModelWithCorners ℝ E F)
    {M : Type} [TopologicalSpace M] [ChartedSpace F M]
    [I.Boundaryless] [IsManifold I ∞ M]

/-- The derivative in a moving tangent representation compared with a fixed chart around the
image, by the chain rule. -/
theorem fixedChart_derivative (a : M) (f : V → M) (v : V)
    (hf : MDifferentiableAt 𝓘(ℝ, V) I f v)
    (ha : f v ∈ (extChartAt I a).source) :
    fderiv ℝ (extChartAt I a ∘ f) v =
      (Spectral.chartEquiv I a ha).toContinuousLinearMap.comp (mfderiv 𝓘(ℝ, V) I f v) := by
  have hc : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I a) (f v) :=
    Transport.mdifferentiableAt_chart a ha
  rw [← mfderiv_eq_fderiv, mfderiv_comp v hc hf]
  rfl

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
