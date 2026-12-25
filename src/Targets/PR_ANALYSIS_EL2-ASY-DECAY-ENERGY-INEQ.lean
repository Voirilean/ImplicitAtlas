import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Inequality
noncomputable section
open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Manifold RealInnerProductSpace
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
theorem verify_PR_ANALYSIS_EL2_ASY_DECAY_ENERGY_INEQ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (L K : ℝ → V →L[ℝ] V) (B : ℝ × V → V →L[ℝ] V) (Q : ℝ × V → V) (r₀ gap μ : ℝ)
    (hr₀ : 0 < r₀) (hg : 0 < gap) (hμ : μ < 1)
    (hSpec : Continuous L ∧ Continuous K ∧ (∀ t : ℝ, ∀ v : V, ‖L t v‖ = ‖v‖) ∧
      (∀ f : ℝ → V, ContDiff ℝ ∞ f → Function.Periodic f 1 →
        gap^2 * (∫ t : ℝ, ‖f t‖^2 ∂orbitMeasure) ≤ (∫ t : ℝ, ‖(L t (deriv f t) + K t (f t))‖^2 ∂orbitMeasure)) ∧
      (∀ f g : ℝ → V, ContDiff ℝ ∞ f → Function.Periodic f 1 → ContDiff ℝ ∞ g → Function.Periodic g 1 →
        (∫ t : ℝ, ⟪f t, (L t (deriv g t) + K t (g t))⟫ ∂orbitMeasure) =
        (∫ t : ℝ, ⟪(L t (deriv f t) + K t (f t)), g t⟫ ∂orbitMeasure)))
    (hRem : ContDiffOn ℝ ∞ B {p : ℝ × V | ‖p.2‖ < r₀} ∧
      ContDiffOn ℝ ∞ Q {p : ℝ × V | ‖p.2‖ < r₀} ∧
      (∀ v : V, ‖v‖ < r₀ → Function.Periodic (fun t : ℝ => B (t,v)) 1 ∧
        Function.Periodic (fun t : ℝ => Q (t,v)) 1) ∧
      (∀ t : ℝ, B (t,0) = 0 ∧ Q (t,0) = 0 ∧
        fderiv ℝ (fun v : V => Q (t,v)) 0 = 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ r₀ ∧
      ∀ r : CylinderRegion, (∀ a b, r = .finite a b → a < b) →
      ∀ ξ : PlaneCoord → V, (ContinuousOn ξ (cylinderDomain r) ∧
      ContDiffOn ℝ ∞ ξ (interior (cylinderDomain r)) ∧
      (∀ x ∈ cylinderDomain r, ξ (x + planeDir 0) = ξ x ∧ ‖ξ x‖ < ε)) →
      (∀ x ∈ interior (cylinderDomain r),
      fderiv ℝ ξ x (planeDir 1) + L (x 0) (fderiv ℝ ξ x (planeDir 0)) +
      K (x 0) (ξ x) + B (x 0, ξ x) (fderiv ℝ ξ x (planeDir 0)) +
      Q (x 0, ξ x) = 0) →
      (∀ s ∈ interior ({s : ℝ | !₂[0,s] ∈ cylinderDomain r}),
        (2 * max μ (1/2) * gap)^2 * (circleNorm ξ s)^2 ≤ (2 * (∫ t : ℝ, ‖fderiv ℝ ξ !₂[t,s] (planeDir 1)‖^2 ∂orbitMeasure) +
        2 * (∫ t : ℝ, ⟪ξ !₂[t,s], fderiv ℝ (fun x : PlaneCoord =>
          fderiv ℝ ξ x (planeDir 1)) !₂[t,s] (planeDir 1)⟫ ∂orbitMeasure))) :=
  cylinderEnergyLowerBound L K B Q r₀ gap μ hr₀ hg hμ hSpec hRem
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
