import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Inequality.VelocityStep
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Inequality.AccelerationStep

/-!
# The energy inequality on one slice (Pardon (C.11.6)–(C.11.9), p. 189)

Combining the velocity estimate and the second order estimate with the spectral gap bounds
`2 ‖∂ₛ f‖² + 2 ⟪f, ∂ₛ∂ₛ f⟫` from below by `(2 max (μ, 1/2) gap)² ‖f‖²` on small tubes.
-/

noncomputable section
open MeasureTheory Set
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Manifold RealInnerProductSpace

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.EnergyIneq

/-- The lower bound for the second derivative of the slice energy, with a uniform `ε`. -/
theorem sliceEnergyLowerBound {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (L K : ℝ → V →L[ℝ] V)
    (B : ℝ × V → V →L[ℝ] V) (Q : ℝ × V → V) (r₀ gap μ c : ℝ) (hr₀ : 0 < r₀) (hg : 0 < gap)
    (hμ : μ < 1) (hc : RemainderBounds B Q r₀ c) (hL : ∀ t : ℝ, ∀ v : V, ‖L t v‖ = ‖v‖)
    (hK : Continuous K)
    (hspec : ∀ f : ℝ → V, ContDiff ℝ ∞ f → Function.Periodic f 1 →
      gap ^ 2 * orbitEnergy f ≤ orbitEnergy (orbitT L K f))
    (hsymm : ∀ f g : ℝ → V, ContDiff ℝ ∞ f → Function.Periodic f 1 →
      ContDiff ℝ ∞ g → Function.Periodic g 1 →
      (∫ t : ℝ, ⟪f t, orbitT L K g t⟫ ∂orbitMeasure) =
        (∫ t : ℝ, ⟪orbitT L K f t, g t⟫ ∂orbitMeasure))
    (hB : ContDiffOn ℝ ∞ B {p : ℝ × V | ‖p.2‖ < r₀} ∧
      ∀ v : V, ‖v‖ < r₀ → Function.Periodic (fun t : ℝ => B (t,v)) 1)
    (hQ : ContDiffOn ℝ ∞ Q {p : ℝ × V | ‖p.2‖ < r₀}) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ r₀ ∧
      ∀ f g w : ℝ → V, ContDiff ℝ ∞ f → Function.Periodic f 1 →
      ContDiff ℝ ∞ g → Function.Periodic g 1 →
      (∀ t : ℝ, g t + orbitT L K f t + B (t, f t) (deriv f t) + Q (t, f t) = 0) →
      (∀ t : ℝ, w t + orbitT L K g t + (fderiv ℝ B (t, f t) (0, g t)) (deriv f t) +
        B (t, f t) (deriv g t) + fderiv ℝ Q (t, f t) (0, g t) = 0) →
      (∀ t : ℝ, ‖f t‖ < ε) →
      (2 * max μ (1/2) * gap) ^ 2 * orbitEnergy f ≤
        2 * orbitEnergy g + 2 * (∫ t : ℝ, ⟪f t, w t⟫ ∂orbitMeasure) := by
  obtain ⟨κ₁, hκ₁, hvel⟩ := c117_velocity L K B Q gap r₀ c hg hc hL hK hspec
  obtain ⟨κ₂, hκ₂, hacc⟩ :=
    c1189_acceleration L K B Q gap r₀ c hr₀ hg hc hL hK hspec hsymm hB hQ
  set m : ℝ := max μ (1/2) with hm
  have hm0 : (1/2 : ℝ) ≤ m := le_max_right _ _
  have hm1 : m < 1 := max_lt hμ (by norm_num)
  have hgap : 0 < 1 - m ^ 2 := by nlinarith
  set d : ℝ := 2 * (κ₁ + κ₂ + 1) with hd
  have hd0 : 0 < d := by positivity
  set ε : ℝ := min (r₀ / 2) ((1 - m ^ 2) / d) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (div_pos hgap hd0)
  have hε1 : ε ≤ r₀ / 2 := min_le_left _ _
  have hε2 : ε * d ≤ 1 - m ^ 2 := (le_div_iff₀ hd0).1 (min_le_right _ _)
  refine ⟨ε, hε0, hε1.trans (by linarith), ?_⟩
  intro f g w hfs hfp hgs hgp heq1 heq2 hfε
  have hv := (hvel ε hε0 hε1 f g hfs hfp hgs hgp heq1 hfε).2
  have ha := hacc ε hε0 hε1 f g w hfs hfp hgs hgp heq1 heq2 hfε
  have hs := hspec f hfs hfp
  have hET : 0 ≤ orbitEnergy (orbitT L K f) := integral_nonneg fun t => sq_nonneg _
  have hv' : (1 - 2 * κ₁ * ε) * orbitEnergy (orbitT L K f) ≤ orbitEnergy g := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hET) hv
    have h2 : 0 ≤ κ₁ * ε := mul_nonneg hκ₁ hε0.le
    by_cases h : 0 ≤ 1 - κ₁ * ε
    · rw [max_eq_right h]
      nlinarith [sq_nonneg (κ₁ * ε)]
    · rw [max_eq_left (le_of_lt (not_le.1 h))]
      nlinarith
  have hcoef : m ^ 2 ≤ 1 - κ₁ * ε - κ₂ * ε / 2 := by
    have h1 : 0 ≤ κ₁ * ε := mul_nonneg hκ₁ hε0.le
    have h2 : 0 ≤ κ₂ * ε := mul_nonneg hκ₂ hε0.le
    have h3 : ε * d = 2 * (κ₁ * ε) + 2 * (κ₂ * ε) + 2 * ε := by
      rw [hd]
      ring
    linarith
  have h4 : m ^ 2 * orbitEnergy (orbitT L K f) ≤
      (1 - κ₁ * ε - κ₂ * ε / 2) * orbitEnergy (orbitT L K f) :=
    mul_le_mul_of_nonneg_right hcoef hET
  have h5 : m ^ 2 * (gap ^ 2 * orbitEnergy f) ≤ m ^ 2 * orbitEnergy (orbitT L K f) :=
    mul_le_mul_of_nonneg_left hs (sq_nonneg _)
  have e1 : (2 * m * gap) ^ 2 * orbitEnergy f = 4 * (m ^ 2 * (gap ^ 2 * orbitEnergy f)) := by ring
  have e2 : 4 * ((1 - κ₁ * ε - κ₂ * ε / 2) * orbitEnergy (orbitT L K f)) =
      2 * ((1 - 2 * κ₁ * ε) * orbitEnergy (orbitT L K f)) +
        2 * ((1 - κ₂ * ε) * orbitEnergy (orbitT L K f)) := by ring
  rw [e1]
  linarith

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.EnergyIneq
