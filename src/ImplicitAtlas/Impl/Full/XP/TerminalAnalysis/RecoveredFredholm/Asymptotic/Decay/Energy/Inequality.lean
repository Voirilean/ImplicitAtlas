import Mathlib
import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Inequality.Taylor
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Inequality.Slice
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Inequality.DerivedEquation
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Inequality.SliceEstimate

/-!
# The energy inequality on a small cylinder (Pardon (C.11.7)–(C.11.9), p. 189)

Assembly card.  The uniform Taylor bounds for the remainder terms are produced from smoothness
and vanishing at the origin by `EnergyIneq.remainderBounds_exist`; the slice estimate
`EnergyIneq.sliceEnergyLowerBound` is then applied on each interior slice `t ↦ ξ !₂[t,s]`.
The undifferentiated and the `s`-differentiated equations on the slice are read off from the
cylinder equation and `EnergyIneq.derivedEquation`, with the derivative identities and the
Clairaut symmetry supplied by `EnergyIneq.slice_smooth`.  The threshold `ε` is uniform over all
cylinder lengths.
-/

noncomputable section
open MeasureTheory Set
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Manifold RealInnerProductSpace

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay

/-- **C.11.7–9.**  On a small cylinder, for every smooth periodic solution `ξ` of the perturbed
linear equation, the quantity `2 ‖∂₁ ξ‖² + 2 ⟪ξ, ∂₁∂₁ ξ⟫` integrated along each interior slice
controls `(2 max (μ, 1/2) gap)²` times the squared `L²`-norm of the slice, with a threshold `ε`
that is uniform over all cylinder lengths. -/
theorem cylinderEnergyLowerBound {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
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
          fderiv ℝ ξ x (planeDir 1)) !₂[t,s] (planeDir 1)⟫ ∂orbitMeasure))) := by
  obtain ⟨-, hCK, hL, hspec, hsymm⟩ := hSpec
  obtain ⟨hB, hQ, hper, hzero⟩ := hRem
  -- Uniform Taylor bounds for the remainder terms on the half-ball.
  obtain ⟨c, hc⟩ := EnergyIneq.remainderBounds_exist B Q r₀ hr₀ ⟨hB, hQ, hzero⟩
  -- The energy inequality on a single slice, with a uniform threshold `ε`.
  obtain ⟨ε, hε0, hε1, hbound⟩ :=
    EnergyIneq.sliceEnergyLowerBound L K B Q r₀ gap μ c hr₀ hg hμ hc hL hCK hspec hsymm
      ⟨hB, fun v hv => (hper v hv).1⟩ hQ
  refine ⟨ε, hε0, hε1, ?_⟩
  intro r _ ξ hξ' hpde s hs
  obtain ⟨-, hξ, hsmall⟩ := hξ'
  have hmem : ∀ t : ℝ, !₂[t,s] ∈ interior (cylinderDomain r) := fun t =>
    EnergyIneq.slice_interior r s t hs
  have hfε : ∀ t : ℝ, ‖ξ !₂[t,s]‖ < ε := fun t => (hsmall !₂[t,s] (interior_subset (hmem t))).2
  obtain ⟨⟨hfs, hfp, hgs, hgp, -, -⟩, hd0f, hdgf, hclf⟩ :=
    EnergyIneq.slice_smooth r ξ hξ (fun x hx => (hsmall x hx).1) hs
  have hd0 : ∀ t : ℝ, deriv (fun t : ℝ => ξ !₂[t,s]) t = fderiv ℝ ξ !₂[t,s] (planeDir 0) :=
    fun t => congrFun hd0f t
  have hdg : ∀ t : ℝ, deriv (fun t : ℝ => fderiv ℝ ξ !₂[t,s] (planeDir 1)) t =
      fderiv ℝ (fun y => fderiv ℝ ξ y (planeDir 1)) !₂[t,s] (planeDir 0) := fun t => congrFun hdgf t
  have hcl : ∀ t : ℝ, fderiv ℝ (fun y => fderiv ℝ ξ y (planeDir 0)) !₂[t,s] (planeDir 1) =
      fderiv ℝ (fun y => fderiv ℝ ξ y (planeDir 1)) !₂[t,s] (planeDir 0) := fun t => congrFun hclf t
  have h0 : ∀ t : ℝ, (!₂[t,s] : PlaneCoord) 0 = t := fun t => by simp
  have h5 : ∀ a b c d e : V, a + b + c + d + e = a + (b + c) + d + e := by
    intro a b c d e; abel
  have h6 : ∀ a b c d e f : V, a + b + c + d + e + f = a + (b + c) + d + e + f := by
    intro a b c d e f; abel
  -- The equation on the slice, in the shape required by `sliceEnergyLowerBound`.
  have heq1 : ∀ t : ℝ,
      fderiv ℝ ξ !₂[t,s] (planeDir 1) + EnergyIneq.orbitT L K (fun t => ξ !₂[t,s]) t +
        B (t, ξ !₂[t,s]) (deriv (fun t => ξ !₂[t,s]) t) + Q (t, ξ !₂[t,s]) = 0 := by
    intro t
    have h := hpde !₂[t,s] (hmem t)
    rw [h0 t, ← hd0 t, h5] at h
    exact h
  -- The `s`-differentiated equation on the slice (Clairaut swaps the mixed derivatives).
  have heq2 : ∀ t : ℝ,
      fderiv ℝ (fun x => fderiv ℝ ξ x (planeDir 1)) !₂[t,s] (planeDir 1) +
        EnergyIneq.orbitT L K (fun t => fderiv ℝ ξ !₂[t,s] (planeDir 1)) t +
        (fderiv ℝ B (t, ξ !₂[t,s]) (0, fderiv ℝ ξ !₂[t,s] (planeDir 1))) (deriv (fun t => ξ !₂[t,s]) t) +
        B (t, ξ !₂[t,s]) (deriv (fun t => fderiv ℝ ξ !₂[t,s] (planeDir 1)) t) +
        fderiv ℝ Q (t, ξ !₂[t,s]) (0, fderiv ℝ ξ !₂[t,s] (planeDir 1)) = 0 := by
    intro t
    have h := EnergyIneq.derivedEquation L K B Q r₀ hr₀ ⟨hB, hQ⟩ r ξ ε hε1 hξ
      (fun x hx => (hsmall x hx).2) hpde !₂[t,s] (hmem t)
    rw [h0 t, ← hd0 t, hcl t, ← hdg t, h6] at h
    exact h
  have h := hbound (fun t => ξ !₂[t,s]) (fun t => fderiv ℝ ξ !₂[t,s] (planeDir 1))
    (fun t => fderiv ℝ (fun x => fderiv ℝ ξ x (planeDir 1)) !₂[t,s] (planeDir 1))
    hfs hfp hgs hgp heq1 heq2 hfε
  have hnn : 0 ≤ ∫ t : ℝ, ‖ξ !₂[t,s]‖ ^ 2 ∂orbitMeasure := integral_nonneg fun t => sq_nonneg _
  rw [show (circleNorm ξ s)^2 = ∫ t : ℝ, ‖ξ !₂[t,s]‖ ^ 2 ∂orbitMeasure by
    rw [circleNorm, Real.sq_sqrt hnn]]
  exact h

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
