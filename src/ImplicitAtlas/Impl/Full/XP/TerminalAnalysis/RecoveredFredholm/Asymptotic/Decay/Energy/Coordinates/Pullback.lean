import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.LocalCoordinates

/-!
# The cylinder equation pulled back to exponential coordinates

Pardon, arXiv:1309.2370v6, C.11.4.  At an interior point of a small Floer cylinder where the
vertical derivative of the exponential coordinates is bijective, the Floer equation becomes
`∂ₛξ + C(t, ξ) ∂ₜξ + R₀(t, ξ) = 0` with `C = (∂_v e)⁻¹ J (∂_v e)` and
`R₀ = (∂_v e)⁻¹ J (∂ₜe - X_H)`.
-/

noncomputable section

open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Manifold RealInnerProductSpace

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay

/-- The Floer equation of a small cylinder in the exponential coordinates of the orbit. -/
theorem cylinderPulledEquation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [TopologicalSpace F] (I : ModelWithCorners ℝ E F) (hI : Set.range I = Set.univ)
    {M : Type} [TopologicalSpace M] [ChartedSpace F M] [T2Space M] [SecondCountableTopology M]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M} {H : ℝ → M → ℝ}
    {γ : ℝ → M} (G : OrbitFrame σ J H γ V)
    (_hG : G.nonDegenerate) (A : OrbitOperator V) (gap : ℝ)
    (_hA : G.isAsymptoticOperator A) (_hg : isEndGap (orbitH1 V) A gap)
    (e : ℝ → V → M) (ρ : ℝ) (he : G.IsExpChart e ρ) :
    let vertical : ℝ × V → V →L[ℝ] E := fun p => mfderiv 𝓘(ℝ,V) I (e p.1) p.2
    let timeDeriv : ℝ × V → E := fun p => mfderiv 𝓘(ℝ,ℝ) I (fun t => e t p.2) p.1 (1 : ℝ)
    let C : ℝ × V → V →L[ℝ] V := fun p =>
      (vertical p).inverse.comp ((J.endo (e p.1 p.2)).comp (vertical p))
    let R₀ : ℝ × V → V := fun p =>
      (vertical p).inverse (J.endo (e p.1 p.2) (timeDeriv p - (show E from hamiltonianField σ (H p.1) (e p.1 p.2))))
    let L : ℝ → V →L[ℝ] V := fun t => (G.frame t).symm.toContinuousLinearMap.comp
      ((J.endo (γ t)).comp (G.frame t).toContinuousLinearMap)
    let _K : ℝ → V →L[ℝ] V := fun t => -(L t).comp ((deriv G.transport t).comp (G.transport t).inverse)

    ∀ (r : CylinderRegion) (ε : ℝ), 0 < ε → ε ≤ ρ →
      ∀ ξ, SmallFloerCylinder σ J H e r ε ξ →
      ∀ x ∈ interior (cylinderDomain r), Function.Bijective (vertical (x 0, ξ x)) →
        fderiv ℝ ξ x (planeDir 1) +
          C (x 0, ξ x) (fderiv ℝ ξ x (planeDir 0)) + R₀ (x 0, ξ x) = 0 := by
  intro vertical timeDeriv C R₀ L K r ε _ hερ ξ hcyl x hx hbij
  haveI : I.Boundaryless := ⟨hI⟩
  haveI := σ.manifold
  haveI := σ.finite
  obtain ⟨-, -, hs, -⟩ := he
  obtain ⟨-, hsm, hbd, heq⟩ := hcyl
  have hz : ‖ξ x‖ < ρ := (hbd x (interior_subset hx)).2.trans_le hερ
  have hξ : ContDiffAt ℝ ∞ ξ x := hsm.contDiffAt (isOpen_interior.mem_nhds hx)
  have hdu := mfderiv_cylinder (I := I) e ρ hs ξ x hz hξ
  have h' : planeDeriv I (fun y => e (y 0) (ξ y)) x (planeDir 1) +
      jAt J (e (x 0) (ξ x))
        (planeDeriv I (fun y => e (y 0) (ξ y)) x (planeDir 0) -
          hamField σ H (x 0) (e (x 0) (ξ x))) = 0 := heq x hx
  rw [hdu, hdu] at h'
  have p00 : (planeDir 0) 0 = 1 := by simp [planeDir]
  have p10 : (planeDir 1) 0 = 0 := by simp [planeDir]
  rw [p00, p10, one_smul, zero_smul, zero_add] at h'
  have hbij' : Function.Bijective (vertDeriv I (e (x 0)) (ξ x)) := hbij
  obtain ⟨B, hB⟩ : ∃ B : V ≃L[ℝ] E, (B : V →L[ℝ] E) = vertDeriv I (e (x 0)) (ξ x) :=
    ⟨(LinearEquiv.ofBijective (vertDeriv I (e (x 0)) (ξ x) : V →ₗ[ℝ] E)
      hbij').toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ => rfl⟩
  have hC : ∀ w : V, B (C (x 0, ξ x) w) = jAt J (e (x 0) (ξ x)) (B w) := by
    intro w
    show B ((vertDeriv I (e (x 0)) (ξ x)).inverse
      (jAt J (e (x 0) (ξ x)) (vertDeriv I (e (x 0)) (ξ x) w))) = _
    rw [← hB, ContinuousLinearMap.inverse_equiv]
    exact B.apply_symm_apply _
  have hR : B (R₀ (x 0, ξ x)) = jAt J (e (x 0) (ξ x))
      (curveVel I (fun s => e s (ξ x)) (x 0) - hamField σ H (x 0) (e (x 0) (ξ x))) := by
    show B ((vertDeriv I (e (x 0)) (ξ x)).inverse (jAt J (e (x 0) (ξ x))
      (curveVel I (fun s => e s (ξ x)) (x 0) - hamField σ H (x 0) (e (x 0) (ξ x))))) = _
    rw [← hB, ContinuousLinearMap.inverse_equiv]
    exact B.apply_symm_apply _
  have hL : ∀ w : V, vertDeriv I (e (x 0)) (ξ x) w = B w := by
    intro w
    rw [← hB]
    rfl
  rw [hL, hL] at h'
  apply B.injective
  rw [map_add, map_add, map_zero, hC, hR, add_assoc, ← map_add]
  have habel : B (fderiv ℝ ξ x (planeDir 0)) +
      (curveVel I (fun s => e s (ξ x)) (x 0) - hamField σ H (x 0) (e (x 0) (ξ x))) =
      curveVel I (fun s => e s (ξ x)) (x 0) + B (fderiv ℝ ξ x (planeDir 0)) -
        hamField σ H (x 0) (e (x 0) (ξ x)) := by
    abel
  rw [habel]
  exact h'

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
