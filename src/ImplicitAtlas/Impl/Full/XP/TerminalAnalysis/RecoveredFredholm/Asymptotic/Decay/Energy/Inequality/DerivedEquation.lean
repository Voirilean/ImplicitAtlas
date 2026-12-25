import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis

/-!
# The equation differentiated in the cylinder direction

Pardon, arXiv:1309.2370v6, (C.11.4) and the identity used in (C.11.8): on the open cylinder the
perturbed Cauchy-Riemann equation can be differentiated in `s`.  The coefficients `L` and `K`
depend only on `t`, so no regularity of them is needed.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.EnergyIneq

open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Topology

/-- Differentiating (C.11.4) in `s` at an interior point of the cylinder. -/
theorem derivedEquation {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (L K : ℝ → V →L[ℝ] V) (B : ℝ × V → V →L[ℝ] V) (Q : ℝ × V → V)
    (r₀ : ℝ) (_hr₀ : 0 < r₀)
    (hBQ : ContDiffOn ℝ ∞ B {p : ℝ × V | ‖p.2‖ < r₀} ∧
      ContDiffOn ℝ ∞ Q {p : ℝ × V | ‖p.2‖ < r₀})
    (r : CylinderRegion) (ξ : PlaneCoord → V) (ε : ℝ) (hε : ε ≤ r₀)
    (hξ : ContDiffOn ℝ ∞ ξ (interior (cylinderDomain r)))
    (hsmall : ∀ x ∈ cylinderDomain r, ‖ξ x‖ < ε)
    (hpde : ∀ x ∈ interior (cylinderDomain r),
      fderiv ℝ ξ x (planeDir 1) + L (x 0) (fderiv ℝ ξ x (planeDir 0)) + K (x 0) (ξ x) +
        B (x 0, ξ x) (fderiv ℝ ξ x (planeDir 0)) + Q (x 0, ξ x) = 0)
    (x : PlaneCoord) (hx : x ∈ interior (cylinderDomain r)) :
    fderiv ℝ (fun y => fderiv ℝ ξ y (planeDir 1)) x (planeDir 1) +
      L (x 0) (fderiv ℝ (fun y => fderiv ℝ ξ y (planeDir 0)) x (planeDir 1)) +
      K (x 0) (fderiv ℝ ξ x (planeDir 1)) +
      (fderiv ℝ B (x 0, ξ x) (0, fderiv ℝ ξ x (planeDir 1))) (fderiv ℝ ξ x (planeDir 0)) +
      B (x 0, ξ x) (fderiv ℝ (fun y => fderiv ℝ ξ y (planeDir 0)) x (planeDir 1)) +
      fderiv ℝ Q (x 0, ξ x) (0, fderiv ℝ ξ x (planeDir 1)) = 0 := by
  have hU : IsOpen (interior (cylinderDomain r)) := isOpen_interior
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
  have h2 : (1 : WithTop ℕ∞) + 1 ≤ ∞ := by
    rw [one_add_one_eq_two]
    exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ ξ) (interior (cylinderDomain r)) :=
    hξ.fderiv_of_isOpen hU h2
  have hdξ : ∀ v : PlaneCoord, DifferentiableAt ℝ (fun y => fderiv ℝ ξ y v) x := fun v =>
    ((hfd.clm_apply contDiffOn_const).differentiableOn le_rfl).differentiableAt (hU.mem_nhds hx)
  have hγ : HasDerivAt (fun h : ℝ => x + h • planeDir 1) (planeDir 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (planeDir 1)).const_add x
  have hγ0 : x + (0 : ℝ) • planeDir 1 = x := by simp
  have ht : ∀ h : ℝ, (x + h • planeDir 1) 0 = x 0 := by
    intro h
    simp [planeDir, EuclideanSpace.single_apply]
  have comp : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : PlaneCoord → W),
      DifferentiableAt ℝ f x →
      HasDerivAt (fun h : ℝ => f (x + h • planeDir 1)) (fderiv ℝ f x (planeDir 1)) 0 := by
    intro W _ _ f hf
    have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • planeDir 1) := by
      rw [hγ0]
      exact hf.hasFDerivAt
    exact hf'.comp_hasDerivAt (0 : ℝ) hγ
  have a1 := comp (fun y => fderiv ℝ ξ y (planeDir 1)) (hdξ _)
  have a0 := comp (fun y => fderiv ℝ ξ y (planeDir 0)) (hdξ _)
  have aξ := comp ξ ((hξ.differentiableOn h1).differentiableAt (hU.mem_nhds hx))
  have a2 := (L (x 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) a0
  have a3 := (K (x 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) aξ
  have apair := (hasDerivAt_const (0 : ℝ) (x 0)).prod aξ
  have hO : IsOpen {p : ℝ × V | ‖p.2‖ < r₀} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hp : (x 0, ξ x) ∈ {p : ℝ × V | ‖p.2‖ < r₀} :=
    lt_of_lt_of_le (hsmall x (interior_subset hx)) hε
  have hB : HasFDerivAt B (fderiv ℝ B (x 0, ξ x)) (x 0, ξ (x + (0 : ℝ) • planeDir 1)) := by
    rw [hγ0]
    exact ((hBQ.1.differentiableOn h1).differentiableAt (hO.mem_nhds hp)).hasFDerivAt
  have hQ : HasFDerivAt Q (fderiv ℝ Q (x 0, ξ x)) (x 0, ξ (x + (0 : ℝ) • planeDir 1)) := by
    rw [hγ0]
    exact ((hBQ.2.differentiableOn h1).differentiableAt (hO.mem_nhds hp)).hasFDerivAt
  have a4 := (hB.comp_hasDerivAt (0 : ℝ) apair).clm_apply a0
  have a5 := hQ.comp_hasDerivAt (0 : ℝ) apair
  have total := (((a1.add a2).add a3).add a4).add a5
  have hev : ∀ᶠ h : ℝ in 𝓝 0, x + h • planeDir 1 ∈ interior (cylinderDomain r) := by
    have hc : Continuous (fun h : ℝ => x + h • planeDir 1) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact hc.continuousAt.preimage_mem_nhds (hU.mem_nhds (by rw [hγ0]; exact hx))
  have key := total.unique ((hasDerivAt_const (0 : ℝ) (0 : V)).congr_of_eventuallyEq
    (hev.mono fun h hh => by
      have := hpde _ hh
      rw [ht] at this
      exact this))
  simp only [zero_smul, add_zero, Function.comp_apply] at key
  refine Eq.trans ?_ key
  abel

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.EnergyIneq
end
