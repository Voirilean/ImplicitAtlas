/- DRAFT, not yet type-checked. Step 1: the linearized equation in coordinates. -/
import Mathlib

noncomputable section
open Set Metric Filter Asymptotics
open scoped ContDiff Topology

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Mixed derivatives: the `s`-derivative of the slice derivative is the slice derivative of the
`s`-derivative. -/
theorem hasDerivAt_slice {U : ℝ × ℂ → E} {z : ℂ} (hU : ContDiffAt ℝ 2 U (0, z)) (v : ℂ) :
    HasDerivAt (fun s => fderiv ℝ (fun y => U (s, y)) z v)
      (fderiv ℝ (fun y => deriv (fun s => U (s, y)) 0) z v) 0 := by
  have hev : ∀ᶠ p in 𝓝 ((0 : ℝ), z), ContDiffAt ℝ 2 U p := hU.eventually (by simp)
  have hf : ∀ᶠ p in 𝓝 ((0 : ℝ), z), HasFDerivAt U (fderiv ℝ U p) p :=
    hev.mono fun p hp => (hp.differentiableAt (by norm_num)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) (0, z)) (0, z) :=
    ((hU.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
  have hsym := second_derivative_symmetric_of_eventually hf h2 (1, 0) (0, v)
  have cs : Tendsto (fun s : ℝ => (s, z)) (𝓝 0) (𝓝 (0, z)) := tendsto_id.prod_mk_nhds tendsto_const_nhds
  have cy : Tendsto (fun y : ℂ => ((0 : ℝ), y)) (𝓝 z) (𝓝 (0, z)) :=
    tendsto_const_nhds.prod_mk_nhds tendsto_id
  have hl : HasDerivAt (fun s : ℝ => fderiv ℝ U (s, z) (0, v))
      (fderiv ℝ (fderiv ℝ U) (0, z) (1, 0) (0, v)) 0 := by
    have hp : HasDerivAt (fun s : ℝ => (s, z)) ((1 : ℝ), (0 : ℂ)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prod (hasDerivAt_const (0 : ℝ) z)
    have := (h2.comp_hasDerivAt (0 : ℝ) hp).clm_apply (hasDerivAt_const (0 : ℝ) ((0 : ℝ), v))
    simpa using this
  have eqs : ∀ᶠ s in 𝓝 (0 : ℝ), fderiv ℝ (fun y => U (s, y)) z v = fderiv ℝ U (s, z) (0, v) := by
    refine (cs.eventually hf).mono fun s hs => ?_
    have hp : HasFDerivAt (fun y : ℂ => (s, y)) (ContinuousLinearMap.inr ℝ ℝ ℂ) z :=
      (hasFDerivAt_const s z).prod (hasFDerivAt_id z)
    exact congrArg (fun L : ℂ →L[ℝ] E => L v) (hs.comp z hp).fderiv
  have eqy : (fun y => deriv (fun s => U (s, y)) 0) =ᶠ[𝓝 z]
      fun y => fderiv ℝ U (0, y) (1, 0) := by
    refine (cy.eventually hf).mono fun y hy => ?_
    have hp : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : ℂ)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prod (hasDerivAt_const (0 : ℝ) y)
    exact (hy.comp_hasDerivAt (0 : ℝ) hp).deriv
  have hr : HasFDerivAt (fun y => fderiv ℝ U (0, y) (1, 0))
      ((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℂ))).comp
        ((fderiv ℝ (fderiv ℝ U) (0, z)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ))) z := by
    have hp : HasFDerivAt (fun y : ℂ => ((0 : ℝ), y)) (ContinuousLinearMap.inr ℝ ℝ ℂ) z :=
      (hasFDerivAt_const (0 : ℝ) z).prod (hasFDerivAt_id z)
    exact (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℂ))).hasFDerivAt.comp z (h2.comp z hp)
  rw [eqy.fderiv_eq, hr.fderiv]
  have : fderiv ℝ (fderiv ℝ U) (0, z) (0, v) (1, 0) =
      fderiv ℝ (fderiv ℝ U) (0, z) (1, 0) (0, v) := hsym.symm
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.inr_apply]
  rw [this]
  exact hl.congr_of_eventuallyEq eqs

/-- The linearized equation. `U s z` is the chart coordinate of `exp (u z) (s • W z)`, `Q s` the
perturbation evaluated on `∂_σ`, and `P s` the coordinate form of the parallel transport. The
conclusion is the pair of equations consumed by `smooth_pair`, with `F = 2 J Q 0` and
`h = J (DJ w) F + 2 J Q'`. -/
theorem linearized {J : E → E →L[ℝ] E} {U : ℝ × ℂ → E} {z : ℂ}
    (hU : ContDiffAt ℝ 2 U (0, z)) (hJ : DifferentiableAt ℝ J (U (0, z)))
    (h2 : ∀ᶠ x in 𝓝 (U (0, z)), ∀ y, J x (J x y) = -y)
    {Q : ℝ → E} {Q' : E} (hQ : HasDerivAt Q Q' 0)
    {P : ℝ → E →L[ℝ] E} {P' : E →L[ℝ] E} (hP : HasDerivAt P P' 0) (hP0 : ∀ y, P 0 y = y)
    (res : ℝ → E)
    (hres : ∀ s, res s = (1 / 2 : ℝ) • (fderiv ℝ (fun y => U (s, y)) z 1 +
      J (U (s, z)) (fderiv ℝ (fun y => U (s, y)) z Complex.I)) + Q s)
    (h0 : res 0 = 0) (hd : HasDerivAt (fun s => P s (res s)) 0 0) :
    let u := fun y => U (0, y)
    let w := fun y => deriv (fun s => U (s, y)) 0
    let F := (2 : ℝ) • J (u z) (Q 0)
    fderiv ℝ u z Complex.I = J (u z) (fderiv ℝ u z 1) + F ∧
    fderiv ℝ w z Complex.I = J (u z) (fderiv ℝ w z 1) +
      fderiv ℝ J (u z) (w z) (fderiv ℝ u z 1) +
      (J (u z) (fderiv ℝ J (u z) (w z) F) + (2 : ℝ) • J (u z) Q') := by
  intro u w F
  have hsq : ∀ y, J (u z) (J (u z) y) = -y := h2.self_of_nhds
  have cs : HasDerivAt (fun s : ℝ => (s, z)) ((1 : ℝ), (0 : ℂ)) 0 :=
    (hasDerivAt_id (0 : ℝ)).prod (hasDerivAt_const (0 : ℝ) z)
  have hUs : HasDerivAt (fun s => U (s, z)) (w z) 0 := by
    have hc := (hU.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) cs
    have : w z = fderiv ℝ U (0, z) (1, 0) := hc.deriv
    rw [this]; exact hc
  have hJs : HasDerivAt (fun s => J (U (s, z))) (fderiv ℝ J (u z) (w z)) 0 :=
    hJ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hUs
  have d1 := hasDerivAt_slice hU 1
  have dI := hasDerivAt_slice hU Complex.I
  have hr : HasDerivAt res ((1 / 2 : ℝ) • (fderiv ℝ w z 1 +
      (fderiv ℝ J (u z) (w z) (fderiv ℝ u z Complex.I) +
        J (u z) (fderiv ℝ w z Complex.I))) + Q') 0 := by
    have := ((d1.add (hJs.clm_apply dI)).const_smul (1 / 2 : ℝ)).add hQ
    exact this.congr_of_eventuallyEq (Eventually.of_forall hres)
  have hr0 : (1 / 2 : ℝ) • (fderiv ℝ w z 1 +
      (fderiv ℝ J (u z) (w z) (fderiv ℝ u z Complex.I) +
        J (u z) (fderiv ℝ w z Complex.I))) + Q' = 0 := by
    have := (hP.clm_apply hr).unique hd
    simpa [h0, hP0] using this
  have eu : fderiv ℝ u z Complex.I = J (u z) (fderiv ℝ u z 1) + F := by
    have h := h0
    rw [hres] at h
    have h' := congrArg (fun y => (2 : ℝ) • J (u z) y) h
    simp only [map_add, map_smul, smul_add, smul_smul, map_zero, smul_zero] at h'
    norm_num at h'
    change J (u z) (fderiv ℝ u z 1) + J (u z) (J (u z) (fderiv ℝ u z Complex.I)) +
      (2 : ℝ) • J (u z) (Q 0) = 0 at h'
    rw [hsq] at h'
    rw [← sub_eq_zero]
    have : fderiv ℝ u z Complex.I - (J (u z) (fderiv ℝ u z 1) + F) =
        -(J (u z) (fderiv ℝ u z 1) + -fderiv ℝ u z Complex.I + (2 : ℝ) • J (u z) (Q 0)) := by
      simp only [F]; abel
    rw [this, h', neg_zero]
  refine ⟨eu, ?_⟩
  have hac : fderiv ℝ J (u z) (w z) (J (u z) (fderiv ℝ u z 1)) =
      -(J (u z) (fderiv ℝ J (u z) (w z) (fderiv ℝ u z 1))) := by
    have h1 := hJ.hasFDerivAt.clm_comp hJ.hasFDerivAt
    have h00 : HasFDerivAt (fun x => (J x).comp (J x)) (0 : E →L[ℝ] E →L[ℝ] E) (u z) := by
      refine (hasFDerivAt_const (-(ContinuousLinearMap.id ℝ E)) (u z)).congr_of_eventuallyEq ?_
      filter_upwards [h2] with x hx
      ext y
      simp [hx y]
    have := congrArg (fun L : E →L[ℝ] E →L[ℝ] E => L (w z) (fderiv ℝ u z 1)) (h1.unique h00)
    refine eq_neg_of_add_eq_zero_left ?_
    simpa [add_comm] using this
  have h' := congrArg (fun y => (2 : ℝ) • J (u z) y) hr0
  simp only [map_add, map_smul, smul_add, smul_smul, map_zero, smul_zero] at h'
  norm_num at h'
  rw [hsq, eu, map_add, hac, map_add, map_neg, hsq, neg_neg] at h'
  rw [← sub_eq_zero]
  have : fderiv ℝ w z Complex.I - (J (u z) (fderiv ℝ w z 1) +
      fderiv ℝ J (u z) (w z) (fderiv ℝ u z 1) +
      (J (u z) (fderiv ℝ J (u z) (w z) F) + (2 : ℝ) • J (u z) Q')) =
      -(J (u z) (fderiv ℝ w z 1) + ((fderiv ℝ J (u z) (w z) (fderiv ℝ u z 1) +
        J (u z) (fderiv ℝ J (u z) (w z) F)) + -fderiv ℝ w z Complex.I) +
        (2 : ℝ) • J (u z) Q') := by
    abel
  rw [this, h', neg_zero]

/-- Smoothness in `(z, u, w)` of the derivative of a perturbation whose parameters (mark
positions and obstruction coefficient) are differentiable at `s = 0`. -/
theorem contDiffOn_source {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {Φ : M × ℂ × E → E} {O : Set (M × ℂ × E)} (hO : IsOpen O) (hΦ : ContDiffOn ℝ ∞ Φ O)
    (p₀ p' : M) :
    ContDiffOn ℝ ∞ (fun x : ℂ × E × E => fderiv ℝ Φ (p₀, x.1, x.2.1) (p', 0, x.2.2))
      {x | (p₀, x.1, x.2.1) ∈ O} := by
  have m : ContDiff ℝ ∞ (fun x : ℂ × E × E => (p₀, x.1, x.2.1)) :=
    contDiff_const.prod (contDiff_fst.prod contDiff_snd.fst)
  have v : ContDiff ℝ ∞ (fun x : ℂ × E × E => (p', (0 : ℂ), x.2.2)) :=
    contDiff_const.prod (contDiff_const.prod contDiff_snd.snd)
  exact ((hΦ.fderiv_of_isOpen hO (m := ∞) (by simp)).comp m.contDiffOn fun x hx => hx).clm_apply
    v.contDiffOn

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel
