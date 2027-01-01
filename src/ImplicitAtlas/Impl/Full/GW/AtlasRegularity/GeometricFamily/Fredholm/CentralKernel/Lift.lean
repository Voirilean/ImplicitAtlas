/- DRAFT, not yet type-checked. XT3_GW_REG_FAMILY_FREDHOLM_CENTER, interior regularity. -/
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth.Basic

noncomputable section
open Set Metric
open scoped ContDiff Topology

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The real linear map `ℂ → E` with values `p` at `1` and `q` at `I`. -/
def rc (p q : E) : ℂ →L[ℝ] E :=
  Complex.reCLM.smulRight p + Complex.imCLM.smulRight q

/-- The almost complex structure on `ℂ × E × E` whose holomorphic graphs
`z ↦ (z, u z, w z)` are solutions of the equation for `u` and of its linearization for `w`. -/
def liftJ (J : E → E →L[ℝ] E) (F : ℂ × E → E) (h : ℂ × E × E → E) (x : ℂ × E × E) :
    (ℂ × E × E) →L[ℝ] (ℂ × E × E) :=
  let a := ContinuousLinearMap.fst ℝ ℂ (E × E)
  let b := (ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ ℂ (E × E))
  let c := (ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ ℂ (E × E))
  let D := fderiv ℝ J x.2.1 x.2.2
  let f := F (x.1, x.2.1)
  ((ContinuousLinearMap.mul ℝ ℂ Complex.I).comp a).prod
    (((J x.2.1).comp b + (rc f (-(J x.2.1 f))).comp a).prod
      ((J x.2.1).comp c + D.comp b + (rc (h x) (-(J x.2.1 (h x) + D f))).comp a))

theorem liftJ_apply (J : E → E →L[ℝ] E) (F : ℂ × E → E) (h : ℂ × E × E → E)
    (x y : ℂ × E × E) :
    liftJ J F h x y =
      (Complex.I * y.1,
       J x.2.1 y.2.1 + (y.1.re • F (x.1, x.2.1) + y.1.im • -(J x.2.1 (F (x.1, x.2.1)))),
       J x.2.1 y.2.2 + fderiv ℝ J x.2.1 x.2.2 y.2.1 +
         (y.1.re • h x +
          y.1.im • -(J x.2.1 (h x) + fderiv ℝ J x.2.1 x.2.2 (F (x.1, x.2.1))))) := rfl

theorem anticommute {J : E → E →L[ℝ] E} {U : Set E} (hU : IsOpen U) (hJ : ContDiffOn ℝ ∞ J U)
    (h2 : ∀ u ∈ U, ∀ y, J u (J u y) = -y) {u : E} (hu : u ∈ U) (w y : E) :
    fderiv ℝ J u w (J u y) = -(J u (fderiv ℝ J u w y)) := by
  have hd : DifferentiableAt ℝ J u :=
    (hJ.contDiffAt (hU.mem_nhds hu)).differentiableAt (by simp)
  have h1 := hd.hasFDerivAt.clm_comp hd.hasFDerivAt
  have h0 : HasFDerivAt (fun v => (J v).comp (J v)) (0 : E →L[ℝ] E →L[ℝ] E) u := by
    refine (hasFDerivAt_const (-(ContinuousLinearMap.id ℝ E)) u).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hu] with v hv
    ext y
    simp [h2 v hv y]
  have := congrArg (fun L : E →L[ℝ] E →L[ℝ] E => L w y) (h1.unique h0)
  refine eq_neg_of_add_eq_zero_left ?_
  simpa [add_comm] using this

theorem liftJ_sq {J : E → E →L[ℝ] E} {U : Set E} (hU : IsOpen U) (hJ : ContDiffOn ℝ ∞ J U)
    (h2 : ∀ u ∈ U, ∀ y, J u (J u y) = -y) (F : ℂ × E → E) (h : ℂ × E × E → E)
    (x : ℂ × E × E) (hx : x.2.1 ∈ U) (y : ℂ × E × E) :
    liftJ J F h x (liftJ J F h x y) = -y := by
  have hac := anticommute hU hJ h2 hx x.2.2
  obtain ⟨a, b, c⟩ := y
  simp only [liftJ_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [← mul_assoc]
  · simp only [map_add, map_smul, map_neg, h2 _ hx, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add, Prod.snd_neg,
      Prod.fst_neg]
    module
  · simp only [map_add, map_smul, map_neg, h2 _ hx, hac, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add, Prod.snd_neg]
    module

theorem liftJ_contDiffOn {Ω : Set ℂ} {U : Set E} (hU : IsOpen U)
    {J : E → E →L[ℝ] E} (hJ : ContDiffOn ℝ ∞ J U)
    {F : ℂ × E → E} (hF : ContDiffOn ℝ ∞ F (Ω ×ˢ U))
    {h : ℂ × E × E → E} (hh : ContDiffOn ℝ ∞ h (Ω ×ˢ (U ×ˢ univ))) :
    ContDiffOn ℝ ∞ (liftJ J F h) (Ω ×ˢ (U ×ˢ univ)) := by
  refine contDiffOn_clm_apply.2 fun y => ?_
  simp only [liftJ_apply]
  have m1 : MapsTo (fun x : ℂ × E × E => x.2.1) (Ω ×ˢ (U ×ˢ univ)) U := fun x hx => hx.2.1
  have m2 : MapsTo (fun x : ℂ × E × E => (x.1, x.2.1)) (Ω ×ˢ (U ×ˢ univ)) (Ω ×ˢ U) :=
    fun x hx => ⟨hx.1, hx.2.1⟩
  have cu : ContDiffOn ℝ ∞ (fun x : ℂ × E × E => J x.2.1) (Ω ×ˢ (U ×ˢ univ)) :=
    hJ.comp contDiff_snd.fst.contDiffOn m1
  have cD : ContDiffOn ℝ ∞ (fun x : ℂ × E × E => fderiv ℝ J x.2.1 x.2.2)
      (Ω ×ˢ (U ×ˢ univ)) :=
    ((hJ.fderiv_of_isOpen hU (m := ∞) (by simp)).comp contDiff_snd.fst.contDiffOn m1).clm_apply
      contDiff_snd.snd.contDiffOn
  have cf : ContDiffOn ℝ ∞ (fun x : ℂ × E × E => F (x.1, x.2.1)) (Ω ×ˢ (U ×ˢ univ)) :=
    hF.comp (contDiff_fst.prod contDiff_snd.fst).contDiffOn m2
  refine contDiffOn_const.prod (ContDiffOn.prod ?_ ?_)
  · exact (cu.clm_apply contDiffOn_const).add
      ((contDiffOn_const.smul cf).add (contDiffOn_const.smul (cu.clm_apply cf).neg))
  · exact ((cu.clm_apply contDiffOn_const).add (cD.clm_apply contDiffOn_const)).add
      ((contDiffOn_const.smul hh).add
        (contDiffOn_const.smul ((cu.clm_apply hh).add (cD.clm_apply cf)).neg))

/-- Interior smoothness for a solution of a perturbed Cauchy–Riemann equation together with a
solution of its linearization. No elliptic theory beyond `C1SolutionSmooth` is used. -/
theorem smooth_pair {Ω : Set ℂ} (hΩ : IsOpen Ω) {U : Set E} (hU : IsOpen U)
    {J : E → E →L[ℝ] E} (hJ : ContDiffOn ℝ ∞ J U) (h2 : ∀ u ∈ U, ∀ y, J u (J u y) = -y)
    {F : ℂ × E → E} (hF : ContDiffOn ℝ ∞ F (Ω ×ˢ U))
    {h : ℂ × E × E → E} (hh : ContDiffOn ℝ ∞ h (Ω ×ˢ (U ×ˢ univ)))
    {u w : ℂ → E} (hu : ContDiffOn ℝ 1 u Ω) (hw : ContDiffOn ℝ 1 w Ω) (hm : MapsTo u Ω U)
    (eu : ∀ z ∈ Ω, fderiv ℝ u z Complex.I = J (u z) (fderiv ℝ u z 1) + F (z, u z))
    (ew : ∀ z ∈ Ω, fderiv ℝ w z Complex.I = J (u z) (fderiv ℝ w z 1) +
      fderiv ℝ J (u z) (w z) (fderiv ℝ u z 1) + h (z, u z, w z))
    {z₀ : ℂ} (hz : z₀ ∈ Ω) : ContDiffAt ℝ ∞ u z₀ ∧ ContDiffAt ℝ ∞ w z₀ := by
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hΩ z₀ hz
  let m : ℂ → ℂ := fun ζ => z₀ + ρ • ζ
  have hmm : MapsTo m (ball 0 1) Ω := by
    intro ζ hζ
    apply hsub
    have : ρ * ‖ζ‖ < ρ := by
      have := mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hζ) hρ
      simpa using this
    simpa [m, mem_ball, dist_eq_norm, norm_smul, abs_of_pos hρ] using this
  let v : ℂ → ℂ × E × E := fun ζ => (m ζ, u (m ζ), w (m ζ))
  have hd : ∀ ζ ∈ ball (0 : ℂ) 1, HasFDerivAt v
      ((ρ • ContinuousLinearMap.id ℝ ℂ).prod
        (((fderiv ℝ u (m ζ)).comp (ρ • ContinuousLinearMap.id ℝ ℂ)).prod
          ((fderiv ℝ w (m ζ)).comp (ρ • ContinuousLinearMap.id ℝ ℂ)))) ζ := by
    intro ζ hζ
    have hm' : HasFDerivAt m (ρ • ContinuousLinearMap.id ℝ ℂ) ζ :=
      ((hasFDerivAt_id ζ).const_smul ρ).const_add z₀
    have du : DifferentiableAt ℝ u (m ζ) :=
      (hu.contDiffAt (hΩ.mem_nhds (hmm hζ))).differentiableAt le_rfl
    have dw : DifferentiableAt ℝ w (m ζ) :=
      (hw.contDiffAt (hΩ.mem_nhds (hmm hζ))).differentiableAt le_rfl
    exact hm'.prod ((du.hasFDerivAt.comp ζ hm').prod (dw.hasFDerivAt.comp ζ hm'))
  have hv1 : ContDiffOn ℝ 1 v (ball 0 1) := by
    have cm : ContDiff ℝ 1 m := contDiff_const.add (contDiff_id.const_smul ρ)
    exact cm.contDiffOn.prod ((hu.comp cm.contDiffOn hmm).prod (hw.comp cm.contDiffOn hmm))
  have key := ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth.Basic.proved
    (ℂ × E × E) (liftJ J F h) (Ω ×ˢ (U ×ˢ univ)) (hΩ.prod (hU.prod isOpen_univ))
    (liftJ_contDiffOn hU hJ hF hh)
    (fun x hx y => liftJ_sq hU hJ h2 F h x hx.2.1 y) v
    (fun ζ hζ => ⟨hmm hζ, hm (hmm hζ), mem_univ _⟩) hv1 (by
      intro ζ hζ
      rw [(hd ζ hζ).fderiv]
      have e1 : (ρ • (1 : ℂ)).re = ρ := by simp
      have e2 : (ρ • (1 : ℂ)).im = 0 := by simp
      simp only [liftJ_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_comp',
        Function.comp_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_id',
        id_eq, v]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [mul_comm]
      · simp only [map_smul, e1, e2, zero_smul, add_zero]
        rw [eu _ (hmm hζ), smul_add]
      · simp only [map_smul, e1, e2, zero_smul, add_zero]
        rw [ew _ (hmm hζ), smul_add, smul_add])
  obtain ⟨r, hr, hsm⟩ := key
  let n : ℂ → ℂ := fun z => ρ⁻¹ • (z - z₀)
  have cn : ContDiff ℝ ∞ n := (contDiff_id.sub contDiff_const).const_smul ρ⁻¹
  have hn0 : n z₀ = 0 := by simp [n]
  have hmn : ∀ z, m (n z) = z := by
    intro z
    simp only [m, n]
    rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
    abel
  have hat : ContDiffAt ℝ ∞ (fun z => v (n z)) z₀ := by
    have : ContDiffAt ℝ ∞ v (n z₀) := by
      rw [hn0]; exact hsm.contDiffAt (ball_mem_nhds 0 hr)
    exact this.comp z₀ cn.contDiffAt
  exact ⟨hat.snd.fst.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by
      simp [v, hmn]),
    hat.snd.snd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by simp [v, hmn])⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel
