import Mathlib
import ImplicitAtlas.Specs.Full.DM.CurveFamilyData

/-!
# A meromorphic `1`-form cannot have exactly one simple pole

`not_both_jump` (Knöppel, *Riemann surfaces*, Lemma 9.2.14 "⇒", Corollary 9.2.3): on a compact
Riemann surface a function with a pole of order exactly `D p + 1` at `p` and a `1`-form vanishing
to order exactly `D p` at `p` cannot both exist, since their product would be a meromorphic
`1`-form with a single simple pole.

The residue statement is proved without a Stokes theorem on the manifold: with a partition of
unity `φ_i = b_i ∏_{j<i} (1 - b_j)`, where `b_0` is a radial cut-off at the pole, coordinate
invariance of `∫ ∂̄φ ∧ ξ` gives `∑ ∫ ∂̄φ_i ∧ ξ = 0`, every term away from the pole vanishes, and
the term at the pole is a nonzero multiple of the residue.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Metric Filter Set MeasureTheory

namespace ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch

namespace ResidueAux

/-! ## The operator `2 ∂/∂z̄` -/

def dbar (g : ℂ → ℂ) (z : ℂ) : ℂ := fderiv ℝ g z 1 + Complex.I * fderiv ℝ g z Complex.I

theorem dbar_mul {g h : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℝ g z)
    (hh : DifferentiableAt ℝ h z) :
    dbar (fun w => g w * h w) z = dbar g z * h z + g z * dbar h z := by
  unfold dbar
  rw [fderiv_mul hg hh]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem dbar_holo {h : ℂ → ℂ} {z : ℂ} (hh : DifferentiableAt ℂ h z) : dbar h z = 0 := by
  unfold dbar
  rw [hh.hasDerivAt.complexToReal_fderiv.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, smul_eq_mul, mul_one]
  linear_combination (deriv h z) * Complex.I_mul_I

theorem clm_decomp (L : ℂ →L[ℝ] ℂ) (a : ℂ) :
    L a = (a.re : ℂ) * L 1 + (a.im : ℂ) * L Complex.I := by
  have h : a = a.re • (1:ℂ) + a.im • Complex.I := by
    simp [Complex.real_smul, Complex.re_add_im]
  conv_lhs => rw [h]
  rw [map_add, L.map_smul, L.map_smul, Complex.real_smul, Complex.real_smul]

theorem dbar_comp {g τ : ℂ → ℂ} {w : ℂ} (hg : DifferentiableAt ℝ g (τ w))
    (hτ : DifferentiableAt ℂ τ w) :
    dbar (fun v => g (τ v)) w = dbar g (τ w) * (starRingEnd ℂ) (deriv τ w) := by
  have h : HasFDerivAt (fun v => g (τ v)) ((fderiv ℝ g (τ w)).comp
      (deriv τ w • (1 : ℂ →L[ℝ] ℂ))) w :=
    hg.hasFDerivAt.comp w hτ.hasDerivAt.complexToReal_fderiv
  unfold dbar
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, smul_eq_mul, mul_one]
  rw [clm_decomp (fderiv ℝ g (τ w)) (deriv τ w),
    clm_decomp (fderiv ℝ g (τ w)) (deriv τ w * Complex.I)]
  have hc : (starRingEnd ℂ) (deriv τ w)
      = ((deriv τ w).re : ℂ) - ((deriv τ w).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hc, Complex.mul_I_re, Complex.mul_I_im]
  push_cast
  linear_combination (((deriv τ w).im : ℂ) * (fderiv ℝ g (τ w)) Complex.I) * Complex.I_mul_I

theorem dbar_continuousAt {g : ℂ → ℂ} {z : ℂ} (h : ContDiffAt ℝ 1 g z) :
    ContinuousAt (dbar g) z := by
  have hc : ContinuousAt (fderiv ℝ g) z := (h.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hv : ∀ v : ℂ, ContinuousAt (fun w => fderiv ℝ g w v) z := fun v =>
    (ContinuousLinearMap.apply ℝ ℂ v).continuous.continuousAt.comp hc
  exact (hv 1).add (continuousAt_const.mul (hv Complex.I))

theorem dbar_congr {g h : ℂ → ℂ} {z : ℂ} (e : g =ᶠ[𝓝 z] h) : dbar g z = dbar h z := by
  unfold dbar
  rw [e.fderiv_eq]

theorem dbar_of_zero {g : ℂ → ℂ} {z : ℂ} (e : g =ᶠ[𝓝 z] fun _ => 0) : dbar g z = 0 := by
  rw [dbar_congr e]
  simp [dbar]

theorem integral_dbar {Φ : ℂ → ℂ} (hΦ : ContDiff ℝ 1 Φ) (hc : HasCompactSupport Φ) :
    Integrable (dbar Φ) ∧ ∫ z, dbar Φ z = 0 := by
  have hv : ∀ v : ℂ, Integrable (fun z => fderiv ℝ Φ z v) := fun v =>
    ((hΦ.continuous_fderiv le_rfl).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  have h0 : ∀ v : ℂ, ∫ z, fderiv ℝ Φ z v = 0 := fun v => by
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun _ : ℂ => (1:ℂ)) (g := Φ) (v := v) (by simp) (by simpa using hv v)
      (by simpa using hΦ.continuous.integrable_of_hasCompactSupport hc)
      (differentiable_const _) (hΦ.differentiable le_rfl)
    simpa using this
  have e : dbar Φ = fun z => fderiv ℝ Φ z 1 + Complex.I * fderiv ℝ Φ z Complex.I := rfl
  rw [e]
  refine ⟨(hv 1).add ((hv _).const_mul _), ?_⟩
  rw [integral_add (hv 1) ((hv _).const_mul _), integral_mul_left, h0, h0, mul_zero, add_zero]

/-! ## Radial cut-offs -/

theorem smoothTransition_mono : Monotone Real.smoothTransition := by
  have hg : Monotone expNegInvGlue := by
    intro x y hxy
    by_cases hx : x ≤ 0
    · rw [expNegInvGlue.zero_of_nonpos hx]; exact expNegInvGlue.nonneg y
    push_neg at hx
    have hy : 0 < y := lt_of_lt_of_le hx hxy
    unfold expNegInvGlue
    rw [if_neg (not_le.2 hx), if_neg (not_le.2 hy)]
    exact Real.exp_le_exp.2 (neg_le_neg (inv_anti₀ hx hxy))
  intro x y hxy
  unfold Real.smoothTransition
  rw [div_le_div_iff₀ (Real.smoothTransition.pos_denom x) (Real.smoothTransition.pos_denom y)]
  have h1 := mul_le_mul (hg hxy) (hg (sub_le_sub_left hxy 1)) (expNegInvGlue.nonneg _)
    (expNegInvGlue.nonneg _)
  nlinarith [h1]

def beta (r t : ℝ) : ℝ := Real.smoothTransition ((r^2 - t) / (r^2 - r^2/4))

theorem beta_contDiff (r : ℝ) : ContDiff ℝ 1 (beta r) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

theorem beta_den {r : ℝ} (hr : 0 < r) : 0 < r^2 - r^2/4 := by
  have : 0 < r^2 := by positivity
  linarith

theorem beta_antitone {r : ℝ} (hr : 0 < r) : Antitone (beta r) := fun _ _ h =>
  smoothTransition_mono (div_le_div_of_nonneg_right (sub_le_sub_left h _) (beta_den hr).le)

theorem antitone_deriv_nonpos {f : ℝ → ℝ} (hf : Antitone f) (hd : Differentiable ℝ f) (t : ℝ) :
    deriv f t ≤ 0 := by
  refine le_of_tendsto (hasDerivAt_iff_tendsto_slope.1 (hd t).hasDerivAt) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [slope_def_field]
  rcases lt_or_gt_of_ne (show y ≠ t from hy) with h | h
  · exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hf h.le)) (sub_nonpos.2 h.le)
  · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hf h.le)) (sub_nonneg.2 h.le)

theorem beta_one {r t : ℝ} (hr : 0 < r) (h : t ≤ r^2/4) : beta r t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (beta_den hr)).2 (by linarith))

theorem beta_zero {r t : ℝ} (hr : 0 < r) (h : r^2 ≤ t) : beta r t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (beta_den hr).le)

theorem beta_deriv_big {r t : ℝ} (hr : 0 < r) (h : r^2 < t) : deriv (beta r) t = 0 := by
  have e : beta r =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds h] with s hs using beta_zero hr (le_of_lt hs)
  rw [e.deriv_eq, deriv_const]

theorem beta_deriv_small {r t : ℝ} (hr : 0 < r) (h : t < r^2/4) : deriv (beta r) t = 0 := by
  have e : beta r =ᶠ[𝓝 t] fun _ => 1 := by
    filter_upwards [Iio_mem_nhds h] with s hs using beta_one hr (le_of_lt hs)
  rw [e.deriv_eq, deriv_const]

theorem normSq_contDiff : ContDiff ℝ 1 (fun w : ℂ => Complex.normSq w) := by
  have e : (fun w : ℂ => Complex.normSq w) = fun w => Complex.reCLM w * Complex.reCLM w
      + Complex.imCLM w * Complex.imCLM w := by
    funext w; simp [Complex.normSq_apply]
  rw [e]
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

theorem radial_contDiff (r : ℝ) (c : ℂ) :
    ContDiff ℝ 1 (fun w => (beta r (Complex.normSq (w - c)) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp
    ((beta_contDiff r).comp (normSq_contDiff.comp (contDiff_id.sub contDiff_const)))

theorem dbar_radial {β : ℝ → ℝ} (hβ : Differentiable ℝ β) (c z : ℂ) :
    dbar (fun w => (β (Complex.normSq (w - c)) : ℂ)) z
      = 2 * ((deriv β (Complex.normSq (z - c)) : ℝ) : ℂ) * (z - c) := by
  have hre : HasFDerivAt (fun w : ℂ => w.re - c.re) Complex.reCLM z :=
    Complex.reCLM.hasFDerivAt.sub_const _
  have him : HasFDerivAt (fun w : ℂ => w.im - c.im) Complex.imCLM z :=
    Complex.imCLM.hasFDerivAt.sub_const _
  have hn : HasFDerivAt (fun w : ℂ => Complex.normSq (w - c))
      (((z.re - c.re) • Complex.reCLM + (z.re - c.re) • Complex.reCLM) +
        ((z.im - c.im) • Complex.imCLM + (z.im - c.im) • Complex.imCLM)) z := by
    have := (hre.mul hre).add (him.mul him)
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun w => by
      simp [Complex.normSq_apply])
  have h : HasFDerivAt (fun w => (β (Complex.normSq (w - c)) : ℂ))
      (Complex.ofRealCLM.comp (deriv β (Complex.normSq (z - c)) •
        (((z.re - c.re) • Complex.reCLM + (z.re - c.re) • Complex.reCLM) +
          ((z.im - c.im) • Complex.imCLM + (z.im - c.im) • Complex.imCLM)))) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z ((hβ _).hasDerivAt.comp_hasFDerivAt z hn)
  unfold dbar
  rw [h.fderiv]
  apply Complex.ext <;> simp <;> ring

/-! ## Transition maps -/

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]

def dom (x y : M) : Set ℂ :=
  (chartAt ℂ y).target ∩ (chartAt ℂ y).symm ⁻¹' (chartAt ℂ x).source

def tr (x y : M) (z : ℂ) : ℂ := chartAt ℂ x ((chartAt ℂ y).symm z)

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem isOpen_dom (x y : M) : IsOpen (dom x y) :=
  (chartAt ℂ y).isOpen_inter_preimage_symm (chartAt ℂ x).open_source

theorem tr_contDiff (x y : M) : ContDiffOn ℂ ω (tr x y) (dom x y) := by
  have h1 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ x) (chartAt ℂ x).source :=
    contMDiffOn_chart
  have h2 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ y).symm (chartAt ℂ y).target :=
    contMDiffOn_chart_symm
  exact contMDiffOn_iff_contDiffOn.1
    (h1.comp (h2.mono inter_subset_left) fun z hz => hz.2)

theorem tr_analytic (x y : M) {z : ℂ} (hz : z ∈ dom x y) : AnalyticAt ℂ (tr x y) z := by
  have hd : DifferentiableOn ℂ (tr x y) (dom x y) := (tr_contDiff x y).differentiableOn le_top
  exact hd.analyticAt ((isOpen_dom x y).mem_nhds hz)

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem tr_symm (x y : M) {z : ℂ} (hz : z ∈ dom x y) :
    (chartAt ℂ x).symm (tr x y z) = (chartAt ℂ y).symm z :=
  (chartAt ℂ x).left_inv hz.2

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem tr_injOn (x y : M) : InjOn (tr x y) (dom x y) := by
  intro a ha b hb h
  have h1 := congrArg (chartAt ℂ x).symm h
  rw [tr_symm x y ha, tr_symm x y hb] at h1
  have h2 := congrArg (chartAt ℂ y) h1
  rwa [(chartAt ℂ y).right_inv ha.1, (chartAt ℂ y).right_inv hb.1] at h2

theorem tr_tendsto (x y : M) {z : ℂ} (hz : z ∈ dom x y) :
    Tendsto (tr x y) (𝓝[≠] z) (𝓝[≠] (tr x y z)) := by
  refine tendsto_nhdsWithin_iff.2
    ⟨(tr_analytic x y hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  have h1 : ∀ᶠ v in 𝓝[≠] z, v ∈ dom x y := nhdsWithin_le_nhds ((isOpen_dom x y).mem_nhds hz)
  filter_upwards [h1, self_mem_nhdsWithin] with v hv hvz h
  exact hvz (tr_injOn x y hv hz h)

theorem factor_comp (x y : M) {z : ℂ} (hz : z ∈ dom x y) :
    chartFactor M y z = chartFactor M x (tr x y z) * deriv (tr x y) z := by
  obtain ⟨u, hu⟩ : ∃ u, u = (chartAt ℂ y).symm z := ⟨_, rfl⟩
  have hτ : (chartAt ℂ x).symm (tr x y z) = u := by rw [hu]; exact tr_symm x y hz
  have hux : u ∈ (chartAt ℂ x).source := by rw [hu]; exact hz.2
  have hmem : tr x y z ∈ dom u x :=
    ⟨(chartAt ℂ x).map_source (by rw [← hu]; exact hux), by
      rw [mem_preimage, hτ]; exact mem_chart_source ℂ u⟩
  have h1 := (tr_analytic u x hmem).differentiableAt.hasDerivAt
  have h2 := (tr_analytic x y hz).differentiableAt.hasDerivAt
  have h3 := h1.comp z h2
  have h4 : tr u y =ᶠ[𝓝 z] tr u x ∘ tr x y := by
    filter_upwards [(isOpen_dom x y).mem_nhds hz] with w hw
    show chartAt ℂ u ((chartAt ℂ y).symm w)
      = chartAt ℂ u ((chartAt ℂ x).symm (tr x y w))
    rw [tr_symm x y hw]
  have e1 : chartFactor M y z = deriv (tr u y) z := by
    unfold chartFactor
    rw [← hu]
    rfl
  have e2 : chartFactor M x (tr x y z) = deriv (tr u x) (tr x y z) := by
    unfold chartFactor
    rw [hτ]
    rfl
  rw [e1, e2]
  exact (h3.congr_of_eventuallyEq h4).deriv

/-! ## The product `1`-form -/

theorem analyticAt_deriv {τ : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ τ z) : AnalyticAt ℂ (deriv τ) z := by
  obtain ⟨r, hr, h'⟩ := h.exists_ball_analyticOnNhd
  have h1 : AnalyticAt ℂ (fderiv ℂ τ) z := h'.fderiv z (mem_ball_self hr)
  exact ((ContinuousLinearMap.apply ℂ ℂ (1:ℂ)).analyticAt _).comp h1

variable (f g : M → ℂ)

def xi (x : M) (z : ℂ) : ℂ :=
  f ((chartAt ℂ x).symm z) * g ((chartAt ℂ x).symm z) * chartFactor M x z

/-- The form with removable singularities filled in. -/
def zeta (x : M) (z : ℂ) : ℂ := limUnder (𝓝[≠] z) (xi f g x)

theorem xi_tr (x y : M) {z : ℂ} (hz : z ∈ dom x y) :
    xi f g y z = xi f g x (tr x y z) * deriv (tr x y) z := by
  unfold xi
  rw [tr_symm x y hz, factor_comp x y hz]
  ring

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem zeta_eq {x : M} {z : ℂ} {H : ℂ → ℂ} (hH : AnalyticAt ℂ H z)
    (h : xi f g x =ᶠ[𝓝[≠] z] H) : zeta f g x =ᶠ[𝓝 z] H := by
  have h1 : ∀ᶠ v in 𝓝 z, ∀ᶠ u in 𝓝[≠] v, xi f g x u = H u := by
    have h2 : ∀ᶠ u in 𝓝 z, u ∈ ({z}ᶜ : Set ℂ) → xi f g x u = H u :=
      eventually_nhdsWithin_iff.1 h
    filter_upwards [h2.eventually_nhds] with v hv
    rcases eq_or_ne v z with rfl | hvz
    · exact eventually_nhdsWithin_iff.2 (hv.mono fun u hu hne => hu hne)
    · have h3 : ∀ᶠ u in 𝓝 v, u ≠ z := eventually_ne_nhds hvz
      exact nhdsWithin_le_nhds ((hv.and h3).mono fun u hu => hu.1 hu.2)
  filter_upwards [h1, hH.eventually_analyticAt] with v hv hHv
  exact ((hHv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (hv.mono fun u hu => hu.symm)).limUnder_eq

theorem regular {E D : M → ℤ} (hf : f ∈ diffSpace M 0 E)
    (hg : g ∈ diffSpace M 1 (fun x => -D x)) (x : M) {z : ℂ} (hz : z ∈ (chartAt ℂ x).target)
    (hED : E ((chartAt ℂ x).symm z) = D ((chartAt ℂ x).symm z)) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H z ∧ xi f g x =ᶠ[𝓝[≠] z] H := by
  obtain ⟨u, hu⟩ : ∃ u, u = (chartAt ℂ x).symm z := ⟨_, rfl⟩
  rw [← hu] at hED
  obtain ⟨h1, hh1, e1⟩ := hf u
  obtain ⟨h2, hh2, e2⟩ := hg u
  have hzS : z ∈ dom u x := ⟨hz, by rw [mem_preimage, ← hu]; exact mem_chart_source ℂ u⟩
  have hτz : tr u x z = chartAt ℂ u u := by unfold tr; rw [← hu]
  have hτa := tr_analytic u x hzS
  refine ⟨fun v => h1 (tr u x v) * h2 (tr u x v) * deriv (tr u x) v,
    ((hh1.comp_of_eq hτa hτz).mul (hh2.comp_of_eq hτa hτz)).mul (analyticAt_deriv hτa), ?_⟩
  have e3 : ∀ᶠ s in 𝓝[≠] (chartAt ℂ u u), xi f g u s = h1 s * h2 s := by
    filter_upwards [nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2, self_mem_nhdsWithin]
      with s a b hs
    rw [pow_zero, mul_one] at a
    rw [pow_one, neg_neg] at b
    have hs0 : s - chartAt ℂ u u ≠ 0 := sub_ne_zero.2 hs
    unfold xi
    rw [mul_assoc, a, b, hED,
      show ∀ p q r t : ℂ, p * q * (r * t) = (p * r) * (q * t) from fun _ _ _ _ => by ring,
      ← zpow_add₀ hs0, neg_add_cancel, zpow_zero, one_mul]
  have ht := tr_tendsto u x hzS
  rw [hτz] at ht
  have hS : ∀ᶠ v in 𝓝[≠] z, v ∈ dom u x := nhdsWithin_le_nhds ((isOpen_dom u x).mem_nhds hzS)
  filter_upwards [ht.eventually e3, hS] with v a hv
  rw [xi_tr f g u x hv, a]

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem pole_data {E D : M → ℤ} (hf : f ∈ diffSpace M 0 E)
    (hg : g ∈ diffSpace M 1 (fun x => -D x)) (p : M) (hp : E p = D p + 1)
    (hfp : ¬ ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
      ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
        f ((chartAt ℂ p).symm z) * chartFactor M p z ^ 0 = (z - chartAt ℂ p p) ^ (-D p) * h z)
    (hgp : ¬ ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
      ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
        g ((chartAt ℂ p).symm z) * chartFactor M p z ^ 1 = (z - chartAt ℂ p p) ^ (E p) * h z) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H (chartAt ℂ p p) ∧ H (chartAt ℂ p p) ≠ 0 ∧
      xi f g p =ᶠ[𝓝[≠] (chartAt ℂ p p)] fun s => (s - chartAt ℂ p p)⁻¹ * H s := by
  obtain ⟨h1, hh1, e1⟩ := hf p
  obtain ⟨h2, hh2, e2⟩ := hg p
  obtain ⟨c, hc⟩ : ∃ c, c = chartAt ℂ p p := ⟨_, rfl⟩
  rw [← hc] at hh1 hh2 e1 e2 hfp hgp ⊢
  have hds : ∀ h : ℂ → ℂ, AnalyticAt ℂ h c → AnalyticAt ℂ (dslope h c) c := by
    intro h hh
    obtain ⟨R, hR, hR'⟩ := hh.exists_ball_analyticOnNhd
    exact ((Complex.differentiableOn_dslope (ball_mem_nhds c hR)).2 hR'.differentiableOn).analyticAt
      (ball_mem_nhds c hR)
  have n1 : h1 c ≠ 0 := by
    intro h0
    apply hfp
    refine ⟨dslope h1 c, hds h1 hh1, ?_⟩
    filter_upwards [nhdsWithin_le_nhds e1, self_mem_nhdsWithin] with s a hs
    have hs0 : s - c ≠ 0 := sub_ne_zero.2 hs
    have e : h1 s = (s - c) * dslope h1 c s := by
      rw [← smul_eq_mul, sub_smul_dslope, h0, sub_zero]
    rw [a, e, ← mul_assoc, ← zpow_add_one₀ hs0, hp]
    congr 2
    ring
  have n2 : h2 c ≠ 0 := by
    intro h0
    apply hgp
    refine ⟨dslope h2 c, hds h2 hh2, ?_⟩
    filter_upwards [nhdsWithin_le_nhds e2, self_mem_nhdsWithin] with s b hs
    have hs0 : s - c ≠ 0 := sub_ne_zero.2 hs
    have e : h2 s = (s - c) * dslope h2 c s := by
      rw [← smul_eq_mul, sub_smul_dslope, h0, sub_zero]
    rw [neg_neg] at b
    rw [b, e, ← mul_assoc, ← zpow_add_one₀ hs0, hp]
  refine ⟨fun s => h1 s * h2 s, hh1.mul hh2, mul_ne_zero n1 n2, ?_⟩
  filter_upwards [nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2, self_mem_nhdsWithin] with s a b hs
  have hs0 : s - c ≠ 0 := sub_ne_zero.2 hs
  rw [pow_zero, mul_one] at a
  rw [pow_one, neg_neg] at b
  unfold xi
  rw [mul_assoc, a, b,
    show ∀ p q r t : ℂ, p * q * (r * t) = (p * r) * (q * t) from fun _ _ _ _ => by ring,
    ← zpow_add₀ hs0, show -E p + D p = -1 by omega, zpow_neg_one]

/-! ## Functions on the surface and the local integrals -/

def Sm (φ : M → ℝ) : Prop :=
  ∀ x : M, ContDiffOn ℝ 1 (fun z => φ ((chartAt ℂ x).symm z)) (chartAt ℂ x).target

def pull (x : M) (φ : M → ℝ) : ℂ → ℂ := fun z => (φ ((chartAt ℂ x).symm z) : ℂ)

def Fm (x : M) (ψ φ : M → ℝ) (z : ℂ) : ℂ :=
  open Classical in
  if z ∈ (chartAt ℂ x).target then
    (ψ ((chartAt ℂ x).symm z) : ℂ) * dbar (pull x φ) z * zeta f g x z
  else 0

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem pull_contDiffAt {φ : M → ℝ} (hφ : Sm φ) (x : M) {z : ℂ}
    (hz : z ∈ (chartAt ℂ x).target) : ContDiffAt ℝ 1 (pull x φ) z :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp z
    ((hφ x).contDiffAt ((chartAt ℂ x).open_target.mem_nhds hz))

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem pull_zero (x : M) {φ : M → ℝ} {z : ℂ} (hz : z ∈ (chartAt ℂ x).target)
    (h : ∀ᶠ u in 𝓝 ((chartAt ℂ x).symm z), φ u = 0) : pull x φ =ᶠ[𝓝 z] fun _ => 0 :=
  (((chartAt ℂ x).continuousAt_symm hz).tendsto.eventually h).mono fun v hv => by
    simp [pull, hv]

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem dbar_flat (x : M) {φ : M → ℝ} {p : M} {z : ℂ} (hz : z ∈ (chartAt ℂ x).target)
    (hp : (chartAt ℂ x).symm z = p) (hφ : ∀ᶠ u in 𝓝 p, φ u = φ p) :
    ∀ᶠ v in 𝓝 z, dbar (pull x φ) v = 0 := by
  have h1 : ∀ᶠ v in 𝓝 z, pull x φ v = (φ p : ℂ) := by
    have h := ((chartAt ℂ x).continuousAt_symm hz).tendsto.eventually
      (show ∀ᶠ u in 𝓝 ((chartAt ℂ x).symm z), φ u = φ p by rw [hp]; exact hφ)
    exact h.mono fun v hv => by simp [pull, hv]
  filter_upwards [h1.eventually_nhds] with v hv
  have h2 : pull x φ =ᶠ[𝓝 v] fun _ => (φ p : ℂ) := hv
  rw [dbar_congr h2]
  simp [dbar]

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem Fm_integrable [T2Space M] (x p : M) {ψ φ : M → ℝ} (hψ : Sm ψ) (hφ : Sm φ)
    (hfl : ∀ᶠ u in 𝓝 p, φ u = φ p) {K : Set M} (hK : IsCompact K)
    (hKs : K ⊆ (chartAt ℂ x).source) (hsupp : (∀ u ∉ K, ψ u = 0) ∨ (∀ u ∉ K, φ u = 0))
    (hreg : ∀ z ∈ (chartAt ℂ x).target, (chartAt ℂ x).symm z ≠ p →
      AnalyticAt ℂ (zeta f g x) z) : Integrable (Fm f g x ψ φ) := by
  have hKc : IsCompact (chartAt ℂ x '' K) :=
    hK.image_of_continuousOn ((chartAt ℂ x).continuousOn.mono hKs)
  have hzero : ∀ z ∉ chartAt ℂ x '' K, Fm f g x ψ φ z = 0 := by
    intro z hz
    unfold Fm
    split_ifs with ht
    · have hu : (chartAt ℂ x).symm z ∉ K := fun h => hz ⟨_, h, (chartAt ℂ x).right_inv ht⟩
      rcases hsupp with h | h
      · rw [h _ hu]; simp
      · rw [dbar_of_zero (pull_zero x ht (by
          filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hu] with v hv using h v hv))]
        simp
    · rfl
  refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro hKc hzero)
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases ht : z ∈ (chartAt ℂ x).target
  · have hev : Fm f g x ψ φ =ᶠ[𝓝 z] fun v =>
        (ψ ((chartAt ℂ x).symm v) : ℂ) * dbar (pull x φ) v * zeta f g x v := by
      filter_upwards [(chartAt ℂ x).open_target.mem_nhds ht] with v hv
      simp only [Fm, if_pos hv]
    refine ContinuousAt.congr ?_ hev.symm
    by_cases hp' : (chartAt ℂ x).symm z = p
    · refine (continuousAt_const (y := (0:ℂ))).congr ?_
      filter_upwards [dbar_flat x ht hp' hfl] with v hv
      simp [hv]
    · have h1 : ContinuousAt (fun v => (ψ ((chartAt ℂ x).symm v) : ℂ)) z :=
        (pull_contDiffAt hψ x ht).continuousAt
      have h2 : ContinuousAt (dbar (pull x φ)) z := dbar_continuousAt (pull_contDiffAt hφ x ht)
      exact (h1.mul h2).mul (hreg z ht hp').continuousAt
  · have h0 : z ∉ chartAt ℂ x '' K := by
      rintro ⟨u, hu, h⟩
      exact ht (h ▸ (chartAt ℂ x).map_source (hKs hu))
    refine (continuousAt_const (y := (0:ℂ))).congr ?_
    filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds h0] with v hv
    exact (hzero v hv).symm

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem Fm_sum_right {ι : Type*} [Fintype ι] (x : M) (ψ : M → ℝ) (φ : ι → M → ℝ)
    (hφ : ∀ i, Sm (φ i)) (z : ℂ) :
    Fm f g x ψ (fun u => ∑ i, φ i u) z = ∑ i, Fm f g x ψ (φ i) z := by
  unfold Fm
  split_ifs with ht
  · have h : dbar (pull x (fun u => ∑ i, φ i u)) z = ∑ i, dbar (pull x (φ i)) z := by
      have e : pull x (fun u => ∑ i, φ i u) = fun v => ∑ i, pull x (φ i) v := by
        funext v; simp [pull]
      unfold dbar
      rw [e, fderiv_sum (fun i _ => (pull_contDiffAt (hφ i) x ht).differentiableAt le_rfl)]
      simp only [ContinuousLinearMap.sum_apply, Finset.mul_sum, Finset.sum_add_distrib]
    rw [h, Finset.mul_sum, Finset.sum_mul]
  · simp

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem Fm_sum_left {ι : Type*} [Fintype ι] (x : M) (ψ : ι → M → ℝ) (φ : M → ℝ) (z : ℂ) :
    Fm f g x (fun u => ∑ i, ψ i u) φ z = ∑ i, Fm f g x (ψ i) φ z := by
  unfold Fm
  split_ifs with ht
  · push_cast
    rw [Finset.sum_mul, Finset.sum_mul]
  · simp

theorem det_smul_one (a : ℂ) : (a • (1 : ℂ →L[ℝ] ℂ)).det = Complex.normSq a := by
  have h : ((a • (1 : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ a :=
    LinearMap.ext fun v => by simp
  show LinearMap.det ((a • (1 : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = _
  rw [h, ← Algebra.norm_apply, Algebra.norm_complex_apply]

theorem Fm_change (x y p : M) {ψ φ : M → ℝ} (hφ : Sm φ) (hfl : ∀ᶠ u in 𝓝 p, φ u = φ p)
    (hsupp : ∀ u, (u ∈ (chartAt ℂ x).source ∧ u ∈ (chartAt ℂ y).source) ∨ ψ u = 0 ∨
      (∀ᶠ v in 𝓝 u, φ v = 0))
    (htr : ∀ w ∈ dom x y, (chartAt ℂ y).symm w ≠ p →
      zeta f g y w = zeta f g x (tr x y w) * deriv (tr x y) w) :
    ∫ z, Fm f g x ψ φ z = ∫ z, Fm f g y ψ φ z := by
  have hvan : ∀ a b : M, (∀ u ∈ (chartAt ℂ a).source, u ∈ (chartAt ℂ b).source ∨ ψ u = 0 ∨
      (∀ᶠ v in 𝓝 u, φ v = 0)) → ∀ z ∉ dom b a, Fm f g a ψ φ z = 0 := by
    intro a b h z hz
    unfold Fm
    split_ifs with ht
    · rcases h ((chartAt ℂ a).symm z) ((chartAt ℂ a).map_target ht) with h1 | h1 | h1
      · exact absurd ⟨ht, h1⟩ hz
      · rw [h1]; simp
      · rw [dbar_of_zero (pull_zero a ht h1)]; simp
    · rfl
  have hx := hvan x y (fun u _ => by
    rcases hsupp u with h | h
    exacts [Or.inl h.2, Or.inr h])
  have hy := hvan y x (fun u _ => by
    rcases hsupp u with h | h
    exacts [Or.inl h.1, Or.inr h])
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hx,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hy]
  have himg : tr x y '' dom x y = dom y x := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨(chartAt ℂ x).map_source hw.2, ?_⟩
      rw [mem_preimage, tr_symm x y hw]
      exact (chartAt ℂ y).map_target hw.1
    · intro hz
      have hw : tr y x z ∈ dom x y := by
        refine ⟨(chartAt ℂ y).map_source hz.2, ?_⟩
        rw [mem_preimage, tr_symm y x hz]
        exact (chartAt ℂ x).map_target hz.1
      refine ⟨tr y x z, hw, ?_⟩
      show chartAt ℂ x ((chartAt ℂ y).symm (tr y x z)) = z
      rw [tr_symm y x hz]
      exact (chartAt ℂ x).right_inv hz.1
  have hder : ∀ w ∈ dom x y, HasFDerivWithinAt (tr x y)
      (deriv (tr x y) w • (1 : ℂ →L[ℝ] ℂ)) (dom x y) w := fun w hw =>
    (tr_analytic x y hw).differentiableAt.hasDerivAt.complexToReal_fderiv.hasFDerivWithinAt
  rw [← himg, integral_image_eq_integral_abs_det_fderiv_smul volume
    (isOpen_dom x y).measurableSet hder (tr_injOn x y)]
  refine setIntegral_congr_fun (isOpen_dom x y).measurableSet fun w hw => ?_
  dsimp only
  rw [det_smul_one, abs_of_nonneg (Complex.normSq_nonneg _)]
  have hu := tr_symm x y hw
  have ht : tr x y w ∈ (chartAt ℂ x).target := (chartAt ℂ x).map_source hw.2
  unfold Fm
  rw [if_pos ht, if_pos hw.1, hu]
  by_cases hp' : (chartAt ℂ y).symm w = p
  · have h1 : dbar (pull y φ) w = 0 := (dbar_flat y hw.1 hp' hfl).self_of_nhds
    have h2 : dbar (pull x φ) (tr x y w) = 0 :=
      (dbar_flat x ht (hu.trans hp') hfl).self_of_nhds
    rw [h1, h2]
    simp
  · have hc : dbar (pull y φ) w
        = dbar (pull x φ) (tr x y w) * (starRingEnd ℂ) (deriv (tr x y) w) := by
      have hev : pull y φ =ᶠ[𝓝 w] fun v => pull x φ (tr x y v) := by
        filter_upwards [(isOpen_dom x y).mem_nhds hw] with v hv
        show (φ ((chartAt ℂ y).symm v) : ℂ) = (φ ((chartAt ℂ x).symm (tr x y v)) : ℂ)
        rw [tr_symm x y hv]
      rw [dbar_congr hev]
      exact dbar_comp ((pull_contDiffAt hφ x ht).differentiableAt le_rfl)
        (tr_analytic x y hw).differentiableAt
    rw [hc, htr w hw hp', Complex.real_smul, Complex.normSq_eq_conj_mul_self]
    ring

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem Fm_one_zero [T2Space M] (x p : M) {φ : M → ℝ} (hφ : Sm φ)
    (h0 : ∀ᶠ u in 𝓝 p, φ u = 0) {K : Set M} (hK : IsCompact K)
    (hKs : K ⊆ (chartAt ℂ x).source) (hsupp : ∀ u ∉ K, φ u = 0)
    (hreg : ∀ z ∈ (chartAt ℂ x).target, (chartAt ℂ x).symm z ≠ p →
      AnalyticAt ℂ (zeta f g x) z) : ∫ z, Fm f g x (fun _ => 1) φ z = 0 := by
  classical
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℂ → ℂ, Φ = fun z =>
      if z ∈ (chartAt ℂ x).target then pull x φ z * zeta f g x z else 0 := ⟨_, rfl⟩
  have hKc : IsCompact (chartAt ℂ x '' K) :=
    hK.image_of_continuousOn ((chartAt ℂ x).continuousOn.mono hKs)
  have hout : ∀ z ∉ chartAt ℂ x '' K, Φ =ᶠ[𝓝 z] fun _ => 0 := by
    intro z hz
    filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hz] with v hv
    rw [hΦ]
    dsimp only
    split_ifs with ht
    · have hu : (chartAt ℂ x).symm v ∉ K := fun h => hv ⟨_, h, (chartAt ℂ x).right_inv ht⟩
      simp [pull, hsupp _ hu]
    · rfl
  have hin : ∀ z ∈ (chartAt ℂ x).target, Φ =ᶠ[𝓝 z] fun v => pull x φ v * zeta f g x v := by
    intro z hz
    filter_upwards [(chartAt ℂ x).open_target.mem_nhds hz] with v hv
    rw [hΦ]
    simp only [if_pos hv]
  have hpz : ∀ z ∈ (chartAt ℂ x).target, (chartAt ℂ x).symm z = p →
      pull x φ =ᶠ[𝓝 z] fun _ => 0 := fun z hz hp' => pull_zero x hz (hp' ▸ h0)
  have hΦp : ∀ z ∈ (chartAt ℂ x).target, (chartAt ℂ x).symm z = p → Φ =ᶠ[𝓝 z] fun _ => 0 := by
    intro z hz hp'
    filter_upwards [hin z hz, hpz z hz hp'] with v a b
    rw [a, b, zero_mul]
  have hcd : ContDiff ℝ 1 Φ := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ chartAt ℂ x '' K
    · have ht : z ∈ (chartAt ℂ x).target := by
        obtain ⟨u, hu, rfl⟩ := hz
        exact (chartAt ℂ x).map_source (hKs hu)
      by_cases hp' : (chartAt ℂ x).symm z = p
      · exact contDiffAt_const.congr_of_eventuallyEq (hΦp z ht hp')
      · exact ((pull_contDiffAt hφ x ht).mul
          ((hreg z ht hp').contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq (hin z ht)
    · exact contDiffAt_const.congr_of_eventuallyEq (hout z hz)
  have hcs : HasCompactSupport Φ :=
    HasCompactSupport.intro hKc (fun z hz => (hout z hz).self_of_nhds)
  have he : ∀ z, Fm f g x (fun _ => 1) φ z = dbar Φ z := by
    intro z
    by_cases ht : z ∈ (chartAt ℂ x).target
    · unfold Fm
      rw [if_pos ht]
      by_cases hp' : (chartAt ℂ x).symm z = p
      · rw [dbar_of_zero (hpz z ht hp'), dbar_of_zero (hΦp z ht hp')]
        simp
      · have hz := (hreg z ht hp').differentiableAt
        rw [dbar_congr (hin z ht), dbar_mul ((pull_contDiffAt hφ x ht).differentiableAt le_rfl)
          (hz.restrictScalars ℝ), dbar_holo hz]
        simp
    · have hz : z ∉ chartAt ℂ x '' K := by
        rintro ⟨u, hu, rfl⟩
        exact ht ((chartAt ℂ x).map_source (hKs hu))
      rw [dbar_of_zero (hout z hz)]
      unfold Fm
      rw [if_neg ht]
  rw [integral_congr_ae (Eventually.of_forall he)]
  exact (integral_dbar hcd hcs).2

/-! ## Bump functions -/

def bump (x : M) (r : ℝ) (u : M) : ℝ :=
  open Classical in
  if u ∈ (chartAt ℂ x).source then beta r (Complex.normSq (chartAt ℂ x u - chartAt ℂ x x)) else 0

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem bump_supp {x : M} {r : ℝ} (hr : 0 < r) :
    ∀ u ∉ (chartAt ℂ x).symm '' closedBall (chartAt ℂ x x) r, bump x r u = 0 := by
  intro u hu
  unfold bump
  split_ifs with h
  · refine beta_zero hr ?_
    by_contra hlt
    push_neg at hlt
    refine hu ⟨chartAt ℂ x u, ?_, (chartAt ℂ x).left_inv h⟩
    rw [mem_closedBall_iff_norm]
    rw [Complex.normSq_eq_abs, ← Complex.norm_eq_abs] at hlt
    exact le_of_lt (lt_of_pow_lt_pow_left₀ 2 hr.le hlt)
  · rfl

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem bump_one {x : M} {r : ℝ} (hr : 0 < r) {u : M} (h : u ∈ (chartAt ℂ x).source)
    (hu : chartAt ℂ x u ∈ ball (chartAt ℂ x x) (r/2)) : bump x r u = 1 := by
  unfold bump
  rw [if_pos h]
  refine beta_one hr ?_
  rw [mem_ball_iff_norm] at hu
  rw [Complex.normSq_eq_abs, ← Complex.norm_eq_abs]
  nlinarith [norm_nonneg (chartAt ℂ x u - chartAt ℂ x x)]

theorem bump_sm [T2Space M] {x : M} {r : ℝ} (hr : 0 < r)
    (hsub : closedBall (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target) : Sm (bump x r) := by
  intro y z hz
  refine ContDiffAt.contDiffWithinAt ?_
  have hK : IsCompact ((chartAt ℂ x).symm '' closedBall (chartAt ℂ x x) r) :=
    (isCompact_closedBall _ _).image_of_continuousOn ((chartAt ℂ x).continuousOn_symm.mono hsub)
  by_cases hu : (chartAt ℂ y).symm z ∈ (chartAt ℂ x).symm '' closedBall (chartAt ℂ x x) r
  · have hsrc : (chartAt ℂ y).symm z ∈ (chartAt ℂ x).source := by
      obtain ⟨s, hs, h⟩ := hu
      rw [← h]; exact (chartAt ℂ x).map_target (hsub hs)
    have hzd : z ∈ dom x y := ⟨hz, hsrc⟩
    have h1 : ContDiffAt ℝ 1 (tr x y) z :=
      (((tr_contDiff x y).contDiffAt ((isOpen_dom x y).mem_nhds hzd)).of_le le_top).restrict_scalars ℝ
    have h2 : ContDiffAt ℝ 1 (fun v => beta r (Complex.normSq (tr x y v - chartAt ℂ x x))) z :=
      (beta_contDiff r).contDiffAt.comp z
        (normSq_contDiff.contDiffAt.comp z (h1.sub contDiffAt_const))
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_dom x y).mem_nhds hzd] with v hv
    unfold bump
    rw [if_pos (show (chartAt ℂ y).symm v ∈ (chartAt ℂ x).source from hv.2)]
    rfl
  · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [((chartAt ℂ y).continuousAt_symm hz).tendsto.eventually
      (hK.isClosed.isOpen_compl.mem_nhds hu)] with v hv
    exact bump_supp hr _ hv

/-! ## The contribution of the pole -/

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem pole_integral [T2Space M] (p : M) {H : ℂ → ℂ} {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    (hsub : ∀ s ∈ ball (chartAt ℂ p p) R, s ∈ (chartAt ℂ p).target ∧ AnalyticAt ℂ H s)
    (hzp : ∀ s ∈ ball (chartAt ℂ p p) R, s ≠ chartAt ℂ p p →
      zeta f g p s = (s - chartAt ℂ p p)⁻¹ * H s)
    (hH0 : H (chartAt ℂ p p) ≠ 0) : ∫ z, Fm f g p (fun _ => 1) (bump p r) z ≠ 0 := by
  obtain ⟨c, hc⟩ : ∃ c, c = chartAt ℂ p p := ⟨_, rfl⟩
  rw [← hc] at hsub hzp hH0
  have hclR : closedBall c r ⊆ ball c R := closedBall_subset_ball hrR
  have hcl : closedBall c r ⊆ (chartAt ℂ p).target := fun s hs => (hsub s (hclR hs)).1
  have hβd : Differentiable ℝ (beta r) := (beta_contDiff r).differentiable le_rfl
  have hbig : ∀ z ∉ closedBall c r, r^2 < Complex.normSq (z - c) := by
    intro z hz
    rw [mem_closedBall_iff_norm, not_le] at hz
    rw [Complex.normSq_eq_abs, ← Complex.norm_eq_abs]
    exact pow_lt_pow_left₀ hz hr.le two_ne_zero
  have hF : ∀ z, Fm f g p (fun _ => 1) (bump p r) z
      = 2 * ((deriv (beta r) (Complex.normSq (z - c)) : ℝ) : ℂ) * H z := by
    intro z
    by_cases hz : z ∈ closedBall c r
    · have ht := hcl hz
      have hpull : pull p (bump p r) =ᶠ[𝓝 z] fun w => (beta r (Complex.normSq (w - c)) : ℂ) := by
        filter_upwards [(chartAt ℂ p).open_target.mem_nhds ht] with v hv
        unfold pull bump
        rw [if_pos ((chartAt ℂ p).map_target hv), (chartAt ℂ p).right_inv hv, hc]
      unfold Fm
      rw [if_pos ht, dbar_congr hpull, dbar_radial hβd]
      by_cases hzc : z = c
      · have h0 : deriv (beta r) (Complex.normSq (z - c)) = 0 := by
          rw [hzc, sub_self, map_zero]
          exact beta_deriv_small hr (by positivity)
        rw [h0]
        simp
      · have h1 : z - c ≠ 0 := sub_ne_zero.2 hzc
        rw [hzp z (hclR hz) hzc]
        push_cast
        field_simp
        ring
    · have h0 : deriv (beta r) (Complex.normSq (z - c)) = 0 := beta_deriv_big hr (hbig z hz)
      rw [h0]
      unfold Fm
      split_ifs with ht
      · have hK : IsCompact ((chartAt ℂ p).symm '' closedBall c r) :=
          (isCompact_closedBall _ _).image_of_continuousOn
            ((chartAt ℂ p).continuousOn_symm.mono hcl)
        have hu : (chartAt ℂ p).symm z ∉ (chartAt ℂ p).symm '' closedBall c r := by
          rintro ⟨s, hs, h⟩
          have h' := congrArg (chartAt ℂ p) h
          rw [(chartAt ℂ p).right_inv (hcl hs), (chartAt ℂ p).right_inv ht] at h'
          exact hz (h' ▸ hs)
        rw [dbar_of_zero (pull_zero p ht (by
          filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hu] with v hv
          exact bump_supp hr v (by rw [← hc]; exact hv)))]
        simp
      · simp
  obtain ⟨G, hGdef⟩ : ∃ G : ℂ → ℂ, G = dslope H c := ⟨_, rfl⟩
  have hR : 0 < R := hr.trans hrR
  have hG : DifferentiableOn ℂ G (ball c R) := by
    rw [hGdef]
    exact (Complex.differentiableOn_dslope (ball_mem_nhds c hR)).2
      (fun s hs => (hsub s hs).2.differentiableAt.differentiableWithinAt)
  have hGa : ∀ z ∈ closedBall c r, AnalyticAt ℂ G z := fun z hz =>
    hG.analyticAt (isOpen_ball.mem_nhds (hclR hz))
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : ℂ → ℂ, Ψ = fun z => (beta r (Complex.normSq (z - c)) : ℂ) * G z :=
    ⟨_, rfl⟩
  have hΨ0 : ∀ z ∉ closedBall c r, Ψ =ᶠ[𝓝 z] fun _ => 0 := by
    intro z hz
    filter_upwards [(Metric.isClosed_ball).isOpen_compl.mem_nhds hz] with v hv
    rw [hΨdef]
    dsimp only
    rw [beta_zero hr (hbig v hv).le]
    simp
  have hΨ : ContDiff ℝ 1 Ψ := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ closedBall c r
    · rw [hΨdef]
      exact (radial_contDiff r c).contDiffAt.mul ((hGa z hz).contDiffAt.restrict_scalars ℝ)
    · exact contDiffAt_const.congr_of_eventuallyEq (hΨ0 z hz)
  have hΨc : HasCompactSupport Ψ :=
    HasCompactSupport.intro (isCompact_closedBall c r) (fun z hz => (hΨ0 z hz).self_of_nhds)
  have hdΨ : ∀ z, dbar Ψ z
      = 2 * ((deriv (beta r) (Complex.normSq (z - c)) : ℝ) : ℂ) * (z - c) * G z := by
    intro z
    by_cases hz : z ∈ closedBall c r
    · have hGd := (hGa z hz).differentiableAt
      rw [hΨdef, dbar_mul ((radial_contDiff r c).differentiable le_rfl z)
        (hGd.restrictScalars ℝ), dbar_holo hGd, dbar_radial hβd]
      ring
    · rw [dbar_of_zero (hΨ0 z hz), beta_deriv_big hr (hbig z hz)]
      simp
  have hsplit : ∀ z, Fm f g p (fun _ => 1) (bump p r) z
      = 2 * H c * ((deriv (beta r) (Complex.normSq (z - c)) : ℝ) : ℂ) + dbar Ψ z := by
    intro z
    have h : H z = H c + (z - c) * G z := by
      rw [hGdef, ← smul_eq_mul, sub_smul_dslope]
      ring
    rw [hF, hdΨ, h]
    ring
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℂ → ℝ, κ = fun z => deriv (beta r) (Complex.normSq (z - c)) :=
    ⟨_, rfl⟩
  have hκc : Continuous κ := by
    rw [hκdef]
    exact ((beta_contDiff r).continuous_deriv le_rfl).comp
      (Complex.continuous_normSq.comp (continuous_id.sub continuous_const))
  have hκs : HasCompactSupport κ :=
    HasCompactSupport.intro (isCompact_closedBall c r) (fun z hz => by
      rw [hκdef]; exact beta_deriv_big hr (hbig z hz))
  have hκle : ∀ z, κ z ≤ 0 := fun z => by rw [hκdef]; exact antitone_deriv_nonpos (beta_antitone hr) hβd _
  have hr2 : (0:ℝ) < r^2 := by positivity
  obtain ⟨t0, ht0, hslope⟩ := exists_deriv_eq_slope (beta r) hr2
    (beta_contDiff r).continuous.continuousOn hβd.differentiableOn
  have hneg : deriv (beta r) t0 < 0 := by
    rw [hslope, beta_zero hr le_rfl, beta_one hr (by positivity : (0:ℝ) ≤ r^2/4), sub_zero]
    exact div_neg_of_neg_of_pos (by norm_num) hr2
  have hz1 : κ (c + (Real.sqrt t0 : ℂ)) = deriv (beta r) t0 := by
    rw [hκdef]
    dsimp only
    rw [add_sub_cancel_left, Complex.normSq_ofReal, Real.mul_self_sqrt ht0.1.le]
  have hint : (∫ z, κ z) < 0 := by
    have h := (hκc.neg).integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume)
      (hκs.comp_left (g := Neg.neg) neg_zero)
      (fun z => neg_nonneg.2 (hκle z)) (x := c + (Real.sqrt t0 : ℂ))
      (neg_ne_zero.2 (by rw [hz1]; exact hneg.ne))
    rw [integral_neg] at h
    linarith
  have hκi : Integrable (fun z => 2 * H c * (κ z : ℂ)) :=
    (hκc.integrable_of_hasCompactSupport hκs).ofReal.const_mul _
  have hsplit' : ∀ z, Fm f g p (fun _ => 1) (bump p r) z = 2 * H c * (κ z : ℂ) + dbar Ψ z := by
    intro z; rw [hsplit, hκdef]
  have hof : (∫ z, (κ z : ℂ)) = ((∫ z, κ z : ℝ) : ℂ) := integral_ofReal
  rw [integral_congr_ae (Eventually.of_forall hsplit'),
    integral_add hκi (integral_dbar hΨ hΨc).1, (integral_dbar hΨ hΨc).2, add_zero,
    integral_mul_left, hof]
  exact mul_ne_zero (mul_ne_zero two_ne_zero hH0) (Complex.ofReal_ne_zero.2 hint.ne)

end ResidueAux

open ResidueAux in
/-- **Residue theorem obstruction**: the two jumps at `p` cannot occur simultaneously. -/
theorem not_both_jump (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (D E : M → ℤ) (p : M) (hp : E p = D p + 1)
    (hne : ∀ x, x ≠ p → E x = D x) :
    ¬ ((∃ q ∈ diffSpace M 0 E, ¬ ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
          ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
            q ((chartAt ℂ p).symm z) * chartFactor M p z ^ 0 =
              (z - chartAt ℂ p p) ^ (-D p) * h z) ∧
      (∃ q ∈ diffSpace M 1 (fun x => -D x), ¬ ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
          ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
            q ((chartAt ℂ p).symm z) * chartFactor M p z ^ 1 =
              (z - chartAt ℂ p p) ^ (E p) * h z)) := by
  classical
  rintro ⟨⟨f, hf, hfp⟩, ⟨g, hg, hgp⟩⟩
  obtain ⟨H, hH, hH0, hxiH⟩ := pole_data f g hf hg p hp hfp hgp
  obtain ⟨c, hc⟩ : ∃ c, c = chartAt ℂ p p := ⟨_, rfl⟩
  rw [← hc] at hH hH0 hxiH
  have hct : c ∈ (chartAt ℂ p).target := by rw [hc]; exact mem_chart_target ℂ p
  obtain ⟨R, hR, hRsub⟩ : ∃ R > 0, ∀ s ∈ ball c R, s ∈ (chartAt ℂ p).target ∧
      AnalyticAt ℂ H s ∧ (s ∈ ({c}ᶜ : Set ℂ) → xi f g p s = (s - c)⁻¹ * H s) :=
    Metric.eventually_nhds_iff_ball.1 (Filter.Eventually.and
      (show ∀ᶠ s in 𝓝 c, s ∈ (chartAt ℂ p).target from (chartAt ℂ p).open_target.mem_nhds hct)
      (hH.eventually_analyticAt.and (eventually_nhdsWithin_iff.1 hxiH)))
  have hzp : ∀ s ∈ ball c R, s ≠ c → zeta f g p s = (s - c)⁻¹ * H s := by
    intro s hs hsc
    have h1 : xi f g p =ᶠ[𝓝 s] fun v => (v - c)⁻¹ * H v := by
      filter_upwards [isOpen_ball.mem_nhds hs, eventually_ne_nhds hsc] with v hv hvc
      exact (hRsub v hv).2.2 hvc
    have ha : AnalyticAt ℂ (fun v => (v - c)⁻¹ * H v) s :=
      ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.2 hsc)).mul (hRsub s hs).2.1
    exact (zeta_eq f g ha (h1.filter_mono nhdsWithin_le_nhds)).self_of_nhds
  -- radii and the finite cover
  have hrad : ∀ x : M, ∃ ρ > 0, closedBall (chartAt ℂ x x) ρ ⊆ (chartAt ℂ x).target := by
    intro x
    obtain ⟨ρ, hρ, h⟩ := Metric.isOpen_iff.1 (chartAt ℂ x).open_target _ (mem_chart_target ℂ x)
    exact ⟨ρ/2, by positivity, (closedBall_subset_ball (by linarith)).trans h⟩
  choose ρ0 hρ0 hρ0s using hrad
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : M → ℝ, ρ = Function.update ρ0 p (R/2) := ⟨_, rfl⟩
  have hρp : ρ p = R/2 := by rw [hρdef, Function.update_self]
  have hρpos : ∀ x, 0 < ρ x := fun x => by
    rcases eq_or_ne x p with h | h
    · rw [h, hρp]; positivity
    · rw [hρdef, Function.update_of_ne h]; exact hρ0 x
  have hρsub : ∀ x, closedBall (chartAt ℂ x x) (ρ x) ⊆ (chartAt ℂ x).target := fun x => by
    rcases eq_or_ne x p with h | h
    · rw [h, hρp, ← hc]
      exact fun s hs => (hRsub s (closedBall_subset_ball (by linarith) hs)).1
    · rw [hρdef, Function.update_of_ne h]; exact hρ0s x
  obtain ⟨W, hW⟩ : ∃ W : M → Set M, W = fun x => (chartAt ℂ x).source ∩
      chartAt ℂ x ⁻¹' ball (chartAt ℂ x x) (ρ x / 2) := ⟨_, rfl⟩
  have hWo : ∀ x, IsOpen (W x) := fun x => by
    rw [hW]; exact (chartAt ℂ x).isOpen_inter_preimage isOpen_ball
  have hWm : ∀ x, x ∈ W x := fun x => by
    rw [hW]; exact ⟨mem_chart_source ℂ x, mem_ball_self (by have := hρpos x; positivity)⟩
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover W
    (fun x _ => (hWo x).mem_nhds (hWm x))
  obtain ⟨pts, hpts⟩ : ∃ pts : Fin (t.card + 1) → M,
      pts = Fin.cons p (fun i => (t.equivFin.symm i : M)) := ⟨_, rfl⟩
  have hpts0 : pts 0 = p := by rw [hpts, Fin.cons_zero]
  obtain ⟨b, hb⟩ : ∃ b : Fin (t.card + 1) → M → ℝ, b = fun i => bump (pts i) (ρ (pts i)) :=
    ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin (t.card + 1) → M → ℝ, φ = fun i u =>
      b i u * ∏ j ∈ Finset.univ.filter (· < i), (1 - b j u) := ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K : Fin (t.card + 1) → Set M, K = fun i =>
      (chartAt ℂ (pts i)).symm '' closedBall (chartAt ℂ (pts i) (pts i)) (ρ (pts i)) := ⟨_, rfl⟩
  have hKc : ∀ i, IsCompact (K i) := fun i => by
    rw [hKdef]
    exact (isCompact_closedBall _ _).image_of_continuousOn
      ((chartAt ℂ (pts i)).continuousOn_symm.mono (hρsub _))
  have hKs : ∀ i, K i ⊆ (chartAt ℂ (pts i)).source := fun i => by
    rw [hKdef]
    rintro u ⟨s, hs, rfl⟩
    exact (chartAt ℂ (pts i)).map_target (hρsub _ hs)
  have hsupp : ∀ i, ∀ u ∉ K i, φ i u = 0 := fun i u hu => by
    have h : b i u = 0 := by
      rw [hb]; rw [hKdef] at hu; exact bump_supp (hρpos _) u hu
    rw [hφ]
    dsimp only
    rw [h, zero_mul]
  have hbsm : ∀ i, Sm (b i) := fun i => by
    rw [hb]; exact bump_sm (hρpos _) (hρsub _)
  have hsm : ∀ i, Sm (φ i) := fun i x => by
    rw [hφ]
    exact (hbsm i x).mul (contDiffOn_prod fun j _ => contDiffOn_const.sub (hbsm j x))
  have hbW : ∀ i, ∀ u ∈ W (pts i), b i u = 1 := fun i u hu => by
    rw [hW] at hu
    rw [hb]
    exact bump_one (hρpos _) hu.1 hu.2
  have hsum : ∀ u, ∑ i, φ i u = 1 := by
    intro u
    have h0 : ∏ j, (1 - b j u) = 0 := by
      obtain ⟨x, hx, hux⟩ := mem_iUnion₂.1 (ht (mem_univ u))
      have hpx : pts (Fin.succ (t.equivFin ⟨x, hx⟩)) = x := by
        rw [hpts, Fin.cons_succ, Equiv.symm_apply_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ (Fin.succ (t.equivFin ⟨x, hx⟩))) ?_
      rw [hbW _ u (by rw [hpx]; exact hux), sub_self]
    have h1 := Finset.prod_one_sub_ordered Finset.univ (fun i => b i u)
    rw [h0] at h1
    rw [hφ]
    dsimp only
    linarith
  have hφ0 : φ 0 = bump p (R/2) := by
    funext u
    have he : Finset.univ.filter (· < (0 : Fin (t.card + 1))) = ∅ :=
      Finset.filter_false_of_mem fun j _ => Fin.not_lt_zero j
    rw [hφ]
    dsimp only
    rw [he, Finset.prod_empty, mul_one, hb]
    dsimp only
    rw [hpts0, hρp]
  have hzero : ∀ i, i ≠ 0 → ∀ u ∈ W p, φ i u = 0 := fun i hi u hu => by
    have h : ∏ j ∈ Finset.univ.filter (· < i), (1 - b j u) = 0 := by
      refine Finset.prod_eq_zero (i := 0) (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        Fin.pos_of_ne_zero hi⟩) ?_
      rw [hbW 0 u (by rw [hpts0]; exact hu), sub_self]
    rw [hφ]
    dsimp only
    rw [h, mul_zero]
  have hWp : W p ∈ 𝓝 p := (hWo p).mem_nhds (hWm p)
  have hflat : ∀ i, ∀ᶠ u in 𝓝 p, φ i u = φ i p := by
    intro i
    rcases eq_or_ne i 0 with hi | hi
    · have h1 : ∀ u ∈ W p, φ i u = 1 := fun u hu => by
        have h2 : b 0 u = 1 := hbW 0 u (by rw [hpts0]; exact hu)
        rw [hi, hφ0]
        rw [hb] at h2
        dsimp only at h2
        rwa [hpts0, hρp] at h2
      filter_upwards [hWp] with u hu
      rw [h1 u hu, h1 p (hWm p)]
    · filter_upwards [hWp] with u hu
      rw [hzero i hi u hu, hzero i hi p (hWm p)]
  have hreg : ∀ x : M, ∀ z ∈ (chartAt ℂ x).target, (chartAt ℂ x).symm z ≠ p →
      AnalyticAt ℂ (zeta f g x) z := by
    intro x z hz hzp'
    obtain ⟨H', hH', he⟩ := regular f g hf hg x hz (hne _ hzp')
    exact hH'.congr (zeta_eq f g hH' he).symm
  have htr : ∀ x y : M, ∀ w ∈ dom x y, (chartAt ℂ y).symm w ≠ p →
      zeta f g y w = zeta f g x (tr x y w) * deriv (tr x y) w := by
    intro x y w hw hwp
    have ht' : tr x y w ∈ (chartAt ℂ x).target := (chartAt ℂ x).map_source hw.2
    obtain ⟨H', hH', he⟩ := regular f g hf hg x ht' (hne _ (by rw [tr_symm x y hw]; exact hwp))
    have hτ := tr_analytic x y hw
    have ha : AnalyticAt ℂ (fun v => H' (tr x y v) * deriv (tr x y) v) w :=
      (hH'.comp_of_eq hτ rfl).mul (analyticAt_deriv hτ)
    have he' : xi f g y =ᶠ[𝓝[≠] w] fun v => H' (tr x y v) * deriv (tr x y) v := by
      have hS : ∀ᶠ v in 𝓝[≠] w, v ∈ dom x y :=
        nhdsWithin_le_nhds ((isOpen_dom x y).mem_nhds hw)
      filter_upwards [(tr_tendsto x y hw).eventually he, hS] with v a hv
      rw [xi_tr f g x y hv, a]
    rw [(zeta_eq f g ha he').self_of_nhds, (zeta_eq f g hH' he).self_of_nhds]
  -- the total vanishes
  have hint : ∀ (x : M) (i j : Fin (t.card + 1)) (K' : Set M), IsCompact K' →
      K' ⊆ (chartAt ℂ x).source → ((∀ u ∉ K', φ j u = 0) ∨ (∀ u ∉ K', φ i u = 0)) →
      Integrable (Fm f g x (φ j) (φ i)) := fun x i j K' h1 h2 h3 =>
    Fm_integrable f g x p (hsm j) (hsm i) (hflat i) h1 h2 h3 (hreg x)
  have htot : ∑ i, ∫ z, Fm f g (pts i) (fun _ => 1) (φ i) z = 0 := by
    have h1 : ∀ i, ∫ z, Fm f g (pts i) (fun _ => 1) (φ i) z
        = ∑ j, ∫ z, Fm f g (pts i) (φ j) (φ i) z := by
      intro i
      rw [← integral_finset_sum _ (fun j _ => hint (pts i) i j (K i) (hKc i) (hKs i)
        (Or.inr (hsupp i)))]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      have e : (fun _ : M => (1:ℝ)) = fun u => ∑ j, φ j u := funext fun u => (hsum u).symm
      dsimp only
      rw [e, Fm_sum_left]
    have h2 : ∀ i j, ∫ z, Fm f g (pts i) (φ j) (φ i) z = ∫ z, Fm f g (pts j) (φ j) (φ i) z := by
      intro i j
      refine Fm_change f g (pts i) (pts j) p (hsm i) (hflat i) (fun u => ?_) (htr _ _)
      by_cases huj : u ∈ K j
      · by_cases hui : u ∈ K i
        · exact Or.inl ⟨hKs i hui, hKs j huj⟩
        · refine Or.inr (Or.inr ?_)
          filter_upwards [(hKc i).isClosed.isOpen_compl.mem_nhds hui] with v hv
          exact hsupp i v hv
      · exact Or.inr (Or.inl (hsupp j u huj))
    have h3 : ∀ j, ∑ i, ∫ z, Fm f g (pts j) (φ j) (φ i) z = 0 := by
      intro j
      rw [← integral_finset_sum _ (fun i _ => hint (pts j) i j (K j) (hKc j) (hKs j)
        (Or.inl (hsupp j)))]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
      dsimp only [Pi.zero_apply]
      rw [← Fm_sum_right f g (pts j) (φ j) φ hsm]
      have e : (fun u => ∑ i, φ i u) = fun _ : M => (1:ℝ) := funext hsum
      rw [e]
      unfold Fm
      split_ifs with hz
      · have h0 : dbar (pull (pts j) (fun _ : M => (1:ℝ))) z = 0 := by
          unfold dbar pull
          simp
        rw [h0]
        simp
      · rfl
    calc ∑ i, ∫ z, Fm f g (pts i) (fun _ => 1) (φ i) z
        = ∑ i, ∑ j, ∫ z, Fm f g (pts i) (φ j) (φ i) z := Finset.sum_congr rfl fun i _ => h1 i
      _ = ∑ i, ∑ j, ∫ z, Fm f g (pts j) (φ j) (φ i) z :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h2 i j
      _ = ∑ j, ∑ i, ∫ z, Fm f g (pts j) (φ j) (φ i) z := Finset.sum_comm
      _ = 0 := Finset.sum_eq_zero fun j _ => h3 j
  have hrest : ∀ i, i ≠ 0 → ∫ z, Fm f g (pts i) (fun _ => 1) (φ i) z = 0 := fun i hi =>
    Fm_one_zero f g (pts i) p (hsm i) (by filter_upwards [hWp] with u hu using hzero i hi u hu)
      (hKc i) (hKs i) (hsupp i) (hreg _)
  rw [Finset.sum_eq_single 0 (fun i _ hi => hrest i hi) (by simp), hpts0, hφ0] at htot
  refine pole_integral f g p (H := H) (R := R) (r := R/2) (by positivity) (by linarith)
    ?_ ?_ ?_ htot
  · rw [← hc]; exact fun s hs => ⟨(hRsub s hs).1, (hRsub s hs).2.1⟩
  · rw [← hc]; exact hzp
  · rw [← hc]; exact hH0

end ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch
