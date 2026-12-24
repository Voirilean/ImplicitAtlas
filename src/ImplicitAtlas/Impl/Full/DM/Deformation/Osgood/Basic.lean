import Mathlib
import ImplicitAtlas.Specs.Full.DM.CurveFamilyData

/-!
# Osgood's theorem

An injective holomorphic map from an open subset of `ℂ^d` to `ℂ^d` has invertible derivative
everywhere (Narasimhan, *Several Complex Variables*, Ch. 5, Theorem 5; Rosay, *Injective
holomorphic mappings*, Amer. Math. Monthly 89 (1982)).

Induction on `d`.  If `Df(p) ≠ 0`, a coordinate change makes one component of `f` a coordinate and
the induction hypothesis applies to a slice.  So `Df` vanishes wherever its determinant does.  If
such a point exists (`d ≥ 2`), a suitable directional derivative of the Jacobian determinant cuts
out a smooth hypersurface contained in the zero set, on which `f` is constant.  `d = 1` is the
classical `k`-th root argument.
-/

noncomputable section
open scoped Topology ContDiff
open Metric Filter Set

namespace ImplicitAtlas.Full.DM.Impl.Deformation

namespace OsgoodAux

variable {d : ℕ}

theorem clm_eq_sum (L : (Fin d → ℂ) →L[ℂ] ℂ) :
    L = ∑ k, L (Pi.single k 1) • (ContinuousLinearMap.proj k : (Fin d → ℂ) →L[ℂ] ℂ) := by
  apply ContinuousLinearMap.ext
  intro x
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : (Pi.single k (x k) : Fin d → ℂ) = x k • (Pi.single k 1 : Fin d → ℂ) := by
    rw [← Pi.single_smul]; simp
  rw [h, map_smul, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    smul_eq_mul, mul_comm]

/-- Directional derivatives of holomorphic functions of several variables are holomorphic. -/
theorem differentiableOn_fderiv_apply {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {f : (Fin d → ℂ) → ℂ} (hf : DifferentiableOn ℂ f U) (v : Fin d → ℂ) :
    DifferentiableOn ℂ (fun z => fderiv ℂ f z v) U := by
  intro z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  have hfz : ContinuousAt f z := hf.continuousOn.continuousAt (hU.mem_nhds hz)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (hU.mem_nhds hz)
    (hfz.norm.eventually_lt_const (lt_add_one ‖f z‖)))
  set M := ‖f z‖ + 1 with hM
  have hM0 : 0 ≤ M := by positivity
  have hmem : ∀ (w u : Fin d → ℂ) (r : ℝ), ‖w - z‖ + r * ‖u‖ < ρ → ∀ t : ℂ, ‖t‖ ≤ r →
      w + t • u ∈ ball z ρ := by
    intro w u r h t ht
    rw [mem_ball_iff_norm, show w + t • u - z = (w - z) + t • u by abel]
    calc _ ≤ ‖w - z‖ + ‖t • u‖ := norm_add_le _ _
      _ ≤ ‖w - z‖ + r * ‖u‖ := by rw [norm_smul]; gcongr
      _ < ρ := h
  have hfd : ∀ w ∈ ball z ρ, DifferentiableAt ℂ f w := fun w hw =>
    hf.differentiableAt (hU.mem_nhds (hball hw).1)
  have hline : ∀ (w u : Fin d → ℂ) (r : ℝ), 0 < r → ‖w - z‖ + r * ‖u‖ < ρ →
      DiffContOnCl ℂ (fun t : ℂ => f (w + t • u)) (ball 0 r) := by
    intro w u r hr h
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball (0:ℂ) hr.ne']
    intro t ht
    have ht' : ‖t‖ ≤ r := by simpa using ht
    have h1 : DifferentiableAt ℂ (fun t : ℂ => w + t • u) t := by fun_prop
    exact ((hfd _ (hmem w u r h t ht')).comp t h1).differentiableWithinAt
  have hder : ∀ w u : Fin d → ℂ, w ∈ ball z ρ →
      HasDerivAt (fun t : ℂ => f (w + t • u)) (fderiv ℂ f w u) 0 := by
    intro w u hw
    have h1 : HasDerivAt (fun t : ℂ => w + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0:ℂ)).smul_const u).const_add w
    have h2 : HasFDerivAt f (fderiv ℂ f w) (w + (0:ℂ) • u) := by
      rw [zero_smul, add_zero]; exact (hfd w hw).hasFDerivAt
    exact h2.comp_hasDerivAt (0:ℂ) h1
  have hbound : ∀ w ∈ ball z (ρ/2), ‖fderiv ℂ f w‖ ≤ M / (ρ/4) := by
    intro w hw
    have hwρ : w ∈ ball z ρ := ball_subset_ball (by linarith) hw
    have hw' : ‖w - z‖ < ρ/2 := mem_ball_iff_norm.1 hw
    have hunit : ∀ u : Fin d → ℂ, ‖u‖ ≤ 1 → ‖fderiv ℂ f w u‖ ≤ M / (ρ/4) := by
      intro u hu
      have hlt : ‖w - z‖ + ρ/4 * ‖u‖ < ρ := by
        have := mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ ρ/4 by positivity)
        linarith
      rw [← (hder w u hwρ).deriv]
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
        (hline w u _ (by positivity) hlt) ?_
      intro t ht
      have ht' : ‖t‖ ≤ ρ/4 := (mem_sphere_zero_iff_norm.1 ht).le
      exact (hball (hmem w u _ hlt t ht')).2.le
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    have hn : (0:ℝ) < ‖u‖ := norm_pos_iff.2 hu
    have h1 := hunit ((‖u‖ : ℂ)⁻¹ • u) (by
      rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hn.ne'])
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_le_iff₀ hn] at h1
    exact h1.trans_eq (mul_comm _ _)
  have hlip : LipschitzOnWith (Real.toNNReal (M/(ρ/4))) f (ball z (ρ/2)) := by
    refine (convex_ball z (ρ/2)).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℂ)
      (fun w hw => hfd w (ball_subset_ball (by linarith) hw)) (fun w hw => ?_)
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (by positivity)]
    exact hbound w hw
  suffices key : ∀ v : Fin d → ℂ, ‖v‖ ≤ 1 → DifferentiableAt ℂ (fun w => fderiv ℂ f w v) z by
    have hpos : (0:ℝ) < ‖v‖ + 1 := by positivity
    have hc : ((‖v‖ + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
    have h1 := (key (((‖v‖ + 1 : ℝ) : ℂ)⁻¹ • v) (by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
        inv_mul_le_iff₀ hpos]
      linarith)).const_mul ((‖v‖ + 1 : ℝ) : ℂ)
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    dsimp only
    rw [map_smul, smul_eq_mul, mul_inv_cancel_left₀ hc]
  intro v hv
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ρ/8 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℂ, c = fun θ =>
      circleMap 0 r θ * Complex.I * (circleMap 0 r θ) ^ (-2 : ℤ) := ⟨_, rfl⟩
  have hcc : Continuous c := by
    rw [hc]
    exact ((continuous_circleMap 0 r).mul continuous_const).mul
      ((continuous_circleMap 0 r).zpow₀ (-2) fun θ => Or.inl (circleMap_ne_center hr0.ne'))
  have hζ : ∀ θ, ‖circleMap 0 r θ‖ = r := fun θ =>
    mem_sphere_zero_iff_norm.1 (circleMap_mem_sphere 0 hr0.le θ)
  have hpt : ∀ w ∈ ball z r, ∀ θ, w + circleMap 0 r θ • v ∈ ball z (ρ/2) := by
    intro w hw θ
    rw [mem_ball_iff_norm, show w + circleMap 0 r θ • v - z = (w - z) + circleMap 0 r θ • v by abel]
    have h1 : ‖circleMap 0 r θ • v‖ ≤ r := by
      rw [norm_smul, hζ]; exact mul_le_of_le_one_right hr0.le hv
    have h2 := mem_ball_iff_norm.1 hw
    calc _ ≤ ‖w - z‖ + ‖circleMap 0 r θ • v‖ := norm_add_le _ _
      _ < ρ/2 := by linarith
  have hmov : Continuous fun θ => z + circleMap 0 r θ • v :=
    continuous_const.add ((continuous_circleMap 0 r).smul continuous_const)
  have hFcont : ∀ w ∈ ball z r, Continuous fun θ => c θ * f (w + circleMap 0 r θ • v) := by
    intro w hw
    refine hcc.mul (continuous_iff_continuousAt.2 fun θ => ?_)
    have h1 : ContinuousAt (fun θ => w + circleMap 0 r θ • v) θ :=
      (continuous_const.add ((continuous_circleMap 0 r).smul continuous_const)).continuousAt
    exact ContinuousAt.comp (g := f) (f := fun θ => w + circleMap 0 r θ • v)
      (hfd _ (ball_subset_ball (by linarith) (hpt w hw θ))).continuousAt h1
  have key := intervalIntegral.hasFDerivAt_integral_of_dominated_loc_of_lip (𝕜 := ℂ)
    (F := fun w θ => c θ * f (w + circleMap 0 r θ • v))
    (F' := fun θ => ∑ k, (c θ * fderiv ℂ f (z + circleMap 0 r θ • v) (Pi.single k 1)) •
      (ContinuousLinearMap.proj k : (Fin d → ℂ) →L[ℂ] ℂ))
    (x₀ := z) (bound := fun θ => ‖c θ‖ * (M/(ρ/4))) (a := 0) (b := 2 * Real.pi)
    (μ := MeasureTheory.volume) (ε := r) hr0
    (by
      filter_upwards [ball_mem_nhds z hr0] with w hw
      exact (hFcont w hw).aestronglyMeasurable)
    ((hFcont z (mem_ball_self hr0)).intervalIntegrable _ _)
    (by
      refine Finset.aestronglyMeasurable_sum _ fun k _ => ?_
      exact ((hcc.measurable.mul ((measurable_fderiv_apply_const ℂ f _).comp
        hmov.measurable)).aestronglyMeasurable).smul_const _)
    (by
      refine Eventually.of_forall fun θ _ => LipschitzOnWith.of_dist_le_mul fun w hw w' hw' => ?_
      rw [Real.coe_nnabs, abs_of_nonneg (by positivity), dist_eq_norm, ← mul_sub, norm_mul,
        mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have := hlip.dist_le_mul _ (hpt w hw θ) _ (hpt w' hw' θ)
      rwa [dist_eq_norm, dist_add_right, Real.coe_toNNReal _ (by positivity)] at this)
    ((hcc.norm.mul continuous_const).intervalIntegrable _ _)
    (by
      refine Eventually.of_forall fun θ _ => ?_
      have hw := ball_subset_ball (show ρ/2 ≤ ρ by linarith) (hpt z (mem_ball_self hr0) θ)
      have h1 : HasFDerivAt (fun w => f (w + circleMap 0 r θ • v))
          (fderiv ℂ f (z + circleMap 0 r θ • v)) z := by
        have := (hfd _ hw).hasFDerivAt.comp z ((hasFDerivAt_id z).add_const (circleMap 0 r θ • v))
        rwa [ContinuousLinearMap.comp_id] at this
      have e : (∑ k, (c θ * fderiv ℂ f (z + circleMap 0 r θ • v) (Pi.single k 1)) •
          (ContinuousLinearMap.proj k : (Fin d → ℂ) →L[ℂ] ℂ))
          = c θ • fderiv ℂ f (z + circleMap 0 r θ • v) := by
        conv_rhs => rw [clm_eq_sum (fderiv ℂ f (z + circleMap 0 r θ • v))]
        rw [Finset.smul_sum]
        simp only [smul_smul]
      dsimp only
      rw [e]
      exact h1.const_mul (c θ))
  refine (key.2.differentiableAt.const_mul (2 * Real.pi * Complex.I : ℂ)⁻¹).congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds z hr0] with w hw
  have hwρ : w ∈ ball z ρ := ball_subset_ball (by linarith) hw
  have hlt : ‖w - z‖ + r * ‖v‖ < ρ := by
    have h1 := mem_ball_iff_norm.1 hw
    have h2 := mul_le_of_le_one_right hr0.le hv
    linarith
  show fderiv ℂ f w v = _
  rw [← (hder w v hwρ).deriv, Complex.deriv_eq_smul_circleIntegral hr0 (hline w v r hr0 hlt),
    smul_eq_mul]
  congr 1
  unfold circleIntegral
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [deriv_circleMap, sub_zero, smul_eq_mul, hc]
  ring

theorem contDiffOn_one {U : Set (Fin d → ℂ)} (hU : IsOpen U) {f : (Fin d → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f U) : ContDiffOn ℂ 1 f U := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add 1).symm,
    contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨hf, by simp, ?_⟩
  rw [contDiffOn_zero]
  have h : ContinuousOn (fun z => ∑ k, fderiv ℂ f z (Pi.single k 1) •
      (ContinuousLinearMap.proj k : (Fin d → ℂ) →L[ℂ] ℂ)) U :=
    continuousOn_finset_sum _ fun k _ =>
      (differentiableOn_fderiv_apply hU hf _).continuousOn.smul continuousOn_const
  exact h.congr fun z _ => clm_eq_sum _

theorem contDiffOn_one_vec {m : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {f : (Fin d → ℂ) → (Fin m → ℂ)} (hf : DifferentiableOn ℂ f U) : ContDiffOn ℂ 1 f U :=
  contDiffOn_pi.2 fun i => contDiffOn_one hU (differentiableOn_pi.1 hf i)

theorem det_ne_zero (L : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (h : Function.Injective L) :
    L.det ≠ 0 := by
  have hu : IsUnit (L : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) :=
    (LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot.2 h)
  exact (hu.map LinearMap.det).ne_zero

/-- A local inverse which is holomorphic on its whole target. -/
theorem local_inverse {W : Set (Fin d → ℂ)} (hW : IsOpen W) (Φ : (Fin d → ℂ) → (Fin d → ℂ))
    (hΦ : ContDiffOn ℂ 1 Φ W) (q : Fin d → ℂ) (hq : q ∈ W)
    (hinj : Function.Injective (fderiv ℂ Φ q)) :
    ∃ e : PartialHomeomorph (Fin d → ℂ) (Fin d → ℂ), q ∈ e.source ∧ e.source ⊆ W ∧ ⇑e = Φ ∧
      ∀ u ∈ e.target, DifferentiableAt ℂ e.symm u := by
  have hcont : ContinuousOn (fun z => (fderiv ℂ Φ z).det) W :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hΦ.continuousOn_fderiv_of_isOpen hW le_rfl)
  obtain ⟨Ω, hΩdef⟩ : ∃ Ω : Set (Fin d → ℂ), Ω = W ∩ (fun z => (fderiv ℂ Φ z).det) ⁻¹' {0}ᶜ :=
    ⟨_, rfl⟩
  have hΩ : IsOpen Ω := by
    rw [hΩdef]; exact hcont.isOpen_inter_preimage hW isOpen_compl_singleton
  have hA : ∀ z ∈ Ω, ∃ A : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ),
      HasFDerivAt Φ (A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) z := by
    intro z hz
    rw [hΩdef] at hz
    refine ⟨(fderiv ℂ Φ z).toContinuousLinearEquivOfDetNeZero hz.2, ?_⟩
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact ((hΦ.contDiffAt (hW.mem_nhds hz.1)).differentiableAt le_rfl).hasFDerivAt
  have hqΩ : q ∈ Ω := by rw [hΩdef]; exact ⟨hq, det_ne_zero _ hinj⟩
  obtain ⟨A, hAq⟩ := hA q hqΩ
  have hcd : ContDiffAt ℂ 1 Φ q := hΦ.contDiffAt (hW.mem_nhds hq)
  refine ⟨(hcd.toPartialHomeomorph Φ hAq le_rfl).restrOpen Ω hΩ,
    ⟨hcd.mem_toPartialHomeomorph_source hAq le_rfl, hqΩ⟩, ?_, rfl, ?_⟩
  · intro z hz
    have h : z ∈ Ω := hz.2
    rw [hΩdef] at h
    exact h.1
  · intro u hu
    have h1 := ((hcd.toPartialHomeomorph Φ hAq le_rfl).restrOpen Ω hΩ).map_target hu
    obtain ⟨B, hB⟩ := hA _ h1.2
    exact (((hcd.toPartialHomeomorph Φ hAq le_rfl).restrOpen Ω hΩ).hasFDerivAt_symm
      (f' := B) hu hB).differentiableAt

/-- The one-variable case. -/
theorem one_var {V : Set ℂ} (hV : IsOpen V) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g V)
    (hi : Set.InjOn g V) {p : ℂ} (hp : p ∈ V) : deriv g p ≠ 0 := by
  intro h0
  have han : AnalyticAt ℂ (fun z => g z - g p) p :=
    (hg.analyticAt (hV.mem_nhds hp)).sub analyticAt_const
  have hne : ¬ ∀ᶠ z in 𝓝 p, g z - g p = 0 := by
    intro h
    have h' : ∀ᶠ z in 𝓝[≠] p, g z - g p = 0 ∧ z ∈ V :=
      (h.and (hV.mem_nhds hp)).filter_mono nhdsWithin_le_nhds
    obtain ⟨z, ⟨hz, hzV⟩, hzp⟩ := (h'.and self_mem_nhdsWithin).exists
    exact hzp (hi hzV hp (sub_eq_zero.1 hz))
  obtain ⟨k, r, hr, hrp, heq⟩ := han.exists_eventuallyEq_pow_smul_nonzero_iff.2 hne
  simp only [smul_eq_mul] at heq
  have hk0 : k ≠ 0 := by
    intro hk
    have := heq.self_of_nhds
    rw [hk, sub_self, pow_zero, one_mul] at this
    exact hrp this.symm
  have hk1 : k ≠ 1 := by
    intro hk
    have h1 : HasDerivAt (fun z => (z - p) * r z) (r p) p := by
      have := ((hasDerivAt_id p).sub_const p).mul hr.differentiableAt.hasDerivAt
      simpa using this
    have h2 : HasDerivAt (fun z => g z - g p) (r p) p :=
      h1.congr_of_eventuallyEq (by
        filter_upwards [heq] with z hz
        rw [hz, hk, pow_one])
    have h3 := ((hg.differentiableAt (hV.mem_nhds hp)).hasDerivAt.sub_const (g p)).unique h2
    rw [h0] at h3
    exact hrp h3.symm
  have hk : 1 < k := by omega
  obtain ⟨s, hsdef⟩ : ∃ s : ℂ → ℂ, s = fun z =>
      Complex.exp ((Complex.log (r p) + Complex.log (r z / r p)) / k) := ⟨_, rfl⟩
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℂ → ℂ, φ = fun z => (z - p) * s z := ⟨_, rfl⟩
  have hsne : ∀ z, s z ≠ 0 := fun z => by rw [hsdef]; exact Complex.exp_ne_zero _
  obtain ⟨s', hs⟩ : ∃ s', HasStrictDerivAt s s' p := by
    have hslit : r p / r p ∈ Complex.slitPlane := by
      rw [div_self hrp]; exact Complex.one_mem_slitPlane
    rw [hsdef]
    exact ⟨_, ((((hr.hasStrictFDerivAt.hasStrictDerivAt.div_const (r p)).clog hslit).const_add _).div_const _).cexp⟩
  have hφ : HasStrictDerivAt φ (s p) p := by
    have h1 : HasStrictDerivAt (fun z : ℂ => z - p) (1 - 0) p :=
      HasStrictDerivAt.sub (hasStrictDerivAt_id p) (hasStrictDerivAt_const p p)
    have := HasStrictDerivAt.mul h1 hs
    rw [hφdef]
    convert this using 1
    simp
  have hmap := hφ.map_nhds_eq (hsne p)
  have hφp : φ p = 0 := by rw [hφdef]; simp
  have hpow : ∀ᶠ z in 𝓝 p, g z - g p = φ z ^ k := by
    have hrz : ∀ᶠ z in 𝓝 p, r z ≠ 0 := hr.continuousAt.eventually_ne hrp
    filter_upwards [heq, hrz] with z hz hz0
    have hk' : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk0
    have hsk : s z ^ k = r z := by
      rw [hsdef]
      show Complex.exp _ ^ k = r z
      rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hk', Complex.exp_add, Complex.exp_log hrp,
        Complex.exp_log (div_ne_zero hz0 hrp), mul_div_cancel₀ _ hrp]
    rw [hz, hφdef]
    show _ = ((z - p) * s z) ^ k
    rw [mul_pow, hsk]
  obtain ⟨W, hWdef⟩ : ∃ W : Set ℂ, W = {z | z ∈ V ∧ g z - g p = φ z ^ k} := ⟨_, rfl⟩
  have hW : W ∈ 𝓝 p := by rw [hWdef]; exact inter_mem (hV.mem_nhds hp) hpow
  have himg : φ '' W ∈ 𝓝 (0:ℂ) := by
    rw [← hφp, ← hmap]; exact image_mem_map hW
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ k := ⟨_, Complex.isPrimitiveRoot_exp k hk0⟩
  have hζ1 : ζ ≠ 1 := hζ.ne_one hk
  have h2 : (fun ε : ℂ => ζ * ε) ⁻¹' (φ '' W) ∈ 𝓝 (0:ℂ) := by
    have hc : ContinuousAt (fun ε : ℂ => ζ * ε) 0 := by fun_prop
    exact hc.preimage_mem_nhds (by rw [mul_zero]; exact himg)
  have hne2 : ∀ᶠ ε in 𝓝[≠] (0:ℂ), (ε ∈ φ '' W ∧ ζ * ε ∈ φ '' W) ∧ ε ≠ 0 := by
    have h3 : ∀ᶠ ε in 𝓝[≠] (0:ℂ), ε ∈ φ '' W ∧ ζ * ε ∈ φ '' W :=
      (Filter.Eventually.and himg h2).filter_mono nhdsWithin_le_nhds
    exact h3.and self_mem_nhdsWithin
  obtain ⟨ε, ⟨h1, h3⟩, hε⟩ := hne2.exists
  obtain ⟨z1, hz1W, hz1e⟩ := h1
  obtain ⟨z2, hz2W, hz2e⟩ := h3
  rw [hWdef] at hz1W hz2W
  have h4 : g z1 = g z2 := by
    have h5 : g z2 - g p = g z1 - g p := by
      rw [hz2W.2, hz1W.2, hz2e, hz1e, mul_pow, hζ.pow_eq_one, one_mul]
    exact (sub_left_inj.1 h5).symm
  have h6 := hi hz1W.1 hz2W.1 h4
  rw [← h6, hz1e] at hz2e
  have h7 : (ζ - 1) * ε = 0 := by rw [sub_mul, one_mul, ← hz2e, sub_self]
  rcases mul_eq_zero.1 h7 with h | h
  · exact hζ1 (sub_eq_zero.1 h)
  · exact hε h

/-- A zero of a holomorphic function of one variable persists under perturbation of parameters. -/
theorem zero_persists {X : Type*} [TopologicalSpace X] (h : X → ℂ → ℂ) (w0 : X) {r : ℝ}
    (hr : 0 < r)
    (hcont : ∀ t ∈ closedBall (0:ℂ) r, ContinuousAt (fun y : X × ℂ => h y.1 y.2) (w0, t))
    (hdiff : ∀ᶠ w in 𝓝 w0, DifferentiableOn ℂ (h w) (closedBall 0 r))
    (h0 : h w0 0 = 0) (hne : ∀ t ∈ sphere (0:ℂ) r, h w0 t ≠ 0) :
    ∀ᶠ w in 𝓝 w0, ∃ t ∈ ball (0:ℂ) r, h w t = 0 := by
  have hcs : ContinuousOn (fun t => ‖h w0 t‖) (sphere (0:ℂ) r) := fun t ht => by
    have h1 : ContinuousAt (fun t => h w0 t) t :=
      ContinuousAt.comp (g := fun y : X × ℂ => h y.1 y.2) (f := fun t : ℂ => (w0, t))
        (hcont t (sphere_subset_closedBall ht)) (continuousAt_const.prod continuousAt_id)
    exact h1.norm.continuousWithinAt
  obtain ⟨t0, ht0, hmin⟩ := (isCompact_sphere (0:ℂ) r).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hr.le) hcs
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = ‖h w0 t0‖ := ⟨_, rfl⟩
  have hμ : 0 < μ := by rw [hμdef]; exact norm_pos_iff.2 (hne t0 ht0)
  have hS : ∀ᶠ w in 𝓝 w0, ∀ t ∈ sphere (0:ℂ) r, μ/2 < ‖h w t‖ := by
    refine (isCompact_sphere (0:ℂ) r).eventually_forall_of_forall_eventually fun t ht => ?_
    have h1 : μ ≤ ‖h w0 t‖ := by rw [hμdef]; exact hmin ht
    exact (hcont t (sphere_subset_closedBall ht)).norm.eventually_const_lt
      (show μ/2 < ‖h w0 t‖ by linarith)
  have h00 : ∀ᶠ w in 𝓝 w0, ‖h w 0‖ < μ/2 := by
    have hc : ContinuousAt (fun w => h w 0) w0 :=
      ContinuousAt.comp (g := fun y : X × ℂ => h y.1 y.2) (f := fun w => (w, (0:ℂ)))
        (hcont 0 (mem_closedBall_self hr.le)) (continuousAt_id.prod continuousAt_const)
    exact hc.norm.eventually_lt_const (show ‖h w0 0‖ < μ/2 by rw [h0, norm_zero]; positivity)
  filter_upwards [hS, h00, hdiff] with w h1 h2 h3
  by_contra hcon
  push_neg at hcon
  have hnz : ∀ t ∈ closedBall (0:ℂ) r, h w t ≠ 0 := by
    intro t ht
    rcases lt_or_eq_of_le (mem_closedBall.1 ht) with hlt | heq
    · exact hcon t (mem_ball.2 hlt)
    · have := h1 t (mem_sphere.2 heq)
      intro h'
      rw [h', norm_zero] at this
      linarith
  have hd : DiffContOnCl ℂ (fun t => (h w t)⁻¹) (ball 0 r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball (0:ℂ) hr.ne']
    exact h3.inv hnz
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (C := (μ/2)⁻¹)
    (fun t ht => by
      rw [frontier_ball (0:ℂ) hr.ne'] at ht
      rw [norm_inv]
      exact inv_anti₀ (by positivity) (h1 t ht).le) (subset_closure (mem_ball_self hr))
  rw [norm_inv] at hmax
  have h4 : 0 < ‖h w 0‖ := norm_pos_iff.2 (hnz 0 (mem_closedBall_self hr.le))
  have h5 := (inv_le_inv₀ h4 (by positivity)).1 hmax
  linarith

/-- Induction step where `Df(p) ≠ 0`: pass to a slice. -/
theorem step {n : ℕ}
    (IH : ∀ (V : Set (Fin n → ℂ)), IsOpen V → ∀ k : (Fin n → ℂ) → (Fin n → ℂ),
      DifferentiableOn ℂ k V → Set.InjOn k V → ∀ x ∈ V, Function.Bijective (fderiv ℂ k x))
    {U : Set (Fin (n+1) → ℂ)} (hU : IsOpen U) {f : (Fin (n+1) → ℂ) → (Fin (n+1) → ℂ)}
    (hf : DifferentiableOn ℂ f U) (hi : Set.InjOn f U) {p : Fin (n+1) → ℂ} (hp : p ∈ U)
    (hne : fderiv ℂ f p ≠ 0) : Function.Injective (fderiv ℂ f p) := by
  obtain ⟨j, i, hij⟩ : ∃ j i, fderiv ℂ f p (Pi.single j 1) i ≠ 0 := by
    by_contra h
    push_neg at h
    apply hne
    apply ContinuousLinearMap.coe_injective
    refine (Pi.basisFun ℂ (Fin (n+1))).ext fun j => ?_
    funext i
    simpa using h j i
  obtain ⟨g, hg⟩ : ∃ g : (Fin (n+1) → ℂ) → (Fin (n+1) → ℂ),
      g = fun z => Function.update z j (f z i) := ⟨_, rfl⟩
  have hgj : ∀ z, g z j = f z i := fun z => by rw [hg]; exact Function.update_self ..
  have hgl : ∀ z l, l ≠ j → g z l = z l := fun z l h => by
    rw [hg]; exact Function.update_of_ne h ..
  have hgd : DifferentiableOn ℂ g U := by
    refine differentiableOn_pi.2 fun l => ?_
    rcases eq_or_ne l j with h | h
    · rw [h]
      exact (differentiableOn_pi.1 hf i).congr fun z _ => hgj z
    · exact (differentiable_apply l).differentiableOn.congr fun z _ => hgl z l h
  have hfp : HasFDerivAt f (fderiv ℂ f p) p := (hf.differentiableAt (hU.mem_nhds hp)).hasFDerivAt
  obtain ⟨L, hL⟩ : ∃ L : Fin (n+1) → ((Fin (n+1) → ℂ) →L[ℂ] ℂ), L = fun l =>
      if l = j then (ContinuousLinearMap.proj i).comp (fderiv ℂ f p)
      else ContinuousLinearMap.proj l := ⟨_, rfl⟩
  have hgp : HasFDerivAt g (ContinuousLinearMap.pi L) p := by
    apply hasFDerivAt_pi'.2
    intro l
    rw [ContinuousLinearMap.proj_pi, hL]
    by_cases h : l = j
    · simp only [if_pos h]
      rw [show (fun z => g z l) = fun z => f z i from funext fun z => by rw [h]; exact hgj z]
      exact (ContinuousLinearMap.proj i : (Fin (n+1) → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp p hfp
    · simp only [if_neg h]
      rw [show (fun z => g z l) = fun z => z l from funext fun z => hgl z l h]
      exact (ContinuousLinearMap.proj l : (Fin (n+1) → ℂ) →L[ℂ] ℂ).hasFDerivAt
  have hA : Function.Injective (fderiv ℂ g p) := by
    rw [hgp.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    have h1 : ∀ l, L l a = 0 := fun l => congrFun ha l
    have h2 : ∀ l, l ≠ j → a l = 0 := fun l h => by
      have := h1 l
      rw [hL] at this
      simpa only [if_neg h, ContinuousLinearMap.proj_apply] using this
    have h3 : a = a j • (Pi.single j 1 : Fin (n+1) → ℂ) := by
      funext l
      rcases eq_or_ne l j with h | h
      · rw [h]; simp
      · simp [h2 l h, h]
    have h4 : fderiv ℂ f p a i = 0 := by
      have := h1 j
      rw [hL] at this
      simpa using this
    rw [h3, map_smul, Pi.smul_apply, smul_eq_mul] at h4
    have h5 := (mul_eq_zero.1 h4).resolve_right hij
    rw [h3, h5, zero_smul]
  obtain ⟨e, hpe, heU, hecoe, hesymm⟩ :=
    local_inverse hU g (contDiffOn_one_vec hU hgd) p hp hA
  obtain ⟨u0, hu0def⟩ : ∃ u0, u0 = g p := ⟨_, rfl⟩
  have hu0 : u0 ∈ e.target := by
    have := e.map_source hpe
    rwa [hecoe, ← hu0def] at this
  have hsp : e.symm u0 = p := by
    have := e.left_inv hpe
    rwa [hecoe, ← hu0def] at this
  have hfs : ∀ u ∈ e.target, e.symm u ∈ U := fun u hu => heU (e.map_target hu)
  have hge : ∀ u ∈ e.target, g (e.symm u) = u := fun u hu => by
    have := e.right_inv hu
    rwa [hecoe] at this
  have hhd : ∀ u ∈ e.target, DifferentiableAt ℂ (fun u => f (e.symm u)) u := fun u hu =>
    (hf.differentiableAt (hU.mem_nhds (hfs u hu))).comp u (hesymm u hu)
  have hhi : ∀ u ∈ e.target, f (e.symm u) i = u j := fun u hu => by
    rw [← hgj, hge u hu]
  have hchain : fderiv ℂ f p = (fderiv ℂ (fun u => f (e.symm u)) u0).comp (fderiv ℂ g p) := by
    have h0 : HasFDerivAt (fun u => f (e.symm u)) (fderiv ℂ (fun u => f (e.symm u)) u0) (g p) := by
      rw [← hu0def]; exact (hhd u0 hu0).hasFDerivAt
    have h1 := h0.comp p hgp.differentiableAt.hasFDerivAt
    have h2 : ((fun u => f (e.symm u)) ∘ g) =ᶠ[𝓝 p] f := by
      filter_upwards [e.open_source.mem_nhds hpe] with z hz
      have := e.left_inv hz
      rw [hecoe] at this
      show f (e.symm (g z)) = f z
      rw [this]
    rw [← h2.fderiv_eq, h1.fderiv]
  have hDi : ∀ b, fderiv ℂ (fun u => f (e.symm u)) u0 b i = b j := by
    intro b
    have h1 : HasFDerivAt (fun u => f (e.symm u) i)
        ((ContinuousLinearMap.proj i).comp (fderiv ℂ (fun u => f (e.symm u)) u0)) u0 :=
      (ContinuousLinearMap.proj i : (Fin (n+1) → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp u0
        (hhd u0 hu0).hasFDerivAt
    have h2 : HasFDerivAt (fun u => f (e.symm u) i)
        (ContinuousLinearMap.proj j : (Fin (n+1) → ℂ) →L[ℂ] ℂ) u0 :=
      (ContinuousLinearMap.proj j : (Fin (n+1) → ℂ) →L[ℂ] ℂ).hasFDerivAt.congr_of_eventuallyEq (by
        filter_upwards [e.open_target.mem_nhds hu0] with u hu
        exact hhi u hu)
    exact congrArg (fun M : (Fin (n+1) → ℂ) →L[ℂ] ℂ => M b) (h1.unique h2)
  obtain ⟨ι, hι⟩ : ∃ ι : (Fin n → ℂ) → (Fin (n+1) → ℂ),
      ι = fun a => j.insertNth (α := fun _ => ℂ) (u0 j) a := ⟨_, rfl⟩
  obtain ⟨T, hTdef⟩ : ∃ T : (Fin n → ℂ) →L[ℂ] (Fin (n+1) → ℂ), T = ContinuousLinearMap.pi
      (j.insertNth (α := fun _ => (Fin n → ℂ) →L[ℂ] ℂ) 0 (fun l => ContinuousLinearMap.proj l)) :=
    ⟨_, rfl⟩
  have hT : ∀ b, T b = j.insertNth (α := fun _ => ℂ) 0 b := by
    intro b
    funext l
    rw [hTdef]
    refine Fin.succAboveCases j ?_ (fun l => ?_) l
    · simp
    · simp
  have hιd : ∀ a, HasFDerivAt ι T a := by
    intro a
    apply hasFDerivAt_pi'.2
    intro l
    rw [hTdef, ContinuousLinearMap.proj_pi, hι]
    refine Fin.succAboveCases j ?_ (fun l => ?_) l
    · simp only [Fin.insertNth_apply_same]
      exact hasFDerivAt_const _ _
    · simp only [Fin.insertNth_apply_succAbove]
      exact (ContinuousLinearMap.proj l : (Fin n → ℂ) →L[ℂ] ℂ).hasFDerivAt
  obtain ⟨V, hVdef⟩ : ∃ V : Set (Fin n → ℂ), V = ι ⁻¹' e.target := ⟨_, rfl⟩
  have hVo : IsOpen V := by
    rw [hVdef]
    exact e.open_target.preimage (continuous_iff_continuousAt.2 fun a => (hιd a).continuousAt)
  have hVm : ∀ a ∈ V, ι a ∈ e.target := fun a ha => by rw [hVdef] at ha; exact ha
  obtain ⟨R, hR⟩ : ∃ R : (Fin (n+1) → ℂ) →L[ℂ] (Fin n → ℂ),
      R = ContinuousLinearMap.pi fun l => ContinuousLinearMap.proj (i.succAbove l) := ⟨_, rfl⟩
  have hk : ∀ a ∈ V, HasFDerivAt (fun a => R (f (e.symm (ι a))))
      (R.comp ((fderiv ℂ (fun u => f (e.symm u)) (ι a)).comp T)) a := fun a ha =>
    R.hasFDerivAt.comp a ((hhd (ι a) (hVm a ha)).hasFDerivAt.comp a (hιd a))
  have hki : Set.InjOn (fun a => R (f (e.symm (ι a)))) V := by
    intro a ha a' ha' h
    have hιj : ∀ b, ι b j = u0 j := fun b => by rw [hι]; simp
    have h1 : f (e.symm (ι a)) = f (e.symm (ι a')) := by
      funext l
      refine Fin.succAboveCases i ?_ (fun l => ?_) l
      · rw [hhi _ (hVm a ha), hhi _ (hVm a' ha'), hιj, hιj]
      · have := congrFun h l
        simpa [hR] using this
    have h2 := hi (hfs _ (hVm a ha)) (hfs _ (hVm a' ha')) h1
    have h3 : ι a = ι a' := by
      have := congrArg g h2
      rwa [hge _ (hVm a ha), hge _ (hVm a' ha')] at this
    funext l
    have := congrFun h3 (j.succAbove l)
    simpa [hι] using this
  obtain ⟨a0, ha0def⟩ : ∃ a0 : Fin n → ℂ, a0 = j.removeNth u0 := ⟨_, rfl⟩
  have hιa0 : ι a0 = u0 := by
    rw [hι, ha0def]; exact Fin.insertNth_self_removeNth j u0
  have ha0 : a0 ∈ V := by
    rw [hVdef]; show ι a0 ∈ e.target; rw [hιa0]; exact hu0
  have hbij := IH V hVo _ (fun a ha => (hk a ha).differentiableAt.differentiableWithinAt) hki a0 ha0
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  obtain ⟨a, haw⟩ : ∃ a, a = fderiv ℂ g p w := ⟨_, rfl⟩
  have h1 : fderiv ℂ (fun u => f (e.symm u)) u0 a = 0 := by
    rw [hchain] at hw; rw [haw]; exact hw
  have h2 : a j = 0 := by rw [← hDi a, h1]; rfl
  have h3 : T (j.removeNth a) = a := by
    rw [hT]
    conv_rhs => rw [← Fin.insertNth_self_removeNth j a]
    rw [h2]
  have h4 : j.removeNth a = 0 := by
    apply hbij.1
    rw [(hk a0 ha0).fderiv, map_zero]
    simp only [ContinuousLinearMap.comp_apply]
    rw [h3, hιa0, h1, map_zero]
  have h5 : a = 0 := by rw [← h3, h4, map_zero]
  exact (injective_iff_map_eq_zero _).1 hA w (haw ▸ h5)

/-- If `Df` vanishes wherever its determinant does, the determinant never vanishes. -/
theorem rankZero {n : ℕ} {U : Set (Fin (n+2) → ℂ)} (hU : IsOpen U)
    {f : (Fin (n+2) → ℂ) → (Fin (n+2) → ℂ)} (hf : DifferentiableOn ℂ f U) (hi : Set.InjOn f U)
    (hflat : ∀ z ∈ U, (fderiv ℂ f z).det = 0 → fderiv ℂ f z = 0) {p : Fin (n+2) → ℂ}
    (hp : p ∈ U) : (fderiv ℂ f p).det ≠ 0 := by
  intro hJp0
  obtain ⟨J, hJ⟩ : ∃ J : (Fin (n+2) → ℂ) → ℂ, J = fun z => (fderiv ℂ f z).det := ⟨_, rfl⟩
  have hJv : ∀ z, J z = (fderiv ℂ f z).det := fun z => by rw [hJ]
  have hJp : J p = 0 := by rw [hJv]; exact hJp0
  have hent : ∀ i k, DifferentiableOn ℂ (fun z => fderiv ℂ f z (Pi.single k 1) i) U := fun i k =>
    (differentiableOn_fderiv_apply hU (differentiableOn_pi.1 hf i) (Pi.single k 1)).congr
      fun z hz => by
        have := ((ContinuousLinearMap.proj i : (Fin (n+2) → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp z
          (hf.differentiableAt (hU.mem_nhds hz)).hasFDerivAt).fderiv
        exact (congrArg (fun M : (Fin (n+2) → ℂ) →L[ℂ] ℂ => M (Pi.single k 1)) this).symm
  have hprod : ∀ (s : Finset (Fin (n+2))) (φ : Fin (n+2) → (Fin (n+2) → ℂ) → ℂ),
      (∀ i, DifferentiableOn ℂ (φ i) U) → DifferentiableOn ℂ (fun z => ∏ i ∈ s, φ i z) U := by
    intro s φ h
    induction s using Finset.induction with
    | empty => simp only [Finset.prod_empty]; exact differentiableOn_const _
    | @insert a s ha ih => simp only [Finset.prod_insert ha]; exact (h a).mul ih
  have hJd : DifferentiableOn ℂ J U := by
    have e : J = fun z => ∑ σ : Equiv.Perm (Fin (n+2)),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, fderiv ℂ f z (Pi.single i 1) (σ i) := by
      funext z
      rw [hJv]
      show LinearMap.det (fderiv ℂ f z : (Fin (n+2) → ℂ) →ₗ[ℂ] (Fin (n+2) → ℂ)) = _
      rw [← LinearMap.det_toMatrix', Matrix.det_apply']
      refine Finset.sum_congr rfl fun σ _ => ?_
      congr 1
    rw [e]
    refine DifferentiableOn.sum fun σ _ => ?_
    exact (differentiableOn_const _).mul (hprod _ _ fun i => hent (σ i) i)
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU p hp
  have hnz : ∃ x ∈ ball p R, J x ≠ 0 := by
    by_contra h
    push_neg at h
    have h0 : ∀ z ∈ ball p R, fderiv ℂ f z = 0 := fun z hz =>
      hflat z (hRU hz) (by rw [← hJv]; exact h z hz)
    obtain ⟨q, hqdef⟩ : ∃ q : Fin (n+2) → ℂ, q = p + Pi.single 0 ((R/2 : ℝ) : ℂ) := ⟨_, rfl⟩
    have hq : q ∈ ball p R := by
      rw [mem_ball_iff_norm, hqdef, add_sub_cancel_left, Pi.norm_single, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith
    have heq : f p = f q := (convex_ball p R).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
      (hf.mono hRU) (fun z hz => by rw [fderivWithin_of_isOpen isOpen_ball hz, h0 z hz])
      (mem_ball_self hR) hq
    have := hi (hRU (mem_ball_self hR)) (hRU hq) heq
    have h' := congrFun this 0
    rw [hqdef, Pi.add_apply, Pi.single_eq_same] at h'
    have h'' : ((R/2 : ℝ) : ℂ) = 0 := add_left_cancel (h'.symm.trans (add_zero _).symm)
    rw [Complex.ofReal_eq_zero] at h''
    linarith
  obtain ⟨x, hx, hJx⟩ := hnz
  obtain ⟨v, hvdef⟩ : ∃ v, v = x - p := ⟨_, rfl⟩
  have hv : v ≠ 0 := fun h => hJx (by
    rw [show x = p from sub_eq_zero.1 (hvdef ▸ h)]; exact hJp)
  obtain ⟨D, hD⟩ : ∃ D : ((Fin (n+2) → ℂ) → ℂ) → ((Fin (n+2) → ℂ) → ℂ),
      D = fun h z => fderiv ℂ h z v := ⟨_, rfl⟩
  have hsucc : ∀ k z, D^[k+1] J z = fderiv ℂ (D^[k] J) z v := fun k z => by
    rw [Function.iterate_succ_apply', hD]
  have hgd : ∀ k, DifferentiableOn ℂ (D^[k] J) U := by
    intro k
    induction k with
    | zero => exact hJd
    | succ k ih =>
      rw [show D^[k+1] J = fun z => fderiv ℂ (D^[k] J) z v from funext (hsucc k)]
      exact differentiableOn_fderiv_apply hU ih v
  have hline : ∀ (k : ℕ) (a : Fin (n+2) → ℂ) (t : ℂ), a + t • v ∈ U →
      HasDerivAt (fun s : ℂ => D^[k] J (a + s • v)) (D^[k+1] J (a + t • v)) t := by
    intro k a t ht
    have h1 : HasDerivAt (fun s : ℂ => a + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add a
    rw [hsucc]
    exact ((hgd k).differentiableAt (hU.mem_nhds ht)).hasFDerivAt.comp_hasDerivAt t h1
  have hex : ∃ k, D^[k] J p ≠ 0 := by
    by_contra h
    push_neg at h
    have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = R/‖v‖ := ⟨_, rfl⟩
    have hρ1 : 1 < ρ := by
      rw [hρ, one_lt_div hvn, hvdef]; exact mem_ball_iff_norm.1 hx
    have hT : ∀ t ∈ ball (0:ℂ) ρ, p + t • v ∈ ball p R := by
      intro t ht
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul]
      have := mem_ball_zero_iff.1 ht
      rwa [hρ, lt_div_iff₀ hvn] at this
    have hit : ∀ k, ∀ t ∈ ball (0:ℂ) ρ,
        iteratedDeriv k (fun s : ℂ => J (p + s • v)) t = D^[k] J (p + t • v) := by
      intro k
      induction k with
      | zero => intro t _; simp
      | succ k ih =>
        intro t ht
        rw [iteratedDeriv_succ]
        have : iteratedDeriv k (fun s : ℂ => J (p + s • v)) =ᶠ[𝓝 t]
            fun s => D^[k] J (p + s • v) := by
          filter_upwards [isOpen_ball.mem_nhds ht] with s hs using ih s hs
        rw [this.deriv_eq]
        exact (hline k p t (hRU (hT t ht))).deriv
    have hd : DifferentiableOn ℂ (fun s : ℂ => J (p + s • v)) (ball 0 ρ) := fun t ht =>
      (hline 0 p t (hRU (hT t ht))).differentiableAt.differentiableWithinAt
    have h1 : (1:ℂ) ∈ ball (0:ℂ) ρ := by simpa using hρ1
    have hs := Complex.hasSum_taylorSeries_on_ball hd h1
    have h0 : ∀ k, iteratedDeriv k (fun s : ℂ => J (p + s • v)) 0 = 0 := fun k => by
      rw [hit k 0 (mem_ball_self (lt_trans one_pos hρ1)), zero_smul, add_zero]; exact h k
    simp only [h0, smul_zero] at hs
    have h2 : J (p + (1:ℂ) • v) = 0 := hs.unique hasSum_zero
    rw [one_smul, hvdef, add_sub_cancel] at h2
    exact hJx h2
  have hex2 : ∃ k, ∃ z ∈ ball p R, J z = 0 ∧ D^[k] J z ≠ 0 := by
    obtain ⟨k, hk⟩ := hex
    exact ⟨k, p, mem_ball_self hR, hJp, hk⟩
  classical
  have hk0 : Nat.find hex2 ≠ 0 := by
    intro h
    obtain ⟨z, _, hz, hne⟩ := Nat.find_spec hex2
    rw [h] at hne
    exact hne hz
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hlow : ∀ z ∈ ball p R, J z = 0 → D^[m] J z = 0 := by
    intro z hz hz0
    by_contra hne
    exact Nat.find_min hex2 (show m < Nat.find hex2 by omega) ⟨z, hz, hz0, hne⟩
  obtain ⟨q, hq, hJq, hqne⟩ := Nat.find_spec hex2
  rw [hm] at hqne
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.1 hv
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Fin (n+2) → ℂ) → (Fin (n+2) → ℂ),
      Φ = fun z => Function.update (z - ((z j - q j) / v j) • v) j (D^[m] J z) := ⟨_, rfl⟩
  have hΦj : ∀ z, Φ z j = D^[m] J z := fun z => by rw [hΦ]; exact Function.update_self ..
  have hΦl : ∀ z l, l ≠ j → Φ z l = z l - (v l / v j) * (z j - q j) := fun z l h => by
    rw [hΦ]
    show Function.update _ j _ l = _
    rw [Function.update_of_ne h, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hΦd : DifferentiableOn ℂ Φ U := by
    refine differentiableOn_pi.2 fun l => ?_
    rcases eq_or_ne l j with h | h
    · rw [h]
      exact (hgd m).congr fun z _ => hΦj z
    · have : Differentiable ℂ (fun z : Fin (n+2) → ℂ => z l - (v l / v j) * (z j - q j)) := by
        fun_prop
      exact this.differentiableOn.congr fun z _ => hΦl z l h
  obtain ⟨L, hL⟩ : ∃ L : Fin (n+2) → ((Fin (n+2) → ℂ) →L[ℂ] ℂ), L = fun l =>
      if l = j then fderiv ℂ (D^[m] J) q
      else ContinuousLinearMap.proj l - (v l / v j) • ContinuousLinearMap.proj j := ⟨_, rfl⟩
  have hΦq : HasFDerivAt Φ (ContinuousLinearMap.pi L) q := by
    apply hasFDerivAt_pi'.2
    intro l
    rw [ContinuousLinearMap.proj_pi, hL]
    by_cases h : l = j
    · simp only [if_pos h]
      rw [show (fun z => Φ z l) = D^[m] J from funext fun z => by rw [h]; exact hΦj z]
      exact ((hgd m).differentiableAt (hU.mem_nhds (hRU hq))).hasFDerivAt
    · simp only [if_neg h]
      rw [show (fun z => Φ z l) = fun z => z l - (v l / v j) * (z j - q j) from
        funext fun z => hΦl z l h]
      exact (ContinuousLinearMap.proj l : (Fin (n+2) → ℂ) →L[ℂ] ℂ).hasFDerivAt.sub
        (((ContinuousLinearMap.proj j : (Fin (n+2) → ℂ) →L[ℂ] ℂ).hasFDerivAt.sub_const
          (q j)).const_mul (v l / v j))
  have hΦinj : Function.Injective (fderiv ℂ Φ q) := by
    rw [hΦq.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    have h1 : ∀ l, L l a = 0 := fun l => congrFun ha l
    have h2 : a = (a j / v j) • v := by
      funext l
      rw [Pi.smul_apply, smul_eq_mul]
      rcases eq_or_ne l j with h | h
      · rw [h, div_mul_cancel₀ _ hj]
      · have := h1 l
        rw [hL] at this
        simp only [if_neg h, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul, sub_eq_zero] at this
        rw [this]; ring
    have h3 : fderiv ℂ (D^[m] J) q a = 0 := by
      have := h1 j
      rw [hL] at this
      simpa using this
    rw [h2, map_smul, ← hsucc, smul_eq_mul] at h3
    have h4 := (mul_eq_zero.1 h3).resolve_right hqne
    rw [h2, h4, zero_smul]
  obtain ⟨e, hqe, heU, hecoe, hesymm⟩ :=
    local_inverse hU Φ (contDiffOn_one_vec hU hΦd) q (hRU hq) hΦinj
  have hiso : ∀ᶠ t in 𝓝 (0:ℂ), q + t • v ∈ ball p R ∩ e.source ∧ (t ≠ 0 → J (q + t • v) ≠ 0) := by
    have h1 : ∀ᶠ t in 𝓝 (0:ℂ), q + t • v ∈ ball p R ∩ e.source := by
      have hc : ContinuousAt (fun t : ℂ => q + t • v) 0 := by fun_prop
      exact hc.preimage_mem_nhds ((isOpen_ball.inter e.open_source).mem_nhds
        (by rw [zero_smul, add_zero]; exact ⟨hq, hqe⟩))
    have h2 : ∀ᶠ t in 𝓝[≠] (0:ℂ), D^[m] J (q + t • v) ≠ 0 := by
      have hd := hline m q 0 (by rw [zero_smul, add_zero]; exact hRU hq)
      rw [zero_smul, add_zero] at hd
      have := (hasDerivAt_iff_tendsto_slope.1 hd).eventually_ne hqne
      filter_upwards [this] with t ht h0
      apply ht
      rw [slope_def_field, h0, zero_smul, add_zero, hlow q hq hJq, sub_self, zero_div]
    rw [eventually_nhdsWithin_iff] at h2
    filter_upwards [h1, h2] with t ht1 ht2
    exact ⟨ht1, fun ht hz => ht2 ht (hlow _ ht1.1 hz)⟩
  obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff_ball.1 hiso
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = δ/2 := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hrdef]; positivity
  have hcl : ∀ t ∈ closedBall (0:ℂ) r, q + t • v ∈ ball p R ∩ e.source ∧
      (t ≠ 0 → J (q + t • v) ≠ 0) := fun t ht =>
    hδball t (closedBall_subset_ball (by rw [hrdef]; linarith) ht)
  have hmem : ∀ᶠ w in 𝓝 q, ∀ t ∈ closedBall (0:ℂ) r, w + t • v ∈ ball p R ∩ e.source := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun t ht => ?_
    have hc : ContinuousAt (fun y : (Fin (n+2) → ℂ) × ℂ => y.1 + y.2 • v) (q, t) := by fun_prop
    exact hc.preimage_mem_nhds ((isOpen_ball.inter e.open_source).mem_nhds (hcl t ht).1)
  have hzero : ∀ᶠ w in 𝓝 q, ∃ t ∈ ball (0:ℂ) r, J (w + t • v) = 0 := by
    refine zero_persists (fun w t => J (w + t • v)) q hr ?_ ?_ ?_ ?_
    · intro t ht
      have hc : ContinuousAt (fun y : (Fin (n+2) → ℂ) × ℂ => y.1 + y.2 • v) (q, t) := by fun_prop
      exact ContinuousAt.comp (g := J) (f := fun y : (Fin (n+2) → ℂ) × ℂ => y.1 + y.2 • v)
        (hJd.continuousOn.continuousAt (hU.mem_nhds (hRU (hcl t ht).1.1))) hc
    · filter_upwards [hmem] with w hw t ht
      exact (hline 0 w t (hRU (hw t ht).1)).differentiableAt.differentiableWithinAt
    · show J (q + (0:ℂ) • v) = 0
      rw [zero_smul, add_zero]; exact hJq
    · intro t ht
      have ht' : t ≠ 0 := by
        intro h
        rw [h, mem_sphere_zero_iff_norm, norm_zero] at ht
        exact hr.ne ht
      exact (hcl t (sphere_subset_closedBall ht)).2 ht'
  have hslice : ∀ᶠ u in 𝓝 (Function.update q j 0), u j = 0 →
      u ∈ e.target ∧ fderiv ℂ f (e.symm u) = 0 ∧ e.symm u ∈ U := by
    have hw : Tendsto (fun u : Fin (n+2) → ℂ => Function.update u j (q j))
        (𝓝 (Function.update q j 0)) (𝓝 q) := by
      have hc : Continuous (fun u : Fin (n+2) → ℂ => Function.update u j (q j)) :=
        continuous_id.update j continuous_const
      have := hc.tendsto (Function.update q j 0)
      simpa only [Function.update_idem, Function.update_eq_self] using this
    filter_upwards [hw.eventually (hzero.and hmem)] with u hu huj
    obtain ⟨⟨t, ht, hJz⟩, hm'⟩ := hu
    obtain ⟨w, hwdef⟩ : ∃ w, w = Function.update u j (q j) := ⟨_, rfl⟩
    rw [← hwdef] at hJz hm'
    obtain ⟨z, hzdef⟩ : ∃ z, z = w + t • v := ⟨_, rfl⟩
    rw [← hzdef] at hJz
    have hzm : z ∈ ball p R ∩ e.source := hzdef ▸ hm' t (ball_subset_closedBall ht)
    have hzj : z j = q j + t * v j := by
      rw [hzdef, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hwdef, Function.update_self]
    have hzt : (z j - q j) / v j = t := by
      rw [hzj, add_sub_cancel_left, mul_div_cancel_right₀ _ hj]
    have hΦz : Φ z = u := by
      have h1 : z - ((z j - q j) / v j) • v = w := by
        rw [hzt, hzdef, add_sub_cancel_right]
      rw [hΦ]
      show Function.update (z - ((z j - q j) / v j) • v) j (D^[m] J z) = u
      rw [h1, hlow z hzm.1 hJz, hwdef, Function.update_idem, ← huj, Function.update_eq_self]
    have hez : e z = u := by rw [hecoe]; exact hΦz
    have hsz : e.symm u = z := by rw [← hez]; exact e.left_inv hzm.2
    refine ⟨hez ▸ e.map_source hzm.2, ?_, ?_⟩
    · rw [hsz]; exact hflat z (hRU hzm.1) (by rw [← hJv]; exact hJz)
    · rw [hsz]; exact hRU hzm.1
  obtain ⟨ε, hε, hS⟩ := Metric.eventually_nhds_iff_ball.1 hslice
  obtain ⟨l, hl⟩ := exists_ne j
  obtain ⟨u0, hu0⟩ : ∃ u0, u0 = Function.update q j 0 := ⟨_, rfl⟩
  rw [← hu0] at hS
  have hφ : ∀ s ∈ ball (0:ℂ) ε, (u0 + Pi.single l s : Fin (n+2) → ℂ) ∈ ball u0 ε ∧
      (u0 + Pi.single l s : Fin (n+2) → ℂ) j = 0 := by
    intro s hs
    constructor
    · rw [mem_ball_iff_norm, add_sub_cancel_left, Pi.norm_single]
      exact mem_ball_zero_iff.1 hs
    · rw [Pi.add_apply, Pi.single_eq_of_ne hl.symm, add_zero, hu0, Function.update_self]
  have hF : ∀ s ∈ ball (0:ℂ) ε, HasDerivAt (fun s => f (e.symm (u0 + Pi.single l s))) 0 s := by
    intro s hs
    obtain ⟨ht, hDf, hU'⟩ := hS _ (hφ s hs).1 (hφ s hs).2
    have h1 : HasDerivAt (fun s : ℂ => u0 + Pi.single l s) (Pi.single l 1) s := by
      have : (fun s : ℂ => u0 + Pi.single l s) =
          fun s => u0 + s • (Pi.single l 1 : Fin (n+2) → ℂ) := by
        funext s; rw [← Pi.single_smul]; simp
      rw [this]
      simpa using ((hasDerivAt_id s).smul_const (Pi.single l 1 : Fin (n+2) → ℂ)).const_add u0
    have h2 := (hf.differentiableAt (hU.mem_nhds hU')).hasFDerivAt
    rw [hDf] at h2
    have h3 := h2.comp (u0 + Pi.single l s) (hesymm _ ht).hasFDerivAt
    rw [ContinuousLinearMap.zero_comp] at h3
    exact h3.comp_hasDerivAt s h1
  have h2mem : ((ε/2 : ℝ) : ℂ) ∈ ball (0:ℂ) ε := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hcst : f (e.symm (u0 + Pi.single l 0)) = f (e.symm (u0 + Pi.single l ((ε/2 : ℝ):ℂ))) :=
    (convex_ball (0:ℂ) ε).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
      (f := fun s => f (e.symm (u0 + Pi.single l s)))
      (fun s hs => (hF s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [fderivWithin_of_isOpen isOpen_ball hs]
        apply ContinuousLinearMap.ext_ring
        rw [(hF s hs).hasFDerivAt.fderiv]
        simp)
      (mem_ball_self hε) h2mem
  have hm0 := hS _ (hφ 0 (mem_ball_self hε)).1 (hφ 0 (mem_ball_self hε)).2
  have hm1 := hS _ (hφ _ h2mem).1 (hφ _ h2mem).2
  have heq := hi hm0.2.2 hm1.2.2 hcst
  have := congrArg e heq
  rw [e.right_inv hm0.1, e.right_inv hm1.1] at this
  have h' := congrFun this l
  rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_same, add_right_inj, eq_comm,
    Complex.ofReal_eq_zero] at h'
  linarith

end OsgoodAux

open OsgoodAux in
/-- **Osgood's theorem**: an injective holomorphic map `ℂ^d ⊇ U → ℂ^d` has bijective derivative
at every point of `U`. -/
theorem osgood (d : ℕ) : ∀ (U : Set (Fin d → ℂ)), IsOpen U → ∀ f : (Fin d → ℂ) → (Fin d → ℂ),
    DifferentiableOn ℂ f U → Set.InjOn f U → ∀ x ∈ U, Function.Bijective (fderiv ℂ f x) := by
  induction d with
  | zero =>
    intro U _ f _ _ x _
    exact ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨0, Subsingleton.elim _ _⟩⟩
  | succ d ih =>
    intro U hU f hf hi x hx
    have hinj : Function.Injective (fderiv ℂ f x) := by
      have hstep : ∀ z ∈ U, fderiv ℂ f z ≠ 0 → Function.Injective (fderiv ℂ f z) :=
        fun z hz h => step ih hU hf hi hz h
      by_cases h0 : fderiv ℂ f x ≠ 0
      · exact hstep x hx h0
      push_neg at h0
      exfalso
      cases d with
      | zero =>
        have hc : ∀ t : ℂ, HasDerivAt (fun t : ℂ => (fun _ : Fin 1 => t)) (fun _ => 1) t :=
          fun t => hasDerivAt_pi.2 fun _ => hasDerivAt_id t
        have h0i : ∀ i : Fin (0+1), i = 0 := fun i => Fin.ext (show i.val = 0 by have := i.isLt; omega)
        have hx' : x = fun _ => x 0 := funext fun i => by rw [h0i i]
        have hV : IsOpen ((fun t : ℂ => (fun _ : Fin 1 => t)) ⁻¹' U) :=
          hU.preimage (continuous_pi fun _ => continuous_id)
        have hg : DifferentiableOn ℂ (fun t : ℂ => f (fun _ => t) 0)
            ((fun t : ℂ => (fun _ : Fin 1 => t)) ⁻¹' U) := fun t ht =>
          ((differentiableAt_pi.1 ((hf.differentiableAt (hU.mem_nhds ht)).comp t
            (hc t).differentiableAt)) 0).differentiableWithinAt
        have gi : Set.InjOn (fun t : ℂ => f (fun _ => t) 0)
            ((fun t : ℂ => (fun _ : Fin 1 => t)) ⁻¹' U) := by
          intro a ha b hb h
          have := hi ha hb (funext fun i => by rw [h0i i]; exact h)
          exact congrFun this 0
        have hxV : x 0 ∈ (fun t : ℂ => (fun _ : Fin 1 => t)) ⁻¹' U := by
          show (fun _ => x 0) ∈ U
          rw [← hx']; exact hx
        apply one_var hV hg gi hxV
        have h1 : HasDerivAt (fun t : ℂ => f (fun _ => t)) (fderiv ℂ f x (fun _ => 1)) (x 0) := by
          have h2 : HasFDerivAt f (fderiv ℂ f x) (fun _ : Fin 1 => x 0) := by
            rw [← hx']; exact (hf.differentiableAt (hU.mem_nhds hx)).hasFDerivAt
          exact h2.comp_hasDerivAt (x 0) (hc (x 0))
        rw [h0] at h1
        simpa using ((hasDerivAt_pi.1 h1) 0).deriv
      | succ n =>
        have := rankZero hU hf hi (fun z hz hdet => by
          by_contra h
          exact det_ne_zero _ (hstep z hz h) hdet) hx
        apply this
        rw [h0]
        simp [ContinuousLinearMap.det, LinearMap.det_zero]
    exact ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (fderiv ℂ f x : (Fin (d+1) → ℂ) →ₗ[ℂ] (Fin (d+1) → ℂ)))).1 hinj⟩

end ImplicitAtlas.Full.DM.Impl.Deformation
