import ImplicitAtlas.Specs.Full.DM.MittagLefflerData
import ImplicitAtlas.Impl.Full.DM.Deformation.RiemannRoch.MittagLeffler.Cutoff

/-!
# The local form of a `∂̄`-corrected principal part, and the first jump

Knöppel, *Riemann surfaces*, the last step of Theorem 9.2.2.  If `u` is a `D`-section with
`∂̄ u = ∂̄ (raw principal part)` in the sense of `Correction`, then in every `E`-frame the
difference of the two coefficients is real differentiable with vanishing `∂̄`, hence analytic.
So `raw - u`, with its value at `p` chosen by the full-neighbourhood convention, is a
meromorphic function with `div ≥ -E`.  Its leading coefficient at `p` equals `1`, so it has no
`D`-bound there.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Filter Set Metric
open ImplicitAtlas.Full.DM ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch.ResidueAux

namespace ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch.MittagLeffler

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- A real differentiable function with `∂̄ = 0` is complex differentiable. -/
theorem differentiableAt_of_dbar_eq_zero {G : ℂ → ℂ} {z : ℂ} (hG : DifferentiableAt ℝ G z)
    (h : dbar G z = 0) : DifferentiableAt ℂ G z := by
  have hI : fderiv ℝ G z Complex.I = Complex.I * fderiv ℝ G z 1 := by
    have h' : fderiv ℝ G z 1 + Complex.I * fderiv ℝ G z Complex.I = 0 := h
    linear_combination (-Complex.I) * h' + (fderiv ℝ G z Complex.I) * Complex.I_mul_I
  have H : ((1 : ℂ →L[ℂ] ℂ).smulRight (fderiv ℝ G z 1)).restrictScalars ℝ = fderiv ℝ G z := by
    apply ContinuousLinearMap.ext
    intro w
    change w • fderiv ℝ G z 1 = fderiv ℝ G z w
    rw [clm_decomp (fderiv ℝ G z) w, hI, smul_eq_mul]
    conv_lhs => rw [← Complex.re_add_im w]
    ring
  exact (hasFDerivAt_of_restrictScalars ℝ hG.hasFDerivAt H).differentiableAt

/-- Two smooth coefficients with the same `∂̄` differ by an analytic function. -/
theorem analyticAt_sub_of_dbar {H J : ℂ → ℂ} {c : ℂ} (hH : ContDiffAt ℝ ∞ H c)
    (hJ : ContDiffAt ℝ ∞ J c) (h : dbar H =ᶠ[𝓝 c] dbar J) :
    AnalyticAt ℂ (fun z => H z - J z) c := by
  have hd : ∀ {F : ℂ → ℂ}, ContDiffAt ℝ ∞ F c → ∀ᶠ z in 𝓝 c, DifferentiableAt ℝ F z := by
    intro F hF
    have h1 : ContDiffAt ℝ 1 F c := hF.of_le (by exact_mod_cast le_top)
    filter_upwards [h1.eventually (by simp)] with z hz
    exact hz.differentiableAt le_rfl
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [hd hH, hd hJ, h] with z h1 h2 h3
  refine differentiableAt_of_dbar_eq_zero (h1.sub h2) ?_
  have e : dbar (fun w => H w - J w) z = dbar H z - dbar J z := by
    unfold dbar
    rw [fderiv_sub h1 h2]
    simp only [ContinuousLinearMap.sub_apply]
    ring
  rw [e, h3, sub_self]

theorem liftCoeff_contDiffAt (p x : M) {J : ℂ → ℂ} {c : ℂ} (hJ : ContDiffAt ℝ ∞ J c) :
    ContDiffAt ℝ ∞ (liftCoeff p x J) c := by
  unfold liftCoeff
  split
  · exact (contDiffAt_id.sub contDiffAt_const).mul hJ
  · exact hJ

theorem liftCoeff_self (p : M) (J : ℂ → ℂ) (z : ℂ) :
    liftCoeff p p J z = (z - chartAt ℂ p p) * J z := by
  unfold liftCoeff
  rw [if_pos rfl]

theorem liftCoeff_of_ne {p x : M} (h : x ≠ p) (J : ℂ → ℂ) : liftCoeff p x J = J := by
  unfold liftCoeff
  rw [if_neg h]

/-- **The first jump** (Knöppel, Theorem 9.2.2): a correction of the cut-off principal part gives
a meromorphic function with `div ≥ -E` which does not satisfy `div ≥ -D` at `p`. -/
theorem correction_gives_jump [T1Space M] (D E : M → ℤ) (p : M) (hp : E p = D p + 1)
    (hne : ∀ x, x ≠ p → E x = D x) (A : PoleChart D p) (u : M → ℂ)
    (hu : Correction D E p A u) : FirstJump D E p := by
  classical
  choose H J hH hJ hd using hu
  have hG : ∀ x, AnalyticAt ℂ (fun z => H x z - liftCoeff p x (J x) z) (chartAt ℂ x x) :=
    fun x => analyticAt_sub_of_dbar (hH x).1 (liftCoeff_contDiffAt p x (hJ x).1) (hd x)
  obtain ⟨q, hq⟩ : ∃ q : M → ℂ, q = fun y =>
      if y = p then (0 : ℂ) ^ (-E p) * H p (chartAt ℂ p p) else A.raw D E p y - u y :=
    ⟨_, rfl⟩
  have hoff : ∀ x, x ≠ p → ∀ᶠ z in 𝓝 (chartAt ℂ x x),
      q ((chartAt ℂ x).symm z) =
        (z - chartAt ℂ x x) ^ (-E x) * (H x z - liftCoeff p x (J x) z) := by
    intro x hxp
    have hcont : ContinuousAt (chartAt ℂ x).symm (chartAt ℂ x x) :=
      (chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)
    have hxs : (chartAt ℂ x).symm (chartAt ℂ x x) = x :=
      (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
    have hav : ∀ᶠ z in 𝓝 (chartAt ℂ x x), (chartAt ℂ x).symm z ∈ ({p}ᶜ : Set M) :=
      hcont.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds (by rw [hxs]; exact hxp))
    filter_upwards [hav, (hH x).2, (hJ x).2] with z hz h1 h2
    have hz' : (chartAt ℂ x).symm z ≠ p := hz
    simp only [hq, if_neg hz']
    rw [h1, h2, liftCoeff_of_ne hxp, hne x hxp, mul_sub]
  have hat : ∀ᶠ z in 𝓝 (chartAt ℂ p p),
      q ((chartAt ℂ p).symm z) =
        (z - chartAt ℂ p p) ^ (-E p) * (H p z - liftCoeff p p (J p) z) := by
    filter_upwards [(chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p), (hH p).2,
      (hJ p).2] with z hz h1 h2
    by_cases hzc : z = chartAt ℂ p p
    · have hps : (chartAt ℂ p).symm (chartAt ℂ p p) = p :=
        (chartAt ℂ p).left_inv (mem_chart_source ℂ p)
      rw [hzc, hps, liftCoeff_self, sub_self, zero_mul, sub_zero]
      simp only [hq, if_true]
    · have hzp : (chartAt ℂ p).symm z ≠ p := fun h => hzc (by
        have := congrArg (chartAt ℂ p) h
        rwa [(chartAt ℂ p).right_inv hz] at this)
      have hw : z - chartAt ℂ p p ≠ 0 := sub_ne_zero.2 hzc
      simp only [hq, if_neg hzp]
      rw [h1, h2, liftCoeff_self, mul_sub, ← mul_assoc, ← zpow_add_one₀ hw, hp,
        show -(D p + 1) + 1 = -D p by ring]
  have hmem : q ∈ diffSpace M 0 E := by
    intro x
    by_cases hxp : x = p
    · rw [hxp]
      refine ⟨_, hG p, ?_⟩
      filter_upwards [hat] with z hz
      rw [pow_zero, mul_one]
      exact hz
    · refine ⟨_, hG x, ?_⟩
      filter_upwards [hoff x hxp] with z hz
      rw [pow_zero, mul_one]
      exact hz
  refine ⟨q, hmem, ?_⟩
  rintro ⟨h, hh, e⟩
  -- the coefficient of the cut-off principal part is `1` at `p`
  have hHc : H p (chartAt ℂ p p) = 1 := by
    have hev : ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p), A.radial D p z = H p z := by
      filter_upwards [nhdsWithin_le_nhds (hH p).2,
        nhdsWithin_le_nhds (raw_center D E p A).1.2, self_mem_nhdsWithin] with z h1 h2 h3
      have hw : (z - chartAt ℂ p p) ^ (-E p) ≠ 0 := zpow_ne_zero _ (sub_ne_zero.2 h3)
      exact mul_left_cancel₀ hw (h2.symm.trans h1)
    have t1 : Tendsto (H p) (𝓝[≠] (chartAt ℂ p p)) (𝓝 (H p (chartAt ℂ p p))) :=
      (hH p).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (A.radial D p) (𝓝[≠] (chartAt ℂ p p))
        (𝓝 (A.radial D p (chartAt ℂ p p))) :=
      (raw_center D E p A).1.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [tendsto_nhds_unique t1 (t2.congr' hev)]
    exact (raw_center D E p A).2
  have hev : ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
      (z - chartAt ℂ p p) * h z = H p z - liftCoeff p p (J p) z := by
    filter_upwards [e, nhdsWithin_le_nhds hat, self_mem_nhdsWithin] with z h1 h2 h3
    have hw : z - chartAt ℂ p p ≠ 0 := sub_ne_zero.2 h3
    rw [pow_zero, mul_one, h2, show -D p = -E p + 1 by rw [hp]; ring, zpow_add_one₀ hw,
      mul_assoc] at h1
    exact (mul_left_cancel₀ (zpow_ne_zero _ hw) h1).symm
  have t1 : Tendsto (fun z => H p z - liftCoeff p p (J p) z) (𝓝[≠] (chartAt ℂ p p))
      (𝓝 (H p (chartAt ℂ p p) - liftCoeff p p (J p) (chartAt ℂ p p))) :=
    (hG p).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have t2 : Tendsto (fun z => (z - chartAt ℂ p p) * h z) (𝓝[≠] (chartAt ℂ p p))
      (𝓝 ((chartAt ℂ p p - chartAt ℂ p p) * h (chartAt ℂ p p))) :=
    ((continuousAt_id.sub continuousAt_const).mul hh.continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds
  have key := tendsto_nhds_unique t1 (t2.congr' hev)
  rw [liftCoeff_self, sub_self, zero_mul, zero_mul, sub_zero, hHc] at key
  exact one_ne_zero key

end ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch.MittagLeffler

end
