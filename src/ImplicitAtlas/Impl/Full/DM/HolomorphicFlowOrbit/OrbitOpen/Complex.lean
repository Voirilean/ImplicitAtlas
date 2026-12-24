import Mathlib

/-!
# Complex-analyticity lemmas for the orbit gluing

* `isOpen_image_of_deriv_ne_zero` : open mapping theorem on a preconnected open subset of `ℂ`;
* `exists_ball_inj_of_deriv_ne_zero` : local injectivity where the derivative does not vanish;
* `eq_const_of_deriv_eq_zero_on_ball` : a holomorphic function with vanishing derivative on a
  ball is constant there.
-/

open Set Filter Topology

namespace ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.OrbitOpen.Complex

/-- Multiplication by a nonzero complex number, as a linear equivalence. -/
noncomputable def mulLE (c : ℂ) (hc : c ≠ 0) : ℂ ≃ₗ[ℂ] ℂ where
  toFun x := x * c
  invFun y := c⁻¹ * y
  map_add' x y := by ring
  map_smul' a x := by simp only [smul_eq_mul, RingHom.id_apply]; ring
  left_inv x := by field_simp
  right_inv y := by field_simp

/-- Multiplication by a nonzero complex number, as a continuous linear equivalence. -/
noncomputable def mulCLE (c : ℂ) (hc : c ≠ 0) : ℂ ≃L[ℂ] ℂ :=
  LinearEquiv.toContinuousLinearEquiv (mulLE c hc)

@[simp] lemma mulCLE_apply (c : ℂ) (hc : c ≠ 0) (x : ℂ) : mulCLE c hc x = x * c := rfl

lemma mulCLE_coe (c : ℂ) (hc : c ≠ 0) :
    (↑(mulCLE c hc) : ℂ →L[ℂ] ℂ) = ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c := by
  refine ContinuousLinearMap.ext fun x => ?_
  simp [smul_eq_mul, mul_comm]

/-- Open mapping theorem (local form) for holomorphic maps. -/
theorem isOpen_image_of_deriv_ne_zero {U : Set ℂ} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U)
    (hU : IsOpen U) {s : Set ℂ} (hsU : s ⊆ U) (hs : IsOpen s) (hspre : IsPreconnected s)
    (hne : ∃ z ∈ s, deriv g z ≠ 0) : IsOpen (g '' s) := by
  have hga : AnalyticOnNhd ℂ g U := hg.analyticOnNhd hU
  rcases (hga.mono hsU).is_constant_or_isOpen hspre with ⟨w, hw⟩ | hop
  · obtain ⟨z, hz, hd⟩ := hne
    have heq : ∀ᶠ x in 𝓝 z, g x = w :=
      Filter.eventually_of_mem (hs.mem_nhds hz) fun x hx => hw x hx
    have heq' : g =ᶠ[𝓝 z] fun _ => w := heq
    rw [heq'.deriv_eq] at hd
    simp only [deriv_const] at hd
    exact (hd rfl).elim
  · exact hop s subset_rfl hs

/-- Local injectivity where the derivative does not vanish. -/
theorem exists_ball_inj_of_deriv_ne_zero {U : Set ℂ} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U)
    (hU : IsOpen U) {t₀ : ℂ} (ht₀ : t₀ ∈ U) (hne : deriv g t₀ ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball t₀ r ⊆ U ∧ ∀ z ∈ Metric.ball t₀ r, g z = g t₀ → z = t₀ := by
  have hga : AnalyticOnNhd ℂ g U := hg.analyticOnNhd hU
  have hA : AnalyticAt ℂ g t₀ := hga t₀ ht₀
  have hd : HasDerivAt g (deriv g t₀) t₀ :=
    ((hg t₀ ht₀).differentiableAt (hU.mem_nhds ht₀)).hasDerivAt
  have hsfd : HasStrictFDerivAt g (fderiv ℂ g t₀) t₀ := hA.hasStrictFDerivAt
  rw [hd.hasFDerivAt.fderiv, ← mulCLE_coe (deriv g t₀) hne] at hsfd
  obtain ⟨ph, hcoe, ht₀s⟩ : ∃ ph : PartialHomeomorph ℂ ℂ, ⇑ph = g ∧ t₀ ∈ ph.source :=
    ⟨HasStrictFDerivAt.toPartialHomeomorph g hsfd, hsfd.toPartialHomeomorph_coe,
      hsfd.mem_toPartialHomeomorph_source⟩
  obtain ⟨r, hr, hball⟩ := (Metric.isOpen_iff.1 (hU.inter ph.open_source)) t₀ ⟨ht₀, ht₀s⟩
  refine ⟨r, hr, hball.trans inter_subset_left, fun z hz hgz => ?_⟩
  exact ph.injOn (hball hz).2 ht₀s (by rw [hcoe, hgz])

/-- A holomorphic function with vanishing derivative on a ball is constant there. -/
theorem eq_const_of_deriv_eq_zero_on_ball {g : ℂ → ℂ} {t₀ : ℂ} {r : ℝ}
    (hg : DifferentiableOn ℂ g (Metric.ball t₀ r)) (hz : ∀ z ∈ Metric.ball t₀ r, deriv g z = 0)
    {z : ℂ} (hz' : z ∈ Metric.ball t₀ r) : g z = g t₀ := by
  have hfd : ∀ x ∈ Metric.ball t₀ r, fderivWithin ℂ g (Metric.ball t₀ r) x = 0 := by
    intro x hx
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hx]
    have hd : HasDerivAt g (deriv g x) x :=
      ((hg x hx).differentiableAt (Metric.isOpen_ball.mem_nhds hx)).hasDerivAt
    rw [hz x hx] at hd
    rw [hd.hasFDerivAt.fderiv]
    refine ContinuousLinearMap.ext fun y => ?_
    simp
  rcases le_or_lt r 0 with hr | hr
  · exact absurd (Metric.mem_ball.1 hz') (not_lt_of_ge (hr.trans dist_nonneg))
  · exact (convex_ball t₀ r).is_const_of_fderivWithin_eq_zero hg hfd hz' (Metric.mem_ball_self hr)

end ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.OrbitOpen.Complex
