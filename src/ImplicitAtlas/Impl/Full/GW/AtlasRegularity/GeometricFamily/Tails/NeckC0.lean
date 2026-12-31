import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails.NeckDecay

/-!
# Exponential decay of a long almost holomorphic cylinder

A periodic solution of `∂_s w = -(2π)⁻¹ J(w) ∂_θ w` which stays close to a point `q0` and has
small angular derivative converges exponentially, from both ends, to the circle average of its
middle slice.  The rate is any `μ < 1` and the constant is proportional to the size of the
angular derivative at the two ends.
-/

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails

open MeasureTheory Set Filter Metric
open scoped InnerProductSpace Real ContDiff Topology

/-- Cauchy–Schwarz on the unit interval. -/
lemma sq_integral_le_integral_sq {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x in (0:ℝ)..1, f x) ^ 2 ≤ ∫ x in (0:ℝ)..1, f x ^ 2 := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∫ x in (0:ℝ)..1, f x := ⟨_, rfl⟩
  have h0 : 0 ≤ ∫ x in (0:ℝ)..1, (f x - A) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  have e : (fun x => (f x - A) ^ 2) = fun x => (f x ^ 2 - (2 * A) * f x) + A ^ 2 := by
    funext x
    ring
  have i1 : IntervalIntegrable (fun x => f x ^ 2) volume 0 1 :=
    (hf.pow 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => (2 * A) * f x) volume 0 1 :=
    (continuous_const.mul hf).intervalIntegrable _ _
  rw [e, intervalIntegral.integral_add (i1.sub i2) intervalIntegrable_const,
    intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, one_smul, ← hA] at h0
  rw [← hA]
  nlinarith

section Circle

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The oscillation of a periodic curve is bounded by the integral of its speed. -/
lemma sub_average_le {u u' : ℝ → V} (hu : ∀ x, HasDerivAt u (u' x) x) (hu' : Continuous u')
    (hper : Function.Periodic u 1) (θ : ℝ) :
    ‖u θ - ∫ t in (0:ℝ)..1, u t‖ ≤ ∫ t in (0:ℝ)..1, ‖u' t‖ := by
  have huc : Continuous u := continuous_iff_continuousAt.2 fun x => (hu x).continuousAt
  obtain ⟨y, hy, hxy⟩ := hper.exists_mem_Ico₀ one_pos θ
  rw [hxy]
  have e : u y - ∫ t in (0:ℝ)..1, u t = ∫ t in (0:ℝ)..1, (u y - u t) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (huc.intervalIntegrable _ _),
      intervalIntegral.integral_const, sub_zero, one_smul]
  rw [e]
  have h : ∀ t ∈ Set.uIoc (0:ℝ) 1, ‖u y - u t‖ ≤ ∫ x in (0:ℝ)..1, ‖u' x‖ := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    have hftc : ∫ x in t..y, u' x = u y - u t :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hu x)
        (hu'.intervalIntegrable _ _)
    rw [← hftc]
    refine intervalIntegral.norm_integral_le_integral_norm_Ioc.trans ?_
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_mono_set ?_ (Eventually.of_forall fun _ => norm_nonneg _) ?_
    · exact (hu'.norm.integrableOn_Icc (a := (0:ℝ)) (b := 1)).mono_set Ioc_subset_Icc_self
    · refine HasSubset.Subset.eventuallyLE ?_
      intro x hx
      rw [Set.uIoc, mem_Ioc] at hx
      exact ⟨(le_min ht.1.le hy.1).trans_lt hx.1, hx.2.trans (max_le ht.2 hy.2.le)⟩
  refine (intervalIntegral.norm_integral_le_of_norm_le_const h).trans_eq ?_
  rw [sub_zero, abs_one, mul_one]

end Circle

set_option maxHeartbeats 1600000 in
/-- The angular decay of an almost holomorphic neck. -/
theorem neck_C0 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (J : V → V →L[ℝ] V) (Q : Set V) (hQ : IsOpen Q) (hJ : ContDiffOn ℝ ∞ J Q) (q0 : V)
    (hq0 : q0 ∈ Q) (hJ2 : ∀ a, J q0 (J q0 a) = -a) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Set ℝ), IsOpen I → ∀ (T1 T2 : ℝ), Icc T1 T2 ⊆ I →
      ∀ w : ℝ × ℝ → V, ContDiffOn ℝ ∞ w (I ×ˢ univ) →
      (∀ s ∈ I, ∀ θ, w (s, θ + 1) = w (s, θ)) →
      (∀ s ∈ I, ∀ θ, dS w (s, θ) = -(2 * π)⁻¹ • J (w (s, θ)) (dT w (s, θ))) →
      (∀ s ∈ I, ∀ θ, w (s, θ) ∈ Q ∧ ‖w (s, θ) - q0‖ < η ∧ ‖dT w (s, θ)‖ < η) →
      ∀ ρ : ℝ, (∀ θ, ‖dT w (T1, θ)‖ ≤ ρ) → (∀ θ, ‖dT w (T2, θ)‖ ≤ ρ) →
      ∀ s ∈ Icc T1 T2, ∀ θ, ‖w (s, θ) - ∫ t in (0:ℝ)..1, w ((T1 + T2) / 2, t)‖
        ≤ C * ρ * Real.exp (-μ * min (s - T1) (T2 - s)) := by
  have h2π : (0:ℝ) < 2 * π := by positivity
  have h2π1 : (2 * π)⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    have := Real.pi_gt_three
    linarith
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨J0, hJ0⟩ : ∃ J0 : V →L[ℝ] V, J0 = J q0 := ⟨_, rfl⟩
  rw [← hJ0] at hJ2
  -- the Hermitian coordinates
  obtain ⟨E⟩ : Nonempty (V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V))) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm⟩
  let H0 := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  let e2 : WithLp 2 (H0 × H0) ≃ₗ[ℝ] H0 × H0 := WithLp.linearEquiv 2 ℝ (H0 × H0)
  obtain ⟨L, hL⟩ : ∃ L : V →L[ℝ] WithLp 2 (H0 × H0),
      ∀ a, L a = (WithLp.equiv 2 (H0 × H0)).symm (E a, E (J0 a)) := by
    refine ⟨LinearMap.toContinuousLinearMap (e2.symm.toLinearMap ∘ₗ
      (LinearMap.prod E.toLinearEquiv.toLinearMap
        (E.toLinearEquiv.toLinearMap ∘ₗ J0.toLinearMap))), fun a => ?_⟩
    rfl
  obtain ⟨R, hR⟩ : ∃ R : WithLp 2 (H0 × H0) →L[ℝ] WithLp 2 (H0 × H0),
      ∀ x, R x = (WithLp.equiv 2 (H0 × H0)).symm (x.2, -x.1) := by
    refine ⟨LinearMap.toContinuousLinearMap (e2.symm.toLinearMap ∘ₗ
      (LinearMap.prod (LinearMap.snd ℝ H0 H0) (-LinearMap.fst ℝ H0 H0)) ∘ₗ e2.toLinearMap),
      fun x => ?_⟩
    rfl
  have hRskew : ∀ a b, ⟪R a, b⟫_ℝ = -⟪a, R b⟫_ℝ := by
    intro a b
    rw [hR, hR, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    simp only [WithLp.equiv_symm_pi_apply, WithLp.equiv_symm_fst, WithLp.equiv_symm_snd,
      inner_neg_left, inner_neg_right]
    ring
  have hRiso : ∀ a, ‖R a‖ = ‖a‖ := by
    intro a
    have h : ⟪R a, R a⟫_ℝ = ⟪a, a⟫_ℝ := by
      rw [hR, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
      simp only [WithLp.equiv_symm_fst, WithLp.equiv_symm_snd, inner_neg_left, inner_neg_right,
        neg_neg]
      exact add_comm _ _
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
  have hLJ : ∀ a, L (J0 a) = R (L a) := by
    intro a
    rw [hR, hL, hL, hJ2, map_neg]
    rfl
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ‖(E.symm : H0 →L[ℝ] V)‖ := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hc ▸ norm_nonneg _
  have hcL : ∀ a, ‖a‖ ≤ c * ‖L a‖ := by
    intro a
    have h1 : ‖a‖ ≤ c * ‖E a‖ := by
      have h := (E.symm : H0 →L[ℝ] V).le_opNorm (E a)
      rw [ContinuousLinearEquiv.coe_coe, E.symm_apply_apply] at h
      rwa [hc]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hc0)
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    have h2 : ‖L a‖ ^ 2 = ‖E a‖ ^ 2 + ‖E (J0 a)‖ ^ 2 := by
      rw [hL, WithLp.prod_norm_sq_eq_of_L2]
      rfl
    rw [h2]
    exact le_add_of_nonneg_right (sq_nonneg _)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = ‖L‖ := ⟨_, rfl⟩
  have hℓ0 : 0 ≤ ℓ := hℓ ▸ norm_nonneg _
  have hLℓ : ∀ a, ‖L a‖ ≤ ℓ * ‖a‖ := fun a => hℓ ▸ L.le_opNorm a
  -- bounds for `J` near `q0`
  obtain ⟨r0, hr0, hr0Q⟩ := Metric.isOpen_iff.1 hQ q0 hq0
  have hK : IsCompact (closedBall q0 (r0 / 2)) := isCompact_closedBall _ _
  have hKQ : closedBall q0 (r0 / 2) ⊆ Q :=
    (closedBall_subset_ball (half_lt_self hr0)).trans hr0Q
  obtain ⟨K0, hK0⟩ := hK.exists_bound_of_continuousOn (hJ.continuousOn.mono hKQ)
  obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn
    ((hJ.continuousOn_fderiv_of_isOpen hQ (by exact_mod_cast le_top)).mono hKQ)
  obtain ⟨K, hKd⟩ : ∃ K : ℝ, K = max K0 0 := ⟨_, rfl⟩
  obtain ⟨M, hMd⟩ : ∃ M : ℝ, M = max M0 0 := ⟨_, rfl⟩
  have hK' : 0 ≤ K := hKd ▸ le_max_right _ _
  have hM' : 0 ≤ M := hMd ▸ le_max_right _ _
  obtain ⟨κ0, hκ0⟩ : ∃ κ0 : ℝ, κ0 = (1 - μ ^ 2) / 5 := ⟨_, rfl⟩
  have hκpos : 0 < κ0 := by
    rw [hκ0]
    have : μ ^ 2 < 1 := by nlinarith
    linarith
  have hμκ : 4 * μ ^ 2 + 20 * κ0 ≤ 4 := by
    rw [hκ0]
    linarith
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = 2 * c * ℓ * (M * (K + 1) + (K + 1)) + 1 := ⟨_, rfl⟩
  have hZ0 : 0 < Z := by
    rw [hZ]
    have : 0 ≤ 2 * c * ℓ * (M * (K + 1) + (K + 1)) := by positivity
    linarith
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = min (κ0 / Z) 1 := ⟨_, rfl⟩
  have he0 : 0 < e := he ▸ lt_min (div_pos hκpos hZ0) one_pos
  have he1 : e ≤ 1 := he ▸ min_le_right _ _
  have heZ : Z * e ≤ κ0 := by
    have h : e ≤ κ0 / Z := he ▸ min_le_left _ _
    rw [le_div_iff₀ hZ0] at h
    linarith
  have hcont : ∀ᶠ x in 𝓝 q0, ‖J x - J0‖ < e := by
    have h : ContinuousAt J q0 := (hJ.continuousOn.continuousAt (hQ.mem_nhds hq0))
    have h' := Metric.continuousAt_iff'.1 h e he0
    filter_upwards [h'] with x hx
    rwa [dist_eq_norm, ← hJ0] at hx
  obtain ⟨r1, hr1, hr1J⟩ := Metric.eventually_nhds_iff_ball.1 hcont
  refine ⟨min (min (r0 / 2) r1) e, lt_min (lt_min (half_pos hr0) hr1) he0,
    2 * c * ℓ * (1 + μ⁻¹), by positivity, ?_⟩
  intro I hI T1 T2 hsub w hw hper heq hsmall ρ hρ1 hρ2 s hs θ
  have hsI : s ∈ I := hsub hs
  have hT12 : T1 ≤ T2 := hs.1.trans hs.2
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hρ1 0)
  -- pointwise facts on the strip
  have hpt : ∀ s ∈ I, ∀ θ, ‖J (w (s, θ)) - J0‖ ≤ e ∧ ‖J (w (s, θ))‖ ≤ K ∧
      ‖fderiv ℝ J (w (s, θ))‖ ≤ M ∧ ‖dT w (s, θ)‖ ≤ e := by
    intro s hs θ
    obtain ⟨-, h1, h2⟩ := hsmall s hs θ
    have hb : w (s, θ) ∈ closedBall q0 (r0 / 2) := by
      rw [mem_closedBall, dist_eq_norm]
      exact h1.le.trans ((min_le_left _ _).trans (min_le_left _ _))
    refine ⟨(hr1J _ ?_).le, ?_, ?_, h2.le.trans (min_le_right _ _)⟩
    · rw [mem_ball, dist_eq_norm]
      exact h1.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    · exact (hK0 _ hb).trans (hKd ▸ le_max_left _ _)
    · exact (hM0 _ hb).trans (hMd ▸ le_max_left _ _)
  have hwS := contDiffOn_dS hI hw
  have hwT := contDiffOn_dT hI hw
  have hwTT := contDiffOn_dT hI hwT
  have hwST := contDiffOn_dS hI hwT
  have hwTper : ∀ s ∈ I, ∀ θ, dT w (s, θ + 1) = dT w (s, θ) := dT_periodic hI hper
  have hwTTper := dT_periodic hI hwTper
  have hJw : ContDiffOn ℝ ∞ (fun p => J (w p)) (I ×ˢ univ) :=
    hJ.comp hw fun p hp => (hsmall p.1 hp.1 p.2).1
  obtain ⟨v, hv⟩ : ∃ v : ℝ × ℝ → WithLp 2 (H0 × H0), v = fun p => L (dT w p) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ × ℝ → WithLp 2 (H0 × H0),
      g = fun p => L ((J (w p) - J0) (dT w p)) := ⟨_, rfl⟩
  have hvs : ContDiffOn ℝ ∞ v (I ×ˢ univ) := by
    rw [hv]
    exact L.contDiff.comp_contDiffOn hwT
  have hgs : ContDiffOn ℝ ∞ g (I ×ˢ univ) := by
    rw [hg]
    exact L.contDiff.comp_contDiffOn ((hJw.sub contDiffOn_const).clm_apply hwT)
  -- derivatives of `J ∘ w`
  have hJT : ∀ s ∈ I, ∀ θ, HasDerivAt (fun x => J (w (s, x)))
      (fderiv ℝ J (w (s, θ)) (dT w (s, θ))) θ := by
    intro s hs θ
    have h1 : HasFDerivAt J (fderiv ℝ J (w (s, θ))) (w (s, θ)) :=
      ((hJ.contDiffAt (hQ.mem_nhds (hsmall s hs θ).1)).differentiableAt
        (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).hasFDerivAt
    exact h1.comp_hasDerivAt (f := fun x => w (s, x)) θ (hasDerivAt_dT hI hw hs)
  have hJS : ∀ s ∈ I, ∀ θ, HasDerivAt (fun x => J (w (x, θ)))
      (fderiv ℝ J (w (s, θ)) (dS w (s, θ))) s := by
    intro s hs θ
    have h1 : HasFDerivAt J (fderiv ℝ J (w (s, θ))) (w (s, θ)) :=
      ((hJ.contDiffAt (hQ.mem_nhds (hsmall s hs θ).1)).differentiableAt
        (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).hasFDerivAt
    exact h1.comp_hasDerivAt (f := fun x => w (x, θ)) s (hasDerivAt_dS hI hw hs)
  have hgT : ∀ s ∈ I, ∀ θ, dT g (s, θ) =
      L (fderiv ℝ J (w (s, θ)) (dT w (s, θ)) (dT w (s, θ)) +
        (J (w (s, θ)) - J0) (dT (dT w) (s, θ))) := by
    intro s hs θ
    have h1 := hasDerivAt_dT (θ := θ) hI hgs hs
    have h2 : HasDerivAt (fun x => g (s, x))
        (L (fderiv ℝ J (w (s, θ)) (dT w (s, θ)) (dT w (s, θ)) +
          (J (w (s, θ)) - J0) (dT (dT w) (s, θ)))) θ := by
      rw [hg]
      exact L.hasFDerivAt.comp_hasDerivAt θ
        (((hJT s hs θ).sub_const J0).clm_apply (hasDerivAt_dT hI hwT hs))
    exact h1.unique h2
  have hgS : ∀ s ∈ I, ∀ θ, dS g (s, θ) =
      L (fderiv ℝ J (w (s, θ)) (dS w (s, θ)) (dT w (s, θ)) +
        (J (w (s, θ)) - J0) (dS (dT w) (s, θ))) := by
    intro s hs θ
    have h1 := hasDerivAt_dS (θ := θ) hI hgs hs
    have h2 : HasDerivAt (fun x => g (x, θ))
        (L (fderiv ℝ J (w (s, θ)) (dS w (s, θ)) (dT w (s, θ)) +
          (J (w (s, θ)) - J0) (dS (dT w) (s, θ)))) s := by
      rw [hg]
      exact L.hasFDerivAt.comp_hasDerivAt s
        (((hJS s hs θ).sub_const J0).clm_apply (hasDerivAt_dS hI hwT hs))
    exact h1.unique h2
  -- the mixed derivative
  have hST : ∀ s ∈ I, ∀ θ, dS (dT w) (s, θ) =
      -(2 * π)⁻¹ • (fderiv ℝ J (w (s, θ)) (dT w (s, θ)) (dT w (s, θ)) +
        J (w (s, θ)) (dT (dT w) (s, θ))) := by
    intro s hs θ
    rw [dS_dT hI hw hs]
    have h1 := hasDerivAt_dT (θ := θ) hI hwS hs
    have h2 : HasDerivAt (fun x => dS w (s, x))
        (-(2 * π)⁻¹ • (fderiv ℝ J (w (s, θ)) (dT w (s, θ)) (dT w (s, θ)) +
          J (w (s, θ)) (dT (dT w) (s, θ)))) θ := by
      have h3 := ((hJT s hs θ).clm_apply (hasDerivAt_dT (θ := θ) hI hwT hs)).const_smul
        (-(2 * π)⁻¹)
      refine h3.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      exact heq s hs x
    exact h1.unique h2
  have hvTv : ∀ s ∈ I, ∀ θ, dT v (s, θ) = L (dT (dT w) (s, θ)) := by
    intro s hs θ
    have h1 := hasDerivAt_dT (θ := θ) hI hvs hs
    have h2 : HasDerivAt (fun x => v (s, x)) (L (dT (dT w) (s, θ))) θ := by
      rw [hv]
      exact L.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_dT hI hwT hs)
    exact h1.unique h2
  have hvSv : ∀ s ∈ I, ∀ θ, dS v (s, θ) = L (dS (dT w) (s, θ)) := by
    intro s hs θ
    have h1 := hasDerivAt_dS (θ := θ) hI hvs hs
    have h2 : HasDerivAt (fun x => v (x, θ)) (L (dS (dT w) (s, θ))) s := by
      rw [hv]
      exact L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_dS hI hwT hs)
    exact h1.unique h2
  have hequ : ∀ s ∈ I, ∀ θ, dS v (s, θ) = -(2 * π)⁻¹ • (R (dT v (s, θ)) + dT g (s, θ)) := by
    intro s hs θ
    rw [hvSv s hs, hvTv s hs, hgT s hs, hST s hs, _root_.map_smul, ← hLJ, ← _root_.map_add]
    congr 2
    rw [ContinuousLinearMap.sub_apply]
    abel
  have hmean : ∀ s ∈ I, ∫ θ in (0:ℝ)..1, dT w (s, θ) = 0 := by
    intro s hs
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (f := fun θ => w (s, θ)) (f' := fun θ => dT w (s, θ))
      (fun θ _ => hasDerivAt_dT hI hw hs)
      ((continuous_slice hwT.continuousOn hs).intervalIntegrable _ _)
    have h1 := hper s hs 0
    rw [zero_add] at h1
    refine h.trans ?_
    show w (s, 1) - w (s, 0) = 0
    rw [h1, sub_self]
  have hvmean : ∀ s ∈ I, ∫ θ in (0:ℝ)..1, v (s, θ) = 0 := by
    intro s hs
    simp only [hv]
    rw [L.intervalIntegral_comp_comm ((continuous_slice hwT.continuousOn hs).intervalIntegrable _ _),
      hmean s hs, map_zero]
  have hvper : ∀ s ∈ I, ∀ θ, v (s, θ + 1) = v (s, θ) := by
    intro s hs θ
    simp only [hv, hwTper s hs]
  have hgper : ∀ s ∈ I, ∀ θ, g (s, θ + 1) = g (s, θ) := by
    intro s hs θ
    simp only [hg, hwTper s hs, hper s hs]
  -- the two smallness estimates
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = ℓ * (M * (K + 1) * e + e * (K + 1)) := ⟨_, rfl⟩
  have hτ0 : 0 ≤ τ := by
    rw [hτ]
    positivity
  have hτκ : 2 * c * τ ≤ κ0 := by
    refine le_trans ?_ heZ
    rw [hτ, hZ]
    nlinarith [he0.le]
  have hwir : ∀ s ∈ I, ∫ θ in (0:ℝ)..1, ‖v (s, θ)‖ ^ 2 ≤
      ∫ θ in (0:ℝ)..1, ‖dT v (s, θ)‖ ^ 2 := by
    intro s hs
    have h := wirtinger (fun θ => v (s, θ)) (fun θ => dT v (s, θ))
      (fun θ => hasDerivAt_dT hI hvs hs)
      (continuous_slice (contDiffOn_dT hI hvs).continuousOn hs) (hvper s hs) (hvmean s hs)
    refine le_trans ?_ h
    refine le_mul_of_one_le_left
      (intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _) ?_
    have := Real.pi_gt_three
    nlinarith
  have hquad : ∀ s ∈ I, ∀ G : ℝ → WithLp 2 (H0 × H0), Continuous G →
      (∀ θ, ‖G θ‖ ≤ τ * (‖dT w (s, θ)‖ + ‖dT (dT w) (s, θ)‖)) →
      ∫ θ in (0:ℝ)..1, ‖G θ‖ ^ 2 ≤ κ0 ^ 2 * ∫ θ in (0:ℝ)..1, ‖dT v (s, θ)‖ ^ 2 := by
    intro s hs G hG hGb
    have cv : Continuous fun θ => v (s, θ) := continuous_slice hvs.continuousOn hs
    have cvT : Continuous fun θ => dT v (s, θ) :=
      continuous_slice (contDiffOn_dT hI hvs).continuousOn hs
    have h1 : ∀ θ, ‖G θ‖ ^ 2 ≤ 2 * (c * τ) ^ 2 * (‖v (s, θ)‖ ^ 2 + ‖dT v (s, θ)‖ ^ 2) := by
      intro θ
      have ha : ‖dT w (s, θ)‖ ≤ c * ‖v (s, θ)‖ := by
        rw [hv]
        exact hcL _
      have hb : ‖dT (dT w) (s, θ)‖ ≤ c * ‖dT v (s, θ)‖ := by
        rw [hvTv s hs]
        exact hcL _
      have h : ‖G θ‖ ≤ c * τ * (‖v (s, θ)‖ + ‖dT v (s, θ)‖) := by
        refine (hGb θ).trans ?_
        have := mul_le_mul_of_nonneg_left (add_le_add ha hb) hτ0
        linarith
      have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
      refine h'.trans ?_
      rw [mul_pow]
      have := add_sq_le (a := ‖v (s, θ)‖) (b := ‖dT v (s, θ)‖)
      nlinarith [sq_nonneg (c * τ)]
    have i1 : IntervalIntegrable (fun θ => ‖v (s, θ)‖ ^ 2) volume 0 1 :=
      (cv.norm.pow 2).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun θ => ‖dT v (s, θ)‖ ^ 2) volume 0 1 :=
      (cvT.norm.pow 2).intervalIntegrable _ _
    have h2 := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      ((hG.norm.pow 2).intervalIntegrable 0 1) ((i1.add i2).const_mul (2 * (c * τ) ^ 2))
      (fun θ _ => h1 θ)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add i1 i2] at h2
    have h3 := hwir s hs
    have h4 : 0 ≤ ∫ θ in (0:ℝ)..1, ‖dT v (s, θ)‖ ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
    have h5 : (2 * c * τ) ^ 2 ≤ κ0 ^ 2 :=
      pow_le_pow_left₀ (by positivity) hτκ 2
    refine h2.trans (le_trans ?_ (mul_le_mul_of_nonneg_right h5 h4))
    have h6 := mul_le_mul_of_nonneg_left (add_le_add_right h3
      (∫ θ in (0:ℝ)..1, ‖dT v (s, θ)‖ ^ 2)) (show 0 ≤ 2 * (c * τ) ^ 2 by positivity)
    nlinarith
  have hbgT : ∀ s ∈ I, ∀ θ, ‖dT g (s, θ)‖ ≤
      τ * (‖dT w (s, θ)‖ + ‖dT (dT w) (s, θ)‖) := by
    intro s hs θ
    obtain ⟨p1, p2, p3, p4⟩ := hpt s hs θ
    rw [hgT s hs]
    refine (hLℓ _).trans ?_
    rw [hτ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hℓ0
    have a0 := norm_nonneg (dT w (s, θ))
    have b0 := norm_nonneg (dT (dT w) (s, θ))
    have t1 : ‖fderiv ℝ J (w (s, θ)) (dT w (s, θ)) (dT w (s, θ))‖ ≤
        M * e * ‖dT w (s, θ)‖ := by
      refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul p3 p4 a0 hM') a0
    have t2 : ‖(J (w (s, θ)) - J0) (dT (dT w) (s, θ))‖ ≤ e * ‖dT (dT w) (s, θ)‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right p1 b0)
    refine (norm_add_le _ _).trans ((add_le_add t1 t2).trans ?_)
    have u1 : M * e * ‖dT w (s, θ)‖ ≤ M * (K + 1) * e * ‖dT w (s, θ)‖ := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ he0.le) a0
      exact le_mul_of_one_le_right hM' (by linarith)
    have u2 : e * ‖dT (dT w) (s, θ)‖ ≤ e * (K + 1) * ‖dT (dT w) (s, θ)‖ :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right he0.le (by linarith)) b0
    have u3 : 0 ≤ M * (K + 1) * e * ‖dT (dT w) (s, θ)‖ := by positivity
    have u4 : 0 ≤ e * (K + 1) * ‖dT w (s, θ)‖ := by positivity
    nlinarith
  have hbgS : ∀ s ∈ I, ∀ θ, ‖dS g (s, θ)‖ ≤
      τ * (‖dT w (s, θ)‖ + ‖dT (dT w) (s, θ)‖) := by
    intro s hs θ
    obtain ⟨p1, p2, p3, p4⟩ := hpt s hs θ
    rw [hgS s hs]
    refine (hLℓ _).trans ?_
    rw [hτ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hℓ0
    have a0 := norm_nonneg (dT w (s, θ))
    have b0 := norm_nonneg (dT (dT w) (s, θ))
    have hS1 : ‖dS w (s, θ)‖ ≤ K * ‖dT w (s, θ)‖ := by
      rw [heq s hs, norm_smul, norm_neg, norm_inv, Real.norm_of_nonneg h2π.le]
      refine (mul_le_of_le_one_left (norm_nonneg _) h2π1).trans ?_
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right p2 a0)
    have hS2 : ‖dS (dT w) (s, θ)‖ ≤ M * e * ‖dT w (s, θ)‖ + K * ‖dT (dT w) (s, θ)‖ := by
      rw [hST s hs, norm_smul, norm_neg, norm_inv, Real.norm_of_nonneg h2π.le]
      refine (mul_le_of_le_one_left (norm_nonneg _) h2π1).trans ?_
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (mul_le_mul p3 p4 a0 hM') a0
      · exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right p2 b0)
    have t1 : ‖fderiv ℝ J (w (s, θ)) (dS w (s, θ)) (dT w (s, θ))‖ ≤
        M * K * e * ‖dT w (s, θ)‖ := by
      refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
      have h1 : ‖fderiv ℝ J (w (s, θ))‖ * ‖dS w (s, θ)‖ ≤ M * (K * ‖dT w (s, θ)‖) :=
        mul_le_mul p3 hS1 (norm_nonneg _) hM'
      refine (mul_le_mul h1 p4 a0 (by positivity)).trans_eq ?_
      ring
    have t2 : ‖(J (w (s, θ)) - J0) (dS (dT w) (s, θ))‖ ≤
        e * (M * e * ‖dT w (s, θ)‖ + K * ‖dT (dT w) (s, θ)‖) :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul p1 hS2 (norm_nonneg _) he0.le)
    refine (norm_add_le _ _).trans ((add_le_add t1 t2).trans ?_)
    have u1 : e * (M * e * ‖dT w (s, θ)‖) ≤ M * e * ‖dT w (s, θ)‖ :=
      mul_le_of_le_one_left (by positivity) he1
    have u3 : 0 ≤ M * (K + 1) * e * ‖dT (dT w) (s, θ)‖ := by positivity
    have u4 : 0 ≤ e * (K + 1) * ‖dT w (s, θ)‖ := by positivity
    have u5 : 0 ≤ e * ‖dT (dT w) (s, θ)‖ := by positivity
    nlinarith
  have hdec := neck_sharp_decay R hRskew hRiso hI hsub hvs hgs hvper hgper hvmean hequ
    hμ0 hκpos hμκ
    (fun s hs => hquad s (hsub hs) (fun θ => dT g (s, θ))
      (continuous_slice (contDiffOn_dT hI hgs).continuousOn (hsub hs)) (hbgT s (hsub hs)))
    (fun s hs => hquad s (hsub hs) (fun θ => dS g (s, θ))
      (continuous_slice (contDiffOn_dS hI hgs).continuousOn (hsub hs)) (hbgS s (hsub hs)))
  -- the angular derivative decays in `L¹`
  have hend : ∀ t ∈ I, (∀ θ, ‖dT w (t, θ)‖ ≤ ρ) →
      ∫ θ in (0:ℝ)..1, ‖v (t, θ)‖ ^ 2 ≤ (ℓ * ρ) ^ 2 := by
    intro t ht hb
    have cv : Continuous fun θ => v (t, θ) := continuous_slice hvs.continuousOn ht
    have h := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => (ℓ * ρ) ^ 2)
      zero_le_one ((cv.norm.pow 2).intervalIntegrable 0 1) intervalIntegrable_const
      (fun θ _ => by
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        rw [hv]
        exact (hLℓ _).trans (mul_le_mul_of_nonneg_left (hb θ) hℓ0))
    simpa using h
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 2 * c * ℓ * ρ := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD]
    positivity
  have hL1 : ∀ t ∈ Icc T1 T2, ∫ θ in (0:ℝ)..1, ‖dT w (t, θ)‖ ≤
      D * Real.exp (-μ * min (t - T1) (T2 - t)) := by
    intro t ht
    have htI := hsub ht
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min (t - T1) (T2 - t) := ⟨_, rfl⟩
    rw [← hm]
    have cv : Continuous fun θ => v (t, θ) := continuous_slice hvs.continuousOn htI
    have hsq : ∫ θ in (0:ℝ)..1, ‖v (t, θ)‖ ^ 2 ≤ (2 * ℓ * ρ * Real.exp (-μ * m)) ^ 2 := by
      refine (hdec t ht).trans ?_
      have h1 := hend T1 (hsub (left_mem_Icc.2 hT12)) hρ1
      have h2 := hend T2 (hsub (right_mem_Icc.2 hT12)) hρ2
      have k1 : Real.exp (-(2 * μ) * (t - T1)) ≤ Real.exp (-μ * m) ^ 2 := by
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.2 ?_
        have : m ≤ t - T1 := hm ▸ min_le_left _ _
        push_cast
        nlinarith
      have k2 : Real.exp (-(2 * μ) * (T2 - t)) ≤ Real.exp (-μ * m) ^ 2 := by
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.2 ?_
        have : m ≤ T2 - t := hm ▸ min_le_right _ _
        push_cast
        nlinarith
      have j1 := mul_le_mul k1 h1
        (intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _) (sq_nonneg _)
      have j2 := mul_le_mul k2 h2
        (intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _) (sq_nonneg _)
      refine (add_le_add j1 j2).trans ?_
      have : 0 ≤ (Real.exp (-μ * m) * (ℓ * ρ)) ^ 2 := sq_nonneg _
      nlinarith
    have h1 : (∫ θ in (0:ℝ)..1, ‖v (t, θ)‖) ≤ 2 * ℓ * ρ * Real.exp (-μ * m) := by
      refine (pow_le_pow_iff_left₀
        (intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _)
        (by positivity) two_ne_zero).1 ?_
      exact (sq_integral_le_integral_sq cv.norm).trans hsq
    have h2 := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      ((continuous_slice hwT.continuousOn htI).norm.intervalIntegrable 0 1)
      ((cv.norm.const_smul c).intervalIntegrable 0 1)
      (fun θ _ => by
        show ‖dT w (t, θ)‖ ≤ c * ‖v (t, θ)‖
        rw [hv]
        exact hcL _)
    rw [intervalIntegral.integral_smul, smul_eq_mul] at h2
    refine h2.trans ((mul_le_mul_of_nonneg_left h1 hc0).trans_eq ?_)
    rw [hD]
    ring
  -- the circle average
  obtain ⟨A, hA⟩ : ∃ A : ℝ → V, A = fun t => ∫ θ in (0:ℝ)..1, w (t, θ) := ⟨_, rfl⟩
  have hAd : ∀ t ∈ I, HasDerivAt A (∫ θ in (0:ℝ)..1, dS w (t, θ)) t := by
    intro t ht
    rw [hA]
    exact hasDerivAt_circle hI hw.continuousOn hwS.continuousOn
      (fun x hx θ => hasDerivAt_dS hI hw hx) ht
  have hAb : ∀ t ∈ Icc T1 T2, ‖∫ θ in (0:ℝ)..1, dS w (t, θ)‖ ≤
      D * Real.exp (-μ * min (t - T1) (T2 - t)) := by
    intro t ht
    have htI := hsub ht
    have cT : Continuous fun θ => dT w (t, θ) := continuous_slice hwT.continuousOn htI
    have cJ : Continuous fun θ => J (w (t, θ)) := continuous_slice hJw.continuousOn htI
    have c1 : Continuous fun θ => (J (w (t, θ)) - J0) (dT w (t, θ)) :=
      (cJ.sub continuous_const).clm_apply cT
    have e1 : ∫ θ in (0:ℝ)..1, dS w (t, θ) =
        -(2 * π)⁻¹ • ∫ θ in (0:ℝ)..1, (J (w (t, θ)) - J0) (dT w (t, θ)) := by
      have e2 : ∀ θ, dS w (t, θ) =
          -(2 * π)⁻¹ • ((J (w (t, θ)) - J0) (dT w (t, θ)) + J0 (dT w (t, θ))) := by
        intro θ
        rw [heq t htI, ContinuousLinearMap.sub_apply, sub_add_cancel]
      have c2 : Continuous fun θ => J0 (dT w (t, θ)) := J0.continuous.comp cT
      simp only [e2]
      rw [intervalIntegral.integral_smul, intervalIntegral.integral_add
        (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
        J0.intervalIntegral_comp_comm (cT.intervalIntegrable _ _), hmean t htI, map_zero,
        add_zero]
    rw [e1, norm_smul, norm_neg, norm_inv, Real.norm_of_nonneg h2π.le]
    refine (mul_le_of_le_one_left (norm_nonneg _) h2π1).trans ?_
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    have h2 := intervalIntegral.integral_mono_on (μ := volume) (g := fun θ => ‖dT w (t, θ)‖)
      zero_le_one (c1.norm.intervalIntegrable 0 1) (cT.norm.intervalIntegrable 0 1)
      (fun θ _ => by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        exact mul_le_of_le_one_left (norm_nonneg _) ((hpt t htI θ).1.trans he1))
    exact h2.trans (hL1 t ht)
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (T1 + T2) / 2 := ⟨_, rfl⟩
  have hSm : S ∈ Icc T1 T2 := ⟨by rw [hS]; linarith, by rw [hS]; linarith⟩
  have hosc : ‖w (s, θ) - A s‖ ≤ D * Real.exp (-μ * min (s - T1) (T2 - s)) := by
    rw [hA]
    exact (sub_average_le (u := fun θ => w (s, θ)) (u' := fun θ => dT w (s, θ))
      (fun x => hasDerivAt_dT hI hw hsI) (continuous_slice hwT.continuousOn hsI)
      (hper s hsI) θ).trans (hL1 s hs)
  have hmid : ‖A s - A S‖ ≤ D / μ * Real.exp (-μ * min (s - T1) (T2 - s)) := by
    have hDμ : 0 ≤ D / μ := div_nonneg hD0 hμ0.le
    rcases le_total s S with h | h
    · have hmin : min (s - T1) (T2 - s) = s - T1 := by
        refine min_eq_left ?_
        rw [hS] at h
        linarith
      rw [hmin, norm_sub_rev]
      have hseg : Icc s S ⊆ Icc T1 T2 := Icc_subset_Icc hs.1 hSm.2
      have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary
        (f := fun t => A t - A s) (f' := fun t => ∫ θ in (0:ℝ)..1, dS w (t, θ))
        (a := s) (b := S)
        (B := fun t => D / μ * (Real.exp (-μ * (s - T1)) - Real.exp (-μ * (t - T1))))
        (B' := fun t => D * Real.exp (-μ * (t - T1)))
        (fun t ht => ((hAd t (hsub (hseg ht))).continuousAt.sub
          continuousAt_const).continuousWithinAt)
        (fun t ht => ((hAd t (hsub (hseg (Ico_subset_Icc_self ht)))).sub_const
          (A s)).hasDerivWithinAt)
        (by simp)
        (fun t => by
          have h1 := ((((hasDerivAt_id t).sub_const T1).const_mul (-μ)).exp.const_sub
            (Real.exp (-μ * (s - T1)))).const_mul (D / μ)
          refine h1.congr_deriv ?_
          simp only [id_eq]
          field_simp
          ring)
        (fun t ht => by
          have htm : min (t - T1) (T2 - t) = t - T1 := by
            refine min_eq_left ?_
            have := ht.2
            rw [hS] at this
            linarith
          have := hAb t (hseg (Ico_subset_Icc_self ht))
          rwa [htm] at this)
        (right_mem_Icc.2 h)
      refine key.trans (mul_le_mul_of_nonneg_left ?_ hDμ)
      have := Real.exp_pos (-μ * (S - T1))
      linarith
    · have hmin : min (s - T1) (T2 - s) = T2 - s := by
        refine min_eq_right ?_
        rw [hS] at h
        linarith
      rw [hmin]
      have hseg : Icc S s ⊆ Icc T1 T2 := Icc_subset_Icc hSm.1 hs.2
      have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary
        (f := fun t => A t - A S) (f' := fun t => ∫ θ in (0:ℝ)..1, dS w (t, θ))
        (a := S) (b := s)
        (B := fun t => D / μ * (Real.exp (-μ * (T2 - t)) - Real.exp (-μ * (T2 - S))))
        (B' := fun t => D * Real.exp (-μ * (T2 - t)))
        (fun t ht => ((hAd t (hsub (hseg ht))).continuousAt.sub
          continuousAt_const).continuousWithinAt)
        (fun t ht => ((hAd t (hsub (hseg (Ico_subset_Icc_self ht)))).sub_const
          (A S)).hasDerivWithinAt)
        (by simp)
        (fun t => by
          have h1 := ((((hasDerivAt_id t).const_sub T2).const_mul (-μ)).exp.sub_const
            (Real.exp (-μ * (T2 - S)))).const_mul (D / μ)
          refine h1.congr_deriv ?_
          simp only [id_eq]
          field_simp
          ring)
        (fun t ht => by
          have htm : min (t - T1) (T2 - t) = T2 - t := by
            refine min_eq_right ?_
            have := ht.1
            rw [hS] at this
            linarith
          have := hAb t (hseg (Ico_subset_Icc_self ht))
          rwa [htm] at this)
        (right_mem_Icc.2 h)
      refine key.trans (mul_le_mul_of_nonneg_left ?_ hDμ)
      have := Real.exp_pos (-μ * (T2 - S))
      linarith
  have hAS : (∫ t in (0:ℝ)..1, w ((T1 + T2) / 2, t)) = A S := by
    rw [hA, hS]
  rw [hAS]
  have htri := norm_sub_le_norm_sub_add_norm_sub (w (s, θ)) (A s) (A S)
  refine htri.trans ((add_le_add hosc hmid).trans_eq ?_)
  rw [hD]
  field_simp
  ring

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails
