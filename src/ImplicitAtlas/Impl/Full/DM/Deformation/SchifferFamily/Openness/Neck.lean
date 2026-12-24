import ImplicitAtlas.Impl.Full.DM.Deformation.SchifferFamily.Openness.Neck.Montel

/-!
The neck `x y = t`: compactness of bounded holomorphic vector fields.

Given `a_k, b_k` holomorphic and uniformly bounded on the annuli `‖t_k‖ / r < ‖x‖ < r` satisfying
`a_k x * (t_k / x) + x * b_k (t_k / x) = τ_k` with `t_k → 0` and `τ_k → τ₀`, we show `τ₀ = 0` and
that a subsequence converges locally uniformly on the punctured disc to holomorphic functions on
the disc which vanish at the node.  Compactness is `montel_annuli`; the vanishing at the node is
read off from the contour integral `∮ z⁻¹ a_k z`, which does not depend on the radius.
-/

noncomputable section

namespace ImplicitAtlas.Full.DM.Impl.Deformation

open scoped Topology Real
open Filter Metric Set
open SchifferNeck

/-- The limit of the first family vanishes at the node. -/
private theorem value_zero (r M : ℝ) (hr : 0 < r) (t τ : ℕ → ℂ) (ht : Tendsto t atTop (𝓝 0))
    (a b : ℕ → ℂ → ℂ) (ha : ∀ k, DifferentiableOn ℂ (a k) (neckAnnulus r (t k)))
    (hbM : ∀ k, ∀ x ∈ neckAnnulus r (t k), ‖b k x‖ ≤ M)
    (hrel : ∀ k, t k ≠ 0 → ∀ x ∈ neckAnnulus r (t k),
      a k x * (t k / x) + x * b k (t k / x) = τ k)
    (hnode : ∀ k, t k = 0 → Tendsto (a k) (𝓝[≠] 0) (𝓝 0))
    (A : ℂ → ℂ) (hA : DifferentiableOn ℂ A (ball 0 r))
    (hlim : TendstoLocallyUniformlyOn a A atTop (ball 0 r \ {0})) : A 0 = 0 := by
  set ρ : ℝ := r / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρr : ρ < r := by rw [hρ]; linarith
  have hshift : ∀ k (s : ℝ), 0 < s → s ≤ ρ → ‖t k‖ / r < s →
      (∮ z in C(0, ρ), (z - 0)⁻¹ • a k z) = ∮ z in C(0, s), (z - 0)⁻¹ • a k z := by
    intro k s hs0 hsρ hts
    have hin : closedBall (0 : ℂ) ρ \ ball 0 s ⊆ neckAnnulus r (t k) := by
      intro z hz
      rw [mem_diff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt] at hz
      exact ⟨hts.trans_le hz.2, hz.1.trans_lt hρr⟩
    refine Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
      hs0 hsρ countable_empty ((ha k).continuousOn.mono hin) fun z hz => ?_
    refine (ha k).differentiableAt ((isOpen_neckAnnulus _ _).mem_nhds (hin ?_))
    exact ⟨ball_subset_closedBall hz.1.1, fun h => hz.1.2 (ball_subset_closedBall h)⟩
  have hbound : ∀ᶠ k in atTop, ‖∮ z in C(0, ρ), (z - 0)⁻¹ • a k z‖ ≤
      8 * π * max M 0 / r ^ 2 * ‖t k‖ := by
    have hsm : ∀ᶠ k in atTop, ‖t k‖ < r ^ 2 / 4 := by
      have h1 := ht.norm
      rw [norm_zero] at h1
      exact h1.eventually_lt_const (by positivity)
    refine hsm.mono fun k hk => ?_
    by_cases h0 : t k = 0
    · have hz : (∮ z in C(0, ρ), (z - 0)⁻¹ • a k z) = 0 := by
        rw [← norm_le_zero_iff]
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖a k z‖ < ε / (2 * π) := by
          have := (hnode k h0).norm
          rw [norm_zero] at this
          exact this.eventually_lt_const (by positivity)
        obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h1)
        set s := min (δ / 2) ρ with hs
        have hs0 : 0 < s := lt_min (by positivity) hρ0
        rw [hshift k s hs0 (min_le_right _ _) (by rw [h0]; simpa using hs0), zero_add]
        have e : 2 * π * s * (ε / (2 * π) / s) = ε := by
          field_simp
          try ring
        refine (circleIntegral.norm_integral_le_of_norm_le_const hs0.le
          (C := ε / (2 * π) / s) fun z hz => ?_).trans_eq e
        rw [mem_sphere_zero_iff_norm] at hz
        have hz0 : z ≠ 0 := norm_pos_iff.1 (hz ▸ hs0)
        have hzδ : dist z 0 < δ := by
          rw [dist_zero_right, hz]
          exact (min_le_left _ _).trans_lt (by linarith)
        rw [sub_zero, norm_smul, norm_inv, hz, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right (hb hzδ hz0).le hs0.le
      rw [hz, norm_zero]
      positivity
    · have htpos : 0 < ‖t k‖ := norm_pos_iff.2 h0
      set s := 2 * ‖t k‖ / r with hs
      have hs0 : 0 < s := by positivity
      have hsρ : s ≤ ρ := by
        rw [hs, hρ, div_le_div_iff₀ hr two_pos]
        nlinarith
      have hts : ‖t k‖ / r < s := by
        rw [hs]; exact div_lt_div_of_pos_right (by linarith) hr
      rw [hshift k s hs0 hsρ hts]
      have hsr : s < r := hsρ.trans_lt hρr
      have hsph : sphere (0 : ℂ) s ⊆ neckAnnulus r (t k) := by
        intro z hz
        rw [mem_sphere_zero_iff_norm] at hz
        exact ⟨hz ▸ hts, hz ▸ hsr⟩
      have hcont : ContinuousOn (fun z : ℂ => (z - 0)⁻¹ • a k z) (sphere 0 s) := by
        refine ContinuousOn.smul ?_ ((ha k).continuousOn.mono hsph)
        refine (continuousOn_id.sub continuousOn_const).inv₀ fun z hz => ?_
        rw [mem_sphere_zero_iff_norm] at hz
        simpa using norm_pos_iff.1 (hz ▸ hs0)
      have hconst : (∮ _ in C(0, s), τ k / t k) = 0 :=
        Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hs0.le countable_empty
          continuousOn_const fun _ _ => differentiableAt_const _
      have hsub : (∮ z in C(0, s), (z - 0)⁻¹ • a k z) =
          ∮ z in C(0, s), ((z - 0)⁻¹ • a k z - τ k / t k) := by
        rw [circleIntegral.integral_sub (hcont.circleIntegrable hs0.le)
          (circleIntegrable_const _ _ _), hconst, sub_zero]
      rw [hsub]
      have e : 2 * π * s * (s * max M 0 / ‖t k‖) = 8 * π * max M 0 / r ^ 2 * ‖t k‖ := by
        have gen : ∀ q K : ℝ, q ≠ 0 →
            2 * π * (2 * q / r) * (2 * q / r * K / q) = 8 * π * K / r ^ 2 * q := by
          intro q K hq
          field_simp
          ring
        rw [hs]
        exact gen _ _ htpos.ne'
      refine (circleIntegral.norm_integral_le_of_norm_le_const hs0.le
        (C := s * max M 0 / ‖t k‖) fun z hz => ?_).trans_eq e
      have hzA := hsph hz
      rw [mem_sphere_zero_iff_norm] at hz
      have hz0 : z ≠ 0 := norm_pos_iff.1 (hz ▸ hs0)
      have hwA : t k / z ∈ neckAnnulus r (t k) := by
        refine ⟨?_, ?_⟩
        · rw [norm_div, hz]
          exact div_lt_div_of_pos_left htpos hs0 hsr
        · rw [norm_div, hz, div_lt_iff₀ hs0, hs, mul_div_cancel₀ _ hr.ne']
          linarith
      have e' : (z - 0)⁻¹ • a k z - τ k / t k = -(z * b k (t k / z) / t k) := by
        rw [sub_zero, smul_eq_mul, ← hrel k h0 z hzA]
        field_simp
        ring
      rw [e', norm_neg, norm_div, norm_mul, hz]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((hbM k _ hwA).trans (le_max_left _ _)) hs0.le) htpos.le
  have hzero : Tendsto (fun k => ∮ z in C(0, ρ), (z - 0)⁻¹ • a k z) atTop (𝓝 0) := by
    refine squeeze_zero_norm' hbound ?_
    simpa using (ht.norm).const_mul (8 * π * max M 0 / r ^ 2)
  have hsphU : sphere (0 : ℂ) ρ ⊆ ball 0 r \ {0} := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨mem_ball_zero_iff.2 (hz ▸ hρr), norm_pos_iff.1 (hz ▸ hρ0)⟩
  have hlimA : Tendsto (fun k => ∮ z in C(0, ρ), (z - 0)⁻¹ • a k z) atTop
      (𝓝 (∮ z in C(0, ρ), (z - 0)⁻¹ • A z)) := by
    have hUo : IsOpen (ball (0 : ℂ) r \ {0}) := isOpen_ball.sdiff isClosed_singleton
    have hu : TendstoUniformlyOn a A atTop (sphere 0 ρ) :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact hUo).1 hlim _ hsphU (isCompact_sphere _ _)
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 := Metric.tendstoUniformlyOn_iff.1 hu (ε / (4 * π)) (by positivity)
    have hsm : ∀ᶠ k in atTop, ‖t k‖ / r < ρ := by
      have h2 := (ht.norm).div_const r
      rw [norm_zero, zero_div] at h2
      exact h2.eventually_lt_const hρ0
    refine (h1.and hsm).mono fun k hk => ?_
    have hsph : sphere (0 : ℂ) ρ ⊆ neckAnnulus r (t k) := fun z hz => by
      rw [mem_sphere_zero_iff_norm] at hz
      exact ⟨hz ▸ hk.2, hz ▸ hρr⟩
    have hinv : ContinuousOn (fun z : ℂ => (z - 0)⁻¹) (sphere 0 ρ) := by
      refine (continuousOn_id.sub continuousOn_const).inv₀ fun z hz => ?_
      rw [mem_sphere_zero_iff_norm] at hz
      simpa using norm_pos_iff.1 (hz ▸ hρ0)
    have hc1 : CircleIntegrable (fun z => (z - 0)⁻¹ • a k z) 0 ρ :=
      (hinv.smul ((ha k).continuousOn.mono hsph)).circleIntegrable hρ0.le
    have hc2 : CircleIntegrable (fun z => (z - 0)⁻¹ • A z) 0 ρ :=
      (hinv.smul (hA.continuousOn.mono fun z hz => (hsphU hz).1)).circleIntegrable hρ0.le
    rw [dist_eq_norm, ← circleIntegral.integral_sub hc1 hc2]
    have e : 2 * π * ρ * (ε / (4 * π) / ρ) = ε / 2 := by
      field_simp
      ring
    refine lt_of_le_of_lt (circleIntegral.norm_integral_le_of_norm_le_const hρ0.le
      (C := ε / (4 * π) / ρ) fun z hz => ?_) (by rw [e]; linarith)
    have h2 := hk.1 z hz
    rw [dist_eq_norm, norm_sub_rev] at h2
    rw [← smul_sub, norm_smul, norm_inv, sub_zero, mem_sphere_zero_iff_norm.1 hz, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right h2.le hρ0.le
  have hval : (∮ z in C(0, ρ), (z - 0)⁻¹ • A z) = 0 := tendsto_nhds_unique hlimA hzero
  have hC : (∮ z in C(0, ρ), (z - 0)⁻¹ • A z) = (2 * π * Complex.I : ℂ) • A 0 :=
    (hA.mono (closedBall_subset_ball hρr)).circleIntegral_sub_inv_smul (mem_ball_self hρ0)
  rw [hC] at hval
  exact (smul_eq_zero.1 hval).resolve_left (by simp [Real.pi_ne_zero, Complex.I_ne_zero])

/-- Compactness of bounded holomorphic vector fields on the neck `x y = t_k`: the node parameter
of the limit vanishes, and a subsequence converges on the punctured discs to holomorphic functions
vanishing at the node. -/
theorem neck_compactness (r M : ℝ) (hr : 0 < r) (t τ : ℕ → ℂ) (τ₀ : ℂ)
    (ht : Tendsto t atTop (𝓝 0)) (hτ : Tendsto τ atTop (𝓝 τ₀))
    (_hsmall : ∀ k, ‖t k‖ < r ^ 2) (a b : ℕ → ℂ → ℂ)
    (ha : ∀ k, DifferentiableOn ℂ (a k) {x | ‖t k‖ / r < ‖x‖ ∧ ‖x‖ < r})
    (hb : ∀ k, DifferentiableOn ℂ (b k) {x | ‖t k‖ / r < ‖x‖ ∧ ‖x‖ < r})
    (haM : ∀ k x, ‖t k‖ / r < ‖x‖ → ‖x‖ < r → ‖a k x‖ ≤ M)
    (hbM : ∀ k x, ‖t k‖ / r < ‖x‖ → ‖x‖ < r → ‖b k x‖ ≤ M)
    (hrel : ∀ k, t k ≠ 0 → ∀ x, ‖t k‖ / r < ‖x‖ → ‖x‖ < r →
      a k x * (t k / x) + x * b k (t k / x) = τ k)
    (hnode : ∀ k, t k = 0 → τ k = 0 ∧ Tendsto (a k) (𝓝[≠] 0) (𝓝 0) ∧
      Tendsto (b k) (𝓝[≠] 0) (𝓝 0)) :
    τ₀ = 0 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ A B : ℂ → ℂ,
      DifferentiableOn ℂ A (ball 0 r) ∧ DifferentiableOn ℂ B (ball 0 r) ∧ A 0 = 0 ∧ B 0 = 0 ∧
      TendstoLocallyUniformlyOn (fun k => a (φ k)) A atTop (ball 0 r \ {0}) ∧
      TendstoLocallyUniformlyOn (fun k => b (φ k)) B atTop (ball 0 r \ {0}) := by
  have haM' : ∀ k, ∀ x ∈ neckAnnulus r (t k), ‖a k x‖ ≤ M := fun k x hx => haM k x hx.1 hx.2
  have hbM' : ∀ k, ∀ x ∈ neckAnnulus r (t k), ‖b k x‖ ≤ M := fun k x hx => hbM k x hx.1 hx.2
  have hrel' : ∀ k, t k ≠ 0 → ∀ x ∈ neckAnnulus r (t k),
      a k x * (t k / x) + x * b k (t k / x) = τ k := fun k h x hx => hrel k h x hx.1 hx.2
  have hflip : ∀ k, t k ≠ 0 → ∀ y ∈ neckAnnulus r (t k), t k / y ∈ neckAnnulus r (t k) := by
    intro k h0 y hy
    have htpos : 0 < ‖t k‖ := norm_pos_iff.2 h0
    have hy0 : 0 < ‖y‖ := lt_of_le_of_lt (by positivity) hy.1
    refine ⟨?_, ?_⟩
    · rw [norm_div]; exact div_lt_div_of_pos_left htpos hy0 hy.2
    · rw [norm_div, div_lt_iff₀ hy0, ← div_lt_iff₀' hr]; exact hy.1
  have hrelsymm : ∀ k, t k ≠ 0 → ∀ y ∈ neckAnnulus r (t k),
      b k y * (t k / y) + y * a k (t k / y) = τ k := by
    intro k h0 y hy
    have h := hrel' k h0 _ (hflip k h0 y hy)
    have e : t k / (t k / y) = y := by rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ h0]
    rw [e] at h
    rw [← h]
    ring
  have hτ0 : τ₀ = 0 := by
    have key : ∀ x : ℂ, 0 < ‖x‖ → ‖x‖ < r → ‖τ₀‖ ≤ max M 0 * ‖x‖ := by
      intro x hx0 hxr
      have h1 : Tendsto (fun k => max M 0 * (‖t k‖ / ‖x‖) + max M 0 * ‖x‖) atTop
          (𝓝 (max M 0 * ‖x‖)) := by
        have h := ht.norm
        rw [norm_zero] at h
        have h' := ((h.div_const ‖x‖).const_mul (max M 0)).add_const (max M 0 * ‖x‖)
        rwa [zero_div, mul_zero, zero_add] at h'
      refine le_of_tendsto_of_tendsto hτ.norm h1 ?_
      have hsm : ∀ᶠ k in atTop, ‖t k‖ / r < ‖x‖ := by
        have h2 := (ht.norm).div_const r
        rw [norm_zero, zero_div] at h2
        exact h2.eventually_lt_const hx0
      refine hsm.mono fun k hk => ?_
      by_cases h0 : t k = 0
      · show ‖τ k‖ ≤ _
        rw [(hnode k h0).1, norm_zero]
        positivity
      · have hxA : x ∈ neckAnnulus r (t k) := ⟨hk, hxr⟩
        show ‖τ k‖ ≤ _
        rw [← hrel' k h0 x hxA]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, norm_div]
          exact mul_le_mul_of_nonneg_right ((haM' k x hxA).trans (le_max_left _ _))
            (by positivity)
        · rw [norm_mul, mul_comm (max M 0)]
          exact mul_le_mul_of_nonneg_left
            ((hbM' _ _ (hflip k h0 x hxA)).trans (le_max_left _ _)) (norm_nonneg _)
    by_contra h
    have hn : 0 < ‖τ₀‖ := norm_pos_iff.2 h
    set L := max M 0 + 1 with hL
    have hLpos : 0 < L := by positivity
    set s := min (r / 2) (‖τ₀‖ / (2 * L)) with hs
    have hs0 : 0 < s := lt_min (by positivity) (by positivity)
    have hxs : ‖((s : ℝ) : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs0.le]
    have h1 := key s (by rw [hxs]; exact hs0)
      (by rw [hxs]; exact (min_le_left _ _).trans_lt (by linarith))
    rw [hxs] at h1
    have h2 : max M 0 * s ≤ L * (‖τ₀‖ / (2 * L)) :=
      mul_le_mul (by linarith) (min_le_right _ _) hs0.le hLpos.le
    rw [← div_div, mul_div_cancel₀ _ hLpos.ne'] at h2
    linarith
  obtain ⟨φ, hφ, A, hAd, hAlim⟩ := montel_annuli r M hr t ht a ha haM'
  obtain ⟨ψ, hψ, B, hBd, hBlim⟩ := montel_annuli r M hr (fun k => t (φ k))
    (ht.comp hφ.tendsto_atTop) (fun k => b (φ k)) (fun k => hb (φ k)) (fun k => hbM' (φ k))
  have hAlim' : TendstoLocallyUniformlyOn (fun k => a (φ (ψ k))) A atTop (ball 0 r \ {0}) := by
    intro u hu x hx
    obtain ⟨V, hV, h⟩ := hAlim u hu x hx
    exact ⟨V, hV, hψ.tendsto_atTop.eventually h⟩
  have htψ : Tendsto (fun k => t (φ (ψ k))) atTop (𝓝 0) :=
    ht.comp (hφ.comp hψ).tendsto_atTop
  have hA0 : A 0 = 0 := value_zero r M hr (fun k => t (φ (ψ k))) (fun k => τ (φ (ψ k))) htψ
    (fun k => a (φ (ψ k))) (fun k => b (φ (ψ k))) (fun k => ha _) (fun k => hbM' _)
    (fun k => hrel' _) (fun k h => (hnode _ h).2.1) A hAd hAlim'
  have hB0 : B 0 = 0 := value_zero r M hr (fun k => t (φ (ψ k))) (fun k => τ (φ (ψ k))) htψ
    (fun k => b (φ (ψ k))) (fun k => a (φ (ψ k))) (fun k => hb _) (fun k => haM' _)
    (fun k => hrelsymm _) (fun k h => (hnode _ h).2.2) B hBd hBlim
  exact ⟨hτ0, fun k => φ (ψ k), hφ.comp hψ, A, B, hAd, hBd, hA0, hB0, hAlim', hBlim⟩

end ImplicitAtlas.Full.DM.Impl.Deformation
