import ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.C1.Core

/-!
# `C¹` regularity at a puncture: localisation

Hölder continuity from the derivative estimate, the form `∂̄u = Q(u) ∂u` of the equation,
the cut-off `f = χu` and the choice of its radius.
-/

noncomputable section
set_option maxSynthPendingDepth 3

open MeasureTheory Metric Set Filter Complex
open scoped ContDiff Topology

namespace ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.C1.Local

open Core

variable {n : ℕ}

theorem radial {u : ℂ → Cn n} (hu0 : u 0 = 0) (huc : ContinuousOn u (ball 0 1))
    (hud : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, DifferentiableAt ℝ u z) {C β : ℝ} (hC : 0 ≤ C)
    (hβ : 0 < β) (hb : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, ‖fderiv ℝ u z‖ ≤ C * ‖z‖ ^ (β - 1)) :
    ∀ z ∈ ball (0 : ℂ) 1, ‖u z‖ ≤ C / β * ‖z‖ ^ β := by
  intro z hz
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [hu0, Real.zero_rpow hβ.ne']
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hz1 : ‖z‖ < 1 := by simpa using hz
  have hmem : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t • z ∈ ball (0 : ℂ) 1 := by
    intro t ht ht1
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht1) hz1
  have key : ∀ ε : ℝ, 0 < ε → ε < 1 → ‖u z - u (ε • z)‖ ≤ C / β * ‖z‖ ^ β := by
    intro ε hε hε1
    have hne : ∀ t : ℝ, ε ≤ t → t • z ≠ 0 := fun t ht =>
      smul_ne_zero (lt_of_lt_of_le hε ht).ne' hz0
    have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (f := fun t : ℝ => u (t • z) - u (ε • z)) (f' := fun t => fderiv ℝ u (t • z) z)
      (a := ε) (b := 1) (B := fun t => C / β * ‖z‖ ^ β * (t ^ β - ε ^ β))
      (B' := fun t => C / β * ‖z‖ ^ β * (β * t ^ (β - 1)))
      (by
        refine ContinuousOn.sub (huc.comp (continuousOn_id.smul continuousOn_const)
          (fun t ht => hmem t (hε.le.trans ht.1) ht.2)) continuousOn_const)
      (by
        intro t ht
        have hd := hud (t • z) ⟨hmem t (hε.le.trans ht.1) ht.2.le, hne t ht.1⟩
        have h1 : HasDerivAt (fun t : ℝ => t • z) ((1 : ℝ) • z) t :=
          (hasDerivAt_id t).smul_const z
        rw [one_smul] at h1
        exact ((hd.hasFDerivAt.comp_hasDerivAt t h1).sub_const _).hasDerivWithinAt)
      (by simp)
      (by
        refine continuousOn_const.mul (ContinuousOn.sub ?_ continuousOn_const)
        exact continuousOn_id.rpow_const fun t _ => Or.inr hβ.le)
      (by
        intro t ht
        have ht0 : t ≠ 0 := (lt_of_lt_of_le hε ht.1).ne'
        exact (((Real.hasDerivAt_rpow_const (Or.inl ht0)).sub_const _).const_mul _).hasDerivWithinAt)
      (by
        intro t ht
        have ht0 : 0 < t := lt_of_lt_of_le hε ht.1
        have h1 := hb (t • z) ⟨hmem t ht0.le ht.2.le, hne t ht.1⟩
        refine le_trans ((fderiv ℝ u (t • z)).le_opNorm z) ?_
        refine le_trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (le_of_eq ?_)
        rw [norm_smul, Real.norm_of_nonneg ht0.le, Real.mul_rpow ht0.le (norm_nonneg _)]
        have e : ‖z‖ ^ β = ‖z‖ ^ (β - 1) * ‖z‖ := by
          rw [← Real.rpow_add_one hzn.ne', sub_add_cancel]
        rw [e]
        field_simp
        ring)
      (right_mem_Icc.2 hε1.le)
    simp only [one_smul, Real.one_rpow] at h
    refine h.trans (mul_le_of_le_one_right ?_ ?_)
    · have : 0 ≤ ‖z‖ ^ β := Real.rpow_nonneg (norm_nonneg _) _
      positivity
    · exact sub_le_self _ (Real.rpow_nonneg hε.le _)
  have hlim : Tendsto (fun ε : ℝ => ‖u z - u (ε • z)‖) (𝓝[>] 0) (𝓝 ‖u z‖) := by
    have h1 : Tendsto (fun ε : ℝ => ε • z) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun ε : ℝ => ε • z) (𝓝 0) (𝓝 ((0 : ℝ) • z)) :=
        (continuous_id.smul continuous_const).tendsto 0
      rw [zero_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto u (𝓝 0) (𝓝 (u 0)) :=
      huc.continuousAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    have h3 := (tendsto_const_nhds (x := u z)).sub (h2.comp h1)
    rw [hu0, sub_zero] at h3
    exact h3.norm
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsWithin_Ioi' (show (0 : ℝ) < 1 by norm_num)] with ε hε
  exact key ε hε.1 hε.2

theorem holder_of {u : ℂ → Cn n} (hud : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, DifferentiableAt ℝ u z)
    {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hb : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, ‖fderiv ℝ u z‖ ≤ C * ‖z‖ ^ (β - 1))
    (hr : ∀ z ∈ ball (0 : ℂ) 1, ‖u z‖ ≤ C / β * ‖z‖ ^ β) :
    ∀ z z' : ℂ, ‖z‖ ≤ 1 / 2 → ‖z'‖ ≤ 1 / 2 → ‖u z - u z'‖ ≤ 4 * C / β * ‖z - z'‖ ^ β := by
  have main : ∀ z z' : ℂ, ‖z‖ ≤ 1 / 2 → ‖z'‖ ≤ 1 / 2 → ‖z'‖ ≤ ‖z‖ →
      ‖u z - u z'‖ ≤ 4 * C / β * ‖z - z'‖ ^ β := by
    intro z z' hz hz' hle
    rcases eq_or_ne z z' with rfl | hne
    · simp [Real.zero_rpow hβ.ne']
    have ht : 0 < ‖z - z'‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have htβ : 0 ≤ ‖z - z'‖ ^ β := Real.rpow_nonneg (norm_nonneg _) _
    have hCβ : 0 ≤ C / β := div_nonneg hC hβ.le
    have hb1 : ∀ w : ℂ, ‖w‖ ≤ 1 / 2 → w ∈ ball (0 : ℂ) 1 := fun w hw => by
      rw [mem_ball_zero_iff]; linarith
    rcases le_or_lt ‖z‖ (2 * ‖z - z'‖) with hfar | hnear
    · have h2 : (2 : ℝ) ^ β ≤ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le (one_le_two (α := ℝ)) hβ1
        rwa [Real.rpow_one] at this
      have hpow : ∀ w : ℂ, ‖w‖ ≤ 2 * ‖z - z'‖ → ‖w‖ ^ β ≤ 2 * ‖z - z'‖ ^ β := by
        intro w hw
        refine le_trans (Real.rpow_le_rpow (norm_nonneg _) hw hβ.le) ?_
        rw [Real.mul_rpow (by norm_num) (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right h2 htβ
      have a1 := (hr z (hb1 z hz)).trans (mul_le_mul_of_nonneg_left (hpow z hfar) hCβ)
      have a2 := (hr z' (hb1 z' hz')).trans
        (mul_le_mul_of_nonneg_left (hpow z' (hle.trans hfar)) hCβ)
      have e : 4 * C / β * ‖z - z'‖ ^ β
          = C / β * (2 * ‖z - z'‖ ^ β) + C / β * (2 * ‖z - z'‖ ^ β) := by ring
      rw [e]
      exact (norm_sub_le _ _).trans (add_le_add a1 a2)
    · have hseg : ∀ w ∈ segment ℝ z' z, ‖z - z'‖ ≤ ‖w‖ ∧ ‖w‖ ≤ 1 / 2 := by
        intro w hw
        constructor
        · have h1 : w ∈ closedBall z ‖z - z'‖ := by
            refine (convex_closedBall z ‖z - z'‖).segment_subset ?_ ?_ hw
            · rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
            · exact mem_closedBall_self (norm_nonneg _)
          rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at h1
          have h2 := norm_sub_norm_le z w
          linarith
        · have h1 : w ∈ closedBall (0 : ℂ) (1 / 2) :=
            (convex_closedBall (0 : ℂ) (1 / 2)).segment_subset (by simpa using hz')
              (by simpa using hz) hw
          simpa using h1
      have h := (convex_segment (𝕜 := ℝ) z' z).norm_image_sub_le_of_norm_fderiv_le
        (f := u) (C := C * ‖z - z'‖ ^ (β - 1))
        (fun w hw => hud w ⟨hb1 w (hseg w hw).2,
          norm_pos_iff.1 (lt_of_lt_of_le ht (hseg w hw).1)⟩)
        (fun w hw => by
          have h0 : w ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le ht (hseg w hw).1)
          refine (hb w ⟨hb1 w (hseg w hw).2, h0⟩).trans (mul_le_mul_of_nonneg_left ?_ hC)
          exact Real.rpow_le_rpow_of_nonpos ht (hseg w hw).1 (by linarith))
        (left_mem_segment ℝ z' z) (right_mem_segment ℝ z' z)
      refine h.trans ?_
      have e : C * ‖z - z'‖ ^ (β - 1) * ‖z - z'‖ = C * ‖z - z'‖ ^ β := by
        rw [mul_assoc, ← Real.rpow_add_one ht.ne', sub_add_cancel]
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ htβ
      rw [le_div_iff₀ hβ]
      nlinarith
  intro z z' hz hz'
  rcases le_total ‖z'‖ ‖z‖ with h | h
  · exact main z z' hz hz' h
  · rw [norm_sub_rev (u z), norm_sub_rev z]
    exact main z' z hz' hz h

theorem adm_of {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {k : ℂ → Cn n} (hk : ContDiff ℝ 1 k)
    (hs : ∀ z : ℂ, 1 < ‖z‖ → k z = 0) : ∃ D, Adm α k D := by
  have hc : HasCompactSupport k := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1) fun z hz => hs z ?_
    rwa [mem_closedBall_zero_iff, not_le] at hz
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hk.continuous
  obtain ⟨L, hL⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hk.continuous_fderiv le_rfl)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hlip : ∀ z z', ‖k z - k z'‖ ≤ L * ‖z - z'‖ := fun z z' =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => hk.differentiable le_rfl w) (fun w _ => hL w) (mem_univ z') (mem_univ z)
  refine ⟨max B (max L (2 * B)), fun z => (hB z).trans (le_max_left _ _), fun z z' => ?_, hs⟩
  have hM : max L (2 * B) ≤ max B (max L (2 * B)) := le_max_right _ _
  have hp : 0 ≤ ‖z - z'‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hM hp)
  rcases le_or_lt ‖z - z'‖ 1 with h | h
  · rcases eq_or_lt_of_le (norm_nonneg (z - z')) with h0 | h0
    · have : z = z' := sub_eq_zero.1 (norm_eq_zero.1 h0.symm)
      subst this
      simp [Real.zero_rpow hα.ne']
    have h1 : ‖z - z'‖ ≤ ‖z - z'‖ ^ α := by
      have := Real.rpow_le_rpow_of_exponent_ge h0 h hα1
      rwa [Real.rpow_one] at this
    exact (hlip z z').trans (mul_le_mul (le_max_left _ _) h1 (norm_nonneg _)
      (hL0.trans (le_max_left _ _)))
  · have h1 : (1 : ℝ) ≤ ‖z - z'‖ ^ α := Real.one_le_rpow h.le hα.le
    have h2 : ‖k z - k z'‖ ≤ 2 * B := by
      refine (norm_sub_le _ _).trans ?_
      have := hB z
      have := hB z'
      linarith
    refine h2.trans (le_trans ?_ (le_mul_of_one_le_right (le_max_of_le_left hL0) h1))
    exact le_max_right _ _

set_option maxHeartbeats 1000000 in
theorem main (ops : Ops n) (B : Cn n → Cn n →L[ℝ] Cn n) (W : Set (Cn n)) (hW : IsOpen W)
    (h0 : (0 : Cn n) ∈ W) (hB : ContDiffOn ℝ ∞ B W) (hB0 : ∀ w, B 0 w = I • w)
    (u : ℂ → Cn n) (hu0 : u 0 = 0) (huc : ContinuousOn u (ball 0 1))
    (hus : ContDiffOn ℝ ∞ u (ball 0 1 \ {0}))
    (hcr : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, pd I u z = B (u z) (pd 1 u z))
    (C β : ℝ) (hC : 0 ≤ C) (hβ : 0 < β) (hβ1 : β ≤ 1 / 2)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, ‖fderiv ℝ u z‖ ≤ C * ‖z‖ ^ (β - 1)) :
    ∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ 1 u (ball 0 r) := by
  have hpo : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hus1 : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, ContDiffAt ℝ 1 u z := fun z hz =>
    (hus.contDiffAt (hpo.mem_nhds hz)).of_le (by exact_mod_cast le_top)
  have hud : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, DifferentiableAt ℝ u z := fun z hz =>
    (hus1 z hz).differentiableAt le_rfl
  have hrad := radial hu0 huc hud hC hβ hbound
  have hhol := holder_of hud hC hβ (by linarith) hbound hrad
  -- the coefficient `Q`
  set J : Cn n →L[ℝ] Cn n := B 0 with hJdef
  set Q : Cn n → Cn n →L[ℝ] Cn n := fun y => Ring.inverse (J + B y) * (J - B y) with hQdef
  have hJJ : J * J = -1 := by
    refine ContinuousLinearMap.ext fun w => ?_
    show J (J w) = -w
    rw [hB0, hB0, smul_smul, I_mul_I, neg_one_smul]
  have hunit : IsUnit (J + B 0) := by
    rw [← hJdef]
    have hJJ' : ∀ w, J (J w) = -w := fun w => by
      rw [hB0, hB0, smul_smul, I_mul_I, neg_one_smul]
    set Ji : Cn n →L[ℝ] Cn n := (-(2⁻¹ : ℝ)) • J with hJi
    have hJiv : ∀ w, Ji w = (-(2⁻¹ : ℝ)) • J w := fun w => rfl
    have e1 : (J + J) * Ji = 1 := by
      refine ContinuousLinearMap.ext fun w => ?_
      show J (Ji w) + J (Ji w) = w
      rw [hJiv, _root_.map_smul, hJJ']
      module
    have e2 : Ji * (J + J) = 1 := by
      refine ContinuousLinearMap.ext fun w => ?_
      show Ji (J w + J w) = w
      rw [hJiv, map_add, hJJ']
      module
    exact ⟨⟨J + J, _, e1, e2⟩, rfl⟩
  have hBat : ContDiffAt ℝ 1 B 0 :=
    (hB.contDiffAt (hW.mem_nhds h0)).of_le (by exact_mod_cast le_top)
  have hsum : ContDiffAt ℝ 1 (fun y => J + B y) 0 := contDiffAt_const.add hBat
  have hQ : ContDiffAt ℝ 1 Q 0 := by
    have hinv : ContDiffAt ℝ 1 Ring.inverse (J + B 0) := by
      have h := contDiffAt_ring_inverse ℝ hunit.unit (n := 1)
      rwa [hunit.unit_spec] at h
    exact (ContDiffAt.comp (g := Ring.inverse) (f := fun y => J + B y) 0 hinv hsum).mul
      (contDiffAt_const.sub hBat)
  have hQ0 : Q 0 = 0 := by simp only [hQdef, ← hJdef, sub_self, mul_zero]
  obtain ⟨L, t, ht, hL⟩ := hQ.exists_lipschitzOnWith
  have hev : ∀ᶠ y in 𝓝 (0 : Cn n), y ∈ t ∧ ContDiffAt ℝ 1 Q y ∧ IsUnit (J + B y) := by
    have h3 : ∀ᶠ y in 𝓝 (0 : Cn n), IsUnit (J + B y) :=
      hsum.continuousAt.eventually (Units.isOpen.mem_nhds hunit)
    have h2 : ∀ᶠ y in 𝓝 (0 : Cn n), ContDiffAt ℝ 1 Q y := hQ.eventually (by simp)
    filter_upwards [ht, h2, h3] with y a b c
    exact ⟨a, b, c⟩
  obtain ⟨ρ1, hρ1, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hev
  have h0b : (0 : Cn n) ∈ closedBall (0 : Cn n) ρ1 := mem_closedBall_self hρ1.le
  have hQlip : ∀ y ∈ closedBall (0 : Cn n) ρ1, ∀ y' ∈ closedBall (0 : Cn n) ρ1,
      ‖Q y - Q y'‖ ≤ L * ‖y - y'‖ := fun y hy y' hy' =>
    hL.norm_sub_le (hball hy).1 (hball hy').1
  have hQn : ∀ y ∈ closedBall (0 : Cn n) ρ1, ‖Q y‖ ≤ L * ‖y‖ := by
    intro y hy
    have := hQlip y hy 0 h0b
    rwa [hQ0, sub_zero, sub_zero] at this
  have hL0 : (0 : ℝ) ≤ L := L.2
  -- constants and the radius
  set α : ℝ := β / 2 with hαdef
  have hα : 0 < α := by rw [hαdef]; linarith
  have hα1 : α < 1 := by rw [hαdef]; linarith
  obtain ⟨K, hK0, hK⟩ := ops.holder α hα hα1
  obtain ⟨L1, hL10, -, hL1⟩ := bump_lip bump'
  set H1 : ℝ := max L1 1 with hH1
  have hH10 : 0 ≤ H1 := le_trans zero_le_one (le_max_right _ _)
  set mf : ℝ → ℝ := fun r => L * (C / β) * (3 * r) ^ β with hmf
  set μf : ℝ → ℝ := fun r =>
    L * (4 * C / β) * (6 * r) ^ α + H1 * (L * (C / β) * 3 ^ β) * r ^ α with hμf
  have hchoose : ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 8 ∧ C / β * (3 * r) ^ β ≤ ρ1 ∧ mf r ≤ 1 / 2 ∧
      (mf r + μf r) * K ≤ 1 / 2 := by
    have hpow : ∀ (a p : ℝ), 0 < p → Tendsto (fun r : ℝ => (a * r) ^ p) (𝓝 0) (𝓝 0) := by
      intro a p hp
      have h : Tendsto (fun r : ℝ => a * r) (𝓝 0) (𝓝 (a * 0)) := tendsto_id.const_mul a
      rw [mul_zero] at h
      have h2 := h.rpow_const (p := p) (Or.inr hp.le)
      rwa [Real.zero_rpow hp.ne'] at h2
    have t1 := hpow 3 β hβ
    have t2 := hpow 6 α hα
    have t3 : Tendsto (fun r : ℝ => r ^ α) (𝓝 0) (𝓝 0) := by simpa using hpow 1 α hα
    have a1 : Tendsto (fun r : ℝ => C / β * (3 * r) ^ β) (𝓝 0) (𝓝 0) := by
      simpa using t1.const_mul (C / β)
    have a2 : Tendsto mf (𝓝 0) (𝓝 0) := by
      simpa [hmf] using t1.const_mul (L * (C / β) : ℝ)
    have a3 : Tendsto μf (𝓝 0) (𝓝 0) := by
      simpa [hμf] using (t2.const_mul (L * (4 * C / β) : ℝ)).add
        (t3.const_mul (H1 * (L * (C / β) * 3 ^ β)))
    have a4 : Tendsto (fun r => (mf r + μf r) * K) (𝓝 0) (𝓝 0) := by
      simpa using (a2.add a3).mul_const K
    have hev2 : ∀ᶠ r in 𝓝 (0 : ℝ), r ≤ 1 / 8 ∧ C / β * (3 * r) ^ β ≤ ρ1 ∧ mf r ≤ 1 / 2 ∧
        (mf r + μf r) * K ≤ 1 / 2 := by
      filter_upwards [eventually_le_nhds (show (0 : ℝ) < 1 / 8 by norm_num),
        a1.eventually_le_const hρ1, a2.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num),
        a4.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)] with r b1 b2 b3 b4
      exact ⟨b1, b2, b3, b4⟩
    have hev3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ (r ≤ 1 / 8 ∧ C / β * (3 * r) ^ β ≤ ρ1 ∧
        mf r ≤ 1 / 2 ∧ (mf r + μf r) * K ≤ 1 / 2) :=
      eventually_mem_nhdsWithin.and (hev2.filter_mono nhdsWithin_le_nhds)
    obtain ⟨r, h1, h2⟩ := hev3.exists
    exact ⟨r, h1, h2⟩
  obtain ⟨r, hr, hr8, hrρ, hm12, hqK⟩ := hchoose
  set χ : ℂ → ℝ := scaled bump r with hχ
  set χ2 : ℂ → ℝ := scaled bump' r with hχ2
  have hχ1 : ∀ z : ℂ, ‖z‖ ≤ r → χ z = 1 := fun z hz =>
    scaled_one bump hr (by show ‖z‖ ≤ 1 * r; rwa [one_mul])
  have hχ0 : ∀ z : ℂ, 2 * r ≤ ‖z‖ → χ z = 0 := fun z hz => scaled_zero bump hr hz
  have hχd : ∀ z : ℂ, ‖z‖ < r ∨ 2 * r ≤ ‖z‖ → cbar χ z = 0 ∧ cdel χ z = 0 := by
    intro z hz
    have : fderiv ℝ χ z = 0 := by
      refine scaled_fderiv_zero bump hr ?_
      rcases hz with hz | hz
      · exact Or.inl (by show ‖z‖ < 1 * r; rwa [one_mul])
      · exact Or.inr hz
    simp [cbar, cdel, pd, this]
  have hχ21 : ∀ z : ℂ, ‖z‖ ≤ 2 * r → χ2 z = 1 := fun z hz => scaled_one bump' hr hz
  have hχ20 : ∀ z : ℂ, 3 * r ≤ ‖z‖ → χ2 z = 0 := fun z hz => scaled_zero bump' hr hz
  have hsmall : ∀ z : ℂ, ‖z‖ < 3 * r → z ∈ ball (0 : ℂ) 1 ∧ ‖u z‖ ≤ C / β * (3 * r) ^ β ∧
      u z ∈ closedBall (0 : Cn n) ρ1 := by
    intro z hz
    have hz1 : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
    have h1 : ‖u z‖ ≤ C / β * (3 * r) ^ β :=
      (hrad z hz1).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hz.le hβ.le) (div_nonneg hC hβ.le))
    exact ⟨hz1, h1, by rw [mem_closedBall_zero_iff]; exact h1.trans hrρ⟩
  set f : ℂ → Cn n := fun z => χ z • u z with hf
  set M : ℂ → Cn n →L[ℝ] Cn n := fun z => χ2 z • Q (u z) with hM
  set k : ℂ → Cn n := fun z => cbar χ z • u z - M z (cdel χ z • u z) with hk
  have hmf0 : 0 ≤ mf r := by
    have : 0 ≤ (3 * r) ^ β := Real.rpow_nonneg (by linarith) _
    simp only [hmf]
    positivity
  have hμf0 : 0 ≤ μf r := by
    have h1 : 0 ≤ (6 * r) ^ α := Real.rpow_nonneg (by linarith) _
    have h2 : 0 ≤ r ^ α := Real.rpow_nonneg hr.le _
    have h3 : 0 ≤ (3 : ℝ) ^ β := Real.rpow_nonneg (by norm_num) _
    simp only [hμf]
    positivity
  have hQm : ∀ z : ℂ, ‖z‖ < 3 * r → ‖Q (u z)‖ ≤ mf r := by
    intro z hz
    obtain ⟨_, h1, h2⟩ := hsmall z hz
    refine (hQn _ h2).trans ?_
    simp only [hmf]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hL0
  have hMb : ∀ z, ‖M z‖ ≤ mf r := by
    intro z
    rcases lt_or_le ‖z‖ (3 * r) with hz | hz
    · simp only [hM]
      rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ χ2 z from scaled_nonneg bump' r z)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (scaled_le_one bump' r z)).trans (hQm z hz)
    · simp only [hM, hχ20 z hz, zero_smul, norm_zero]
      exact hmf0
  have hχ2h : ∀ z z' : ℂ, ‖χ2 z - χ2 z'‖ ≤ H1 * (‖z - z'‖ ^ α / r ^ α) := by
    intro z z'
    set s := ‖z - z'‖ / r with hs
    have hs0 : 0 ≤ s := div_nonneg (norm_nonneg _) hr.le
    have e : ‖z - z'‖ ^ α / r ^ α = s ^ α := by rw [hs, Real.div_rpow (norm_nonneg _) hr.le]
    rw [e]
    have h1 : ‖χ2 z - χ2 z'‖ ≤ L1 * s := by
      have h := hL1 (r⁻¹ • z) (r⁻¹ • z')
      rw [← smul_sub, norm_inv_smul hr] at h
      exact h
    have h2 : ‖χ2 z - χ2 z'‖ ≤ 1 := by
      have a1 : 0 ≤ χ2 z := scaled_nonneg bump' r z
      have a2 : χ2 z ≤ 1 := scaled_le_one bump' r z
      have a3 : 0 ≤ χ2 z' := scaled_nonneg bump' r z'
      have a4 : χ2 z' ≤ 1 := scaled_le_one bump' r z'
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    rcases le_or_lt s 1 with hs1 | hs1
    · rcases eq_or_lt_of_le hs0 with hz | hz
      · rw [← hz, mul_zero] at h1
        exact h1.trans (mul_nonneg hH10 (Real.rpow_nonneg hs0 _))
      have h3 : s ≤ s ^ α := by
        have := Real.rpow_le_rpow_of_exponent_ge hz hs1 hα1.le
        rwa [Real.rpow_one] at this
      exact h1.trans (mul_le_mul (le_max_left _ _) h3 hs0 hH10)
    · have h3 : (1 : ℝ) ≤ s ^ α := Real.one_le_rpow hs1.le hα.le
      refine h2.trans (le_trans ?_ (le_mul_of_one_le_right hH10 h3))
      exact le_max_right _ _
  have hrα : 0 < r ^ α := Real.rpow_pos_of_pos hr _
  have hsplit : r ^ β = r ^ α * r ^ α := by
    rw [← Real.rpow_add hr, hαdef, add_halves]
  have hcut : ∀ z z' : ℂ, ‖z'‖ < 3 * r →
      ‖(χ2 z - χ2 z') • Q (u z')‖ ≤ H1 * (L * (C / β) * 3 ^ β) * r ^ α * ‖z - z'‖ ^ α := by
    intro z z' hz'
    rw [norm_smul]
    refine le_trans (mul_le_mul (hχ2h z z') (hQm z' hz') (norm_nonneg _)
      (mul_nonneg hH10 (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hrα.le))) (le_of_eq ?_)
    simp only [hmf]
    rw [Real.mul_rpow (by norm_num) hr.le, hsplit]
    field_simp
    ring
  have hMh : ∀ z z', ‖M z - M z'‖ ≤ μf r * ‖z - z'‖ ^ α := by
    intro z z'
    have hp : 0 ≤ ‖z - z'‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
    have hfirst : 0 ≤ L * (4 * C / β) * (6 * r) ^ α * ‖z - z'‖ ^ α := by
      have : 0 ≤ (6 * r) ^ α := Real.rpow_nonneg (by linarith) _
      positivity
    have hsecond : 0 ≤ H1 * (L * (C / β) * 3 ^ β) * r ^ α * ‖z - z'‖ ^ α := by
      have : 0 ≤ (3 : ℝ) ^ β := Real.rpow_nonneg (by norm_num) _
      positivity
    have hsum2 : μf r * ‖z - z'‖ ^ α = L * (4 * C / β) * (6 * r) ^ α * ‖z - z'‖ ^ α
        + H1 * (L * (C / β) * 3 ^ β) * r ^ α * ‖z - z'‖ ^ α := by
      simp only [hμf]; ring
    have one : ∀ a b : ℂ, ‖a‖ < 3 * r → 3 * r ≤ ‖b‖ →
        ‖M a - M b‖ ≤ H1 * (L * (C / β) * 3 ^ β) * r ^ α * ‖a - b‖ ^ α := by
      intro a b ha hb'
      have e : M a - M b = (χ2 b - χ2 a) • (-(Q (u a))) := by
        simp only [hM, hχ20 b hb', zero_smul, sub_zero, zero_sub, smul_neg, neg_smul, neg_neg]
      rw [e, smul_neg, norm_neg, norm_sub_rev a b]
      exact hcut b a ha
    rw [hsum2]
    rcases lt_or_le ‖z‖ (3 * r) with hz | hz <;> rcases lt_or_le ‖z'‖ (3 * r) with hz' | hz'
    · have e : M z - M z' = χ2 z • (Q (u z) - Q (u z')) + (χ2 z - χ2 z') • Q (u z') := by
        simp only [hM]; module
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ (hcut z z' hz'))
      rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ χ2 z from scaled_nonneg bump' r z)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (scaled_le_one bump' r z)).trans ?_
      refine (hQlip _ (hsmall z hz).2.2 _ (hsmall z' hz').2.2).trans ?_
      have h1 := hhol z z' (by linarith) (by linarith)
      have h2 : ‖z - z'‖ ^ β ≤ (6 * r) ^ α * ‖z - z'‖ ^ α := by
        have h6 : ‖z - z'‖ ≤ 6 * r := (norm_sub_le _ _).trans (by linarith)
        have e2 : ‖z - z'‖ ^ β = ‖z - z'‖ ^ α * ‖z - z'‖ ^ α := by
          rw [← Real.rpow_add_of_nonneg (norm_nonneg _) hα.le hα.le, hαdef, add_halves]
        rw [e2]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) h6 hα.le) hp
      have h3 : 0 ≤ 4 * C / β := by positivity
      calc (L : ℝ) * ‖u z - u z'‖ ≤ L * (4 * C / β * ((6 * r) ^ α * ‖z - z'‖ ^ α)) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 h3)) hL0
        _ = L * (4 * C / β) * (6 * r) ^ α * ‖z - z'‖ ^ α := by ring
    · exact (one z z' hz hz').trans (le_add_of_nonneg_left hfirst)
    · rw [norm_sub_rev (M z), norm_sub_rev z]
      refine (one z' z hz' hz).trans ?_
      rw [norm_sub_rev z' z]
      exact le_add_of_nonneg_left (by rwa [norm_sub_rev] at hfirst ⊢)
    · simp only [hM, hχ20 z hz, hχ20 z' hz', zero_smul, sub_self, norm_zero]
      exact add_nonneg hfirst hsecond
  have hMs : ∀ z : ℂ, 1 < ‖z‖ → M z = 0 := fun z hz => by
    simp only [hM, hχ20 z (by linarith), zero_smul]
  have hχs : ContDiff ℝ ∞ χ := scaled_smooth bump r
  have hχ2s : ContDiff ℝ ∞ χ2 := scaled_smooth bump' r
  have hfz : ∀ z : ℂ, 2 * r < ‖z‖ → f =ᶠ[𝓝 z] fun _ => 0 := by
    intro z hz
    have : ∀ᶠ y in 𝓝 z, 2 * r < ‖y‖ := continuous_norm.continuousAt.eventually (lt_mem_nhds hz)
    refine this.mono fun y hy => ?_
    simp only [hf, hχ0 y hy.le, zero_smul]
  have hfd : ∀ z : ℂ, z ≠ 0 → ContDiffAt ℝ 1 f z := by
    intro z hz
    rcases lt_or_le ‖z‖ 1 with h1 | h1
    · exact (hχs.of_le (by exact_mod_cast le_top)).contDiffAt.smul
        (hus1 z ⟨by simpa using h1, hz⟩)
    · exact contDiffAt_const.congr_of_eventuallyEq (hfz z (by linarith))
  have hfc : Continuous f := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    rcases lt_or_le ‖z‖ 1 with h1 | h1
    · exact hχs.continuous.continuousAt.smul
        (huc.continuousAt (isOpen_ball.mem_nhds (by simpa using h1)))
    · exact continuousAt_const.congr (hfz z (by linarith)).symm
  -- the equation for `u`
  have hrel : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, u z ∈ closedBall (0 : Cn n) ρ1 →
      dbar u z = Q (u z) (del u z) := by
    intro z hz hu
    have hcrz := hcr z hz
    set X := B (u z) with hX
    set a := pd 1 u z with ha
    set b := pd I u z with hb
    have hXa : X a = b := hcrz.symm
    have h2 : (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    have hXs : ∀ v : Cn n, X ((2⁻¹ : ℂ) • v) = (2⁻¹ : ℂ) • X v := by
      intro v
      rw [h2, Complex.coe_smul, Complex.coe_smul, _root_.map_smul]
    have key : (J + X) (dbar u z) = (J - X) (del u z) := by
      have e1 : dbar u z = (2⁻¹ : ℂ) • (a + I • b) := rfl
      have e2 : del u z = (2⁻¹ : ℂ) • (a - I • b) := rfl
      rw [e1, e2, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, hB0, hB0,
        hXs, hXs, map_add, map_sub, hXa]
      simp only [smul_add, smul_sub, smul_smul]
      have hI : I * (2⁻¹ * I) = -(2⁻¹ : ℂ) := by
        rw [mul_left_comm, I_mul_I, mul_neg_one]
      rw [hI]
      have hI2 : (I * 2⁻¹ : ℂ) = 2⁻¹ * I := mul_comm _ _
      rw [hI2]
      module
    have hu' := (hball hu).2.2
    have h1 : Ring.inverse (J + X) * (J + X) = 1 := Ring.inverse_mul_cancel _ hu'
    have h3 := congrArg (fun T : Cn n →L[ℝ] Cn n => T (dbar u z)) h1
    change Ring.inverse (J + X) ((J + X) (dbar u z)) = dbar u z at h3
    rw [key] at h3
    exact h3.symm
  have heqf : ∀ z : ℂ, z ≠ 0 → dbar f z = M z (del f z) + k z := by
    intro z hz
    rcases lt_or_le ‖z‖ 1 with h1 | h1
    · have hzp : z ∈ ball (0 : ℂ) 1 \ {0} := ⟨by simpa using h1, hz⟩
      have hw := wirt_smul (g := u) (hχs.differentiable (by exact_mod_cast le_top) z) (hud z hzp)
      have hf1 : dbar f z = χ z • dbar u z + cbar χ z • u z := hw.1
      have hf2 : del f z = χ z • del u z + cdel χ z • u z := hw.2
      rcases lt_or_le ‖z‖ (2 * r) with h2 | h2
      · have hsm := hsmall z (by linarith)
        have hMz : M z = Q (u z) := by simp only [hM, hχ21 z h2.le, one_smul]
        simp only [hk]
        rw [hMz, hf1, hf2, hrel z hzp hsm.2.2, map_add, _root_.map_smul]
        abel
      · have hd := hχd z (Or.inr h2)
        simp only [hk]
        rw [hf1, hf2, hχ0 z h2, hd.1, hd.2]
        simp
    · have h2 : 2 * r < ‖z‖ := by linarith
      have hfd0 : fderiv ℝ f z = 0 := by rw [(hfz z h2).fderiv_eq]; simp
      have hd := hχd z (Or.inr h2.le)
      have a1 : dbar f z = 0 := by simp [dbar, pd, hfd0]
      have a2 : del f z = 0 := by simp [del, pd, hfd0]
      simp only [hk]
      rw [a1, a2, hd.1, hd.2]
      simp
  -- the inhomogeneity
  have hks : ContDiff ℝ 1 k := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    have hzero : ∀ s : Set ℂ, IsOpen s → z ∈ s → (∀ y ∈ s, ‖y‖ < r ∨ 2 * r ≤ ‖y‖) →
        ContDiffAt ℝ 1 k z := by
      intro s hs hzs h
      have h00 : ContDiffAt ℝ 1 (fun _ : ℂ => (0 : Cn n)) z := contDiffAt_const
      refine h00.congr_of_eventuallyEq ?_
      filter_upwards [hs.mem_nhds hzs] with y hy
      have hd := hχd y (h y hy)
      simp only [hk, hd.1, hd.2, zero_smul, map_zero, sub_zero]
    rcases lt_or_le ‖z‖ r with h1 | h1
    · exact hzero {y | ‖y‖ < r} (isOpen_lt continuous_norm continuous_const) h1
        fun y hy => Or.inl hy
    rcases lt_or_le (2 * r) ‖z‖ with h2 | h2
    · exact hzero {y | 2 * r < ‖y‖} (isOpen_lt continuous_const continuous_norm) h2
        fun y hy => Or.inr (le_of_lt hy)
    have hzp : z ∈ ball (0 : ℂ) 1 \ {0} :=
      ⟨by rw [mem_ball_zero_iff]; linarith, norm_pos_iff.1 (lt_of_lt_of_le hr h1)⟩
    have hsm := hsmall z (by linarith)
    have hfdχ : ContDiff ℝ 1 (fderiv ℝ χ) := by
      have h2 : (1 : WithTop ℕ∞) + 1 ≤ ∞ := by
        rw [one_add_one_eq_two]
        exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
      exact hχs.fderiv_right h2
    have hpd : ∀ e : ℂ, ContDiff ℝ 1 (fun y => ((pd e χ y : ℝ) : ℂ)) := fun e =>
      ofRealCLM.contDiff.comp (hfdχ.clm_apply contDiff_const)
    have hcb : ContDiff ℝ 1 (cbar χ) :=
      ((hpd 1).add (contDiff_const.mul (hpd I))).div_const _
    have hcd : ContDiff ℝ 1 (cdel χ) :=
      ((hpd 1).sub (contDiff_const.mul (hpd I))).div_const _
    have hu1 := hus1 z hzp
    have hQu : ContDiffAt ℝ 1 (fun y => Q (u y)) z :=
      ContDiffAt.comp (g := Q) (f := u) z (hball hsm.2.2).2.1 hu1
    have hMc : ContDiffAt ℝ 1 M z :=
      (hχ2s.of_le (by exact_mod_cast le_top)).contDiffAt.smul hQu
    have t1 : ContDiffAt ℝ 1 (fun y => cbar χ y • u y) z :=
      ((ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] Cn n →L[ℝ] Cn n).contDiff.contDiffAt.comp z
        (hcb.contDiffAt (x := z))).clm_apply hu1
    have t2 : ContDiffAt ℝ 1 (fun y => cdel χ y • u y) z :=
      ((ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] Cn n →L[ℝ] Cn n).contDiff.contDiffAt.comp z
        (hcd.contDiffAt (x := z))).clm_apply hu1
    exact t1.sub (hMc.clm_apply t2)
  have hks0 : ∀ z : ℂ, 1 < ‖z‖ → k z = 0 := by
    intro z hz
    have hd := hχd z (Or.inr (by linarith))
    simp only [hk, hd.1, hd.2, zero_smul, map_zero, sub_zero]
  obtain ⟨D, hkA⟩ := adm_of hα hα1.le hks hks0
  obtain ⟨w, D', hw, hfix⟩ := fixed ops hα hα1 M k hK0 hK hmf0 hμf0 hMb hMh hMs hqK hkA
  obtain ⟨hTc, hT1, hTI⟩ := ops.deriv α hα hα1 w D' hw
  have hTd : ∀ z, dbar (ops.T w) z = w z ∧ del (ops.T w) z = ops.S w z := by
    intro z
    constructor
    · rw [dbar, hT1, hTI, smul_smul, I_mul_I, neg_one_smul]
      module
    · rw [del, hT1, hTI, smul_smul, I_mul_I, neg_one_smul]
      module
  set d : ℂ → Cn n := fun z => f z - ops.T w z with hd
  have hdc : Continuous d := hfc.sub hTc.continuous
  have hdd : ContDiffOn ℝ 1 d {(0 : ℂ)}ᶜ := fun z hz =>
    ((hfd z hz).sub hTc.contDiffAt).contDiffWithinAt
  have heqd : ∀ z : ℂ, z ≠ 0 → dbar d z = M z (del d z) := by
    intro z hz
    have hs := wirt_sub (g := f) (h := ops.T w) ((hfd z hz).differentiableAt le_rfl)
      (hTc.differentiable le_rfl z)
    have a1 : dbar d z = dbar f z - dbar (ops.T w) z := hs.1
    have a2 : del d z = del f z - del (ops.T w) z := hs.2
    rw [a1, a2, heqf z hz, (hTd z).1, (hTd z).2, map_sub]
    conv_lhs => rw [hfix z]
    abel
  obtain ⟨Lt, hLt⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hTc.continuous_fderiv le_rfl).continuousOn
  have hLt0 : 0 ≤ Lt := (norm_nonneg _).trans (hLt 0 (mem_closedBall_self zero_le_one))
  have hf0 : f 0 = 0 := by simp only [hf, hu0, smul_zero]
  have hdh : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖d z - d 0‖ ≤ (C / β + Lt) * ‖z‖ ^ β := by
    intro z hz
    have e : d z - d 0 = f z - (ops.T w z - ops.T w 0) := by
      simp only [hd, hf0]; abel
    have a1 : ‖f z‖ ≤ C / β * ‖z‖ ^ β := by
      rcases lt_or_le ‖z‖ 1 with h1 | h1
      · simp only [hf]
        rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ χ z from scaled_nonneg bump r z)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (scaled_le_one bump r z)).trans
          (hrad z (by simpa using h1))
      · simp only [hf, hχ0 z (by linarith), zero_smul, norm_zero]
        have : 0 ≤ ‖z‖ ^ β := Real.rpow_nonneg (norm_nonneg _) _
        positivity
    have a2 : ‖ops.T w z - ops.T w 0‖ ≤ Lt * ‖z‖ ^ β := by
      have h := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_fderiv_le
        (f := ops.T w) (C := Lt) (fun y _ => hTc.differentiable le_rfl y) (fun y hy => hLt y hy)
        (mem_closedBall_self zero_le_one) (mem_closedBall_zero_iff.2 hz)
      rw [sub_zero] at h
      refine h.trans (mul_le_mul_of_nonneg_left ?_ hLt0)
      rcases eq_or_lt_of_le (norm_nonneg z) with h0 | h0
      · rw [← h0, Real.zero_rpow hβ.ne']
      have := Real.rpow_le_rpow_of_exponent_ge h0 hz (show β ≤ 1 by linarith)
      rwa [Real.rpow_one] at this
    rw [e, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add a1 a2)
  obtain ⟨Kd, hKd⟩ := ops.decay α hα hα1 w D' hw
  have hdec : ∀ z : ℂ, 2 ≤ ‖z‖ → ‖d z‖ ≤ Kd / ‖z‖ := by
    intro z hz
    have : f z = 0 := by simp only [hf, hχ0 z (by linarith), zero_smul]
    simp only [hd, this, zero_sub, norm_neg]
    exact (hKd z hz).1
  have hzero := vanish ops hdc hdd M (fun z => (hMb z).trans hm12) heqd hβ hdh hdec
  refine ⟨r, hr, hTc.contDiffOn.congr fun z hz => ?_⟩
  have h1 : ‖z‖ ≤ r := (mem_ball_zero_iff.1 hz).le
  have h2 := sub_eq_zero.1 (hzero z)
  simpa only [hf, hχ1 z h1, one_smul] using h2

/-! ### Reduction to the model -/

theorem exists_complex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (J : E →L[ℝ] E) (hJ : ∀ y, J (J y) = -y) :
    ∃ (n : ℕ) (Φ : E ≃L[ℝ] Cn n), ∀ y, Φ (J y) = I • Φ y := by
  have hJ2 : (J : E →ₗ[ℝ] E) * (J : E →ₗ[ℝ] E) = -1 := LinearMap.ext fun y => hJ y
  set φ : ℂ →ₐ[ℝ] Module.End ℝ E := Complex.lift ⟨(J : E →ₗ[ℝ] E), hJ2⟩ with hφ
  letI : Module ℂ E := Module.compHom E (φ : ℂ →+* Module.End ℝ E)
  have hsm : ∀ (c : ℂ) (y : E), c • y = φ c y := fun _ _ => rfl
  haveI : IsScalarTower ℝ ℂ E := ⟨fun r c y => by rw [hsm, hsm, _root_.map_smul]; rfl⟩
  haveI : Module.Finite ℂ E := Module.Finite.of_restrictScalars_finite ℝ ℂ E
  set e : E ≃ₗ[ℂ] Cn (Module.finrank ℂ E) :=
    (Module.finBasis ℂ E).equivFun.trans (WithLp.linearEquiv 2 ℂ _).symm with he
  refine ⟨_, (e.restrictScalars ℝ).toContinuousLinearEquiv, fun y => ?_⟩
  show e (J y) = I • e y
  have h1 : J y = (I : ℂ) • y := by
    rw [hsm]
    have : φ I = (J : E →ₗ[ℝ] E) := Complex.liftAux_apply_I _ hJ2
    rw [this]
    rfl
  rw [h1, _root_.map_smul]

theorem of_ops (h : ∀ n, Nonempty (Ops n)) : ImplicitAtlas.Full.GW.PunctureRegularityC1 := by
  intro E _ _ _ A V hV hA hA2 v hvc hmaps hvs hcr hbd
  obtain ⟨C, β, hβ, hb⟩ := hbd
  set p := v 0 with hp
  have hpV : p ∈ V := hmaps (mem_ball_self one_pos)
  obtain ⟨n, Φ, hΦ⟩ := exists_complex (A p) (hA2 p hpV)
  obtain ⟨ops⟩ := h n
  set Φc : E →L[ℝ] Cn n := (Φ : E →L[ℝ] Cn n) with hΦc
  set Ψc : Cn n →L[ℝ] E := (Φ.symm : Cn n →L[ℝ] E) with hΨc
  set B : Cn n → Cn n →L[ℝ] Cn n := fun y => Φc.comp ((A (p + Φ.symm y)).comp Ψc) with hB
  set W : Set (Cn n) := (fun y => p + Φ.symm y) ⁻¹' V with hW
  have hWo : IsOpen W := hV.preimage (continuous_const.add Φ.symm.continuous)
  have h0W : (0 : Cn n) ∈ W := by
    show p + Φ.symm 0 ∈ V
    rwa [map_zero, add_zero]
  have hBs : ContDiffOn ℝ ∞ B W := by
    have h1 : ContDiffOn ℝ ∞ (fun y => A (p + Φ.symm y)) W :=
      hA.comp (contDiff_const.add Ψc.contDiff).contDiffOn (fun y hy => hy)
    exact contDiffOn_const.clm_comp (h1.clm_comp contDiffOn_const)
  have hB0 : ∀ w, B 0 w = I • w := by
    intro w
    show Φ (A (p + Φ.symm 0) (Φ.symm w)) = I • w
    rw [map_zero, add_zero, hΦ, Φ.apply_symm_apply]
  set u : ℂ → Cn n := fun z => Φ (v z - p) with hu
  have hu0 : u 0 = 0 := by simp only [hu, ← hp, sub_self, map_zero]
  have huc : ContinuousOn u (ball 0 1) :=
    Φ.continuous.comp_continuousOn (hvc.sub continuousOn_const)
  have hus : ContDiffOn ℝ ∞ u (ball 0 1 \ {0}) :=
    Φc.contDiff.comp_contDiffOn (hvs.sub contDiffOn_const)
  have hpo : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hfd : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, fderiv ℝ u z = Φc.comp (fderiv ℝ v z) := by
    intro z hz
    have hv : DifferentiableAt ℝ v z :=
      (hvs.contDiffAt (hpo.mem_nhds hz)).differentiableAt (by exact_mod_cast le_top)
    exact (Φc.hasFDerivAt.comp z (hv.hasFDerivAt.sub_const p)).fderiv
  have hucr : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, pd I u z = B (u z) (pd 1 u z) := by
    intro z hz
    have e1 : p + Φ.symm (u z) = v z := by
      simp only [hu, Φ.symm_apply_apply, add_sub_cancel]
    have e2 : ∀ e, pd e u z = Φ (fderiv ℝ v z e) := fun e => by
      unfold pd; rw [hfd z hz]; rfl
    show pd I u z = Φ (A (p + Φ.symm (u z)) (Φ.symm (pd 1 u z)))
    rw [e1, e2, e2, Φ.symm_apply_apply, hcr z hz]
  set β' := min β (1 / 2) with hβ'
  set C' := ‖Φc‖ * max C 0 with hC'
  have hC'0 : 0 ≤ C' := mul_nonneg (norm_nonneg _) (le_max_right _ _)
  have hub : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, ‖fderiv ℝ u z‖ ≤ C' * ‖z‖ ^ (β' - 1) := by
    intro z hz
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz.2
    have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.1 hz.1).le
    have h1 : ‖z‖ ^ (β - 1) ≤ ‖z‖ ^ (β' - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hz0 hz1 (sub_le_sub_right (min_le_left _ _) 1)
    have h2 : ‖fderiv ℝ v z‖ ≤ max C 0 * ‖z‖ ^ (β' - 1) :=
      (hb z hz).trans (mul_le_mul (le_max_left _ _) h1 (Real.rpow_nonneg hz0.le _)
        (le_max_right _ _))
    rw [hfd z hz, hC', mul_assoc]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  obtain ⟨r, hr, hur⟩ := main ops B W hWo h0W hBs hB0 u hu0 huc hus hucr C' β' hC'0
    (lt_min hβ (by norm_num)) (min_le_right _ _) hub
  refine ⟨r, hr, ?_⟩
  have e : v = fun z => p + Ψc (u z) := by
    funext z
    show v z = p + Φ.symm (Φ (v z - p))
    rw [Φ.symm_apply_apply, add_sub_cancel]
  rw [e]
  exact contDiffOn_const.add (Ψc.contDiff.comp_contDiffOn hur)

end ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.C1.Local
