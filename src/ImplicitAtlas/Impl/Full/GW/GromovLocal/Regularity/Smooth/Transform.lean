import ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth.Iterate

/-!
# The Beurling transform preserves the classes `C^{m,1/2}`
-/

noncomputable section
open Set Metric Complex Filter Topology Asymptotics
open scoped ContDiff

namespace ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem holBd_weaken {f : ℂ → G} {C : ℝ} (h : HolBd (1/2) f C) : HolBd (1/4) f (2 * C) := by
  have hC := h.nonneg
  refine ⟨by positivity, fun z => (h.bound z).trans (by linarith), fun z w => ?_⟩
  have hp : 0 ≤ ‖z - w‖ ^ (1/4 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  rcases le_total ‖z - w‖ 1 with h1 | h1
  · have : ‖z - w‖ ^ (1/2 : ℝ) ≤ ‖z - w‖ ^ (1/4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge_of_imp (norm_nonneg _) h1 (by norm_num)
        (fun _ h2 => absurd h2 (by norm_num))
    exact (h.holder z w).trans (mul_le_mul (by linarith) this
      (Real.rpow_nonneg (norm_nonneg _) _) (by positivity))
  · have : 1 ≤ ‖z - w‖ ^ (1/4 : ℝ) := Real.one_le_rpow h1 (by norm_num)
    calc ‖f z - f w‖ ≤ ‖f z‖ + ‖f w‖ := norm_sub_le _ _
      _ ≤ 2 * C * 1 := by linarith [h.bound z, h.bound w]
      _ ≤ 2 * C * ‖z - w‖ ^ (1/4 : ℝ) := mul_le_mul_of_nonneg_left this (by positivity)

theorem norm_fderiv_sub_le {f : ℂ → G} {C : ℝ} (h1 : HolBd (1/2) (pd 1 f) C)
    (h2 : HolBd (1/2) (pd I f) C) (x y : ℂ) :
    ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ 2 * C * ‖x - y‖ ^ (1/2 : ℝ) := by
  have e : fderiv ℝ f x - fderiv ℝ f y =
      assemble (pd 1 f x - pd 1 f y) (pd I f x - pd I f y) := by
    refine ContinuousLinearMap.ext fun h => ?_
    rw [fderiv_eq_assemble f x, fderiv_eq_assemble f y, ContinuousLinearMap.sub_apply,
      assemble_apply, assemble_apply, assemble_apply, smul_sub, smul_sub]
    abel
  rw [e]
  refine (norm_assemble_le _ _).trans ?_
  have a1 := h1.holder x y
  have a2 := h2.holder x y
  linarith

/-- The second order difference of a `C^{1,1/2}` function is small in `C^{1/4}`. -/
theorem holBd_remainder {f : ℂ → G} {C : ℝ} (hf : Differentiable ℝ f)
    (h1 : HolBd (1/2) (pd 1 f) C) (h2 : HolBd (1/2) (pd I f) C) (h : ℂ) (hh : ‖h‖ ≤ 1) :
    HolBd (1/4) (fun x => f (x + h) - f x - fderiv ℝ f x h) (4 * C * ‖h‖ ^ (5/4 : ℝ)) := by
  have hC := h1.nonneg
  have hn := norm_nonneg h
  have hD : ∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ 2 * C * ‖x - y‖ ^ (1/2 : ℝ) :=
    norm_fderiv_sub_le h1 h2
  have hsup : ∀ x, ‖f (x + h) - f x - fderiv ℝ f x h‖ ≤ 2 * C * ‖h‖ ^ (3/2 : ℝ) := by
    intro x
    have := (convex_closedBall x ‖h‖).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := f)
      (φ := fderiv ℝ f x) (C := 2 * C * ‖h‖ ^ (1/2 : ℝ)) (x := x) (y := x + h)
      (fun z _ => hf z) (fun z hz => ?_) (mem_closedBall_self hn) (by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left])
    · rw [add_sub_cancel_left] at this
      refine this.trans_eq ?_
      rw [mul_assoc, show (3/2 : ℝ) = 1/2 + 1 by norm_num,
        Real.rpow_add' hn (by norm_num), Real.rpow_one]
    · refine (hD z x).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [mem_closedBall, dist_eq_norm] at hz
      exact Real.rpow_le_rpow (norm_nonneg _) hz (by norm_num)
  have hdif : ∀ x y, ‖(f (x + h) - f x - fderiv ℝ f x h) - (f (y + h) - f y - fderiv ℝ f y h)‖ ≤
      4 * C * ‖x - y‖ ^ (1/2 : ℝ) * ‖h‖ := by
    intro x y
    set g : ℂ → G := fun t => f (x + t) - f (y + t) with hg
    have hgd : ∀ t, HasFDerivAt g (fderiv ℝ f (x + t) - fderiv ℝ f (y + t)) t := by
      intro t
      have a1 : HasFDerivAt (fun t => f (x + t)) (fderiv ℝ f (x + t)) t := by
        have := (hf (x + t)).hasFDerivAt.comp t ((hasFDerivAt_id t).const_add x)
        rwa [ContinuousLinearMap.comp_id] at this
      have a2 : HasFDerivAt (fun t => f (y + t)) (fderiv ℝ f (y + t)) t := by
        have := (hf (y + t)).hasFDerivAt.comp t ((hasFDerivAt_id t).const_add y)
        rwa [ContinuousLinearMap.comp_id] at this
      exact a1.sub a2
    have hb : ‖g h - g 0‖ ≤ 2 * C * ‖x - y‖ ^ (1/2 : ℝ) * ‖h - 0‖ := by
      refine (convex_univ (𝕜 := ℝ) (E := ℂ)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun t _ => (hgd t).differentiableAt) (fun t _ => ?_) (mem_univ 0) (mem_univ h)
      rw [(hgd t).fderiv]
      refine (hD _ _).trans_eq ?_
      rw [add_sub_add_right_eq_sub]
    have hc : ‖(fderiv ℝ f x - fderiv ℝ f y) h‖ ≤ 2 * C * ‖x - y‖ ^ (1/2 : ℝ) * ‖h‖ :=
      (fderiv ℝ f x - fderiv ℝ f y).le_of_opNorm_le (hD x y) h
    have e : (f (x + h) - f x - fderiv ℝ f x h) - (f (y + h) - f y - fderiv ℝ f y h) =
        (g h - g 0) - (fderiv ℝ f x - fderiv ℝ f y) h := by
      simp only [hg, add_zero, ContinuousLinearMap.sub_apply]
      abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [sub_zero] at hb
    linarith
  have h54 : ‖h‖ ^ (3/2 : ℝ) ≤ ‖h‖ ^ (5/4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge_of_imp hn hh (by norm_num)
      (fun _ h2 => absurd h2 (by norm_num))
  refine ⟨by positivity, fun x => (hsup x).trans ?_, fun x y => ?_⟩
  · have : 0 ≤ C * ‖h‖ ^ (5/4 : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h54 hC]
  · set d := ‖x - y‖ with hd
    have hd0 : 0 ≤ d := norm_nonneg _
    have b1 : ‖(f (x + h) - f x - fderiv ℝ f x h) - (f (y + h) - f y - fderiv ℝ f y h)‖ ≤
        4 * C * ‖h‖ ^ (3/2 : ℝ) := by
      refine (norm_sub_le _ _).trans ?_
      linarith [hsup x, hsup y]
    have b2 := hdif x y
    rw [← hd] at b2
    have key : ‖(f (x + h) - f x - fderiv ℝ f x h) - (f (y + h) - f y - fderiv ℝ f y h)‖ ^ 2 ≤
        (4 * C * ‖h‖ ^ (5/4 : ℝ) * d ^ (1/4 : ℝ)) ^ 2 := by
      rw [sq, sq]
      refine (mul_le_mul b1 b2 (norm_nonneg _) (by positivity)).trans_eq ?_
      have e1 : ‖h‖ ^ (3/2 : ℝ) * ‖h‖ = ‖h‖ ^ (5/4 : ℝ) * ‖h‖ ^ (5/4 : ℝ) := by
        rw [← Real.rpow_add' hn (by norm_num), show (5/4 : ℝ) + 5/4 = 3/2 + 1 by norm_num,
          Real.rpow_add' hn (by norm_num), Real.rpow_one]
      have e2 : d ^ (1/2 : ℝ) = d ^ (1/4 : ℝ) * d ^ (1/4 : ℝ) := by
        rw [← Real.rpow_add' hd0 (by norm_num)]; norm_num
      rw [e2]
      linear_combination (16 * C ^ 2 * (d ^ (1/4 : ℝ) * d ^ (1/4 : ℝ))) * e1
    exact abs_le_of_sq_le_sq' key (by positivity) |>.2

variable {n : ℕ}

theorem adm_of {w : ℂ → Cn n} {β C R : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hR : 1 ≤ R)
    (h : HolBd β w C) (hs : ∀ z, R < ‖z‖ → w z = 0) : Adm β w C R := ⟨hβ, hβ1, hR, h, hs⟩

theorem pd_eq_zero_of_supp {w : ℂ → G} {R : ℝ} (hs : ∀ z, R < ‖z‖ → w z = 0) (e : ℂ) :
    ∀ z, R < ‖z‖ → pd e w z = 0 := by
  intro z hz
  have ho : IsOpen {y : ℂ | R < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have : w =ᶠ[𝓝 z] fun _ => 0 := Filter.mem_of_superset (ho.mem_nhds hz) fun y hy => hs y hy
  simp [pd, this.fderiv_eq]

theorem S_add (ops : CauchyOps n) {w₁ w₂ : ℂ → Cn n} {β C₁ C₂ R : ℝ} (h1 : Adm β w₁ C₁ R)
    (h2 : Adm β w₂ C₂ R) (z : ℂ) :
    ops.S (fun x => w₁ x + w₂ x) z = ops.S w₁ z + ops.S w₂ z := by
  have hn : Adm β (fun x => (-1 : ℝ) • w₂ x) C₂ R := by
    refine adm_of h2.pos h2.lt_one h2.one_le ?_ fun z hz => by rw [h2.supp z hz, smul_zero]
    refine ⟨h2.hol.nonneg, fun z => by simpa using h2.hol.bound z, fun z w => ?_⟩
    rw [← smul_sub, norm_smul]
    simpa using h2.hol.holder z w
  have := ops.S_sub h1 hn z
  rw [ops.S_smul h2] at this
  simpa only [neg_smul, one_smul, sub_neg_eq_add] using this

/-- `S` is bounded on the classes `C^{m,1/2}` with supports in the disc of radius `3`. -/
theorem exists_S_HC (ops : CauchyOps n) (m : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ (w : ℂ → Cn n) (C : ℝ), HC (1/2) m w C → (∀ z, 3 < ‖z‖ → w z = 0) →
      HC (1/2) m (ops.S w) (K * C) := by
  obtain ⟨K0, hK0, h0⟩ := ops.S_bound (1/2) 3 (by norm_num) (by norm_num) (by norm_num)
  have base : ∀ (w : ℂ → Cn n) (C : ℝ), HolBd (1/2) w C → (∀ z, 3 < ‖z‖ → w z = 0) →
      HolBd (1/2) (ops.S w) (K0 * C) := fun w C h hs =>
    h0 w C (adm_of (by norm_num) (by norm_num) (by norm_num) h hs)
  induction m with
  | zero => exact ⟨K0, hK0, base⟩
  | succ m ih =>
    obtain ⟨K, hK, hi⟩ := ih
    obtain ⟨K4, hK4, h4⟩ := ops.S_bound (1/4) 4 (by norm_num) (by norm_num) (by norm_num)
    refine ⟨max K0 K, le_trans hK0 (le_max_left _ _), fun w C hw hs => ?_⟩
    have hC := hw.1.nonneg
    have hwd := hw.2.1
    have hp1 := hw.2.2.1.holBd
    have hp2 := hw.2.2.2.holBd
    have hs1 := pd_eq_zero_of_supp hs 1
    have hs2 := pd_eq_zero_of_supp hs I
    have a4 : ∀ (g : ℂ → Cn n), HolBd (1/2) g C → (∀ z, 3 < ‖z‖ → g z = 0) →
        Adm (1/4) g (2 * C) 4 := fun g hg hgs =>
      adm_of (by norm_num) (by norm_num) (by norm_num) (holBd_weaken hg)
        fun z hz => hgs z (by linarith)
    have hder : ∀ z, HasFDerivAt (ops.S w)
        (assemble (ops.S (pd 1 w) z) (ops.S (pd I w) z)) z := by
      intro z
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      have hbound : ∀ h : ℂ, ‖h‖ ≤ 1 →
          ‖ops.S w (z + h) - ops.S w z - assemble (ops.S (pd 1 w) z) (ops.S (pd I w) z) h‖ ≤
            K4 * (4 * C * ‖h‖ ^ (5/4 : ℝ)) := by
        intro h hh
        set Δ : ℂ → Cn n := fun x => w (x + h) - w x - fderiv ℝ w x h with hΔ
        have hshift : Adm (1/4) (fun x => w (x + h)) (2 * C) 4 := by
          have h14 := holBd_weaken hw.1
          refine adm_of (by norm_num) (by norm_num) (by norm_num) ?_ fun x hx => hs _ ?_
          · refine ⟨h14.nonneg, fun x => h14.bound _, fun x y => ?_⟩
            have := h14.holder (x + h) (y + h)
            rwa [add_sub_add_right_eq_sub] at this
          · have := norm_sub_norm_le x (-h)
            rw [norm_neg, sub_neg_eq_add] at this
            linarith
        have hw4 := a4 w hw.1 hs
        have h14 := a4 (pd 1 w) hp1 hs1
        have h24 := a4 (pd I w) hp2 hs2
        have hsm : ∀ (c : ℝ) (g : ℂ → Cn n) (D : ℝ), Adm (1/4) g D 4 →
            Adm (1/4) (fun x => c • g x) (|c| * D) 4 := by
          intro c g D hg
          refine adm_of hg.pos hg.lt_one hg.one_le ?_ fun x hx => by rw [hg.supp x hx, smul_zero]
          refine ⟨mul_nonneg (abs_nonneg _) hg.hol.nonneg, fun x => ?_, fun x y => ?_⟩
          · rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hg.hol.bound x) (abs_nonneg _)
          · rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
            exact mul_le_mul_of_nonneg_left (hg.hol.holder x y) (abs_nonneg _)
        have s1 := hsm h.re _ _ h14
        have s2 := hsm h.im _ _ h24
        have hsum : Adm (1/4) (fun x => h.re • pd 1 w x + h.im • pd I w x)
            (|h.re| * (2 * C) + |h.im| * (2 * C)) 4 :=
          adm_of s1.pos s1.lt_one s1.one_le (s1.hol.add s2.hol) fun x hx => by
            rw [s1.supp x hx, s2.supp x hx, add_zero]
        have hdiff : Adm (1/4) (fun x => w (x + h) - w x) (2 * C + 2 * C) 4 := by
          have hneg := hsm (-1) _ _ hw4
          have := hshift.hol.add hneg.hol
          have e : (fun x => w (x + h) + (-1 : ℝ) • w x) = fun x => w (x + h) - w x := by
            funext x
            rw [neg_smul, one_smul, ← sub_eq_add_neg]
          rw [e] at this
          refine adm_of s1.pos s1.lt_one s1.one_le (this.mono (by norm_num)) fun x hx => ?_
          rw [hshift.supp x hx, hw4.supp x hx, sub_zero]
        have eΔ : Δ = fun x => (w (x + h) - w x) - (h.re • pd 1 w x + h.im • pd I w x) := by
          funext x
          simp only [hΔ]
          rw [fderiv_eq_assemble w x, assemble_apply]
        have hSΔ : ops.S Δ z =
            ops.S w (z + h) - ops.S w z - assemble (ops.S (pd 1 w) z) (ops.S (pd I w) z) h := by
          rw [eΔ, ops.S_sub hdiff hsum, ops.S_sub hshift hw4, S_add ops s1 s2,
            ops.S_shift hw4, ops.S_smul h14, ops.S_smul h24, assemble_apply]
        have hΔh : HolBd (1/4) Δ (4 * C * ‖h‖ ^ (5/4 : ℝ)) :=
          holBd_remainder hwd hp1 hp2 h hh
        have hΔa : Adm (1/4) Δ (4 * C * ‖h‖ ^ (5/4 : ℝ)) 4 := by
          refine adm_of (by norm_num) (by norm_num) (by norm_num) hΔh fun x hx => ?_
          rw [eΔ]
          show (w (x + h) - w x) - (h.re • pd 1 w x + h.im • pd I w x) = 0
          rw [hshift.supp x hx, hw4.supp x hx, h14.supp x hx, h24.supp x hx, smul_zero,
            smul_zero, add_zero, sub_zero, sub_zero]
        rw [← hSΔ]
        exact (h4 Δ _ hΔa).bound z
      have hlim : Tendsto (fun h : ℂ => K4 * (4 * C) * ‖h‖ ^ (1/4 : ℝ)) (𝓝 0) (𝓝 0) := by
        have h1 : Tendsto (fun h : ℂ => ‖h‖) (𝓝 0) (𝓝 0) := tendsto_norm_zero
        have h2 := (h1.rpow_const (p := (1/4 : ℝ)) (Or.inr (by norm_num))).const_mul (K4 * (4 * C))
        rwa [Real.zero_rpow (by norm_num), mul_zero] at h2
      refine isLittleO_iff.2 fun ε hε => ?_
      filter_upwards [closedBall_mem_nhds (0:ℂ) one_pos, hlim.eventually_lt_const hε] with h hh hh2
      rw [mem_closedBall, dist_zero_right] at hh
      refine (hbound h hh).trans ?_
      have e : ‖h‖ ^ (5/4 : ℝ) = ‖h‖ ^ (1/4 : ℝ) * ‖h‖ := by
        rw [show (5/4 : ℝ) = 1/4 + 1 by norm_num, Real.rpow_add' (norm_nonneg _) (by norm_num),
          Real.rpow_one]
      have := mul_le_mul_of_nonneg_right hh2.le (norm_nonneg h)
      rw [e]
      refine le_trans (le_of_eq ?_) this
      ring
    have hpd1 : pd 1 (ops.S w) = ops.S (pd 1 w) := by
      funext z
      simp only [pd]
      rw [(hder z).fderiv, assemble_apply]
      simp [pd]
    have hpd2 : pd I (ops.S w) = ops.S (pd I w) := by
      funext z
      show fderiv ℝ (ops.S w) z I = _
      rw [(hder z).fderiv, assemble_apply]
      simp
    refine ⟨(base w C hw.1 hs).mono (mul_le_mul_of_nonneg_right (le_max_left _ _) hC),
      fun z => (hder z).differentiableAt, ?_, ?_⟩
    · rw [hpd1]
      exact (hi _ C hw.2.2.1 hs1).mono (mul_le_mul_of_nonneg_right (le_max_right _ _) hC)
    · rw [hpd2]
      exact (hi _ C hw.2.2.2 hs2).mono (mul_le_mul_of_nonneg_right (le_max_right _ _) hC)

end ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth
end
