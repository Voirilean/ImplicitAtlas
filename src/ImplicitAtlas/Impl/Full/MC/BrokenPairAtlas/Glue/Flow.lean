import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Local.Proof

/-!
# Analytic lemmas for the assembly of the gluing chart

* a global flow for a globally Lipschitz vector field vanishing at the origin;
* an orbit meets a disk of the unstable cone only once near a given point.
-/

noncomputable section

open Set Filter Metric
open scoped Topology NNReal

namespace ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem lipschitz_of {V : E → E} {K : ℝ} (hK : 0 ≤ K) (hVK : ∀ x y, ‖V x - V y‖ ≤ K * ‖x - y‖) :
    LipschitzWith K.toNNReal V :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal K hK]
    exact hVK x y

/-- Two solutions on `[0, T]` separate at most exponentially. -/
theorem sol_dist {V : E → E} {K : ℝ} (hK : 0 ≤ K) (hVK : ∀ x y, ‖V x - V y‖ ≤ K * ‖x - y‖)
    {x y : ℝ → E} {T : ℝ} (hx : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt x (V (x t)) (Icc 0 T) t)
    (hy : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt y (V (y t)) (Icc 0 T) t) :
    ∀ t ∈ Icc (0 : ℝ) T, ‖x t - y t‖ ≤ ‖x 0 - y 0‖ * Real.exp (K * t) := by
  have hL := lipschitz_of hK hVK
  have hd : ∀ w : ℝ → E, (∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt w (V (w t)) (Icc 0 T) t) →
      ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt w (V (w t)) (Ici t) t := by
    intro w hw t ht
    refine (hw t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin ?_
    exact mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds ht.2))
      fun r hr => ⟨ht.1.trans hr.1, le_of_lt hr.2⟩
  intro t ht
  have h := dist_le_of_trajectories_ODE (v := fun _ => V) (fun _ => hL)
    (fun s hs => (hx s hs).continuousWithinAt) (hd x hx)
    (fun s hs => (hy s hs).continuousWithinAt) (hd y hy) (le_of_eq (dist_eq_norm _ _)) t ht
  rwa [dist_eq_norm, sub_zero, Real.coe_toNNReal K hK] at h

variable [CompleteSpace E]

theorem exists_forward (V : E → E) (K : ℝ) (hK : 0 ≤ K)
    (hVK : ∀ x y, ‖V x - V y‖ ≤ K * ‖x - y‖) (hV0 : V 0 = 0) (v : E) :
    ∃ w : ℝ → E, w 0 = v ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w (V (w t)) (Ici 0) t := by
  set c : ℝ := 2 * K + 1 with hcdef
  have hc : 0 < c := by positivity
  let τ : ℝ → ℝ := fun t => max t 0
  have hτ : Continuous τ := continuous_id.max continuous_const
  have hτ0 : ∀ t, 0 ≤ τ t := fun t => le_max_right _ _
  have hVc : Continuous V := (lipschitz_of hK hVK).continuous
  let f : BoundedContinuousFunction ℝ E → ℝ → E := fun u s => V (Real.exp (c * s) • u s)
  have hfc : ∀ u, Continuous (f u) := fun u =>
    hVc.comp ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul u.continuous)
  let F : BoundedContinuousFunction ℝ E → ℝ → E := fun u t =>
    Real.exp (-(c * τ t)) • (v + ∫ s in (0 : ℝ)..τ t, f u s)
  have hFc : ∀ u, Continuous (F u) := by
    intro u
    refine (Real.continuous_exp.comp (continuous_const.mul hτ).neg).smul
      (continuous_const.add ?_)
    exact (intervalIntegral.continuous_primitive
      (fun a b => (hfc u).intervalIntegrable a b) 0).comp hτ
  have hexpint : ∀ x : ℝ, ∫ s in (0 : ℝ)..x, Real.exp (c * s) = (Real.exp (c * x) - 1) / c := by
    intro x
    have hd : ∀ s ∈ uIcc (0 : ℝ) x, HasDerivAt (fun s => Real.exp (c * s) / c)
        (Real.exp (c * s)) s := by
      intro s _
      have h1 := (((hasDerivAt_id s).const_mul c).exp).div_const c
      simp only [id_eq, mul_one] at h1
      rwa [mul_div_assoc, div_self hc.ne', mul_one] at h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _),
      mul_zero, Real.exp_zero, sub_div]
  have hint : ∀ (h : ℝ → E) (hh : Continuous h) (B x : ℝ), 0 ≤ B → 0 ≤ x →
      (∀ s, ‖h s‖ ≤ B * Real.exp (c * s)) →
      Real.exp (-(c * x)) * ‖∫ s in (0 : ℝ)..x, h s‖ ≤ B / c := by
    intro h hh B x hB hx hb
    have h1 : ‖∫ s in (0 : ℝ)..x, h s‖ ≤ B * ((Real.exp (c * x) - 1) / c) := by
      refine (intervalIntegral.norm_integral_le_integral_norm hx).trans ?_
      rw [← hexpint, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hx (hh.norm.intervalIntegrable _ _)
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable _ _) fun s _ => hb s
    refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_
    have h2 : Real.exp (-(c * x)) * Real.exp (c * x) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h3 : Real.exp (-(c * x)) * (B * ((Real.exp (c * x) - 1) / c)) =
        B / c * (1 - Real.exp (-(c * x))) := by
      calc _ = B / c * (Real.exp (-(c * x)) * Real.exp (c * x) - Real.exp (-(c * x))) := by ring
        _ = _ := by rw [h2]
    rw [h3]
    refine mul_le_of_le_one_right (div_nonneg hB hc.le) ?_
    linarith [Real.exp_pos (-(c * x))]
  have hfb : ∀ u : BoundedContinuousFunction ℝ E, ∀ s, ‖f u s‖ ≤ K * ‖u‖ * Real.exp (c * s) := by
    intro u s
    have h1 := hVK (Real.exp (c * s) • u s) 0
    rw [hV0, sub_zero, sub_zero, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    refine h1.trans ?_
    rw [mul_comm (Real.exp (c * s)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm s) hK)
      (Real.exp_pos _).le
  have hFb : ∀ u t, ‖F u t‖ ≤ ‖v‖ + K * ‖u‖ / c := by
    intro u t
    change ‖Real.exp (-(c * τ t)) • (v + ∫ s in (0 : ℝ)..τ t, f u s)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le).trans ?_
    rw [mul_add]
    refine add_le_add ?_ (hint _ (hfc u) _ _ (by positivity) (hτ0 t) (hfb u))
    refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
    have := mul_nonneg hc.le (hτ0 t)
    linarith
  let T : BoundedContinuousFunction ℝ E → BoundedContinuousFunction ℝ E := fun u =>
    BoundedContinuousFunction.ofNormedAddCommGroup (F u) (hFc u) _ (hFb u)
  have hTc : ContractingWith (1 / 2 : ℝ≥0) T := by
    refine ⟨by exact_mod_cast (show (1 / 2 : ℝ) < 1 by norm_num),
      LipschitzWith.of_dist_le_mul fun u u' => ?_⟩
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro t
    change dist (F u t) (F u' t) ≤ _
    have hsub : F u t - F u' t =
        Real.exp (-(c * τ t)) • ∫ s in (0 : ℝ)..τ t, (f u s - f u' s) := by
      change Real.exp (-(c * τ t)) • (v + ∫ s in (0 : ℝ)..τ t, f u s) -
        Real.exp (-(c * τ t)) • (v + ∫ s in (0 : ℝ)..τ t, f u' s) = _
      rw [← smul_sub, add_sub_add_left_eq_sub,
        intervalIntegral.integral_sub ((hfc u).intervalIntegrable _ _)
          ((hfc u').intervalIntegrable _ _)]
    have hd : ∀ s, ‖f u s - f u' s‖ ≤ K * dist u u' * Real.exp (c * s) := by
      intro s
      have h1 := hVK (Real.exp (c * s) • u s) (Real.exp (c * s) • u' s)
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
      refine h1.trans ?_
      rw [mul_comm (Real.exp (c * s)), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hK) (Real.exp_pos _).le
      rw [← dist_eq_norm]
      exact BoundedContinuousFunction.dist_coe_le_dist s
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (hint (fun s => f u s - f u' s) ((hfc u).sub (hfc u')) _ _
      (mul_nonneg hK dist_nonneg) (hτ0 t) hd).trans ?_
    have h1 : K / c ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hc two_pos, hcdef]
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (dist_nonneg (x := u) (y := u'))
    rw [div_mul_eq_mul_div] at h2
    refine h2.trans (le_of_eq ?_)
    norm_num
  set u := ContractingWith.fixedPoint T hTc with hu
  have hfix : ∀ t, u t = F u t := by
    intro t
    have h := ContractingWith.fixedPoint_isFixedPt hTc
    exact (DFunLike.congr_fun h t).symm
  let w : ℝ → E := fun t => Real.exp (c * t) • u t
  have hwc : Continuous w :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul u.continuous
  have hg : Continuous fun s => V (w s) := hVc.comp hwc
  have hW : ∀ t, 0 ≤ t → w t = v + ∫ s in (0 : ℝ)..t, V (w s) := by
    intro t ht
    have hτt : τ t = t := max_eq_left ht
    have h1 : (∫ s in (0 : ℝ)..t, f u s) = ∫ s in (0 : ℝ)..t, V (w s) := rfl
    change Real.exp (c * t) • u t = _
    rw [hfix t]
    change Real.exp (c * t) • (Real.exp (-(c * τ t)) • (v + ∫ s in (0 : ℝ)..τ t, f u s)) = _
    rw [hτt, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul, h1]
  refine ⟨w, ?_, fun t ht => ?_⟩
  · rw [hW 0 le_rfl, intervalIntegral.integral_same, add_zero]
  · have h1 : HasDerivAt (fun t => v + ∫ s in (0 : ℝ)..t, V (w s)) (V (w t)) t :=
      (hg.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add v
    exact h1.hasDerivWithinAt.congr (fun s hs => hW s hs) (hW t ht)

/-- A globally Lipschitz vector field vanishing at the origin has a global flow. -/
theorem exists_flow (V : E → E) (K : ℝ) (hK : 0 ≤ K) (hVK : ∀ x y, ‖V x - V y‖ ≤ K * ‖x - y‖)
    (hV0 : V 0 = 0) :
    ∃ Φ : ℝ → E → E, (∀ z, Φ 0 z = z) ∧ (∀ z t, HasDerivAt (fun s => Φ s z) (V (Φ t z)) t) ∧
      ∀ s t z, Φ (s + t) z = Φ s (Φ t z) := by
  have h1 := fun z => exists_forward V K hK hVK hV0 z
  have h2 := fun z => exists_forward (fun x => -V x) K hK
    (fun x y => by rw [neg_sub_neg, norm_sub_rev]; exact hVK x y)
    (by show -V 0 = 0; rw [hV0, neg_zero]) z
  choose a ha0 ha using h1
  choose b hb0 hb using h2
  let Φ : ℝ → E → E := fun t z => if 0 ≤ t then a z t else b z (-t)
  have h0 : ∀ z, Φ 0 z = z := fun z => (if_pos le_rfl).trans (ha0 z)
  have hd : ∀ z t, HasDerivAt (fun s => Φ s z) (V (Φ t z)) t := by
    intro z t
    have hR : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => Φ s z) (V (Φ t z)) (Ici 0) t := by
      intro t ht
      have e : ∀ s ∈ Ici (0 : ℝ), Φ s z = a z s := fun s hs => if_pos hs
      rw [e t ht]
      exact (ha z t ht).congr e (e t ht)
    have hL : ∀ t, t ≤ 0 → HasDerivWithinAt (fun s => Φ s z) (V (Φ t z)) (Iic 0) t := by
      intro t ht
      have e : ∀ s ∈ Iic (0 : ℝ), Φ s z = b z (-s) := by
        intro s hs
        by_cases h : 0 ≤ s
        · have hs0 : s = 0 := le_antisymm hs h
          rw [hs0, h0, neg_zero, hb0]
        · exact if_neg h
      have ht' : (0 : ℝ) ≤ -t := neg_nonneg.2 ht
      have hmaps : MapsTo (fun s : ℝ => -s) (Iic 0) (Ici 0) := fun s hs => by
        have : s ≤ 0 := hs
        exact neg_nonneg.2 this
      have hc := (hb z (-t) ht').scomp t ((hasDerivAt_neg t).hasDerivWithinAt (s := Iic 0)) hmaps
      rw [e t ht]
      refine (hc.congr_deriv ?_).congr e (e t ht)
      rw [neg_one_smul, neg_neg]
    rcases lt_trichotomy t 0 with h | h | h
    · exact (hL t h.le).hasDerivAt (Iic_mem_nhds h)
    · subst h
      have := (hL 0 le_rfl).union (hR 0 le_rfl)
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
    · exact (hR t h.le).hasDerivAt (Ici_mem_nhds h)
  refine ⟨Φ, h0, hd, fun s t z => ?_⟩
  have key : ∀ (W : E → E), (∀ x y, ‖W x - W y‖ ≤ K * ‖x - y‖) → ∀ (x y : ℝ → E),
      (∀ r, HasDerivAt x (W (x r)) r) → (∀ r, HasDerivAt y (W (y r)) r) → x 0 = y 0 →
      ∀ r, 0 ≤ r → x r = y r := by
    intro W hW x y hx hy h00 r hr
    have h := sol_dist (V := W) hK hW (x := x) (y := y) (T := r)
      (fun u _ => (hx u).hasDerivWithinAt) (fun u _ => (hy u).hasDerivWithinAt) r
      (right_mem_Icc.2 hr)
    rw [h00, sub_self, norm_zero, zero_mul] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h)
  have hx : ∀ r, HasDerivAt (fun r => Φ (r + t) z) (V (Φ (r + t) z)) r := fun r =>
    (hd z (r + t)).comp_add_const r t
  have hy : ∀ r, HasDerivAt (fun r => Φ r (Φ t z)) (V (Φ r (Φ t z))) r := fun r => hd (Φ t z) r
  have h00 : Φ (0 + t) z = Φ 0 (Φ t z) := by rw [zero_add, h0]
  rcases le_total 0 s with hs | hs
  · exact key V hVK _ _ hx hy h00 s hs
  · have hn : ∀ (u : ℝ → E), (∀ r, HasDerivAt u (V (u r)) r) →
        ∀ r, HasDerivAt (fun r => u (-r)) (-V (u (-r))) r := fun u hu r => by
      have h := (hu (-r)).scomp r (hasDerivAt_neg r)
      rwa [neg_one_smul] at h
    have h := key (fun x => -V x) (fun x y => by
        show ‖-V x - -V y‖ ≤ K * ‖x - y‖
        rw [neg_sub_neg, norm_sub_rev]; exact hVK x y)
      _ _ (hn _ hx) (hn _ hy) (by simp only [neg_zero]; exact h00) (-s) (neg_nonneg.2 hs)
    simpa only [neg_neg] using h

section Cross

variable {E1 E2 : Type} [NormedAddCommGroup E1] [InnerProductSpace ℝ E1]
  [NormedAddCommGroup E2] [InnerProductSpace ℝ E2]

/-- A solution which starts on the disk `x₂ = G₁ x₁` near a non-stationary point meets the disk
only once in a short time window, provided it exists for a long time. -/
theorem cross_once (S : Local.Sys E1 E2) {μ K d : ℝ} (h : S.Hyp μ) (hK : 0 < K)
    (hVK : ∀ x y, ‖S.V x - S.V y‖ ≤ K * ‖x - y‖) (hd : 0 < d) (α0 : E1 × E2)
    (hα : S.V α0 ≠ 0) :
    ∃ κ0 ε0 T1 : ℝ, 0 < κ0 ∧ 0 < ε0 ∧ ∀ (x : ℝ → E1 × E2) (T s : ℝ), T1 ≤ T → 0 ≤ s → s ≤ κ0 →
      S.Sol x (Icc 0 T) → (∀ t ∈ Icc (0 : ℝ) T, ‖x t‖ ≤ d) → (x 0).2 = S.G1 (x 0).1 →
      (x s).2 = S.G1 (x s).1 → ‖x 0 - α0‖ ≤ ε0 → s = 0 := by
  set c := ‖S.V α0‖ with hcdef
  have hc : 0 < c := norm_pos_iff.2 hα
  have hμ := h.pos
  set κ0 : ℝ := c / (4 * K ^ 2 * d) with hκ
  have hκ0 : 0 < κ0 := by positivity
  have hlim : Tendsto (fun T : ℝ => 2 * K * d * Real.exp (-(μ / 2) * (T - κ0))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => -(μ / 2) * (T - κ0)) atTop atBot := by
      refine Tendsto.const_mul_atTop_of_neg (by linarith) ?_
      exact (tendsto_atTop_add_const_right atTop (-κ0) tendsto_id).congr fun T => by
        rw [id_eq, sub_eq_add_neg]
    have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul (2 * K * d)
    rwa [mul_zero] at h2
  obtain ⟨T2, hT2⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (half_pos hc)))
  refine ⟨κ0, c / (4 * K), max T2 κ0, hκ0, by positivity, ?_⟩
  intro x T s hT hs hsκ hx hb h0 hsg hnear
  rcases hs.eq_or_lt with hs0 | hs'
  · exact hs0.symm
  exfalso
  have hsT : s ≤ T := hsκ.trans ((le_max_right _ _).trans hT)
  have hT0 : 0 ≤ T := hs.trans hsT
  have hV0 : S.V 0 = 0 := h.V_zero
  have hv : ∀ t ∈ Icc (0 : ℝ) T, ‖S.V (x t)‖ ≤ K * d := by
    intro t ht
    have h1 := hVK (x t) 0
    rw [hV0, sub_zero, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hb t ht) hK.le)
  have hmv : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) T → b ∈ Icc (0 : ℝ) T → ‖x b - x a‖ ≤ K * d * ‖b - a‖ :=
    fun a b ha hb' => (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => hx t ht) hv ha hb'
  have hlow : s * c / 2 ≤ ‖x s - x 0‖ := by
    have hder : ∀ t ∈ Icc (0 : ℝ) s, HasDerivWithinAt (fun t => x t - t • S.V α0)
        (S.V (x t) - S.V α0) (Icc 0 s) t := by
      intro t ht
      have := ((hx t ⟨ht.1, ht.2.trans hsT⟩).mono (Icc_subset_Icc_right hsT)).sub
        ((hasDerivWithinAt_id t (Icc 0 s)).smul_const (S.V α0))
      rwa [one_smul] at this
    have hbd : ∀ t ∈ Icc (0 : ℝ) s, ‖S.V (x t) - S.V α0‖ ≤ c / 2 := by
      intro t ht
      have h1 : ‖x t - x 0‖ ≤ K * d * s := by
        refine (hmv 0 t (left_mem_Icc.2 hT0) ⟨ht.1, ht.2.trans hsT⟩).trans ?_
        rw [sub_zero, Real.norm_of_nonneg ht.1]
        exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
      have h2 : K * d * s ≤ c / (4 * K) := by
        have : K * d * s ≤ K * d * κ0 := mul_le_mul_of_nonneg_left hsκ (by positivity)
        refine this.trans_eq ?_
        rw [hκ]
        field_simp
        ring
      have h3 : ‖x t - α0‖ ≤ c / (2 * K) := by
        have h4 := norm_sub_le_norm_sub_add_norm_sub (x t) (x 0) α0
        have e : c / (2 * K) = c / (4 * K) + c / (4 * K) := by
          field_simp
          ring
        linarith
      refine (hVK _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left h3 hK.le).trans_eq ?_
      field_simp
      ring
    have h4 := (convex_Icc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd
      (left_mem_Icc.2 hs) (right_mem_Icc.2 hs)
    simp only [zero_smul, sub_zero, Real.norm_of_nonneg hs] at h4
    have h5 : ‖s • S.V α0‖ = s * c := by rw [norm_smul, Real.norm_of_nonneg hs]
    have h6 : ‖s • S.V α0‖ ≤ ‖x s - x 0‖ + ‖x s - s • S.V α0 - x 0‖ := by
      have e : s • S.V α0 = (x s - x 0) - (x s - s • S.V α0 - x 0) := by abel
      conv_lhs => rw [e]
      exact norm_sub_le _ _
    linarith
  have hy : S.Sol (fun t => x (t + s)) (Icc 0 (T - s)) := by
    intro t ht
    have hmaps : MapsTo (fun t : ℝ => t + s) (Icc 0 (T - s)) (Icc 0 T) :=
      fun r hr => ⟨add_nonneg hr.1 hs, by show r + s ≤ T; linarith [hr.2]⟩
    have := (hx (t + s) (hmaps ht)).scomp t
      (((hasDerivAt_id t).add_const s).hasDerivWithinAt (s := Icc 0 (T - s))) hmaps
    rwa [one_smul] at this
  have hT' : 0 ≤ T - s := sub_nonneg.2 hsT
  have hx' : S.Sol x (Icc 0 (T - s)) := hx.mono (Icc_subset_Icc_right (sub_le_self _ hs))
  have hw := Local.Sys.weighted h hT' hx' hy h0 (by
    show (x (0 + s)).2 = S.G1 (x (0 + s)).1
    rw [zero_add]
    exact hsg) 0 (left_mem_Icc.2 hT')
  simp only [zero_add, sub_add_cancel, sub_zero] at hw
  have h7 : ‖(x (T - s) - x T).1‖ ≤ K * d * s := by
    refine (norm_fst_le _).trans ?_
    refine (hmv T (T - s) ⟨hT0, le_rfl⟩ ⟨hT', sub_le_self _ hs⟩).trans_eq ?_
    rw [sub_sub_cancel_left, norm_neg, Real.norm_of_nonneg hs]
  have h8 : Real.exp (-(μ / 2) * (T - s)) ≤ Real.exp (-(μ / 2) * (T - κ0)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left (by linarith) (by linarith))
  have h9 := hT2 T ((le_max_left _ _).trans hT)
  have h10 : s * c / 2 ≤ 2 * (K * d * s) * Real.exp (-(μ / 2) * (T - κ0)) := by
    rw [norm_sub_rev] at hw
    exact hlow.trans (hw.trans (mul_le_mul (mul_le_mul_of_nonneg_left h7 zero_le_two) h8
      (Real.exp_pos _).le (by positivity)))
  have h11 := mul_lt_mul_of_pos_left h9 hs'
  linarith

/-- Orbit segments of the linearly hyperbolic system are controlled by their two ends. -/
theorem orbit_bound (S : Local.Sys E1 E2) {μ K d t1 : ℝ} (h : S.Hyp μ) (h1 : S.G1 = 0)
    (h2 : S.G2 = 0) (hK : 0 ≤ K) (hVK : ∀ x y, ‖S.V x - S.V y‖ ≤ K * ‖x - y‖)
    {x y : ℝ → E1 × E2} (hx : S.Sol x (Icc 0 t1)) (hy : S.Sol y (Icc 0 t1))
    (h0 : ‖x 0 - y 0‖ * Real.exp (K * (2 / μ)) ≤ d) (hx1 : ‖(x t1).1‖ ≤ d)
    (hyb : ∀ s ∈ Icc (0 : ℝ) t1, ‖y s‖ ≤ d) : ∀ s ∈ Icc (0 : ℝ) t1, ‖x s‖ ≤ 7 * d := by
  intro s hs
  have hμ := h.pos
  have ht1 : 0 ≤ t1 := hs.1.trans hs.2
  have hτ : 0 ≤ 2 / μ := div_nonneg zero_le_two hμ.le
  have h00 : ‖x 0 - y 0‖ ≤ d := by
    refine le_trans ?_ h0
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (mul_nonneg hK hτ))
  have hd : 0 ≤ d := (norm_nonneg _).trans h00
  have hxy : ‖x s - y s‖ ≤ 6 * d := by
    by_cases hT : 2 / μ ≤ t1
    · have h3 := Local.Sys.two_point h hT hx hy s hs
      rw [h1, h2] at h3
      simp only [Pi.zero_apply, sub_zero] at h3
      have h4 : ‖(x 0).2 - (y 0).2‖ ≤ d := by
        rw [← Prod.snd_sub]
        exact (norm_snd_le _).trans h00
      have h5 : ‖(x t1).1 - (y t1).1‖ ≤ d + d :=
        (norm_sub_le _ _).trans (add_le_add hx1
          ((norm_fst_le _).trans (hyb t1 (right_mem_Icc.2 ht1))))
      linarith
    · have h3 := sol_dist hK hVK hx hy s hs
      have h4 : Real.exp (K * s) ≤ Real.exp (K * (2 / μ)) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hs.2.trans (not_le.1 hT).le) hK)
      have h5 : ‖x s - y s‖ ≤ d :=
        h3.trans ((mul_le_mul_of_nonneg_left h4 (norm_nonneg _)).trans h0)
      linarith
  have h6 := norm_sub_norm_le (x s) (y s)
  linarith [hyb s hs]

end Cross

end ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Flow
