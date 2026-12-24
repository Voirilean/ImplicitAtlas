import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis

/-!
# Interior gradient bound for `J`-holomorphic maps of small oscillation

The proof uses no Sobolev theory.  The equation gives `|Δw| ≤ (B₀ + B₀²) |Dw|²`; a barrier and
the maximum principle on a rectangle give an interior gradient estimate for the Laplacian; and the
quadratic term is absorbed at a maximum point of `|Dw|` times the distance to the boundary.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Estimate

open ImplicitAtlas.Full.EL Set Metric Filter
open scoped ContDiff Topology RealInnerProductSpace

/-- At a local minimum the second derivative is nonnegative. -/
theorem second_deriv_nonneg_of_isLocalMin {g g1 g2 : ℝ → ℝ} {a : ℝ}
    (hg : ∀ᶠ t in 𝓝 a, HasDerivAt g (g1 t) t) (hg1 : ∀ᶠ t in 𝓝 a, HasDerivAt g1 (g2 t) t)
    (hc : ContinuousAt g2 a) (hmin : IsLocalMin g a) : 0 ≤ g2 a := by
  by_contra hlt
  push_neg at hlt
  have h0 : g1 a = 0 := hmin.hasDerivAt_eq_zero hg.self_of_nhds
  have hneg : ∀ᶠ t in 𝓝 a, g2 t < 0 := hc.eventually (gt_mem_nhds hlt)
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 (hg.and (hg1.and (hneg.and hmin)))
  have hI : ∀ t ∈ Icc a (a + ε / 2), dist t a < ε := by
    intro t ht
    rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
    linarith [ht.2]
  have hab : a < a + ε / 2 := by linarith
  have h1 : StrictAntiOn g1 (Icc a (a + ε / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t ht => (H (hI t ht)).2.1.continuousAt.continuousWithinAt) fun t ht => ?_
    have ht' := interior_subset ht
    rw [(H (hI t ht')).2.1.deriv]
    exact (H (hI t ht')).2.2.1
  have h2 : StrictAntiOn g (Icc a (a + ε / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t ht => (H (hI t ht)).1.continuousAt.continuousWithinAt) fun t ht => ?_
    have ht' := interior_subset ht
    rw [(H (hI t ht')).1.deriv, ← h0]
    rw [interior_Icc] at ht
    exact h1 (left_mem_Icc.2 hab.le) ht' ht.1
  have h3 : g (a + ε / 2) < g a := h2 (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
  exact not_lt.2 (H (hI _ (right_mem_Icc.2 hab.le))).2.2.2 h3

theorem line_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : PlaneCoord → F} {p u : PlaneCoord} {s : ℝ} (hg : DifferentiableAt ℝ g (p + s • u)) :
    HasDerivAt (fun s : ℝ => g (p + s • u)) (fderiv ℝ g (p + s • u) u) s := by
  have h : HasDerivAt (fun s : ℝ => p + s • u) u s := by
    simpa using ((hasDerivAt_id s).smul_const u).const_add p
  exact hg.hasFDerivAt.comp_hasDerivAt s h

/-- The second derivative in the direction `u`. -/
def second {n : ℕ} (w : PlaneCoord → BallModel n) (u y : PlaneCoord) : BallModel n :=
  fderiv ℝ (fun z => fderiv ℝ w z u) y u

section Smooth

variable {n : ℕ} {w : PlaneCoord → BallModel n} {y u : PlaneCoord}

theorem contDiffAt_partial (hw : ContDiffAt ℝ 2 w y) (u : PlaneCoord) :
    ContDiffAt ℝ 1 (fun z => fderiv ℝ w z u) y :=
  (hw.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

theorem differentiableAt_partial (hw : ContDiffAt ℝ 2 w y) (u : PlaneCoord) :
    DifferentiableAt ℝ (fun z => fderiv ℝ w z u) y :=
  (contDiffAt_partial hw u).differentiableAt le_rfl

theorem continuousAt_second (hw : ContDiffAt ℝ 2 w y) (u : PlaneCoord) :
    ContinuousAt (second w u) y :=
  (((contDiffAt_partial hw u).fderiv_right (m := 0) (by norm_num)).clm_apply
    contDiffAt_const).continuousAt

theorem line_first (e c : BallModel n) {p : PlaneCoord} {s : ℝ}
    (hw : ContDiffAt ℝ 2 w (p + s • u)) :
    HasDerivAt (fun s : ℝ => ⟪e, w (p + s • u) - c⟫)
      ⟪e, fderiv ℝ w (p + s • u) u⟫ s := by
  have h := (line_hasDerivAt (hw.differentiableAt (by norm_num))).sub_const c
  exact (innerSL ℝ e).hasFDerivAt.comp_hasDerivAt s h

theorem line_second (e : BallModel n) {p : PlaneCoord} {s : ℝ}
    (hw : ContDiffAt ℝ 2 w (p + s • u)) :
    HasDerivAt (fun s : ℝ => ⟪e, fderiv ℝ w (p + s • u) u⟫)
      ⟪e, second w u (p + s • u)⟫ s := by
  have h := line_hasDerivAt (g := fun z => fderiv ℝ w z u) (differentiableAt_partial hw u)
  exact (innerSL ℝ e).hasFDerivAt.comp_hasDerivAt s h

end Smooth

set_option maxHeartbeats 1000000 in
/-- The barrier estimate on a rectangle for one component. -/
theorem barrier {n : ℕ} {w : PlaneCoord → BallModel n} {c e : BallModel n}
    {x u v : PlaneCoord} {R N F η : ℝ} (hR : 0 < R) (hη : 0 < η) (hN : 0 ≤ N) (hF : 0 ≤ F)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (he : ‖e‖ ≤ 1)
    (hw : ∀ y, ‖y - x‖ ≤ 2 * R → ContDiffAt ℝ 2 w y)
    (hosc : ∀ y, ‖y - x‖ ≤ 2 * R → ‖w y - c‖ ≤ N)
    (hlap : ∀ y, ‖y - x‖ ≤ 2 * R → ‖second w u y + second w v y‖ ≤ F)
    {t : ℝ} (ht0 : 0 ≤ t) (htR : t ≤ R) :
    (⟪e, w (x + t • v) - c⟫ - ⟪e, w (x + (-t) • v) - c⟫) / 2 ≤
      t * (3 * N / R + (F + η) * R / 2) := by
  have hnear : ∀ s t : ℝ, |s| ≤ R → |t| ≤ R → ‖x + s • u + t • v - x‖ ≤ 2 * R := by
    intro s t hs ht
    rw [add_assoc, add_sub_cancel_left]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hu, hv, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  have habs : ∀ y, ‖y - x‖ ≤ 2 * R → |⟪e, w y - c⟫| ≤ N := by
    intro y hy
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖e‖ * ‖w y - c‖ ≤ 1 * N := mul_le_mul he (hosc y hy) (norm_nonneg _) zero_le_one
      _ = N := one_mul N
  let f : PlaneCoord → ℝ := fun y => ⟪e, w y - c⟫
  let h : ℝ × ℝ → ℝ := fun q =>
    N / R ^ 2 * (q.1 ^ 2 + q.2 * (3 * R - q.2)) + (F + η) * q.2 * (R - q.2) / 2 -
      (f (x + q.1 • u + q.2 • v) - f (x + q.1 • u + (-q.2) • v)) / 2
  let K : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc 0 R
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hsR : ∀ {s : ℝ}, s ∈ Icc (-R) R → |s| ≤ R := fun hs => abs_le.2 ⟨hs.1, hs.2⟩
  have htR' : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) R → |t| ≤ R := fun ht =>
    abs_le.2 ⟨by linarith [ht.1], ht.2⟩
  have hfc : ∀ y, ‖y - x‖ ≤ 2 * R → ContinuousAt f y := fun y hy =>
    (innerSL ℝ e).continuous.continuousAt.comp ((hw y hy).continuousAt.sub continuousAt_const)
  have hcont : ContinuousOn h K := by
    intro q hq
    refine ContinuousAt.continuousWithinAt ?_
    have c1 : ContinuousAt (fun q : ℝ × ℝ => f (x + q.1 • u + q.2 • v)) q :=
      ContinuousAt.comp (g := f) (hfc _ (hnear _ _ (hsR hq.1) (htR' hq.2)))
        (by fun_prop : Continuous fun q : ℝ × ℝ => x + q.1 • u + q.2 • v).continuousAt
    have c2 : ContinuousAt (fun q : ℝ × ℝ => f (x + q.1 • u + (-q.2) • v)) q :=
      ContinuousAt.comp (g := f)
        (hfc _ (hnear _ _ (hsR hq.1) (by rw [abs_neg]; exact htR' hq.2)))
        (by fun_prop : Continuous fun q : ℝ × ℝ => x + q.1 • u + (-q.2) • v).continuousAt
    exact ((by fun_prop : Continuous fun q : ℝ × ℝ =>
      N / R ^ 2 * (q.1 ^ 2 + q.2 * (3 * R - q.2)) +
        (F + η) * q.2 * (R - q.2) / 2).continuousAt).sub ((c1.sub c2).div_const 2)
  have hnonneg : ∀ q ∈ K, 0 ≤ h q := by
    have hne : K.Nonempty := ⟨(0, 0),
      Set.mk_mem_prod ⟨by linarith, by linarith⟩ ⟨le_rfl, hR.le⟩⟩
    obtain ⟨⟨s0, t0⟩, hq0, hmin⟩ := hK.exists_isMinOn hne hcont
    suffices 0 ≤ h (s0, t0) from fun q hq => this.trans (hmin hq)
    by_contra hneg
    push_neg at hneg
    have hs0 : |s0| ≤ R := hsR hq0.1
    have ht0' : |t0| ≤ R := htR' hq0.2
    have hb1 := habs _ (hnear s0 t0 hs0 ht0')
    have hb2 := habs _ (hnear s0 (-t0) hs0 (by rwa [abs_neg]))
    have hdiff : (f (x + s0 • u + t0 • v) - f (x + s0 • u + (-t0) • v)) / 2 ≤ N := by
      have := (abs_le.1 hb1).2
      have := (abs_le.1 hb2).1
      simp only [f]
      linarith
    have hpos : 0 ≤ (F + η) * t0 * (R - t0) / 2 :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith) hq0.2.1) (by linarith [hq0.2.2]))
        zero_le_two
    -- the minimum is not on the boundary
    have hside : N ≤ N / R ^ 2 * (R ^ 2 + t0 * (3 * R - t0)) := by
      have h1 : 0 ≤ t0 * (3 * R - t0) := mul_nonneg hq0.2.1 (by linarith [hq0.2.2])
      have h2 : N / R ^ 2 * R ^ 2 = N := div_mul_cancel₀ N (by positivity)
      have h3 : 0 ≤ N / R ^ 2 * (t0 * (3 * R - t0)) := mul_nonneg (by positivity) h1
      rw [mul_add, h2]
      linarith
    have ht00 : t0 ≠ 0 := by
      intro h0
      have : h (s0, t0) = N / R ^ 2 * s0 ^ 2 := by
        simp only [h, h0, neg_zero, zero_smul, add_zero, mul_zero, zero_mul, zero_div,
          sub_self, sub_zero]
      rw [this] at hneg
      exact not_lt.2 (mul_nonneg (by positivity) (sq_nonneg s0)) hneg
    have htRR : t0 ≠ R := by
      intro h0
      have h1 : N ≤ N / R ^ 2 * (s0 ^ 2 + t0 * (3 * R - t0)) := by
        have h2 : N / R ^ 2 * R ^ 2 = N := div_mul_cancel₀ N (by positivity)
        have h3 : R ^ 2 ≤ s0 ^ 2 + t0 * (3 * R - t0) := by
          rw [h0]; nlinarith [sq_nonneg s0, sq_nonneg R]
        calc N = N / R ^ 2 * R ^ 2 := h2.symm
          _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
      have : 0 ≤ h (s0, t0) := by
        simp only [h]
        linarith
      linarith
    have hsne : s0 ^ 2 ≠ R ^ 2 := by
      intro h0
      have : 0 ≤ h (s0, t0) := by
        simp only [h, h0]
        linarith
      linarith
    have hsio : s0 ∈ Ioo (-R) R := by
      refine ⟨lt_of_le_of_ne hq0.1.1 fun h0 => hsne ?_,
        lt_of_le_of_ne hq0.1.2 fun h0 => hsne ?_⟩
      · rw [← h0, neg_sq]
      · rw [h0]
    have htio : t0 ∈ Ioo (0 : ℝ) R :=
      ⟨lt_of_le_of_ne hq0.2.1 (Ne.symm ht00), lt_of_le_of_ne hq0.2.2 htRR⟩
    -- second derivative in `s`
    have hs : 0 ≤ N / R ^ 2 * 2 -
        (⟪e, second w u (x + t0 • v + s0 • u)⟫ -
          ⟪e, second w u (x + (-t0) • v + s0 • u)⟫) / 2 := by
      have hpt : ∀ s τ : ℝ, x + τ • v + s • u = x + s • u + τ • v := fun s τ =>
        add_right_comm _ _ _
      have hreg : ∀ᶠ s in 𝓝 s0, ContDiffAt ℝ 2 w (x + t0 • v + s • u) ∧
          ContDiffAt ℝ 2 w (x + (-t0) • v + s • u) := by
        filter_upwards [Ioo_mem_nhds hsio.1 hsio.2] with s hs
        have hsa : |s| ≤ R := abs_le.2 ⟨hs.1.le, hs.2.le⟩
        rw [hpt, hpt]
        exact ⟨hw _ (hnear s t0 hsa ht0'), hw _ (hnear s (-t0) hsa (by rwa [abs_neg]))⟩
      refine second_deriv_nonneg_of_isLocalMin
        (g := fun s => N / R ^ 2 * (s ^ 2 + t0 * (3 * R - t0)) + (F + η) * t0 * (R - t0) / 2 -
          (⟪e, w (x + t0 • v + s • u) - c⟫ - ⟪e, w (x + (-t0) • v + s • u) - c⟫) / 2)
        (g1 := fun s => N / R ^ 2 * (2 * s) -
          (⟪e, fderiv ℝ w (x + t0 • v + s • u) u⟫ -
            ⟪e, fderiv ℝ w (x + (-t0) • v + s • u) u⟫) / 2)
        (g2 := fun s => N / R ^ 2 * 2 -
          (⟪e, second w u (x + t0 • v + s • u)⟫ -
            ⟪e, second w u (x + (-t0) • v + s • u)⟫) / 2)
        ?_ ?_ ?_ ?_
      · filter_upwards [hreg] with s hs
        have hq : HasDerivAt (fun s : ℝ => N / R ^ 2 * (s ^ 2 + t0 * (3 * R - t0)) +
            (F + η) * t0 * (R - t0) / 2) (N / R ^ 2 * (2 * s)) s := by
          simpa using (((hasDerivAt_pow 2 s).add_const _).const_mul (N / R ^ 2)).add_const _
        exact hq.sub (((line_first e c hs.1).sub (line_first e c hs.2)).div_const 2)
      · filter_upwards [hreg] with s hs
        have hq : HasDerivAt (fun s : ℝ => N / R ^ 2 * (2 * s)) (N / R ^ 2 * 2) s := by
          simpa using ((hasDerivAt_id s).const_mul 2).const_mul (N / R ^ 2)
        exact hq.sub (((line_second e hs.1).sub (line_second e hs.2)).div_const 2)
      · have h0 := hreg.self_of_nhds
        have k1 : ContinuousAt (fun s : ℝ => ⟪e, second w u (x + t0 • v + s • u)⟫) s0 :=
          (innerSL ℝ e).continuous.continuousAt.comp
            (ContinuousAt.comp (g := second w u) (continuousAt_second h0.1 u)
              (by fun_prop : Continuous fun s : ℝ => x + t0 • v + s • u).continuousAt)
        have k2 : ContinuousAt (fun s : ℝ => ⟪e, second w u (x + (-t0) • v + s • u)⟫) s0 :=
          (innerSL ℝ e).continuous.continuousAt.comp
            (ContinuousAt.comp (g := second w u) (continuousAt_second h0.2 u)
              (by fun_prop : Continuous fun s : ℝ => x + (-t0) • v + s • u).continuousAt)
        exact continuousAt_const.sub ((k1.sub k2).div_const 2)
      · filter_upwards [Ioo_mem_nhds hsio.1 hsio.2] with s hs
        have hm : h (s0, t0) ≤ h (s, t0) := hmin ⟨⟨hs.1.le, hs.2.le⟩, hq0.2⟩
        simp only [h, f] at hm
        simp only [hpt]
        exact hm
    -- second derivative in `t`
    have ht : 0 ≤ N / R ^ 2 * (-2) - (F + η) -
        (⟪e, second w v (x + s0 • u + t0 • v)⟫ -
          ⟪e, second w v (x + s0 • u + (-t0) • v)⟫) / 2 := by
      have hneg_pt : ∀ τ : ℝ, x + s0 • u + (-τ) • v = x + s0 • u + τ • (-v) := fun τ => by
        rw [neg_smul, smul_neg]
      have hreg : ∀ᶠ τ in 𝓝 t0, ContDiffAt ℝ 2 w (x + s0 • u + τ • v) ∧
          ContDiffAt ℝ 2 w (x + s0 • u + τ • (-v)) := by
        filter_upwards [Ioo_mem_nhds htio.1 htio.2] with τ hτ
        have hτa : |τ| ≤ R := abs_le.2 ⟨by linarith [hτ.1], hτ.2.le⟩
        rw [← hneg_pt]
        exact ⟨hw _ (hnear s0 τ hs0 hτa), hw _ (hnear s0 (-τ) hs0 (by rwa [abs_neg]))⟩
      have hsec : ∀ y, ContDiffAt ℝ 2 w y → second w (-v) y = second w v y := by
        intro y hy
        have e1 : (fun z => fderiv ℝ w z (-v)) = fun z => -(fderiv ℝ w z v) := by
          funext z; rw [map_neg]
        simp only [second, e1, fderiv_neg, ContinuousLinearMap.neg_apply, map_neg, neg_neg]
      have hmain : 0 ≤ N / R ^ 2 * (-2) - (F + η) -
          (⟪e, second w v (x + s0 • u + t0 • v)⟫ -
            ⟪e, second w (-v) (x + s0 • u + t0 • (-v))⟫) / 2 := by
        refine second_deriv_nonneg_of_isLocalMin
          (g := fun τ => N / R ^ 2 * (s0 ^ 2 + τ * (3 * R - τ)) + (F + η) * τ * (R - τ) / 2 -
            (⟪e, w (x + s0 • u + τ • v) - c⟫ - ⟪e, w (x + s0 • u + τ • (-v)) - c⟫) / 2)
          (g1 := fun τ => N / R ^ 2 * (3 * R - 2 * τ) + (F + η) * (R - 2 * τ) / 2 -
            (⟪e, fderiv ℝ w (x + s0 • u + τ • v) v⟫ -
              ⟪e, fderiv ℝ w (x + s0 • u + τ • (-v)) (-v)⟫) / 2)
          (g2 := fun τ => N / R ^ 2 * (-2) - (F + η) -
            (⟪e, second w v (x + s0 • u + τ • v)⟫ -
              ⟪e, second w (-v) (x + s0 • u + τ • (-v))⟫) / 2)
          ?_ ?_ ?_ ?_
        · filter_upwards [hreg] with τ hτ
          have hq : HasDerivAt (fun τ : ℝ => N / R ^ 2 * (s0 ^ 2 + τ * (3 * R - τ)) +
              (F + η) * τ * (R - τ) / 2)
              (N / R ^ 2 * (3 * R - 2 * τ) + (F + η) * (R - 2 * τ) / 2) τ := by
            have a1 := (((hasDerivAt_id τ).mul ((hasDerivAt_id τ).const_sub (3 * R))).const_add
              (s0 ^ 2)).const_mul (N / R ^ 2)
            have a2 := (((hasDerivAt_id τ).const_mul (F + η)).mul
              ((hasDerivAt_id τ).const_sub R)).div_const 2
            refine (a1.add a2).congr_deriv ?_
            simp only [id_eq]
            ring
          exact hq.sub (((line_first e c hτ.1).sub (line_first e c hτ.2)).div_const 2)
        · filter_upwards [hreg] with τ hτ
          have hq : HasDerivAt (fun τ : ℝ => N / R ^ 2 * (3 * R - 2 * τ) +
              (F + η) * (R - 2 * τ) / 2) (N / R ^ 2 * (-2) - (F + η)) τ := by
            have a1 := (((hasDerivAt_id τ).const_mul 2).const_sub (3 * R)).const_mul (N / R ^ 2)
            have a2 := ((((hasDerivAt_id τ).const_mul 2).const_sub R).const_mul (F + η)).div_const 2
            refine (a1.add a2).congr_deriv ?_
            ring
          exact hq.sub (((line_second e hτ.1).sub (line_second e hτ.2)).div_const 2)
        · have h0 := hreg.self_of_nhds
          have k1 : ContinuousAt (fun τ : ℝ => ⟪e, second w v (x + s0 • u + τ • v)⟫) t0 :=
            (innerSL ℝ e).continuous.continuousAt.comp
              (ContinuousAt.comp (g := second w v) (continuousAt_second h0.1 v)
                (by fun_prop : Continuous fun τ : ℝ => x + s0 • u + τ • v).continuousAt)
          have k2 : ContinuousAt
              (fun τ : ℝ => ⟪e, second w (-v) (x + s0 • u + τ • (-v))⟫) t0 :=
            (innerSL ℝ e).continuous.continuousAt.comp
              (ContinuousAt.comp (g := second w (-v)) (continuousAt_second h0.2 (-v))
                (by fun_prop : Continuous fun τ : ℝ => x + s0 • u + τ • (-v)).continuousAt)
          exact continuousAt_const.sub ((k1.sub k2).div_const 2)
        · filter_upwards [Ioo_mem_nhds htio.1 htio.2] with τ hτ
          have hm : h (s0, t0) ≤ h (s0, τ) := hmin ⟨hq0.1, ⟨hτ.1.le, hτ.2.le⟩⟩
          simp only [h, f] at hm
          rw [hneg_pt, hneg_pt] at hm
          exact hm
      have hy : ContDiffAt ℝ 2 w (x + s0 • u + t0 • (-v)) := hreg.self_of_nhds.2
      rw [hsec _ hy, ← hneg_pt] at hmain
      exact hmain
    have hp1 := hlap _ (hnear s0 t0 hs0 ht0')
    have hp2 := hlap _ (hnear s0 (-t0) hs0 (by rwa [abs_neg]))
    have hi : ∀ y : PlaneCoord, ‖second w u y + second w v y‖ ≤ F →
        |⟪e, second w u y⟫ + ⟪e, second w v y⟫| ≤ F := by
      intro y hy
      rw [← inner_add_right]
      refine (abs_real_inner_le_norm _ _).trans ?_
      calc ‖e‖ * ‖second w u y + second w v y‖ ≤ 1 * F :=
            mul_le_mul he hy (norm_nonneg _) zero_le_one
        _ = F := one_mul F
    have i1 := (abs_le.1 (hi _ hp1)).1
    have i2 := (abs_le.1 (hi _ hp2)).2
    rw [add_right_comm x (t0 • v), add_right_comm x ((-t0) • v)] at hs
    have hNR : N / R ^ 2 * 2 + N / R ^ 2 * (-2) = 0 := by ring
    linarith
  have h0t := hnonneg (0, t) (Set.mk_mem_prod ⟨by linarith, by linarith⟩ ⟨ht0, htR⟩)
  simp only [h, f, zero_smul, add_zero] at h0t
  have b1 : N / R ^ 2 * (0 ^ 2 + t * (3 * R - t)) ≤ t * (3 * N / R) := by
    have h1 : t * (3 * R - t) ≤ t * (3 * R) := mul_le_mul_of_nonneg_left (by linarith) ht0
    have h2 : N / R ^ 2 * (t * (3 * R)) = t * (3 * N / R) := by
      field_simp
      ring
    have h3 : (0 : ℝ) ^ 2 + t * (3 * R - t) = t * (3 * R - t) := by ring
    rw [h3, ← h2]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have b2 : (F + η) * t * (R - t) / 2 ≤ t * ((F + η) * R / 2) := by
    have h1 : (F + η) * t * (R - t) ≤ (F + η) * t * R :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) ht0)
    linarith
  rw [mul_add]
  linarith

/-- The interior gradient estimate for the Laplacian, one direction at a time. -/
theorem partial_le {n : ℕ} {w : PlaneCoord → BallModel n} {c : BallModel n}
    {x u v : PlaneCoord} {R N F : ℝ} (hR : 0 < R) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hw : ∀ y, ‖y - x‖ ≤ 2 * R → ContDiffAt ℝ 2 w y)
    (hosc : ∀ y, ‖y - x‖ ≤ 2 * R → ‖w y - c‖ ≤ N)
    (hlap : ∀ y, ‖y - x‖ ≤ 2 * R → ‖second w u y + second w v y‖ ≤ F) :
    ‖fderiv ℝ w x v‖ ≤ 3 * N / R + F * R / 2 := by
  have hx : ‖x - x‖ ≤ 2 * R := by rw [sub_self, norm_zero]; linarith
  have hN : 0 ≤ N := (norm_nonneg _).trans (hosc x hx)
  have hF : 0 ≤ F := (norm_nonneg _).trans (hlap x hx)
  have key : ∀ e : BallModel n, ‖e‖ ≤ 1 → ⟪e, fderiv ℝ w x v⟫ ≤ 3 * N / R + F * R / 2 := by
    intro e he
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hη : 0 < 2 * ε / R := by positivity
    set C := 3 * N / R + (F + 2 * ε / R) * R / 2 with hC
    have hCeq : C = 3 * N / R + F * R / 2 + ε := by
      rw [hC]
      field_simp
      ring
    have hC0 : 0 ≤ C := by rw [hCeq]; positivity
    let g : ℝ → ℝ := fun t => (⟪e, w (x + t • v) - c⟫ - ⟪e, w (x + (-t) • v) - c⟫) / 2
    have hbound : ∀ t : ℝ, |t| ≤ R → |g t| ≤ C * |t| := by
      have pos : ∀ t : ℝ, 0 ≤ t → t ≤ R → |g t| ≤ t * C := by
        intro t ht0 htR
        refine abs_le.2 ⟨?_, barrier hR hη hN hF hu hv he hw hosc hlap ht0 htR⟩
        have hneg := barrier (e := -e) hR hη hN hF hu hv (by rwa [norm_neg]) hw hosc hlap ht0 htR
        rw [inner_neg_left, inner_neg_left, ← hC] at hneg
        simp only [g]
        linarith
      intro t ht
      rcases le_total 0 t with h0 | h0
      · rw [abs_of_nonneg h0] at ht ⊢
        rw [mul_comm]
        exact pos t h0 ht
      · rw [abs_of_nonpos h0] at ht ⊢
        have hodd : g t = -g (-t) := by
          simp only [g, neg_neg]
          ring
        rw [hodd, abs_neg, mul_comm]
        exact pos (-t) (by linarith) ht
    have hd : HasDerivAt g ⟪e, fderiv ℝ w x v⟫ 0 := by
      have h1 : HasDerivAt (fun t : ℝ => ⟪e, w (x + t • v) - c⟫) ⟪e, fderiv ℝ w x v⟫ 0 := by
        have := line_first (w := w) (u := v) e c (p := x) (s := 0)
          (by rw [zero_smul, add_zero]; exact hw x hx)
        simpa using this
      have h2 : HasDerivAt (fun t : ℝ => ⟪e, w (x + (-t) • v) - c⟫)
          (-⟪e, fderiv ℝ w x v⟫) 0 := by
        have h1' : HasDerivAt (fun t : ℝ => ⟪e, w (x + t • v) - c⟫) ⟪e, fderiv ℝ w x v⟫ (-0) := by
          rwa [neg_zero]
        exact (h1'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).congr_deriv (mul_neg_one _)
      refine ((h1.sub h2).div_const 2).congr_deriv ?_
      ring
    have hg0 : g 0 = 0 := by simp [g]
    have hlip : ∀ᶠ t in 𝓝 (0 : ℝ), ‖g t - g 0‖ ≤ C * ‖t - 0‖ := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hR] with t ht
      rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      exact hbound t ht.le
    have := hd.le_of_lip' hC0 hlip
    rw [← hCeq]
    exact (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at this)
  set d := fderiv ℝ w x v with hd
  rcases eq_or_ne d 0 with h0 | h0
  · rw [h0, norm_zero]
    positivity
  have hpos : 0 < ‖d‖ := norm_pos_iff.2 h0
  have h := key (‖d‖⁻¹ • d) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne'])
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at h
  have e1 : ‖d‖⁻¹ * ‖d‖ ^ 2 = ‖d‖ := by
    field_simp
    ring
  rwa [e1] at h

theorem norm_planeDir (i : Fin 2) : ‖planeDir i‖ = 1 := by
  simp [planeDir, EuclideanSpace.norm_single]

theorem opNorm_le_two_mul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : PlaneCoord →L[ℝ] F) {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, ‖T (planeDir i)‖ ≤ b) :
    ‖T‖ ≤ 2 * b := by
  refine T.opNorm_le_bound (by linarith) fun v => ?_
  have hv : v 0 • planeDir 0 + v 1 • planeDir 1 = v := by
    ext i
    fin_cases i <;> simp [planeDir]
  have hc : ∀ i, |v i| ≤ ‖v‖ := fun i => by
    have e : ⟪planeDir i, v⟫ = v i := by simp [planeDir, EuclideanSpace.inner_single_left]
    rw [← e]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_planeDir, one_mul]
  have hterm : ∀ i, ‖v i • T (planeDir i)‖ ≤ ‖v‖ * b := fun i => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hc i) (h i) (norm_nonneg _) (norm_nonneg _)
  calc ‖T v‖ = ‖v 0 • T (planeDir 0) + v 1 • T (planeDir 1)‖ := by
        rw [← map_smul, ← map_smul, ← map_add, hv]
    _ ≤ ‖v‖ * b + ‖v‖ * b := (norm_add_le _ _).trans (add_le_add (hterm 0) (hterm 1))
    _ = 2 * b * ‖v‖ := by ring

set_option maxHeartbeats 1000000 in
/-- The equation turns the Laplacian into a quadratic expression in the first derivatives. -/
theorem laplacian_le {n : ℕ} {B₀ : ℝ} (hB : 0 < B₀)
    {j : BallModel n → BallModel n →L[ℝ] BallModel n} {w : PlaneCoord → BallModel n}
    {s : Set PlaneCoord} {y : PlaneCoord} (hs : IsOpen s) (hy : y ∈ s)
    (hj : IsUnitBallStructure j)
    (hjB : ∀ m ≤ 2, ∀ z ∈ Metric.ball (0 : BallModel n) 1, ‖iteratedFDeriv ℝ m j z‖ ≤ B₀)
    (hw : ∀ z ∈ s, ContDiffAt ℝ 2 w z) (hp : w y ∈ Metric.ball (0 : BallModel n) 1)
    (heq : ∀ z ∈ s, fderiv ℝ w z (planeDir 0) + j (w z) (fderiv ℝ w z (planeDir 1)) = 0) :
    ‖second w (planeDir 0) y + second w (planeDir 1) y‖ ≤
      (B₀ + B₀ ^ 2) * ‖fderiv ℝ w y‖ ^ 2 := by
  have h2 : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  have hwy := hw y hy
  have hjp : ContDiffAt ℝ 2 j (w y) :=
    (hj.1.contDiffAt (isOpen_ball.mem_nhds hp)).of_le h2
  have hJ : HasFDerivAt (fun z => j (w z)) ((fderiv ℝ j (w y)).comp (fderiv ℝ w y)) y :=
    (hjp.differentiableAt (by norm_num)).hasFDerivAt.comp y
      (hwy.differentiableAt (by norm_num)).hasFDerivAt
  have ha : ∀ v, HasFDerivAt (fun z => fderiv ℝ w z v)
      (fderiv ℝ (fun z => fderiv ℝ w z v) y) y := fun v =>
    (differentiableAt_partial hwy v).hasFDerivAt
  have hD := (ha (planeDir 0)).add (hJ.clm_apply (ha (planeDir 1)))
  have hzero := hD.unique ((hasFDerivAt_const (0 : BallModel n) y).congr_of_eventuallyEq (by
    filter_upwards [hs.mem_nhds hy] with z hz
    exact heq z hz))
  have hv : ∀ v : PlaneCoord,
      fderiv ℝ (fun z => fderiv ℝ w z (planeDir 0)) y v +
        (j (w y) (fderiv ℝ (fun z => fderiv ℝ w z (planeDir 1)) y v) +
          fderiv ℝ j (w y) (fderiv ℝ w y v) (fderiv ℝ w y (planeDir 1))) = 0 := by
    intro v
    have := congrArg (fun L : PlaneCoord →L[ℝ] BallModel n => L v) hzero
    simpa using this
  have hdd : HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) y) y :=
    ((hwy.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
  have hev : ∀ᶠ z in 𝓝 y, HasFDerivAt w (fderiv ℝ w z) z := by
    filter_upwards [hs.mem_nhds hy] with z hz
    exact ((hw z hz).differentiableAt (by norm_num)).hasFDerivAt
  have hsym := second_derivative_symmetric_of_eventually hev hdd (planeDir 0) (planeDir 1)
  have hflip : ∀ a b : PlaneCoord,
      fderiv ℝ (fun z => fderiv ℝ w z a) y b = fderiv ℝ (fderiv ℝ w) y b a := by
    intro a b
    have h := hdd.clm_apply (hasFDerivAt_const a y)
    rw [h.fderiv]
    simp
  have hmix : fderiv ℝ (fun z => fderiv ℝ w z (planeDir 0)) y (planeDir 1) =
      fderiv ℝ (fun z => fderiv ℝ w z (planeDir 1)) y (planeDir 0) := by
    rw [hflip, hflip, hsym]
  have e0 := hv (planeDir 0)
  have e1 := hv (planeDir 1)
  rw [hmix] at e1
  have hsq : ∀ z, j (w y) (j (w y) z) = -z := hj.2 (w y) hp
  have hlap : second w (planeDir 0) y + second w (planeDir 1) y =
      j (w y) (fderiv ℝ j (w y) (fderiv ℝ w y (planeDir 1)) (fderiv ℝ w y (planeDir 1))) -
        fderiv ℝ j (w y) (fderiv ℝ w y (planeDir 0)) (fderiv ℝ w y (planeDir 1)) := by
    rw [eq_neg_of_add_eq_zero_left e1, map_neg, map_add, hsq] at e0
    rw [← sub_eq_zero, ← e0]
    unfold second
    abel
  rw [hlap]
  set P := ‖fderiv ℝ w y‖ with hP
  have hP0 : 0 ≤ P := norm_nonneg _
  have hJ0 : ‖j (w y)‖ ≤ B₀ := by
    have := hjB 0 (by norm_num) (w y) hp
    rwa [norm_iteratedFDeriv_zero] at this
  have hJ1 : ‖fderiv ℝ j (w y)‖ ≤ B₀ := by
    have := hjB 1 (by norm_num) (w y) hp
    rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this
  have hd : ∀ i, ‖fderiv ℝ w y (planeDir i)‖ ≤ P := fun i => by
    refine ((fderiv ℝ w y).le_opNorm _).trans ?_
    rw [norm_planeDir, mul_one]
  have hDj : ∀ i k, ‖fderiv ℝ j (w y) (fderiv ℝ w y (planeDir i))
      (fderiv ℝ w y (planeDir k))‖ ≤ B₀ * P * P := fun i k => by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    refine mul_le_mul ?_ (hd k) (norm_nonneg _) (mul_nonneg hB.le hP0)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hJ1 (hd i) (norm_nonneg _) hB.le)
  refine (norm_sub_le _ _).trans ?_
  have h1 := (j (w y)).le_of_opNorm_le hJ0
    (fderiv ℝ j (w y) (fderiv ℝ w y (planeDir 1)) (fderiv ℝ w y (planeDir 1)))
  have h3 := h1.trans (mul_le_mul_of_nonneg_left (hDj 1 1) hB.le)
  have h4 := hDj 0 1
  nlinarith

theorem gradientBound :
    ∀ n : ℕ, ∀ B₀ : ℝ, 0 < B₀ → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ 1/4 → ∃ K : ℝ, 0 < K ∧
      ∀ (j : BallModel n → BallModel n →L[ℝ] BallModel n) (w : PlaneCoord → BallModel n)
        (c : BallModel n),
        IsUnitBallStructure j →
        (∀ m ≤ 2, ∀ z ∈ Metric.ball (0 : BallModel n) 1, ‖iteratedFDeriv ℝ m j z‖ ≤ B₀) →
        (∀ x ∈ Metric.closedBall localCentre r, ContDiffAt ℝ ∞ w x) →
        Set.MapsTo w (Metric.closedBall localCentre r) (Metric.ball 0 1) →
        (∀ x ∈ Metric.ball localCentre r,
          fderiv ℝ w x (planeDir 0) + j (w x) (fderiv ℝ w x (planeDir 1)) = 0) →
        (∀ x ∈ Metric.ball localCentre r, ‖w x - c‖ ≤ δ) →
        ∀ x ∈ Metric.ball localCentre (r/2), ‖fderiv ℝ w x‖ ≤ K := by
  intro n B₀ hB
  have hA : 0 < B₀ + B₀ ^ 2 := by positivity
  set A := B₀ + B₀ ^ 2 with hAdef
  refine ⟨1 / (192 * A), by positivity, fun r hr _ => ⟨1 / (A * r), by positivity, ?_⟩⟩
  intro j w c hj hjB hw hmaps heq hosc x hx
  set δ := 1 / (192 * A) with hδ
  have hδ0 : 0 < δ := by positivity
  have h2 : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  have hw2 : ∀ y ∈ Metric.closedBall localCentre r, ContDiffAt ℝ 2 w y := fun y hy =>
    (hw y hy).of_le h2
  set x0 := localCentre with hx0
  let Φ : PlaneCoord → ℝ := fun y => ‖fderiv ℝ w y‖ * (3 * r / 4 - ‖y - x0‖)
  have hsub : ∀ y : PlaneCoord, ‖y - x0‖ ≤ 3 * r / 4 → y ∈ Metric.ball x0 r := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm]
    linarith
  have hcont : ContinuousOn Φ (Metric.closedBall x0 (3 * r / 4)) := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have hy' := Metric.ball_subset_closedBall (hsub y hy)
    have h1 : ContinuousAt (fderiv ℝ w) y :=
      ((hw2 y hy').fderiv_right (m := 1) (by norm_num)).continuousAt
    exact (h1.norm.mul (continuousAt_const.sub
      (continuousAt_id.sub continuousAt_const).norm)).continuousWithinAt
  obtain ⟨z, hz, hmax⟩ := (isCompact_closedBall x0 (3 * r / 4)).exists_isMaxOn
    ⟨x0, Metric.mem_closedBall_self (by positivity)⟩ hcont
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have hΦ : ∀ y : PlaneCoord, ‖y - x0‖ ≤ 3 * r / 4 → Φ y ≤ Φ z := fun y hy =>
    hmax (by rwa [Metric.mem_closedBall, dist_eq_norm])
  have hM : Φ z ≤ 48 * δ := by
    by_cases hM0 : Φ z ≤ 0
    · linarith
    push_neg at hM0
    set P := ‖fderiv ℝ w z‖ with hP
    set d := 3 * r / 4 - ‖z - x0‖ with hd
    have hMPd : Φ z = P * d := rfl
    have hP0 : 0 ≤ P := norm_nonneg _
    have hPd : 0 < P * d := hMPd ▸ hM0
    have hd0 : 0 < d := pos_of_mul_pos_right hPd hP0
    set M := P * d with hMdef
    set t := min (1 / 4 : ℝ) (1 / (8 * A * M)) with ht
    have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
    have ht4 : t ≤ 1 / 4 := min_le_left _ _
    have htM : t * (8 * A * M) ≤ 1 := by
      have h1 : t ≤ 1 / (8 * A * M) := min_le_right _ _
      exact (le_div_iff₀ (by positivity)).1 h1
    set R := t * d with hR
    have hR0 : 0 < R := mul_pos ht0 hd0
    have hnear : ∀ y : PlaneCoord, ‖y - z‖ ≤ 2 * R → ‖y - x0‖ ≤ 3 * r / 4 ∧
        d / 2 ≤ 3 * r / 4 - ‖y - x0‖ := by
      intro y hy
      have h1 : 2 * R ≤ d / 2 := by
        have := mul_le_mul_of_nonneg_right ht4 hd0.le
        rw [hR]
        linarith
      have h3 : ‖y - x0‖ ≤ ‖y - z‖ + ‖z - x0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      constructor <;> linarith
    have hgrad : ∀ y : PlaneCoord, ‖y - z‖ ≤ 2 * R → ‖fderiv ℝ w y‖ ≤ 2 * P := by
      intro y hy
      obtain ⟨hy1, hy2⟩ := hnear y hy
      have h1 : ‖fderiv ℝ w y‖ * (d / 2) ≤ P * d :=
        (mul_le_mul_of_nonneg_left hy2 (norm_nonneg _)).trans (hΦ y hy1)
      have h3 : ‖fderiv ℝ w y‖ * (d / 2) ≤ (2 * P) * (d / 2) := by linarith
      exact le_of_mul_le_mul_right h3 (half_pos hd0)
    have hpart : ∀ i : Fin 2,
        ‖fderiv ℝ w z (planeDir i)‖ ≤ 3 * δ / R + A * (2 * P) ^ 2 * R / 2 := by
      have hreg : ∀ y : PlaneCoord, ‖y - z‖ ≤ 2 * R → ContDiffAt ℝ 2 w y := fun y hy =>
        hw2 y (Metric.ball_subset_closedBall (hsub y (hnear y hy).1))
      have hos : ∀ y : PlaneCoord, ‖y - z‖ ≤ 2 * R → ‖w y - c‖ ≤ δ := fun y hy =>
        hosc y (hsub y (hnear y hy).1)
      have hlap : ∀ y : PlaneCoord, ‖y - z‖ ≤ 2 * R →
          ‖second w (planeDir 0) y + second w (planeDir 1) y‖ ≤ A * (2 * P) ^ 2 := by
        intro y hy
        have hyb := hsub y (hnear y hy).1
        refine (laplacian_le (s := Metric.ball x0 r) hB Metric.isOpen_ball hyb hj hjB
          (fun q hq => hw2 q (Metric.ball_subset_closedBall hq))
          (hmaps (Metric.ball_subset_closedBall hyb)) heq).trans ?_
        rw [← hAdef]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hgrad y hy) 2) hA.le
      intro i
      fin_cases i
      · exact partial_le hR0 (norm_planeDir 1) (norm_planeDir 0) hreg hos
          (fun y hy => by rw [add_comm]; exact hlap y hy)
      · exact partial_le hR0 (norm_planeDir 0) (norm_planeDir 1) hreg hos hlap
    have hPle : P ≤ 2 * (3 * δ / R + A * (2 * P) ^ 2 * R / 2) :=
      opNorm_le_two_mul (fderiv ℝ w z) (by positivity) hpart
    have hMle : M ≤ 6 * δ / t + 4 * A * t * M ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hPle hd0.le
      have e : 2 * (3 * δ / R + A * (2 * P) ^ 2 * R / 2) * d =
          6 * δ / t + 4 * A * t * M ^ 2 := by
        have hdne : d ≠ 0 := hd0.ne'
        have htne : t ≠ 0 := ht0.ne'
        rw [hR, hMdef]
        field_simp
        ring
      rwa [e] at h1
    have habsorb : 4 * A * t * M ^ 2 ≤ M / 2 := by
      have h1 := mul_le_mul_of_nonneg_right htM (le_of_lt (show 0 < M / 2 by positivity))
      have e : t * (8 * A * M) * (M / 2) = 4 * A * t * M ^ 2 := by ring
      linarith
    have hMt : M * t ≤ 12 * δ := by
      have h1 : M ≤ 12 * δ / t := by
        have e : 12 * δ / t = 2 * (6 * δ / t) := by ring
        linarith
      exact (le_div_iff₀ ht0).1 h1
    rw [hMPd]
    rcases le_total (1 / 4 : ℝ) (1 / (8 * A * M)) with h | h
    · have e : t = 1 / 4 := min_eq_left h
      rw [e] at hMt
      linarith
    · have e : t = 1 / (8 * A * M) := min_eq_right h
      have e1 : M * t = 1 / (8 * A) := by
        have hMne : M ≠ 0 := hPd.ne'
        have hAne : A ≠ 0 := hA.ne'
        rw [e]
        field_simp
        ring
      have e2 : 12 * δ = 1 / (16 * A) := by
        have hAne : A ≠ 0 := hA.ne'
        rw [hδ]
        field_simp
        ring
      rw [e1, e2] at hMt
      have : 1 / (16 * A) < 1 / (8 * A) := by
        apply one_div_lt_one_div_of_lt (by positivity)
        linarith
      linarith
  have hxn : ‖x - x0‖ < r / 2 := by rwa [Metric.mem_ball, dist_eq_norm] at hx
  have hxΦ := (hΦ x (by linarith)).trans hM
  have h1 : ‖fderiv ℝ w x‖ * (r / 4) ≤ 48 * δ :=
    (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)).trans hxΦ
  have e : 1 / (A * r) * (r / 4) = 48 * δ := by
    have hAne : A ≠ 0 := hA.ne'
    have hrne : r ≠ 0 := hr.ne'
    rw [hδ]
    field_simp
    ring
  rw [← e] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Estimate
