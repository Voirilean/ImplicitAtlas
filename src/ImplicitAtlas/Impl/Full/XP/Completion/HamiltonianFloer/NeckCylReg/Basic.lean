import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylReg.BootstrapHigh

/-!
# Centered Interior `L² → C^k` Elliptic Regularity on Connecting Cylinders

Assembles `ImplicitAtlas.Full.HF.NeckDecaySplit.ConnectingCylinderInteriorReg` from
`bootstrap_all_orders`, the 2D Sobolev embedding `cyl_Linf_cutoff_le`, the elementary
partial-derivative comparison `‖iteratedFDeriv ℝ k ξ p‖ ≤ 2^k * derivSum ξ k p`, and
uniqueness of real `NormedSpace ℝ V` structures on a fixed `[NormedAddCommGroup V]`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylReg.Basic

open MeasureTheory Filter Topology
open ImplicitAtlas.Full
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylReg
open scoped RealInnerProductSpace

private lemma normedSpace_real_eq {V : Type*} [NormedAddCommGroup V]
    (h1 h2 : NormedSpace ℝ V) : h1 = h2 := by
  have hsmul : ∀ (r : ℝ) (v : V), @SMul.smul ℝ V h1.toModule.toSMul r v =
      @SMul.smul ℝ V h2.toModule.toSMul r v := by
    intro r v
    have hcont1 : Continuous (fun t : ℝ => @SMul.smul ℝ V h1.toModule.toSMul t v) := by
      letI : NormedSpace ℝ V := h1
      exact continuous_id.smul continuous_const
    have hcont2 : Continuous (fun t : ℝ => @SMul.smul ℝ V h2.toModule.toSMul t v) := by
      letI : NormedSpace ℝ V := h2
      exact continuous_id.smul continuous_const
    have hrat : ∀ q : ℚ, @SMul.smul ℝ V h1.toModule.toSMul (q : ℝ) v =
        @SMul.smul ℝ V h2.toModule.toSMul (q : ℝ) v := by
      intro q
      have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
      have hmul : ∀ (h : NormedSpace ℝ V),
          (q.den : ℕ) • (@SMul.smul ℝ V h.toModule.toSMul (q : ℝ) v) = q.num • v := by
        intro h
        letI : NormedSpace ℝ V := h
        change (q.den : ℕ) • ((q : ℝ) • v) = q.num • v
        rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← Rat.cast_natCast, ← Rat.cast_mul,
          mul_comm, Rat.mul_den_eq_num, Rat.cast_intCast, Int.cast_smul_eq_zsmul]
      have heq : (q.den : ℕ) • (@SMul.smul ℝ V h1.toModule.toSMul (q : ℝ) v) =
          (q.den : ℕ) • (@SMul.smul ℝ V h2.toModule.toSMul (q : ℝ) v) := by
        rw [hmul h1, hmul h2]
      letI : NormedSpace ℝ V := h1
      have h1' : (q.den : ℝ) • (@SMul.smul ℝ V h1.toModule.toSMul (q : ℝ) v) =
          (q.den : ℝ) • (@SMul.smul ℝ V h2.toModule.toSMul (q : ℝ) v) := by
        simpa only [Nat.cast_smul_eq_nsmul] using heq
      exact smul_right_injective V hden_ne h1'
    exact congrFun (Rat.denseRange_cast.equalizer hcont1 hcont2 (funext hrat)) r
  cases h1
  cases h2
  congr 1
  ext r v
  exact hsmul r v

private lemma pderiv_dt_eq {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (a b : ℕ) :
    pderiv a b (dt ξ) = pderiv (a + 1) b ξ := by
  induction b with
  | zero =>
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [pderiv_succ_left (contDiff_dt hξ) a 0, ih, ← pderiv_succ_left hξ (a + 1) 0]
  | succ b ih =>
    change ds (pderiv a b (dt ξ)) = ds (pderiv (a + 1) b ξ)
    rw [ih]

private lemma pderiv_ds_eq {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (a b : ℕ) :
    pderiv a b (ds ξ) = pderiv a (b + 1) ξ := by
  induction a with
  | zero =>
    induction b with
    | zero => rfl
    | succ b ih =>
      change ds (pderiv 0 b (ds ξ)) = ds (pderiv 0 (b + 1) ξ)
      rw [ih]
  | succ a ih =>
    rw [pderiv_succ_left (contDiff_ds hξ) a b, ih, ← pderiv_succ_left hξ a (b + 1)]

private lemma derivSum_dt_le {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (k : ℕ) (p : ℝ × ℝ) :
    derivSum (dt ξ) k p ≤ derivSum ξ (k + 1) p := by
  unfold derivSum
  have hrew : ∑ i ∈ Finset.range (k + 1), ‖pderiv i (k - i) (dt ξ) p‖ =
      ∑ i ∈ Finset.range (k + 1), ‖pderiv (i + 1) ((k + 1) - (i + 1)) ξ p‖ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pderiv_dt_eq hξ i (k - i), Nat.add_sub_add_right]
  rw [hrew]
  rw [show ∑ a ∈ Finset.range (k + 1 + 1), ‖pderiv a (k + 1 - a) ξ p‖ =
      (∑ i ∈ Finset.range (k + 1), ‖pderiv (i + 1) (k + 1 - (i + 1)) ξ p‖) +
      ‖pderiv 0 (k + 1 - 0) ξ p‖ from Finset.sum_range_succ' _ _]
  have hnn : 0 ≤ ‖pderiv 0 (k + 1 - 0) ξ p‖ := norm_nonneg _
  linarith only [hnn]

private lemma derivSum_ds_le {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (k : ℕ) (p : ℝ × ℝ) :
    derivSum (ds ξ) k p ≤ derivSum ξ (k + 1) p := by
  unfold derivSum
  have hrew : ∑ i ∈ Finset.range (k + 1), ‖pderiv i (k - i) (ds ξ) p‖ =
      ∑ i ∈ Finset.range (k + 1), ‖pderiv i ((k + 1) - i) ξ p‖ := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [pderiv_ds_eq hξ i (k - i), show k - i + 1 = k + 1 - i by omega]
  rw [hrew]
  rw [show ∑ a ∈ Finset.range (k + 1 + 1), ‖pderiv a (k + 1 - a) ξ p‖ =
      (∑ i ∈ Finset.range (k + 1), ‖pderiv i (k + 1 - i) ξ p‖) +
      ‖pderiv (k + 1) (k + 1 - (k + 1)) ξ p‖ from Finset.sum_range_succ _ _]
  have hnn : 0 ≤ ‖pderiv (k + 1) (k + 1 - (k + 1)) ξ p‖ := norm_nonneg _
  linarith only [hnn]

private lemma norm_iteratedFDeriv_le_pow_two_mul_derivSum {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] :
    ∀ (k : ℕ) {ξ : ℝ × ℝ → V}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ →
      ∀ (p : ℝ × ℝ), ‖iteratedFDeriv ℝ k ξ p‖ ≤ (2 : ℝ) ^ k * derivSum ξ k p := by
  intro k
  induction k with
  | zero =>
    intro ξ _ p
    rw [norm_iteratedFDeriv_zero, pow_zero, one_mul]
    unfold derivSum
    rw [Finset.sum_range_one, Nat.sub_zero]
    exact le_rfl
  | succ k ih =>
    intro ξ hξ p
    have hstep : ‖iteratedFDeriv ℝ (k + 1) ξ p‖ ≤
        ‖iteratedFDeriv ℝ k (dt ξ) p‖ + ‖iteratedFDeriv ℝ k (ds ξ) p‖ := by
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
      rw [iteratedFDeriv_succ_apply_right]
      have hv_last : v (Fin.last k) = (v (Fin.last k)).1 • ((1 : ℝ), (0 : ℝ)) +
          (v (Fin.last k)).2 • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      have hfd_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ ξ) :=
        hξ.fderiv_right (by decide : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
      let ev₁ : ((ℝ × ℝ) →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V (1, 0)
      let ev₂ : ((ℝ × ℝ) →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V (0, 1)
      have hev₁ : ev₁ (iteratedFDeriv ℝ k (fderiv ℝ ξ) p (Fin.init v)) =
          iteratedFDeriv ℝ k (dt ξ) p (Fin.init v) := by
        have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_left ev₁
          (hfd_cd.contDiffAt (x := p)) (i := k) (by exact_mod_cast le_top)
        exact (congrFun (congrArg DFunLike.coe hcomp) (Fin.init v)).symm
      have hev₂ : ev₂ (iteratedFDeriv ℝ k (fderiv ℝ ξ) p (Fin.init v)) =
          iteratedFDeriv ℝ k (ds ξ) p (Fin.init v) := by
        have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_left ev₂
          (hfd_cd.contDiffAt (x := p)) (i := k) (by exact_mod_cast le_top)
        exact (congrFun (congrArg DFunLike.coe hcomp) (Fin.init v)).symm
      have hsplit : (iteratedFDeriv ℝ k (fderiv ℝ ξ) p (Fin.init v)) (v (Fin.last k)) =
          (v (Fin.last k)).1 • iteratedFDeriv ℝ k (dt ξ) p (Fin.init v) +
          (v (Fin.last k)).2 • iteratedFDeriv ℝ k (ds ξ) p (Fin.init v) := by
        conv_lhs => rw [hv_last]
        rw [map_add, _root_.map_smul, _root_.map_smul]
        exact congrArg₂ (· + ·) (congrArg _ hev₁) (congrArg _ hev₂)
      rw [hsplit]
      have h1 : ‖(v (Fin.last k)).1‖ ≤ ‖v (Fin.last k)‖ := norm_fst_le (v (Fin.last k))
      have h2 : ‖(v (Fin.last k)).2‖ ≤ ‖v (Fin.last k)‖ := norm_snd_le (v (Fin.last k))
      have ht : ‖iteratedFDeriv ℝ k (dt ξ) p (Fin.init v)‖ ≤
          ‖iteratedFDeriv ℝ k (dt ξ) p‖ * ∏ i : Fin k, ‖Fin.init v i‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
      have hs : ‖iteratedFDeriv ℝ k (ds ξ) p (Fin.init v)‖ ≤
          ‖iteratedFDeriv ℝ k (ds ξ) p‖ * ∏ i : Fin k, ‖Fin.init v i‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
      have hprod : ‖v (Fin.last k)‖ * ∏ i : Fin k, ‖Fin.init v i‖ = ∏ i : Fin (k + 1), ‖v i‖ := by
        rw [Fin.prod_univ_castSucc, mul_comm]; rfl
      calc ‖(v (Fin.last k)).1 • iteratedFDeriv ℝ k (dt ξ) p (Fin.init v) +
              (v (Fin.last k)).2 • iteratedFDeriv ℝ k (ds ξ) p (Fin.init v)‖
          ≤ ‖(v (Fin.last k)).1‖ * ‖iteratedFDeriv ℝ k (dt ξ) p (Fin.init v)‖ +
              ‖(v (Fin.last k)).2‖ * ‖iteratedFDeriv ℝ k (ds ξ) p (Fin.init v)‖ :=
            (norm_add_le
              ((v (Fin.last k)).1 • iteratedFDeriv ℝ k (dt ξ) p (Fin.init v))
              ((v (Fin.last k)).2 • iteratedFDeriv ℝ k (ds ξ) p (Fin.init v))).trans_eq
              (by rw [norm_smul, norm_smul])
        _ ≤ ‖v (Fin.last k)‖ * (‖iteratedFDeriv ℝ k (dt ξ) p‖ * ∏ i : Fin k, ‖Fin.init v i‖) +
              ‖v (Fin.last k)‖ * (‖iteratedFDeriv ℝ k (ds ξ) p‖ * ∏ i : Fin k, ‖Fin.init v i‖) :=
            add_le_add
              (mul_le_mul h1 ht (norm_nonneg (iteratedFDeriv ℝ k (dt ξ) p (Fin.init v)))
                (norm_nonneg (v (Fin.last k))))
              (mul_le_mul h2 hs (norm_nonneg (iteratedFDeriv ℝ k (ds ξ) p (Fin.init v)))
                (norm_nonneg (v (Fin.last k))))
        _ = (‖iteratedFDeriv ℝ k (dt ξ) p‖ + ‖iteratedFDeriv ℝ k (ds ξ) p‖) *
              (‖v (Fin.last k)‖ * ∏ i : Fin k, ‖Fin.init v i‖) := by ring
        _ = (‖iteratedFDeriv ℝ k (dt ξ) p‖ + ‖iteratedFDeriv ℝ k (ds ξ) p‖) *
              ∏ i : Fin (k + 1), ‖v i‖ := by rw [hprod]
    have hdt := (ih (contDiff_dt hξ) p).trans
      (mul_le_mul_of_nonneg_left (derivSum_dt_le hξ k p) (by positivity))
    have hds := (ih (contDiff_ds hξ) p).trans
      (mul_le_mul_of_nonneg_left (derivSum_ds_le hξ k p) (by positivity))
    have hpow : (2 : ℝ) ^ (k + 1) * derivSum ξ (k + 1) p =
        (2 : ℝ) ^ k * derivSum ξ (k + 1) p + (2 : ℝ) ^ k * derivSum ξ (k + 1) p := by ring
    linarith only [hstep, hdt, hds, hpow]

/-- Main theorem proving `ImplicitAtlas.Full.HF.NeckDecaySplit.ConnectingCylinderInteriorReg`. -/
theorem proved : ImplicitAtlas.Full.HF.NeckDecaySplit.ConnectingCylinderInteriorReg := by
  intro V _ instNS instIPS
  have hns : instNS = instIPS.toNormedSpace := normedSpace_real_eq instNS instIPS.toNormedSpace
  subst hns
  intro J Γ hJper hΓper hJcd hΓcd hsym hgap A Q hAQ
  obtain ⟨S⟩ := build_cylSetup hJper hΓper hJcd hΓcd hsym hgap hAQ
  obtain ⟨ε3, hε3_pos, hall⟩ := bootstrap_all_orders S
  choose C_arr B_arr hC_pos _ hboot using hall
  let c : ℕ → ℝ := fun k =>
    (2 : ℝ) ^ k * ((k + 1 : ℕ) : ℝ) *
      Real.sqrt (4 * (1 + (S.C_cut / (1 / 16 - 1 / 32)) ^ 2) * (4 * C_arr k))
  refine ⟨ε3, hε3_pos, c, fun k => by have := hC_pos k; positivity, ?_⟩
  intro ξ hξtop hper hsmall hξeq k t
  have hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ := contDiff_top_to_infty hξtop
  have hE_rk := (hboot k hξ hper hsmall hξeq).1
  have hrk : (1 / 16 : ℝ) ≤ r_rad k := (r_rad_gt k).le
  have hE_16 : ∀ j ≤ k + 4, orderL2Sq ξ j (1 / 16) ≤ C_arr k * cylL2Sq ξ := fun j hj =>
    (orderL2Sq_mono hξ j (by norm_num) hrk).trans (hE_rk j hj)
  have hE0_nn : 0 ≤ cylL2Sq ξ := cylIntSq_nonneg 1 ξ
  have hterm : ∀ a ∈ Finset.range (k + 1),
      ‖pderiv a (k - a) ξ (t, 0)‖ ≤
        Real.sqrt (4 * (1 + (S.C_cut / (1 / 16 - 1 / 32)) ^ 2) * (4 * C_arr k)) *
          Real.sqrt (cylL2Sq ξ) := by
    intro a ha
    have ha' : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have h1 := cyl_Linf_cutoff_le (r₁ := 1 / 32) (r₂ := 1 / 16) (by norm_num) (by norm_num)
      (by norm_num) S.hC_cut_pos.le (S.hC_cut (by norm_num))
      (contDiff_pderiv hξ a (k - a)) (periodic_pderiv hξ hper a (k - a))
      (t := t) (s := 0) (by norm_num)
    have hw0 : cylIntSq (1 / 16) (pderiv a (k - a) ξ) ≤ C_arr k * cylL2Sq ξ := by
      have := cylIntSq_pderiv_le_orderL2Sq ξ (a := a) (b := k - a) (1 / 16)
      rw [show a + (k - a) = k by omega] at this
      exact this.trans (hE_16 k (by omega))
    have hwt : cylIntSq (1 / 16) (dt (pderiv a (k - a) ξ)) ≤ C_arr k * cylL2Sq ξ := by
      rw [← pderiv_succ_left hξ a (k - a)]
      have := cylIntSq_pderiv_le_orderL2Sq ξ (a := a + 1) (b := k - a) (1 / 16)
      rw [show a + 1 + (k - a) = k + 1 by omega] at this
      exact this.trans (hE_16 (k + 1) (by omega))
    have hws : cylIntSq (1 / 16) (ds (pderiv a (k - a) ξ)) ≤ C_arr k * cylL2Sq ξ := by
      change cylIntSq (1 / 16) (pderiv a (k - a + 1) ξ) ≤ _
      have := cylIntSq_pderiv_le_orderL2Sq ξ (a := a) (b := k - a + 1) (1 / 16)
      rw [show a + (k - a + 1) = k + 1 by omega] at this
      exact this.trans (hE_16 (k + 1) (by omega))
    have hwst : cylIntSq (1 / 16) (ds (dt (pderiv a (k - a) ξ))) ≤ C_arr k * cylL2Sq ξ := by
      rw [← pderiv_succ_left hξ a (k - a)]
      change cylIntSq (1 / 16) (pderiv (a + 1) (k - a + 1) ξ) ≤ _
      have := cylIntSq_pderiv_le_orderL2Sq ξ (a := a + 1) (b := k - a + 1) (1 / 16)
      rw [show a + 1 + (k - a + 1) = k + 2 by omega] at this
      exact this.trans (hE_16 (k + 2) (by omega))
    have hsum : cylIntSq (1 / 16) (pderiv a (k - a) ξ) +
        cylIntSq (1 / 16) (dt (pderiv a (k - a) ξ)) +
        cylIntSq (1 / 16) (ds (pderiv a (k - a) ξ)) +
        cylIntSq (1 / 16) (ds (dt (pderiv a (k - a) ξ))) ≤
        4 * C_arr k * cylL2Sq ξ := by
      linarith only [hw0, hwt, hws, hwst]
    have hsq : ‖pderiv a (k - a) ξ (t, 0)‖ ^ 2 ≤
        (4 * (1 + (S.C_cut / (1 / 16 - 1 / 32)) ^ 2) * (4 * C_arr k)) * cylL2Sq ξ := by
      have := h1.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
      exact this.trans_eq (by ring)
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by have := hC_pos k; positivity)] at hrt
    exact hrt
  have hderiv : derivSum ξ k (t, 0) ≤
      ((k + 1 : ℕ) : ℝ) *
        Real.sqrt (4 * (1 + (S.C_cut / (1 / 16 - 1 / 32)) ^ 2) * (4 * C_arr k)) *
        Real.sqrt (cylL2Sq ξ) := by
    unfold derivSum
    calc ∑ a ∈ Finset.range (k + 1), ‖pderiv a (k - a) ξ (t, 0)‖
        ≤ ∑ _a ∈ Finset.range (k + 1),
            Real.sqrt (4 * (1 + (S.C_cut / (1 / 16 - 1 / 32)) ^ 2) * (4 * C_arr k)) *
              Real.sqrt (cylL2Sq ξ) := Finset.sum_le_sum hterm
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hfinal : ‖iteratedFDeriv ℝ k ξ (t, 0)‖ ≤ c k * Real.sqrt (cylL2Sq ξ) :=
    (norm_iteratedFDeriv_le_pow_two_mul_derivSum k hξ (t, 0)).trans
      ((mul_le_mul_of_nonneg_left hderiv (by positivity)).trans_eq (by dsimp only [c]; ring))
  exact hfinal

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylReg.Basic
