import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Compose.Inner.Taylor

/-!
# Second-Order `L²` Taylor Expansion for `jetD`

Proves `eLpNorm_jetD_taylor_le`: for `x ∈ ball 0 ctx.rad`, `|w| ≤ k - 1`, and `ε > 0`,
there exists `δ > 0` (independent of `h₂`) such that for `‖h₁‖ < δ` (`x + h₁ ∈ ball 0 ctx.rad`)
and all `h₂ : X`,
`eLpNorm (fun z => ctx.jetD (x + h₁) h₂ w z - ctx.jetD x h₂ w z - ctx.jetH x h₁ h₂ w z) 2 μ1 ≤ ENNReal.ofReal (ε * ‖h₁‖ * ‖h₂‖)`.
-/

noncomputable section

open MeasureTheory Filter Metric Set Topology
open scoped ContDiff BigOperators ENNReal
open ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyResidualDiff
open ImplicitAtlas.Full.GW.AtlasFamilyCoreCalculus
open ImplicitAtlas.Full.GW.AtlasFamilyCoreCompose
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Compose.Inner

namespace InnerCtx

variable {P E X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {q n k : ℕ}
  (ctx : InnerCtx P E X q n k)

private theorem cmm_cons_add' {m : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => F) G)
    (a b : F) (v : Fin m → F) :
    L (Fin.cons (a + b) v) = L (Fin.cons a v) + L (Fin.cons b v) := by
  rw [← ContinuousMultilinearMap.curryLeft_apply, ← ContinuousMultilinearMap.curryLeft_apply,
    ← ContinuousMultilinearMap.curryLeft_apply, map_add, ContinuousMultilinearMap.add_apply]

private theorem cmm_cons_sub' {m : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => F) G)
    (a b : F) (v : Fin m → F) :
    L (Fin.cons (a - b) v) = L (Fin.cons a v) - L (Fin.cons b v) := by
  rw [← ContinuousMultilinearMap.curryLeft_apply, ← ContinuousMultilinearMap.curryLeft_apply,
    ← ContinuousMultilinearMap.curryLeft_apply, map_sub, ContinuousMultilinearMap.sub_apply]

/-- Exact 7-piece algebraic decomposition for Part A of `evalTermD (x + h₁) h₂ - evalTermD x h₂ - evalTermH x h₁ h₂`. -/
private theorem evalTermD_partA_decomp {m : ℕ}
    (Ta1 Tb1 : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => Args P E q n) (Out n))
    (Ta2 : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 2) => Args P E q n) (Out n))
    (Δg h10 h20 h20' d2 : Args P E q n) (v w1 : Fin m → Args P E q n) :
    Tb1 (Fin.cons h20' (v + w1)) - Ta1 (Fin.cons h20 v) -
      (Ta2 (Fin.cons h10 (Fin.cons h20 v)) + Ta1 (Fin.cons d2 v) +
        ∑ r : Fin m, Ta1 (Fin.cons h20 (Function.update v r (w1 r)))) =
      (Tb1 - Ta1 - Ta2.curryLeft Δg) (Fin.cons h20 v) +
      Ta2 (Fin.cons (Δg - h10) (Fin.cons h20 v)) +
      Ta1 (Fin.cons (h20' - h20 - d2) v) +
      (Tb1 - Ta1) (Fin.cons (h20' - h20) v) +
      (∑ r : Fin m, (Tb1 - Ta1) (Fin.cons h20 (Function.update v r (w1 r)))) +
      (∑ r : Fin m, Tb1 (Fin.cons (h20' - h20) (Function.update (cmmMix v w1 r.val) r (w1 r)))) +
      (∑ r : Fin m, ∑ s ∈ Finset.univ.filter (fun s : Fin m => s.val < r.val),
        Tb1 (Fin.cons h20 (Function.update (Function.update (cmmMix v w1 s.val) r (w1 r)) s (w1 s)))) := by
  have h6 : ∑ r : Fin m, Tb1 (Fin.cons (h20' - h20) (Function.update (cmmMix v w1 r.val) r (w1 r))) =
      Tb1 (Fin.cons (h20' - h20) (v + w1)) - Tb1 (Fin.cons (h20' - h20) v) := by
    have := cmm_add_sub_eq (Tb1.curryLeft (h20' - h20)) v w1
    simp only [ContinuousMultilinearMap.curryLeft_apply] at this
    exact this.symm
  have h7 : ∑ r : Fin m, ∑ s ∈ Finset.univ.filter (fun s : Fin m => s.val < r.val),
        Tb1 (Fin.cons h20 (Function.update (Function.update (cmmMix v w1 s.val) r (w1 r)) s (w1 s))) =
      Tb1 (Fin.cons h20 (v + w1)) - Tb1 (Fin.cons h20 v) -
        ∑ r : Fin m, Tb1 (Fin.cons h20 (Function.update v r (w1 r))) := by
    have := cmm_add_sub_linear_eq (Tb1.curryLeft h20) v w1
    simpa [ContinuousMultilinearMap.curryLeft_apply] using this.symm
  rw [h6, h7]
  simp only [ContinuousMultilinearMap.sub_apply, ContinuousMultilinearMap.curryLeft_apply,
    cmm_cons_sub', Finset.sum_sub_distrib]
  abel

/-- Exact 4-piece algebraic decomposition for each `r` in Part B of `evalTermD (x + h₁) h₂ - evalTermD x h₂ - evalTermH x h₁ h₂`. -/
private theorem evalTermD_partB_decomp {m : ℕ}
    (Ta Tb : ContinuousMultilinearMap ℝ (fun _ : Fin m => Args P E q n) (Out n))
    (Ta1 : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => Args P E q n) (Out n))
    (Δg h10 : Args P E q n) (v w1 w2 : Fin m → Args P E q n) (r : Fin m) :
    let v' := Function.update v r (w2 r)
    let w1' := Function.update w1 r 0
    Tb (Function.update (v + w1) r (w2 r)) - Ta v' -
      (Ta1 (Fin.cons h10 v') + ∑ s ∈ Finset.univ.erase r, Ta (Function.update v' s (w1 s))) =
      (Tb - Ta - Ta1.curryLeft Δg) v' +
      Ta1 (Fin.cons (Δg - h10) v') +
      (∑ s : Fin m, (Tb - Ta) (Function.update v' s (w1' s))) +
      (∑ s : Fin m, ∑ t ∈ Finset.univ.filter (fun t : Fin m => t.val < s.val),
        Tb (Function.update (Function.update (cmmMix v' w1' t.val) s (w1' s)) t (w1' t))) := by
  intro v' w1'
  have hupd_eq : Function.update (v + w1) r (w2 r) = v' + w1' := by
    funext i
    by_cases hi : i = r
    · subst hi; simp [v', w1']
    · simp [v', w1', Function.update_of_ne hi]
  have hsum_eq : ∑ s ∈ Finset.univ.erase r, Ta (Function.update v' s (w1 s)) =
      ∑ s : Fin m, Ta (Function.update v' s (w1' s)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    have h0 : Ta (Function.update v' r (w1' r)) = 0 := by
      simp only [w1', Function.update_self]
      exact Ta.map_coord_zero r (Function.update_self r 0 v')
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun s hs => ?_
    simp [w1', Function.update_of_ne (Finset.mem_erase.1 hs).1]
  rw [hupd_eq, hsum_eq, ← cmm_add_sub_linear_eq Tb v' w1']
  simp only [ContinuousMultilinearMap.sub_apply, ContinuousMultilinearMap.curryLeft_apply,
    cmm_cons_sub', Finset.sum_sub_distrib]
  abel

/-- Helper product bound with at most one special slot `r₀ : Option (Fin m)`. -/
private theorem prod_option_bound {m : ℕ} (r₀ : Option (Fin m)) {K : ℝ} (hK : 1 ≤ K)
    (a : Fin m → ℝ) (A₀ : ℝ) (ha : ∀ i, 0 ≤ a i) (hA0 : 0 ≤ A₀)
    (hoth : ∀ i, r₀ ≠ some i → a i ≤ K)
    (hsp : ∀ i₀, r₀ = some i₀ → a i₀ ≤ A₀) :
    (∏ i : Fin m, a i) ≤ K ^ m * Option.elim r₀ 1 (fun _ => A₀) := by
  cases hr : r₀ with
  | none =>
    dsimp only [Option.elim]
    calc ∏ i : Fin m, a i ≤ ∏ _i : Fin m, K :=
          Finset.prod_le_prod (fun i _ => ha i) (fun i _ => hoth i (by simp [hr]))
      _ = K ^ m * 1 := by simp
  | some i₀ =>
    dsimp only [Option.elim]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    have hrest : ∏ i ∈ Finset.univ.erase i₀, a i ≤ K ^ (m - 1) := by
      calc ∏ i ∈ Finset.univ.erase i₀, a i ≤ ∏ _i ∈ Finset.univ.erase i₀, K :=
            Finset.prod_le_prod (fun i _ => ha i) fun i hi => hoth i (by simp [hr, (Finset.mem_erase.1 hi).1.symm])
        _ = K ^ (m - 1) := by simp
    have hpow : K ^ (m - 1) ≤ K ^ m := pow_le_pow_right₀ hK (Nat.sub_le _ _)
    calc a i₀ * ∏ i ∈ Finset.univ.erase i₀, a i
        ≤ A₀ * K ^ m := mul_le_mul (hsp i₀ hr) (hrest.trans hpow) (Finset.prod_nonneg fun i _ => ha i) hA0
      _ = K ^ m * A₀ := mul_comm _ _

set_option maxHeartbeats 8000000 in
/-- Pointwise bound on Part A + Part B of `evalTermD (x + h₁) h₂ - evalTermD x h₂ - evalTermH x h₁ h₂`. -/
private theorem evalTermD_taylor_pointwise {m : ℕ}
    (Ta Tb : ContinuousMultilinearMap ℝ (fun _ : Fin m => Args P E q n) (Out n))
    (Ta1 Tb1 : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => Args P E q n) (Out n))
    (Ta2 : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 2) => Args P E q n) (Out n))
    (Δg h10 h20 h20' d2 : Args P E q n) (v w1 w2 : Fin m → Args P E q n)
    {C B K0 εA εt nh1 nh2 : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hK0 : 1 ≤ K0) (hBK0 : B ≤ K0)
    (hεA : 0 ≤ εA) (hεt : 0 ≤ εt) (hnh1_0 : 0 ≤ nh1) (hnh1_1 : nh1 ≤ 1) (hnh2_0 : 0 ≤ nh2)
    (hTb : ‖Tb‖ ≤ C) (hTa1 : ‖Ta1‖ ≤ C) (hTb1 : ‖Tb1‖ ≤ C) (hTa2 : ‖Ta2‖ ≤ C)
    (hTsub : ‖Tb - Ta‖ ≤ C * B * nh1) (hT1sub : ‖Tb1 - Ta1‖ ≤ C * B * nh1)
    (hTtay : ‖Tb - Ta - Ta1.curryLeft Δg‖ ≤ εA * B * nh1)
    (hT1tay : ‖Tb1 - Ta1 - Ta2.curryLeft Δg‖ ≤ εA * B * nh1)
    (hr10 : ‖Δg - h10‖ ≤ B * nh1 ^ 2)
    (hh20 : ‖h20‖ ≤ K0 * nh2)
    (hh20_sub : ‖h20' - h20‖ ≤ B * nh1 * nh2)
    (hr20 : ‖h20' - h20 - d2‖ ≤ εt * nh1 * nh2)
    (r₀ : Option (Fin m))
    (hother_v : ∀ i : Fin m, r₀ ≠ some i → ‖v i‖ ≤ K0)
    (hother_w1 : ∀ i : Fin m, r₀ ≠ some i → ‖w1 i‖ ≤ K0 * nh1)
    (hother_w2 : ∀ i : Fin m, r₀ ≠ some i → ‖w2 i‖ ≤ K0 * nh2) :
    ‖(Tb1 (Fin.cons h20' (v + w1)) + ∑ r : Fin m, Tb (Function.update (v + w1) r (w2 r))) -
      (Ta1 (Fin.cons h20 v) + ∑ r : Fin m, Ta (Function.update v r (w2 r))) -
      (Ta2 (Fin.cons h10 (Fin.cons h20 v)) + Ta1 (Fin.cons d2 v) +
        (∑ r : Fin m, Ta1 (Fin.cons h20 (Function.update v r (w1 r)))) +
        (∑ r : Fin m, Ta1 (Fin.cons h10 (Function.update v r (w2 r)))) +
        (∑ r : Fin m, ∑ s ∈ Finset.univ.erase r, Ta (Function.update (Function.update v r (w2 r)) s (w1 s))))‖ ≤
      ((εA * B * (m + 1) + εt * C + (2 * C * B * (m + 1) ^ 2 + C * (m + 1) ^ 3) * nh1) * (2 * K0) ^ (m + 1)) *
        Option.elim r₀ (nh1 * nh2) (fun i₀ => nh1 * nh2 * ‖v i₀‖ + nh2 * ‖w1 i₀‖ + nh1 * ‖w2 i₀‖) := by
  set G : ℝ := Option.elim r₀ (nh1 * nh2) (fun i₀ => nh1 * nh2 * ‖v i₀‖ + nh2 * ‖w1 i₀‖ + nh1 * ‖w2 i₀‖)
  have hG_nn : 0 ≤ G := by cases r₀ <;> dsimp only [G, Option.elim] <;> positivity
  have h2K0_ge1 : 1 ≤ 2 * K0 := by linarith
  have hK0_nn : 0 ≤ K0 := by linarith
  -- Split into Part A + ∑_r Part B_r
  have hsplit : (Tb1 (Fin.cons h20' (v + w1)) + ∑ r : Fin m, Tb (Function.update (v + w1) r (w2 r))) -
      (Ta1 (Fin.cons h20 v) + ∑ r : Fin m, Ta (Function.update v r (w2 r))) -
      (Ta2 (Fin.cons h10 (Fin.cons h20 v)) + Ta1 (Fin.cons d2 v) +
        (∑ r : Fin m, Ta1 (Fin.cons h20 (Function.update v r (w1 r)))) +
        (∑ r : Fin m, Ta1 (Fin.cons h10 (Function.update v r (w2 r)))) +
        (∑ r : Fin m, ∑ s ∈ Finset.univ.erase r, Ta (Function.update (Function.update v r (w2 r)) s (w1 s)))) =
      (Tb1 (Fin.cons h20' (v + w1)) - Ta1 (Fin.cons h20 v) -
        (Ta2 (Fin.cons h10 (Fin.cons h20 v)) + Ta1 (Fin.cons d2 v) +
          ∑ r : Fin m, Ta1 (Fin.cons h20 (Function.update v r (w1 r))))) +
      ∑ r : Fin m, (Tb (Function.update (v + w1) r (w2 r)) - Ta (Function.update v r (w2 r)) -
        (Ta1 (Fin.cons h10 (Function.update v r (w2 r))) +
          ∑ s ∈ Finset.univ.erase r, Ta (Function.update (Function.update v r (w2 r)) s (w1 s)))) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]; abel
  rw [hsplit]
  -- Useful product bounds
  have hv_le : nh1 * nh2 * ∏ i : Fin m, ‖v i‖ ≤ (2 * K0) ^ m * G := by
    cases hr : r₀ with
    | none =>
      have h1 := prod_option_bound none h2K0_ge1 (fun i => ‖v i‖) 0 (fun _ => norm_nonneg _) le_rfl
        (fun i _ => (hother_v i (by simp [hr])).trans (by linarith)) (fun _ h => by simp at h)
      simp only [Option.elim, mul_one] at h1; simp only [G, hr, Option.elim]
      calc nh1 * nh2 * ∏ i : Fin m, ‖v i‖ ≤ nh1 * nh2 * (2 * K0) ^ m := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 * K0) ^ m * (nh1 * nh2) := mul_comm _ _
    | some i₀ =>
      have h1 := prod_option_bound (some i₀) h2K0_ge1 (fun i => ‖v i‖) ‖v i₀‖ (fun _ => norm_nonneg _) (norm_nonneg _)
        (fun i hi => (hother_v i (by simpa [hr] using hi)).trans (by linarith))
        (fun j hj => by have : j = i₀ := (Option.some.inj hj).symm; subst this; exact le_rfl)
      simp only [G, hr, Option.elim]
      calc nh1 * nh2 * ∏ i : Fin m, ‖v i‖
          ≤ nh1 * nh2 * ((2 * K0) ^ m * ‖v i₀‖) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 * K0) ^ m * (nh1 * nh2 * ‖v i₀‖) := by ring
        _ ≤ (2 * K0) ^ m * (nh1 * nh2 * ‖v i₀‖ + nh2 * ‖w1 i₀‖ + nh1 * ‖w2 i₀‖) :=
            mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hnh2_0 (norm_nonneg (w1 i₀)), mul_nonneg hnh1_0 (norm_nonneg (w2 i₀))]) (by positivity)
  have hu_mix : ∀ (j : ℕ) (i : Fin m), r₀ ≠ some i → ‖cmmMix v w1 j i‖ ≤ 2 * K0 := fun j i hi => by
    simp only [cmmMix]; split_ifs
    · calc ‖v i + w1 i‖ ≤ ‖v i‖ + ‖w1 i‖ := norm_add_le _ _
        _ ≤ K0 + K0 * nh1 := add_le_add (hother_v i hi) (hother_w1 i hi)
        _ ≤ 2 * K0 := by nlinarith
    · exact (hother_v i hi).trans (by linarith)
  have hupd_w1 : ∀ (j : ℕ) (r : Fin m),
      nh2 * ∏ i : Fin m, ‖Function.update (cmmMix v w1 j) r (w1 r) i‖ ≤ (2 * K0) ^ m * G := by
    intro j r
    cases hr : r₀ with
    | none =>
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r), Function.update_self]
      have hwr : ‖w1 r‖ ≤ (2 * K0) * nh1 := (hother_w1 r (by simp [hr])).trans (by nlinarith)
      have hrest : ∏ i ∈ Finset.univ.erase r, ‖Function.update (cmmMix v w1 j) r (w1 r) i‖ ≤ (2 * K0) ^ (m - 1) := by
        calc ∏ i ∈ Finset.univ.erase r, ‖Function.update (cmmMix v w1 j) r (w1 r) i‖
            ≤ ∏ _i ∈ Finset.univ.erase r, (2 * K0) :=
              Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => by
                rw [Function.update_of_ne (Finset.mem_erase.1 hi).1]; exact hu_mix j i (by simp [hr])
          _ = (2 * K0) ^ (m - 1) := by simp
      have hpow : (2 * K0) * (2 * K0) ^ (m - 1) = (2 * K0) ^ m := by
        rw [← pow_succ']; congr 1; have := Fin.pos r; omega
      simp only [G, hr, Option.elim]
      calc nh2 * (‖w1 r‖ * ∏ i ∈ Finset.univ.erase r, ‖Function.update (cmmMix v w1 j) r (w1 r) i‖)
          ≤ nh2 * (((2 * K0) * nh1) * (2 * K0) ^ (m - 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hwr hrest (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)) hnh2_0
        _ = ((2 * K0) * (2 * K0) ^ (m - 1)) * (nh1 * nh2) := by ring
        _ = (2 * K0) ^ m * (nh1 * nh2) := by rw [hpow]
    | some i₀ =>
      by_cases hir : r = i₀
      · subst hir
        have h1 := prod_option_bound (some r) h2K0_ge1 (fun i => ‖Function.update (cmmMix v w1 j) r (w1 r) i‖)
          ‖w1 r‖ (fun _ => norm_nonneg _) (norm_nonneg _)
          (fun i hi => by
            have hne : i ≠ r := fun h => hi (by simp [h])
            dsimp only; rw [Function.update_of_ne hne]; exact hu_mix j i (by simpa [hr] using hi))
          (fun l hl => by have : l = r := (Option.some.inj hl).symm; subst this; simp)
        simp only [G, hr, Option.elim]
        calc nh2 * ∏ i : Fin m, ‖Function.update (cmmMix v w1 j) r (w1 r) i‖
            ≤ nh2 * ((2 * K0) ^ m * ‖w1 r‖) := mul_le_mul_of_nonneg_left h1 hnh2_0
          _ = (2 * K0) ^ m * (nh2 * ‖w1 r‖) := by ring
          _ ≤ (2 * K0) ^ m * (nh1 * nh2 * ‖v r‖ + nh2 * ‖w1 r‖ + nh1 * ‖w2 r‖) :=
              mul_le_mul_of_nonneg_left (by linarith [mul_nonneg (mul_nonneg hnh1_0 hnh2_0) (norm_nonneg (v r)), mul_nonneg hnh1_0 (norm_nonneg (w2 r))]) (by positivity)
      · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), Function.update_of_ne (Ne.symm hir)]
        have hr_in : r ∈ Finset.univ.erase i₀ := Finset.mem_erase.2 ⟨hir, Finset.mem_univ r⟩
        rw [← Finset.mul_prod_erase _ _ hr_in, Function.update_self]
        have hwr : ‖w1 r‖ ≤ (2 * K0) * nh1 := (hother_w1 r (by simp [hr, Ne.symm hir])).trans (by nlinarith)
        have hui0 : ‖cmmMix v w1 j i₀‖ ≤ ‖v i₀‖ + ‖w1 i₀‖ := by
          simp only [cmmMix]; split_ifs
          · exact norm_add_le _ _
          · linarith [norm_nonneg (w1 i₀)]
        have hrest : ∏ i ∈ (Finset.univ.erase i₀).erase r, ‖Function.update (cmmMix v w1 j) r (w1 r) i‖ ≤ (2 * K0) ^ (m - 2) := by
          calc ∏ i ∈ (Finset.univ.erase i₀).erase r, ‖Function.update (cmmMix v w1 j) r (w1 r) i‖
              ≤ ∏ _i ∈ (Finset.univ.erase i₀).erase r, (2 * K0) :=
                Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => by
                  have hne_r := (Finset.mem_erase.1 hi).1
                  have hne_i0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
                  rw [Function.update_of_ne hne_r]; exact hu_mix j i (by simp [hr, hne_i0.symm])
            _ = (2 * K0) ^ (m - 2) := by
                rw [Finset.prod_const, Finset.card_erase_of_mem hr_in, Finset.card_erase_of_mem (Finset.mem_univ i₀),
                  Finset.card_univ, Fintype.card_fin]; rfl
        have hpow : (2 * K0) * (2 * K0) ^ (m - 2) ≤ (2 * K0) ^ m := by
          rw [← pow_succ']; exact pow_le_pow_right₀ h2K0_ge1 (by omega)
        have hG_le : nh1 * nh2 * (‖v i₀‖ + ‖w1 i₀‖) ≤ G := by
          simp only [G, hr, Option.elim]
          have h1 : nh1 * (nh2 * ‖w1 i₀‖) ≤ nh2 * ‖w1 i₀‖ := mul_le_of_le_one_left (by positivity) hnh1_1
          linarith [mul_nonneg hnh1_0 (norm_nonneg (w2 i₀))]
        calc nh2 * (‖cmmMix v w1 j i₀‖ * (‖w1 r‖ * ∏ i ∈ (Finset.univ.erase i₀).erase r, ‖Function.update (cmmMix v w1 j) r (w1 r) i‖))
            ≤ nh2 * ((‖v i₀‖ + ‖w1 i₀‖) * (((2 * K0) * nh1) * (2 * K0) ^ (m - 2))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hui0 (mul_le_mul hwr hrest (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity))
                (by positivity) (by positivity)) hnh2_0
          _ = ((2 * K0) * (2 * K0) ^ (m - 2)) * (nh1 * nh2 * (‖v i₀‖ + ‖w1 i₀‖)) := by ring
          _ ≤ (2 * K0) ^ m * G := mul_le_mul hpow hG_le (by positivity) (by positivity)
  have hupd_w1_2 : ∀ (j : ℕ) (r s : Fin m), s ≠ r →
      nh2 * ∏ i : Fin m, ‖Function.update (Function.update (cmmMix v w1 j) r (w1 r)) s (w1 s) i‖ ≤
        nh1 * (2 * K0) ^ m * G := by
    intro j r s hsr
    let u := Function.update (Function.update (cmmMix v w1 j) r (w1 r)) s (w1 s)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
    have hr_in : r ∈ Finset.univ.erase s := Finset.mem_erase.2 ⟨hsr.symm, Finset.mem_univ r⟩
    rw [← Finset.mul_prod_erase _ _ hr_in]
    have hus : u s = w1 s := by simp [u]
    have hur : u r = w1 r := by simp [u, Function.update_of_ne hsr.symm]
    change nh2 * (‖u s‖ * (‖u r‖ * ∏ i ∈ (Finset.univ.erase s).erase r, ‖u i‖)) ≤ _
    rw [hus, hur]
    cases hr : r₀ with
    | none =>
      have hws : ‖w1 s‖ ≤ (2 * K0) * nh1 := (hother_w1 s (by simp [hr])).trans (by nlinarith)
      have hwr : ‖w1 r‖ ≤ (2 * K0) * nh1 := (hother_w1 r (by simp [hr])).trans (by nlinarith)
      have hrest : ∏ i ∈ (Finset.univ.erase s).erase r, ‖u i‖ ≤ (2 * K0) ^ (m - 2) := by
        calc ∏ i ∈ (Finset.univ.erase s).erase r, ‖u i‖
            ≤ ∏ _i ∈ (Finset.univ.erase s).erase r, (2 * K0) :=
              Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => by
                have hne_r := (Finset.mem_erase.1 hi).1
                have hne_s := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
                simp only [u, Function.update_of_ne hne_s, Function.update_of_ne hne_r]
                exact hu_mix j i (by simp [hr])
          _ = (2 * K0) ^ (m - 2) := by
              rw [Finset.prod_const, Finset.card_erase_of_mem hr_in, Finset.card_erase_of_mem (Finset.mem_univ s),
                Finset.card_univ, Fintype.card_fin]; rfl
      have hpow : (2 * K0) * (2 * K0) * (2 * K0) ^ (m - 2) ≤ (2 * K0) ^ m := by
        rw [mul_assoc, ← pow_succ', ← pow_succ']; exact pow_le_pow_right₀ h2K0_ge1 (by omega)
      simp only [G, hr, Option.elim]
      calc nh2 * (‖w1 s‖ * (‖w1 r‖ * ∏ i ∈ (Finset.univ.erase s).erase r, ‖u i‖))
          ≤ nh2 * (((2 * K0) * nh1) * (((2 * K0) * nh1) * (2 * K0) ^ (m - 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hws (mul_le_mul hwr hrest (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity))
              (by positivity) (by positivity)) hnh2_0
        _ = nh1 * ((2 * K0) * (2 * K0) * (2 * K0) ^ (m - 2)) * (nh1 * nh2) := by ring
        _ ≤ nh1 * (2 * K0) ^ m * (nh1 * nh2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hnh1_0) (by positivity)
    | some i₀ =>
      by_cases hi0s : i₀ = s
      · subst hi0s
        have hwr : ‖w1 r‖ ≤ (2 * K0) * nh1 := (hother_w1 r (by simp [hr, hsr])).trans (by nlinarith)
        have hrest : ∏ i ∈ (Finset.univ.erase i₀).erase r, ‖u i‖ ≤ (2 * K0) ^ (m - 2) := by
          calc ∏ i ∈ (Finset.univ.erase i₀).erase r, ‖u i‖ ≤ ∏ _i ∈ (Finset.univ.erase i₀).erase r, (2 * K0) :=
                Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => by
                  have hne_r := (Finset.mem_erase.1 hi).1
                  have hne_s := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
                  simp only [u, Function.update_of_ne hne_s, Function.update_of_ne hne_r]
                  exact hu_mix j i (by simp [hr, hne_s.symm])
            _ = (2 * K0) ^ (m - 2) := by
                rw [Finset.prod_const, Finset.card_erase_of_mem hr_in, Finset.card_erase_of_mem (Finset.mem_univ i₀),
                  Finset.card_univ, Fintype.card_fin]; rfl
        have hpow : (2 * K0) * (2 * K0) ^ (m - 2) ≤ (2 * K0) ^ m := by
          rw [← pow_succ']; exact pow_le_pow_right₀ h2K0_ge1 (by omega)
        simp only [G, hr, Option.elim]
        calc nh2 * (‖w1 i₀‖ * (‖w1 r‖ * ∏ i ∈ (Finset.univ.erase i₀).erase r, ‖u i‖))
            ≤ nh2 * (‖w1 i₀‖ * (((2 * K0) * nh1) * (2 * K0) ^ (m - 2))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul hwr hrest (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)) (norm_nonneg _)) hnh2_0
          _ = nh1 * ((2 * K0) * (2 * K0) ^ (m - 2)) * (nh2 * ‖w1 i₀‖) := by ring
          _ ≤ nh1 * (2 * K0) ^ m * (nh1 * nh2 * ‖v i₀‖ + nh2 * ‖w1 i₀‖ + nh1 * ‖w2 i₀‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpow hnh1_0) (by linarith [mul_nonneg (mul_nonneg hnh1_0 hnh2_0) (norm_nonneg (v i₀)), mul_nonneg hnh1_0 (norm_nonneg (w2 i₀))]) (by positivity) (by positivity)
      · by_cases hi0r : i₀ = r
        · subst hi0r
          have hws : ‖w1 s‖ ≤ (2 * K0) * nh1 := (hother_w1 s (by simp [hr, hi0s])).trans (by nlinarith)
          have hrest : ∏ i ∈ (Finset.univ.erase s).erase i₀, ‖u i‖ ≤ (2 * K0) ^ (m - 2) := by
            calc ∏ i ∈ (Finset.univ.erase s).erase i₀, ‖u i‖ ≤ ∏ _i ∈ (Finset.univ.erase s).erase i₀, (2 * K0) :=
                  Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => by
                    have hne_r := (Finset.mem_erase.1 hi).1
                    have hne_s := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
                    simp only [u, Function.update_of_ne hne_s, Function.update_of_ne hne_r]
                    exact hu_mix j i (by simp [hr, hne_r.symm])
              _ = (2 * K0) ^ (m - 2) := by
                  rw [Finset.prod_const, Finset.card_erase_of_mem hr_in, Finset.card_erase_of_mem (Finset.mem_univ s),
                    Finset.card_univ, Fintype.card_fin]; rfl
          have hpow : (2 * K0) * (2 * K0) ^ (m - 2) ≤ (2 * K0) ^ m := by
            rw [← pow_succ']; exact pow_le_pow_right₀ h2K0_ge1 (by omega)
          simp only [G, hr, Option.elim]
          calc nh2 * (‖w1 s‖ * (‖w1 i₀‖ * ∏ i ∈ (Finset.univ.erase s).erase i₀, ‖u i‖))
              ≤ nh2 * (((2 * K0) * nh1) * (‖w1 i₀‖ * (2 * K0) ^ (m - 2))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hws (mul_le_mul_of_nonneg_left hrest (norm_nonneg _)) (by positivity) (by positivity)) hnh2_0
            _ = nh1 * ((2 * K0) * (2 * K0) ^ (m - 2)) * (nh2 * ‖w1 i₀‖) := by ring
            _ ≤ nh1 * (2 * K0) ^ m * (nh1 * nh2 * ‖v i₀‖ + nh2 * ‖w1 i₀‖ + nh1 * ‖w2 i₀‖) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hpow hnh1_0) (by linarith [mul_nonneg (mul_nonneg hnh1_0 hnh2_0) (norm_nonneg (v i₀)), mul_nonneg hnh1_0 (norm_nonneg (w2 i₀))]) (by positivity) (by positivity)
        · have hi0_in : i₀ ∈ (Finset.univ.erase s).erase r :=
            Finset.mem_erase.2 ⟨hi0r, Finset.mem_erase.2 ⟨hi0s, Finset.mem_univ i₀⟩⟩
          rw [← Finset.mul_prod_erase _ _ hi0_in]
          have hws : ‖w1 s‖ ≤ (2 * K0) * nh1 := (hother_w1 s (by simp [hr, hi0s])).trans (by nlinarith)
          have hwr : ‖w1 r‖ ≤ (2 * K0) * nh1 := (hother_w1 r (by simp [hr, hi0r])).trans (by nlinarith)
          have hui0 : ‖u i₀‖ ≤ ‖v i₀‖ + ‖w1 i₀‖ := by
            simp only [u, Function.update_of_ne hi0s, Function.update_of_ne hi0r, cmmMix]
            split_ifs
            · exact norm_add_le _ _
            · linarith [norm_nonneg (w1 i₀)]
          have hrest : ∏ i ∈ ((Finset.univ.erase s).erase r).erase i₀, ‖u i‖ ≤ (2 * K0) ^ (m - 3) := by
            calc ∏ i ∈ ((Finset.univ.erase s).erase r).erase i₀, ‖u i‖
                ≤ ∏ _i ∈ ((Finset.univ.erase s).erase r).erase i₀, (2 * K0) :=
                  Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => by
                    have hne_i0 := (Finset.mem_erase.1 hi).1
                    have hne_r := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
                    have hne_s := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).2).1
                    simp only [u, Function.update_of_ne hne_s, Function.update_of_ne hne_r]
                    exact hu_mix j i (by simp [hr, hne_i0.symm])
              _ = (2 * K0) ^ (m - 3) := by
                  rw [Finset.prod_const, Finset.card_erase_of_mem hi0_in,
                    Finset.card_erase_of_mem hr_in, Finset.card_erase_of_mem (Finset.mem_univ s),
                    Finset.card_univ, Fintype.card_fin]; rfl
          have hpow : (2 * K0) * (2 * K0) * (2 * K0) ^ (m - 3) ≤ (2 * K0) ^ m := by
            rw [mul_assoc, ← pow_succ', ← pow_succ']; exact pow_le_pow_right₀ h2K0_ge1 (by omega)
          have hG_le : nh1 * nh2 * (‖v i₀‖ + ‖w1 i₀‖) ≤ G := by
            simp only [G, hr, Option.elim]
            have h1 : nh1 * (nh2 * ‖w1 i₀‖) ≤ nh2 * ‖w1 i₀‖ := mul_le_of_le_one_left (by positivity) hnh1_1
            linarith [mul_nonneg hnh1_0 (norm_nonneg (w2 i₀))]
          calc nh2 * (‖w1 s‖ * (‖w1 r‖ * (‖u i₀‖ * ∏ i ∈ ((Finset.univ.erase s).erase r).erase i₀, ‖u i‖)))
              ≤ nh2 * (((2 * K0) * nh1) * (((2 * K0) * nh1) * ((‖v i₀‖ + ‖w1 i₀‖) * (2 * K0) ^ (m - 3)))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hws (mul_le_mul hwr (mul_le_mul hui0 hrest (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity))
                  (by positivity) (by positivity)) (by positivity) (by positivity)) hnh2_0
            _ = nh1 * ((2 * K0) * (2 * K0) * (2 * K0) ^ (m - 3)) * (nh1 * nh2 * (‖v i₀‖ + ‖w1 i₀‖)) := by ring
            _ ≤ nh1 * (2 * K0) ^ m * G :=
                mul_le_mul (mul_le_mul_of_nonneg_left hpow hnh1_0) hG_le (by positivity) (by positivity)
  -- Bound Part A (7 pieces)
  have hPartA : ‖Tb1 (Fin.cons h20' (v + w1)) - Ta1 (Fin.cons h20 v) -
      (Ta2 (Fin.cons h10 (Fin.cons h20 v)) + Ta1 (Fin.cons d2 v) +
        ∑ r : Fin m, Ta1 (Fin.cons h20 (Function.update v r (w1 r))))‖ ≤
      (εA * B + εt * C + (2 * C * B + m * C * B + m * C + m * m * C) * nh1) * (2 * K0) ^ (m + 1) * G := by
    rw [evalTermD_partA_decomp Ta1 Tb1 Ta2 Δg h10 h20 h20' d2 v w1]
    have hpow1 : K0 * (2 * K0) ^ m ≤ (2 * K0) ^ (m + 1) := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hpowB : B * (2 * K0) ^ m ≤ (2 * K0) ^ (m + 1) :=
      (mul_le_mul_of_nonneg_right hBK0 (by positivity)).trans hpow1
    have hpow0 : (2 * K0) ^ m ≤ (2 * K0) ^ (m + 1) :=
      pow_le_pow_right₀ h2K0_ge1 (Nat.le_succ m)
    have hA1 : ‖(Tb1 - Ta1 - Ta2.curryLeft Δg) (Fin.cons h20 v)‖ ≤ εA * B * (2 * K0) ^ (m + 1) * G := by
      have hA1_op : ‖(Tb1 - Ta1 - Ta2.curryLeft Δg) (Fin.cons h20 v)‖ ≤
          ‖Tb1 - Ta1 - Ta2.curryLeft Δg‖ * (‖h20‖ * ∏ i : Fin m, ‖v i‖) := by
        have hle := ContinuousMultilinearMap.le_opNorm (Tb1 - Ta1 - Ta2.curryLeft Δg) (Fin.cons h20 v)
        rw [Fin.prod_univ_succ] at hle
        simpa only [Fin.cons_zero, Fin.cons_succ] using hle
      calc ‖(Tb1 - Ta1 - Ta2.curryLeft Δg) (Fin.cons h20 v)‖
          ≤ ‖Tb1 - Ta1 - Ta2.curryLeft Δg‖ * (‖h20‖ * ∏ i : Fin m, ‖v i‖) := hA1_op
        _ ≤ (εA * B * nh1) * ((K0 * nh2) * ∏ i : Fin m, ‖v i‖) :=
            mul_le_mul hT1tay (mul_le_mul_of_nonneg_right hh20 (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (by positivity) (by positivity)
        _ = (εA * B * K0) * (nh1 * nh2 * ∏ i : Fin m, ‖v i‖) := by ring
        _ ≤ (εA * B * K0) * ((2 * K0) ^ m * G) := mul_le_mul_of_nonneg_left hv_le (by positivity)
        _ = (εA * B) * (K0 * (2 * K0) ^ m) * G := by ring
        _ ≤ (εA * B) * (2 * K0) ^ (m + 1) * G := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow1 (by positivity)) hG_nn
    have hA2 : ‖Ta2 (Fin.cons (Δg - h10) (Fin.cons h20 v))‖ ≤ C * B * nh1 * (2 * K0) ^ (m + 1) * G := by
      calc ‖Ta2 (Fin.cons (Δg - h10) (Fin.cons h20 v))‖
          ≤ ‖Ta2‖ * (‖Δg - h10‖ * (‖h20‖ * ∏ i : Fin m, ‖v i‖)) := by
            have := ContinuousMultilinearMap.le_opNorm Ta2 (Fin.cons (Δg - h10) (Fin.cons h20 v))
            rw [Fin.prod_univ_succ, Fin.prod_univ_succ] at this; simpa using this
        _ ≤ C * ((B * nh1 ^ 2) * ((K0 * nh2) * ∏ i : Fin m, ‖v i‖)) :=
            mul_le_mul hTa2 (mul_le_mul hr10 (mul_le_mul_of_nonneg_right hh20 (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (by positivity) (by positivity)) (by positivity) hC
        _ = (C * B * nh1 * K0) * (nh1 * nh2 * ∏ i : Fin m, ‖v i‖) := by ring
        _ ≤ (C * B * nh1 * K0) * ((2 * K0) ^ m * G) := mul_le_mul_of_nonneg_left hv_le (by positivity)
        _ = (C * B * nh1) * (K0 * (2 * K0) ^ m) * G := by ring
        _ ≤ (C * B * nh1) * (2 * K0) ^ (m + 1) * G := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow1 (by positivity)) hG_nn
    have hA3 : ‖Ta1 (Fin.cons (h20' - h20 - d2) v)‖ ≤ εt * C * (2 * K0) ^ (m + 1) * G := by
      calc ‖Ta1 (Fin.cons (h20' - h20 - d2) v)‖
          ≤ ‖Ta1‖ * (‖h20' - h20 - d2‖ * ∏ i : Fin m, ‖v i‖) := by
            have := ContinuousMultilinearMap.le_opNorm Ta1 (Fin.cons (h20' - h20 - d2) v)
            rw [Fin.prod_univ_succ] at this; simpa using this
        _ ≤ C * ((εt * nh1 * nh2) * ∏ i : Fin m, ‖v i‖) :=
            mul_le_mul hTa1 (mul_le_mul_of_nonneg_right hr20 (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (by positivity) hC
        _ = (εt * C) * (nh1 * nh2 * ∏ i : Fin m, ‖v i‖) := by ring
        _ ≤ (εt * C) * ((2 * K0) ^ m * G) := mul_le_mul_of_nonneg_left hv_le (by positivity)
        _ ≤ (εt * C) * ((2 * K0) ^ (m + 1) * G) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow0 hG_nn) (by positivity)
        _ = εt * C * (2 * K0) ^ (m + 1) * G := by ring
    have hA4 : ‖(Tb1 - Ta1) (Fin.cons (h20' - h20) v)‖ ≤ C * B * nh1 * (2 * K0) ^ (m + 1) * G := by
      calc ‖(Tb1 - Ta1) (Fin.cons (h20' - h20) v)‖
          ≤ ‖Tb1 - Ta1‖ * (‖h20' - h20‖ * ∏ i : Fin m, ‖v i‖) := by
            have := ContinuousMultilinearMap.le_opNorm (Tb1 - Ta1) (Fin.cons (h20' - h20) v)
            rw [Fin.prod_univ_succ] at this; simpa using this
        _ ≤ (C * B * nh1) * ((B * nh1 * nh2) * ∏ i : Fin m, ‖v i‖) :=
            mul_le_mul hT1sub (mul_le_mul_of_nonneg_right hh20_sub (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (by positivity) (by positivity)
        _ = (C * B * nh1 * B) * (nh1 * nh2 * ∏ i : Fin m, ‖v i‖) := by ring
        _ ≤ (C * B * nh1 * B) * ((2 * K0) ^ m * G) := mul_le_mul_of_nonneg_left hv_le (by positivity)
        _ = (C * B * nh1) * (B * (2 * K0) ^ m) * G := by ring
        _ ≤ (C * B * nh1) * (2 * K0) ^ (m + 1) * G := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowB (by positivity)) hG_nn
    have hA5 : ‖∑ r : Fin m, (Tb1 - Ta1) (Fin.cons h20 (Function.update v r (w1 r)))‖ ≤
        m * C * B * nh1 * (2 * K0) ^ (m + 1) * G := by
      calc ‖∑ r : Fin m, (Tb1 - Ta1) (Fin.cons h20 (Function.update v r (w1 r)))‖
          ≤ ∑ r : Fin m, ‖(Tb1 - Ta1) (Fin.cons h20 (Function.update v r (w1 r)))‖ := norm_sum_le _ _
        _ ≤ ∑ _r : Fin m, (C * B * nh1 * (2 * K0) ^ (m + 1) * G) := by
            refine Finset.sum_le_sum fun r _ => ?_
            have h0 := hupd_w1 0 r; rw [cmmMix_zero] at h0
            calc ‖(Tb1 - Ta1) (Fin.cons h20 (Function.update v r (w1 r)))‖
                ≤ ‖Tb1 - Ta1‖ * (‖h20‖ * ∏ i : Fin m, ‖Function.update v r (w1 r) i‖) := by
                  have := ContinuousMultilinearMap.le_opNorm (Tb1 - Ta1) (Fin.cons h20 (Function.update v r (w1 r)))
                  rw [Fin.prod_univ_succ] at this; simpa using this
              _ ≤ (C * B * nh1) * ((K0 * nh2) * ∏ i : Fin m, ‖Function.update v r (w1 r) i‖) :=
                  mul_le_mul hT1sub (mul_le_mul_of_nonneg_right hh20 (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (by positivity) (by positivity)
              _ = (C * B * nh1 * K0) * (nh2 * ∏ i : Fin m, ‖Function.update v r (w1 r) i‖) := by ring
              _ ≤ (C * B * nh1 * K0) * ((2 * K0) ^ m * G) := mul_le_mul_of_nonneg_left h0 (by positivity)
              _ = (C * B * nh1) * (K0 * (2 * K0) ^ m) * G := by ring
              _ ≤ (C * B * nh1) * (2 * K0) ^ (m + 1) * G := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow1 (by positivity)) hG_nn
        _ = m * C * B * nh1 * (2 * K0) ^ (m + 1) * G := by simp [mul_assoc]
    have hA6 : ‖∑ r : Fin m, Tb1 (Fin.cons (h20' - h20) (Function.update (cmmMix v w1 r.val) r (w1 r)))‖ ≤
        m * C * nh1 * (2 * K0) ^ (m + 1) * G := by
      calc ‖∑ r : Fin m, Tb1 (Fin.cons (h20' - h20) (Function.update (cmmMix v w1 r.val) r (w1 r)))‖
          ≤ ∑ r : Fin m, ‖Tb1 (Fin.cons (h20' - h20) (Function.update (cmmMix v w1 r.val) r (w1 r)))‖ := norm_sum_le _ _
        _ ≤ ∑ _r : Fin m, (C * nh1 * (2 * K0) ^ (m + 1) * G) := by
            refine Finset.sum_le_sum fun r _ => ?_
            calc ‖Tb1 (Fin.cons (h20' - h20) (Function.update (cmmMix v w1 r.val) r (w1 r)))‖
                ≤ ‖Tb1‖ * (‖h20' - h20‖ * ∏ i : Fin m, ‖Function.update (cmmMix v w1 r.val) r (w1 r) i‖) := by
                  have := ContinuousMultilinearMap.le_opNorm Tb1 (Fin.cons (h20' - h20) (Function.update (cmmMix v w1 r.val) r (w1 r)))
                  rw [Fin.prod_univ_succ] at this; simpa using this
              _ ≤ C * ((B * nh1 * nh2) * ∏ i : Fin m, ‖Function.update (cmmMix v w1 r.val) r (w1 r) i‖) :=
                  mul_le_mul hTb1 (mul_le_mul_of_nonneg_right hh20_sub (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (by positivity) hC
              _ = (C * nh1 * B) * (nh2 * ∏ i : Fin m, ‖Function.update (cmmMix v w1 r.val) r (w1 r) i‖) := by ring
              _ ≤ (C * nh1 * B) * ((2 * K0) ^ m * G) := mul_le_mul_of_nonneg_left (hupd_w1 r.val r) (by positivity)
              _ = (C * nh1) * (B * (2 * K0) ^ m) * G := by ring
              _ ≤ (C * nh1) * (2 * K0) ^ (m + 1) * G := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowB (by positivity)) hG_nn
        _ = m * C * nh1 * (2 * K0) ^ (m + 1) * G := by simp [mul_assoc]
    have hA7 : ‖∑ r : Fin m, ∑ s ∈ Finset.univ.filter (fun s : Fin m => s.val < r.val),
        Tb1 (Fin.cons h20 (Function.update (Function.update (cmmMix v w1 s.val) r (w1 r)) s (w1 s)))‖ ≤
        m * m * C * nh1 * (2 * K0) ^ (m + 1) * G := by
      calc ‖∑ r : Fin m, ∑ s ∈ Finset.univ.filter (fun s : Fin m => s.val < r.val),
              Tb1 (Fin.cons h20 (Function.update (Function.update (cmmMix v w1 s.val) r (w1 r)) s (w1 s)))‖
          ≤ ∑ r : Fin m, ∑ s ∈ Finset.univ.filter (fun s : Fin m => s.val < r.val),
              ‖Tb1 (Fin.cons h20 (Function.update (Function.update (cmmMix v w1 s.val) r (w1 r)) s (w1 s)))‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
        _ ≤ ∑ _r : Fin m, ∑ _s ∈ Finset.univ.filter (fun s : Fin m => s.val < _r.val),
              (C * nh1 * (2 * K0) ^ (m + 1) * G) := by
            refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s hs => ?_
            have hsr : s ≠ r := fun h => by have := (Finset.mem_filter.1 hs).2; rw [h] at this; exact lt_irrefl _ this
            calc ‖Tb1 (Fin.cons h20 (Function.update (Function.update (cmmMix v w1 s.val) r (w1 r)) s (w1 s)))‖
                ≤ ‖Tb1‖ * (‖h20‖ * ∏ i : Fin m, ‖Function.update (Function.update (cmmMix v w1 s.val) r (w1 r)) s (w1 s) i‖) := by
                  have := ContinuousMultilinearMap.le_opNorm Tb1 (Fin.cons h20 (Function.update (Function.update (cmmMix v w1 s.val) r (w1 r)) s (w1 s)))
                  rw [Fin.prod_univ_succ] at this; simpa using this
              _ ≤ C * ((K0 * nh2) * ∏ i : Fin m, ‖Function.update (Function.update (cmmMix v w1 s.val) r (w1 r)) s (w1 s) i‖) :=
                  mul_le_mul hTb1 (mul_le_mul_of_nonneg_right hh20 (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (by positivity) hC
              _ = (C * K0) * (nh2 * ∏ i : Fin m, ‖Function.update (Function.update (cmmMix v w1 s.val) r (w1 r)) s (w1 s) i‖) := by ring
              _ ≤ (C * K0) * (nh1 * (2 * K0) ^ m * G) := mul_le_mul_of_nonneg_left (hupd_w1_2 s.val r s hsr) (by positivity)
              _ = (C * nh1) * (K0 * (2 * K0) ^ m) * G := by ring
              _ ≤ (C * nh1) * (2 * K0) ^ (m + 1) * G := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow1 (by positivity)) hG_nn
        _ ≤ ∑ _r : Fin m, (m * (C * nh1 * (2 * K0) ^ (m + 1) * G)) := by
            refine Finset.sum_le_sum fun r _ => ?_
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)) (by positivity)
        _ = m * m * C * nh1 * (2 * K0) ^ (m + 1) * G := by simp [mul_assoc]
    have htri : ∀ a1 a2 a3 a4 a5 a6 a7 : Out n,
        ‖a1 + a2 + a3 + a4 + a5 + a6 + a7‖ ≤ ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖a4‖ + ‖a5‖ + ‖a6‖ + ‖a7‖ := fun a1 a2 a3 a4 a5 a6 a7 => by
      linarith [norm_add_le (a1 + a2 + a3 + a4 + a5 + a6) a7, norm_add_le (a1 + a2 + a3 + a4 + a5) a6,
        norm_add_le (a1 + a2 + a3 + a4) a5, norm_add_le (a1 + a2 + a3) a4, norm_add_le (a1 + a2) a3, norm_add_le a1 a2]
    refine (htri _ _ _ _ _ _ _).trans ?_
    linarith
  -- Bound Part B (for each `r : Fin m`, 4 pieces)
  have hPartB_r : ∀ r : Fin m,
      ‖Tb (Function.update (v + w1) r (w2 r)) - Ta (Function.update v r (w2 r)) -
        (Ta1 (Fin.cons h10 (Function.update v r (w2 r))) +
          ∑ s ∈ Finset.univ.erase r, Ta (Function.update (Function.update v r (w2 r)) s (w1 s)))‖ ≤
      (εA * B + (C * B + m * C * B + m * m * C) * nh1) * (2 * K0) ^ (m + 1) * G := by
    intro r
    rw [evalTermD_partB_decomp Ta Tb Ta1 Δg h10 v w1 w2 r]
    set v' := Function.update v r (w2 r)
    set w1' := Function.update w1 r 0
    have hpow0 : (2 * K0) ^ m ≤ (2 * K0) ^ (m + 1) := pow_le_pow_right₀ h2K0_ge1 (Nat.le_succ m)
    -- Product bound for `nh1 * ∏ ‖v' i‖`
    have hv'_le : nh1 * ∏ i : Fin m, ‖v' i‖ ≤ (2 * K0) ^ m * G := by
      cases hr : r₀ with
      | none =>
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
        have hvr : ‖v' r‖ ≤ (2 * K0) * nh2 := by simp [v']; exact (hother_w2 r (by simp [hr])).trans (by nlinarith)
        have hrest : ∏ i ∈ Finset.univ.erase r, ‖v' i‖ ≤ (2 * K0) ^ (m - 1) := by
          calc ∏ i ∈ Finset.univ.erase r, ‖v' i‖ ≤ ∏ _i ∈ Finset.univ.erase r, (2 * K0) :=
                Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => by
                  simp only [v', Function.update_of_ne (Finset.mem_erase.1 hi).1]; exact (hother_v i (by simp [hr])).trans (by linarith)
            _ = (2 * K0) ^ (m - 1) := by simp
        have hpow : (2 * K0) * (2 * K0) ^ (m - 1) = (2 * K0) ^ m := by rw [← pow_succ']; congr 1; have := Fin.pos r; omega
        simp only [G, hr, Option.elim]
        calc nh1 * (‖v' r‖ * ∏ i ∈ Finset.univ.erase r, ‖v' i‖)
            ≤ nh1 * (((2 * K0) * nh2) * (2 * K0) ^ (m - 1)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hvr hrest (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)) hnh1_0
          _ = ((2 * K0) * (2 * K0) ^ (m - 1)) * (nh1 * nh2) := by ring
          _ = (2 * K0) ^ m * (nh1 * nh2) := by rw [hpow]
      | some i₀ =>
        by_cases hir : r = i₀
        · subst hir
          have h1 := prod_option_bound (some r) h2K0_ge1 (fun i => ‖v' i‖) ‖w2 r‖ (fun _ => norm_nonneg _) (norm_nonneg _)
            (fun i hi => by have hne : i ≠ r := fun h => hi (by simp [h]); simp only [v', Function.update_of_ne hne]; exact (hother_v i (by simpa [hr] using hi)).trans (by linarith))
            (fun l hl => by have : l = r := (Option.some.inj hl).symm; subst this; simp [v'])
          simp only [G, hr, Option.elim]
          calc nh1 * ∏ i : Fin m, ‖v' i‖ ≤ nh1 * ((2 * K0) ^ m * ‖w2 r‖) := mul_le_mul_of_nonneg_left h1 hnh1_0
            _ = (2 * K0) ^ m * (nh1 * ‖w2 r‖) := by ring
            _ ≤ (2 * K0) ^ m * (nh1 * nh2 * ‖v r‖ + nh2 * ‖w1 r‖ + nh1 * ‖w2 r‖) :=
                mul_le_mul_of_nonneg_left (by linarith [mul_nonneg (mul_nonneg hnh1_0 hnh2_0) (norm_nonneg (v r)), mul_nonneg hnh2_0 (norm_nonneg (w1 r))]) (by positivity)
        · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
          have hr_in : r ∈ Finset.univ.erase i₀ := Finset.mem_erase.2 ⟨hir, Finset.mem_univ r⟩
          rw [← Finset.mul_prod_erase _ _ hr_in]
          have hvi0 : v' i₀ = v i₀ := Function.update_of_ne (Ne.symm hir) _ _
          have hvr : ‖v' r‖ ≤ (2 * K0) * nh2 := by simp [v']; exact (hother_w2 r (by simp [hr, Ne.symm hir])).trans (by nlinarith)
          have hrest : ∏ i ∈ (Finset.univ.erase i₀).erase r, ‖v' i‖ ≤ (2 * K0) ^ (m - 2) := by
            calc ∏ i ∈ (Finset.univ.erase i₀).erase r, ‖v' i‖ ≤ ∏ _i ∈ (Finset.univ.erase i₀).erase r, (2 * K0) :=
                  Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => by
                    have hne_r := (Finset.mem_erase.1 hi).1
                    have hne_i0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
                    simp only [v', Function.update_of_ne hne_r]; exact (hother_v i (by simp [hr, hne_i0.symm])).trans (by linarith)
              _ = (2 * K0) ^ (m - 2) := by
                  rw [Finset.prod_const, Finset.card_erase_of_mem hr_in, Finset.card_erase_of_mem (Finset.mem_univ i₀),
                    Finset.card_univ, Fintype.card_fin]; rfl
          have hpow : (2 * K0) * (2 * K0) ^ (m - 2) ≤ (2 * K0) ^ m := by
            rw [← pow_succ']; exact pow_le_pow_right₀ h2K0_ge1 (by omega)
          rw [hvi0]; simp only [G, hr, Option.elim]
          calc nh1 * (‖v i₀‖ * (‖v' r‖ * ∏ i ∈ (Finset.univ.erase i₀).erase r, ‖v' i‖))
              ≤ nh1 * (‖v i₀‖ * (((2 * K0) * nh2) * (2 * K0) ^ (m - 2))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul hvr hrest (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)) (norm_nonneg _)) hnh1_0
            _ = ((2 * K0) * (2 * K0) ^ (m - 2)) * (nh1 * nh2 * ‖v i₀‖) := by ring
            _ ≤ (2 * K0) ^ m * (nh1 * nh2 * ‖v i₀‖ + nh2 * ‖w1 i₀‖ + nh1 * ‖w2 i₀‖) :=
                mul_le_mul hpow (by linarith [mul_nonneg hnh2_0 (norm_nonneg (w1 i₀)), mul_nonneg hnh1_0 (norm_nonneg (w2 i₀))]) (by positivity) (by positivity)
    have hB1 : ‖(Tb - Ta - Ta1.curryLeft Δg) v'‖ ≤ εA * B * (2 * K0) ^ (m + 1) * G := by
      calc ‖(Tb - Ta - Ta1.curryLeft Δg) v'‖ ≤ ‖Tb - Ta - Ta1.curryLeft Δg‖ * ∏ i : Fin m, ‖v' i‖ := ContinuousMultilinearMap.le_opNorm _ _
        _ ≤ (εA * B * nh1) * ∏ i : Fin m, ‖v' i‖ := mul_le_mul_of_nonneg_right hTtay (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        _ = (εA * B) * (nh1 * ∏ i : Fin m, ‖v' i‖) := by ring
        _ ≤ (εA * B) * ((2 * K0) ^ m * G) := mul_le_mul_of_nonneg_left hv'_le (by positivity)
        _ ≤ (εA * B) * ((2 * K0) ^ (m + 1) * G) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow0 hG_nn) (by positivity)
        _ = εA * B * (2 * K0) ^ (m + 1) * G := by ring
    have hB2 : ‖Ta1 (Fin.cons (Δg - h10) v')‖ ≤ C * B * nh1 * (2 * K0) ^ (m + 1) * G := by
      calc ‖Ta1 (Fin.cons (Δg - h10) v')‖ ≤ ‖Ta1‖ * (‖Δg - h10‖ * ∏ i : Fin m, ‖v' i‖) := by
            have := ContinuousMultilinearMap.le_opNorm Ta1 (Fin.cons (Δg - h10) v')
            rw [Fin.prod_univ_succ] at this; simpa using this
        _ ≤ C * ((B * nh1 ^ 2) * ∏ i : Fin m, ‖v' i‖) :=
            mul_le_mul hTa1 (mul_le_mul_of_nonneg_right hr10 (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (by positivity) hC
        _ = (C * B * nh1) * (nh1 * ∏ i : Fin m, ‖v' i‖) := by ring
        _ ≤ (C * B * nh1) * ((2 * K0) ^ m * G) := mul_le_mul_of_nonneg_left hv'_le (by positivity)
        _ ≤ (C * B * nh1) * ((2 * K0) ^ (m + 1) * G) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow0 hG_nn) (by positivity)
        _ = C * B * nh1 * (2 * K0) ^ (m + 1) * G := by ring
    -- Helper: for `s ≠ r`, `∏ i, ‖Function.update v' s (w1' s) i‖ ≤ (2 * K0) ^ (m + 1) * G`
    -- Notice: for `s = r`, `w1' r = 0` so the whole term is `0`!
    have hB3 : ‖∑ s : Fin m, (Tb - Ta) (Function.update v' s (w1' s))‖ ≤
        m * C * B * nh1 * (2 * K0) ^ (m + 1) * G := by
      calc ‖∑ s : Fin m, (Tb - Ta) (Function.update v' s (w1' s))‖
          ≤ ∑ s : Fin m, ‖(Tb - Ta) (Function.update v' s (w1' s))‖ := norm_sum_le _ _
        _ ≤ ∑ _s : Fin m, (C * B * nh1 * (2 * K0) ^ (m + 1) * G) := by
            refine Finset.sum_le_sum fun s _ => ?_
            by_cases hsr : s = r
            · subst hsr
              have h0 : (Tb - Ta) (Function.update v' s (w1' s)) = 0 := by
                simp only [w1', Function.update_self]
                exact (Tb - Ta).map_coord_zero s (Function.update_self s 0 v')
              rw [h0, norm_zero]; positivity
            · have hprod_s : ∏ i : Fin m, ‖Function.update v' s (w1' s) i‖ ≤ (2 * K0) ^ (m + 1) * G := by
                -- Pull out `r` (has `w2 r`) and `s` (has `w1 s`)!
                rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
                have hs_in : s ∈ Finset.univ.erase r := Finset.mem_erase.2 ⟨hsr, Finset.mem_univ s⟩
                rw [← Finset.mul_prod_erase _ _ hs_in]
                have hur : Function.update v' s (w1' s) r = w2 r := by simp [v', Function.update_of_ne (Ne.symm hsr)]
                have hus : Function.update v' s (w1' s) s = w1 s := by simp [w1', Function.update_of_ne hsr]
                rw [hur, hus]
                cases hr : r₀ with
                | none =>
                  have hwr : ‖w2 r‖ ≤ (2 * K0) * nh2 := (hother_w2 r (by simp [hr])).trans (by nlinarith)
                  have hws : ‖w1 s‖ ≤ (2 * K0) * nh1 := (hother_w1 s (by simp [hr])).trans (by nlinarith)
                  have hrest : ∏ i ∈ (Finset.univ.erase r).erase s, ‖Function.update v' s (w1' s) i‖ ≤ (2 * K0) ^ (m - 2) := by
                    calc ∏ i ∈ (Finset.univ.erase r).erase s, ‖Function.update v' s (w1' s) i‖
                        ≤ ∏ _i ∈ (Finset.univ.erase r).erase s, (2 * K0) :=
                          Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => by
                            have hne_s := (Finset.mem_erase.1 hi).1
                            have hne_r := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
                            simp only [v', Function.update_of_ne hne_s, Function.update_of_ne hne_r]
                            exact (hother_v i (by simp [hr])).trans (by linarith)
                      _ = (2 * K0) ^ (m - 2) := by
                          rw [Finset.prod_const, Finset.card_erase_of_mem hs_in, Finset.card_erase_of_mem (Finset.mem_univ r),
                            Finset.card_univ, Fintype.card_fin]; rfl
                  have hpow : (2 * K0) * (2 * K0) * (2 * K0) ^ (m - 2) ≤ (2 * K0) ^ (m + 1) := by
                    rw [mul_assoc, ← pow_succ', ← pow_succ']; exact pow_le_pow_right₀ h2K0_ge1 (by omega)
                  simp only [G, hr, Option.elim]
                  calc ‖w2 r‖ * (‖w1 s‖ * ∏ i ∈ (Finset.univ.erase r).erase s, ‖Function.update v' s (w1' s) i‖)
                      ≤ ((2 * K0) * nh2) * (((2 * K0) * nh1) * (2 * K0) ^ (m - 2)) :=
                        mul_le_mul hwr (mul_le_mul hws hrest (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)) (by positivity) (by positivity)
                    _ = ((2 * K0) * (2 * K0) * (2 * K0) ^ (m - 2)) * (nh1 * nh2) := by ring
                    _ ≤ (2 * K0) ^ (m + 1) * (nh1 * nh2) := mul_le_mul_of_nonneg_right hpow (by positivity)
                | some i₀ =>
                  by_cases hi0r : i₀ = r
                  · subst hi0r
                    have hws : ‖w1 s‖ ≤ (2 * K0) * nh1 := (hother_w1 s (by simp [hr, Ne.symm hsr])).trans (by nlinarith)
                    have hrest : ∏ i ∈ (Finset.univ.erase i₀).erase s, ‖Function.update v' s (w1' s) i‖ ≤ (2 * K0) ^ (m - 2) := by
                      calc ∏ i ∈ (Finset.univ.erase i₀).erase s, ‖Function.update v' s (w1' s) i‖
                          ≤ ∏ _i ∈ (Finset.univ.erase i₀).erase s, (2 * K0) :=
                            Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => by
                              have hne_s := (Finset.mem_erase.1 hi).1
                              have hne_r := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
                              simp only [v', Function.update_of_ne hne_s, Function.update_of_ne hne_r]
                              exact (hother_v i (by simp [hr, hne_r.symm])).trans (by linarith)
                        _ = (2 * K0) ^ (m - 2) := by
                            rw [Finset.prod_const, Finset.card_erase_of_mem hs_in, Finset.card_erase_of_mem (Finset.mem_univ i₀),
                              Finset.card_univ, Fintype.card_fin]; rfl
                    have hpow : (2 * K0) * (2 * K0) ^ (m - 2) ≤ (2 * K0) ^ (m + 1) := by
                      rw [← pow_succ']; exact pow_le_pow_right₀ h2K0_ge1 (by omega)
                    simp only [G, hr, Option.elim]
                    calc ‖w2 i₀‖ * (‖w1 s‖ * ∏ i ∈ (Finset.univ.erase i₀).erase s, ‖Function.update v' s (w1' s) i‖)
                        ≤ ‖w2 i₀‖ * (((2 * K0) * nh1) * (2 * K0) ^ (m - 2)) :=
                          mul_le_mul_of_nonneg_left (mul_le_mul hws hrest (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)) (norm_nonneg _)
                      _ = ((2 * K0) * (2 * K0) ^ (m - 2)) * (nh1 * ‖w2 i₀‖) := by ring
                      _ ≤ (2 * K0) ^ (m + 1) * (nh1 * nh2 * ‖v i₀‖ + nh2 * ‖w1 i₀‖ + nh1 * ‖w2 i₀‖) :=
                          mul_le_mul hpow (by linarith [mul_nonneg (mul_nonneg hnh1_0 hnh2_0) (norm_nonneg (v i₀)), mul_nonneg hnh2_0 (norm_nonneg (w1 i₀))]) (by positivity) (by positivity)
                  · by_cases hi0s : i₀ = s
                    · subst hi0s
                      have hwr : ‖w2 r‖ ≤ (2 * K0) * nh2 := (hother_w2 r (by simp [hr, hsr])).trans (by nlinarith)
                      have hrest : ∏ i ∈ (Finset.univ.erase r).erase i₀, ‖Function.update v' i₀ (w1' i₀) i‖ ≤ (2 * K0) ^ (m - 2) := by
                        calc ∏ i ∈ (Finset.univ.erase r).erase i₀, ‖Function.update v' i₀ (w1' i₀) i‖
                            ≤ ∏ _i ∈ (Finset.univ.erase r).erase i₀, (2 * K0) :=
                              Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => by
                                have hne_s := (Finset.mem_erase.1 hi).1
                                have hne_r := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
                                simp only [v', Function.update_of_ne hne_s, Function.update_of_ne hne_r]
                                exact (hother_v i (by simp [hr, hne_s.symm])).trans (by linarith)
                          _ = (2 * K0) ^ (m - 2) := by
                              rw [Finset.prod_const, Finset.card_erase_of_mem hs_in, Finset.card_erase_of_mem (Finset.mem_univ r),
                                Finset.card_univ, Fintype.card_fin]; rfl
                      have hpow : (2 * K0) * (2 * K0) ^ (m - 2) ≤ (2 * K0) ^ (m + 1) := by
                        rw [← pow_succ']; exact pow_le_pow_right₀ h2K0_ge1 (by omega)
                      simp only [G, hr, Option.elim]
                      calc ‖w2 r‖ * (‖w1 i₀‖ * ∏ i ∈ (Finset.univ.erase r).erase i₀, ‖Function.update v' i₀ (w1' i₀) i‖)
                          ≤ ((2 * K0) * nh2) * (‖w1 i₀‖ * (2 * K0) ^ (m - 2)) :=
                            mul_le_mul hwr (mul_le_mul_of_nonneg_left hrest (norm_nonneg _)) (by positivity) (by positivity)
                        _ = ((2 * K0) * (2 * K0) ^ (m - 2)) * (nh2 * ‖w1 i₀‖) := by ring
                        _ ≤ (2 * K0) ^ (m + 1) * (nh1 * nh2 * ‖v i₀‖ + nh2 * ‖w1 i₀‖ + nh1 * ‖w2 i₀‖) :=
                            mul_le_mul hpow (by linarith [mul_nonneg (mul_nonneg hnh1_0 hnh2_0) (norm_nonneg (v i₀)), mul_nonneg hnh1_0 (norm_nonneg (w2 i₀))]) (by positivity) (by positivity)
                    · have hi0_in : i₀ ∈ (Finset.univ.erase r).erase s :=
                        Finset.mem_erase.2 ⟨hi0s, Finset.mem_erase.2 ⟨hi0r, Finset.mem_univ i₀⟩⟩
                      rw [← Finset.mul_prod_erase _ _ hi0_in]
                      have hwr : ‖w2 r‖ ≤ (2 * K0) * nh2 := (hother_w2 r (by simp [hr, hi0r])).trans (by nlinarith)
                      have hws : ‖w1 s‖ ≤ (2 * K0) * nh1 := (hother_w1 s (by simp [hr, hi0s])).trans (by nlinarith)
                      have hui0 : Function.update v' s (w1' s) i₀ = v i₀ := by
                        simp [v', Function.update_of_ne hi0s, Function.update_of_ne hi0r]
                      rw [hui0]
                      have hrest : ∏ i ∈ ((Finset.univ.erase r).erase s).erase i₀, ‖Function.update v' s (w1' s) i‖ ≤ (2 * K0) ^ (m - 3) := by
                        calc ∏ i ∈ ((Finset.univ.erase r).erase s).erase i₀, ‖Function.update v' s (w1' s) i‖
                            ≤ ∏ _i ∈ ((Finset.univ.erase r).erase s).erase i₀, (2 * K0) :=
                              Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => by
                                have hne_i0 := (Finset.mem_erase.1 hi).1
                                have hne_s := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
                                have hne_r := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).2).1
                                simp only [v', Function.update_of_ne hne_s, Function.update_of_ne hne_r]
                                exact (hother_v i (by simp [hr, hne_i0.symm])).trans (by linarith)
                          _ = (2 * K0) ^ (m - 3) := by
                              rw [Finset.prod_const, Finset.card_erase_of_mem hi0_in,
                                Finset.card_erase_of_mem hs_in, Finset.card_erase_of_mem (Finset.mem_univ r),
                                Finset.card_univ, Fintype.card_fin]; rfl
                      have hpow : (2 * K0) * (2 * K0) * (2 * K0) ^ (m - 3) ≤ (2 * K0) ^ (m + 1) := by
                        rw [mul_assoc, ← pow_succ', ← pow_succ']; exact pow_le_pow_right₀ h2K0_ge1 (by omega)
                      simp only [G, hr, Option.elim]
                      calc ‖w2 r‖ * (‖w1 s‖ * (‖v i₀‖ * ∏ i ∈ ((Finset.univ.erase r).erase s).erase i₀, ‖Function.update v' s (w1' s) i‖))
                          ≤ ((2 * K0) * nh2) * (((2 * K0) * nh1) * (‖v i₀‖ * (2 * K0) ^ (m - 3))) :=
                            mul_le_mul hwr (mul_le_mul hws (mul_le_mul_of_nonneg_left hrest (norm_nonneg _)) (by positivity) (by positivity)) (by positivity) (by positivity)
                        _ = ((2 * K0) * (2 * K0) * (2 * K0) ^ (m - 3)) * (nh1 * nh2 * ‖v i₀‖) := by ring
                        _ ≤ (2 * K0) ^ (m + 1) * (nh1 * nh2 * ‖v i₀‖ + nh2 * ‖w1 i₀‖ + nh1 * ‖w2 i₀‖) :=
                            mul_le_mul hpow (by linarith [mul_nonneg hnh2_0 (norm_nonneg (w1 i₀)), mul_nonneg hnh1_0 (norm_nonneg (w2 i₀))]) (by positivity) (by positivity)
              calc ‖(Tb - Ta) (Function.update v' s (w1' s))‖
                  ≤ ‖Tb - Ta‖ * ∏ i : Fin m, ‖Function.update v' s (w1' s) i‖ := ContinuousMultilinearMap.le_opNorm _ _
                _ ≤ (C * B * nh1) * ((2 * K0) ^ (m + 1) * G) := mul_le_mul hTsub hprod_s (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
                _ = C * B * nh1 * (2 * K0) ^ (m + 1) * G := by ring
        _ = m * C * B * nh1 * (2 * K0) ^ (m + 1) * G := by simp [mul_assoc]
    have hB4 : ‖∑ s : Fin m, ∑ t ∈ Finset.univ.filter (fun t : Fin m => t.val < s.val),
        Tb (Function.update (Function.update (cmmMix v' w1' t.val) s (w1' s)) t (w1' t))‖ ≤
        m * m * C * nh1 * (2 * K0) ^ (m + 1) * G := by
      calc ‖∑ s : Fin m, ∑ t ∈ Finset.univ.filter (fun t : Fin m => t.val < s.val),
              Tb (Function.update (Function.update (cmmMix v' w1' t.val) s (w1' s)) t (w1' t))‖
          ≤ ∑ s : Fin m, ∑ t ∈ Finset.univ.filter (fun t : Fin m => t.val < s.val),
              ‖Tb (Function.update (Function.update (cmmMix v' w1' t.val) s (w1' s)) t (w1' t))‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
        _ ≤ ∑ _s : Fin m, ∑ _t ∈ Finset.univ.filter (fun t : Fin m => t.val < _s.val),
              (C * nh1 * (2 * K0) ^ (m + 1) * G) := by
            refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t ht => ?_
            have hts : t ≠ s := fun h => by have := (Finset.mem_filter.1 ht).2; rw [h] at this; exact lt_irrefl _ this
            by_cases hsr : s = r
            · subst hsr
              have h0 : Tb (Function.update (Function.update (cmmMix v' w1' t.val) s (w1' s)) t (w1' t)) = 0 := by
                exact Tb.map_coord_zero s (by simp [w1', Function.update_of_ne hts.symm])
              rw [h0, norm_zero]; positivity
            · by_cases htr : t = r
              · subst htr
                have h0 : Tb (Function.update (Function.update (cmmMix v' w1' t.val) s (w1' s)) t (w1' t)) = 0 := by
                  simp only [w1', Function.update_self]
                  exact Tb.map_coord_zero t (Function.update_self t 0 _)
                rw [h0, norm_zero]; positivity
              · -- Now `r, s, t` are pairwise distinct!
                let u := Function.update (Function.update (cmmMix v' w1' t.val) s (w1' s)) t (w1' t)
                have hur : u r = w2 r := by
                  simp [u, Function.update_of_ne (Ne.symm htr), Function.update_of_ne (Ne.symm hsr),
                    cmmMix, v', w1']
                have hus : u s = w1 s := by
                  simp [u, Function.update_of_ne hts.symm, w1', Function.update_of_ne hsr]
                have hut : u t = w1 t := by
                  simp [u, w1', Function.update_of_ne htr]
                have hu_other : ∀ i, i ≠ r → i ≠ s → i ≠ t → u i = cmmMix v w1 t.val i := fun i hir his hit => by
                  simp [u, Function.update_of_ne hit, Function.update_of_ne his, cmmMix, v', w1', Function.update_of_ne hir]
                have hprod_rst : ∏ i : Fin m, ‖u i‖ ≤ nh1 * (2 * K0) ^ (m + 1) * G := by
                  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
                  have hs_in : s ∈ Finset.univ.erase r := Finset.mem_erase.2 ⟨hsr, Finset.mem_univ s⟩
                  rw [← Finset.mul_prod_erase _ _ hs_in]
                  have ht_in : t ∈ (Finset.univ.erase r).erase s :=
                    Finset.mem_erase.2 ⟨hts, Finset.mem_erase.2 ⟨htr, Finset.mem_univ t⟩⟩
                  rw [← Finset.mul_prod_erase _ _ ht_in, hur, hus, hut]
                  let restSet := ((Finset.univ.erase r).erase s).erase t
                  have hcard_rest : restSet.card = m - 3 := by
                    simp only [restSet, Finset.card_erase_of_mem ht_in, Finset.card_erase_of_mem hs_in,
                      Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]; omega
                  have hrest_all : (∀ i ∈ restSet, r₀ ≠ some i) → ∏ i ∈ restSet, ‖u i‖ ≤ (2 * K0) ^ (m - 3) := by
                    intro hall
                    calc ∏ i ∈ restSet, ‖u i‖ ≤ ∏ _i ∈ restSet, (2 * K0) :=
                          Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => by
                            have hne_t := (Finset.mem_erase.1 hi).1
                            have hne_s := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
                            have hne_r := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).2).1
                            rw [hu_other i hne_r hne_s hne_t]; exact hu_mix t.val i (hall i hi)
                      _ = (2 * K0) ^ (m - 3) := by rw [Finset.prod_const, hcard_rest]
                  have hpow3 : (2 * K0) * (2 * K0) * (2 * K0) * (2 * K0) ^ (m - 3) ≤ (2 * K0) ^ (m + 1) := by
                    rw [mul_assoc, mul_assoc, ← pow_succ', ← pow_succ', ← pow_succ']
                    exact pow_le_pow_right₀ h2K0_ge1 (by omega)
                  have hpow2 : (2 * K0) * (2 * K0) * (2 * K0) ^ (m - 3) ≤ (2 * K0) ^ (m + 1) := by
                    rw [mul_assoc, ← pow_succ', ← pow_succ']
                    exact pow_le_pow_right₀ h2K0_ge1 (by omega)
                  cases hr : r₀ with
                  | none =>
                    have hwr : ‖w2 r‖ ≤ (2 * K0) * nh2 := (hother_w2 r (by simp [hr])).trans (by nlinarith)
                    have hws : ‖w1 s‖ ≤ (2 * K0) * nh1 := (hother_w1 s (by simp [hr])).trans (by nlinarith)
                    have hwt : ‖w1 t‖ ≤ (2 * K0) * nh1 := (hother_w1 t (by simp [hr])).trans (by nlinarith)
                    have hrest := hrest_all (fun i _ => by simp [hr])
                    simp only [G, hr, Option.elim]
                    calc ‖w2 r‖ * (‖w1 s‖ * (‖w1 t‖ * ∏ i ∈ restSet, ‖u i‖))
                        ≤ ((2 * K0) * nh2) * (((2 * K0) * nh1) * (((2 * K0) * nh1) * (2 * K0) ^ (m - 3))) :=
                          mul_le_mul hwr (mul_le_mul hws (mul_le_mul hwt hrest (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)) (by positivity) (by positivity)) (by positivity) (by positivity)
                      _ = nh1 * ((2 * K0) * (2 * K0) * (2 * K0) * (2 * K0) ^ (m - 3)) * (nh1 * nh2) := by ring
                      _ ≤ nh1 * (2 * K0) ^ (m + 1) * (nh1 * nh2) :=
                          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow3 hnh1_0) (by positivity)
                  | some i₀ =>
                    by_cases hi0r : i₀ = r
                    · subst hi0r
                      have hws : ‖w1 s‖ ≤ (2 * K0) * nh1 := (hother_w1 s (by simp [hr, Ne.symm hsr])).trans (by nlinarith)
                      have hwt : ‖w1 t‖ ≤ (2 * K0) * nh1 := (hother_w1 t (by simp [hr, Ne.symm htr])).trans (by nlinarith)
                      have hrest := hrest_all (fun i hi => by
                        have hne_r := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).2).1
                        simp [hr, hne_r.symm])
                      simp only [G, hr, Option.elim]
                      calc ‖w2 i₀‖ * (‖w1 s‖ * (‖w1 t‖ * ∏ i ∈ restSet, ‖u i‖))
                          ≤ ‖w2 i₀‖ * (((2 * K0) * nh1) * (((2 * K0) * nh1) * (2 * K0) ^ (m - 3))) :=
                            mul_le_mul_of_nonneg_left (mul_le_mul hws (mul_le_mul hwt hrest (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)) (by positivity) (by positivity)) (norm_nonneg _)
                        _ = nh1 * ((2 * K0) * (2 * K0) * (2 * K0) ^ (m - 3)) * (nh1 * ‖w2 i₀‖) := by ring
                        _ ≤ nh1 * (2 * K0) ^ (m + 1) * (nh1 * nh2 * ‖v i₀‖ + nh2 * ‖w1 i₀‖ + nh1 * ‖w2 i₀‖) :=
                            mul_le_mul (mul_le_mul_of_nonneg_left hpow2 hnh1_0) (by linarith [mul_nonneg (mul_nonneg hnh1_0 hnh2_0) (norm_nonneg (v i₀)), mul_nonneg hnh2_0 (norm_nonneg (w1 i₀))]) (by positivity) (by positivity)
                    · by_cases hi0s : i₀ = s
                      · subst hi0s
                        have hwr : ‖w2 r‖ ≤ (2 * K0) * nh2 := (hother_w2 r (by simp [hr, hsr])).trans (by nlinarith)
                        have hwt : ‖w1 t‖ ≤ (2 * K0) * nh1 := (hother_w1 t (by simp [hr, hts.symm])).trans (by nlinarith)
                        have hrest := hrest_all (fun i hi => by
                          have hne_s := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
                          simp [hr, hne_s.symm])
                        simp only [G, hr, Option.elim]
                        calc ‖w2 r‖ * (‖w1 i₀‖ * (‖w1 t‖ * ∏ i ∈ restSet, ‖u i‖))
                            ≤ ((2 * K0) * nh2) * (‖w1 i₀‖ * (((2 * K0) * nh1) * (2 * K0) ^ (m - 3))) :=
                              mul_le_mul hwr (mul_le_mul_of_nonneg_left (mul_le_mul hwt hrest (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)) (norm_nonneg _)) (by positivity) (by positivity)
                          _ = nh1 * ((2 * K0) * (2 * K0) * (2 * K0) ^ (m - 3)) * (nh2 * ‖w1 i₀‖) := by ring
                          _ ≤ nh1 * (2 * K0) ^ (m + 1) * (nh1 * nh2 * ‖v i₀‖ + nh2 * ‖w1 i₀‖ + nh1 * ‖w2 i₀‖) :=
                              mul_le_mul (mul_le_mul_of_nonneg_left hpow2 hnh1_0) (by linarith [mul_nonneg (mul_nonneg hnh1_0 hnh2_0) (norm_nonneg (v i₀)), mul_nonneg hnh1_0 (norm_nonneg (w2 i₀))]) (by positivity) (by positivity)
                      · by_cases hi0t : i₀ = t
                        · subst hi0t
                          have hwr : ‖w2 r‖ ≤ (2 * K0) * nh2 := (hother_w2 r (by simp [hr, htr])).trans (by nlinarith)
                          have hws : ‖w1 s‖ ≤ (2 * K0) * nh1 := (hother_w1 s (by simp [hr, hts])).trans (by nlinarith)
                          have hrest := hrest_all (fun i hi => by
                            have hne_t := (Finset.mem_erase.1 hi).1
                            simp [hr, hne_t.symm])
                          simp only [G, hr, Option.elim]
                          calc ‖w2 r‖ * (‖w1 s‖ * (‖w1 i₀‖ * ∏ i ∈ restSet, ‖u i‖))
                              ≤ ((2 * K0) * nh2) * (((2 * K0) * nh1) * (‖w1 i₀‖ * (2 * K0) ^ (m - 3))) :=
                                mul_le_mul hwr (mul_le_mul hws (mul_le_mul_of_nonneg_left hrest (norm_nonneg _)) (by positivity) (by positivity)) (by positivity) (by positivity)
                            _ = nh1 * ((2 * K0) * (2 * K0) * (2 * K0) ^ (m - 3)) * (nh2 * ‖w1 i₀‖) := by ring
                            _ ≤ nh1 * (2 * K0) ^ (m + 1) * (nh1 * nh2 * ‖v i₀‖ + nh2 * ‖w1 i₀‖ + nh1 * ‖w2 i₀‖) :=
                                mul_le_mul (mul_le_mul_of_nonneg_left hpow2 hnh1_0) (by linarith [mul_nonneg (mul_nonneg hnh1_0 hnh2_0) (norm_nonneg (v i₀)), mul_nonneg hnh1_0 (norm_nonneg (w2 i₀))]) (by positivity) (by positivity)
                        · have hi0_in : i₀ ∈ restSet :=
                            Finset.mem_erase.2 ⟨hi0t, Finset.mem_erase.2 ⟨hi0s, Finset.mem_erase.2 ⟨hi0r, Finset.mem_univ i₀⟩⟩⟩
                          rw [← Finset.mul_prod_erase _ _ hi0_in]
                          have hwr : ‖w2 r‖ ≤ (2 * K0) * nh2 := (hother_w2 r (by simp [hr, hi0r])).trans (by nlinarith)
                          have hws : ‖w1 s‖ ≤ (2 * K0) * nh1 := (hother_w1 s (by simp [hr, hi0s])).trans (by nlinarith)
                          have hwt : ‖w1 t‖ ≤ (2 * K0) * nh1 := (hother_w1 t (by simp [hr, hi0t])).trans (by nlinarith)
                          have hui0 : ‖u i₀‖ ≤ ‖v i₀‖ + ‖w1 i₀‖ := by
                            rw [hu_other i₀ hi0r hi0s hi0t]; simp only [cmmMix]; split_ifs
                            · exact norm_add_le _ _
                            · linarith [norm_nonneg (w1 i₀)]
                          have hrest : ∏ i ∈ restSet.erase i₀, ‖u i‖ ≤ (2 * K0) ^ (m - 4) := by
                            calc ∏ i ∈ restSet.erase i₀, ‖u i‖ ≤ ∏ _i ∈ restSet.erase i₀, (2 * K0) :=
                                  Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => by
                                    have hne_i0 := (Finset.mem_erase.1 hi).1
                                    have hi_rest := (Finset.mem_erase.1 hi).2
                                    have hne_t := (Finset.mem_erase.1 hi_rest).1
                                    have hne_s := (Finset.mem_erase.1 (Finset.mem_erase.1 hi_rest).2).1
                                    have hne_r := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hi_rest).2).2).1
                                    rw [hu_other i hne_r hne_s hne_t]; exact hu_mix t.val i (by simp [hr, hne_i0.symm])
                              _ = (2 * K0) ^ (m - 4) := by
                                  rw [Finset.prod_const, Finset.card_erase_of_mem hi0_in, hcard_rest]; rfl
                          have hpow4 : (2 * K0) * (2 * K0) * (2 * K0) * (2 * K0) ^ (m - 4) ≤ (2 * K0) ^ (m + 1) := by
                            rw [mul_assoc, mul_assoc, ← pow_succ', ← pow_succ', ← pow_succ']
                            exact pow_le_pow_right₀ h2K0_ge1 (by omega)
                          have hG_le : nh1 * nh2 * (‖v i₀‖ + ‖w1 i₀‖) ≤ G := by
                            simp only [G, hr, Option.elim]
                            have h1 : nh1 * (nh2 * ‖w1 i₀‖) ≤ nh2 * ‖w1 i₀‖ := mul_le_of_le_one_left (by positivity) hnh1_1
                            linarith [mul_nonneg hnh1_0 (norm_nonneg (w2 i₀))]
                          calc ‖w2 r‖ * (‖w1 s‖ * (‖w1 t‖ * (‖u i₀‖ * ∏ i ∈ restSet.erase i₀, ‖u i‖)))
                              ≤ ((2 * K0) * nh2) * (((2 * K0) * nh1) * (((2 * K0) * nh1) * ((‖v i₀‖ + ‖w1 i₀‖) * (2 * K0) ^ (m - 4)))) :=
                                mul_le_mul hwr (mul_le_mul hws (mul_le_mul hwt (mul_le_mul hui0 hrest (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)) (by positivity) (by positivity)) (by positivity) (by positivity)) (by positivity) (by positivity)
                            _ = nh1 * ((2 * K0) * (2 * K0) * (2 * K0) * (2 * K0) ^ (m - 4)) * (nh1 * nh2 * (‖v i₀‖ + ‖w1 i₀‖)) := by ring
                            _ ≤ nh1 * (2 * K0) ^ (m + 1) * G :=
                                mul_le_mul (mul_le_mul_of_nonneg_left hpow4 hnh1_0) hG_le (by positivity) (by positivity)
                calc ‖Tb u‖ ≤ ‖Tb‖ * ∏ i : Fin m, ‖u i‖ := ContinuousMultilinearMap.le_opNorm _ _
                  _ ≤ C * (nh1 * (2 * K0) ^ (m + 1) * G) := mul_le_mul hTb hprod_rst (Finset.prod_nonneg fun _ _ => norm_nonneg _) hC
                  _ = C * nh1 * (2 * K0) ^ (m + 1) * G := by ring
        _ ≤ ∑ _s : Fin m, (m * (C * nh1 * (2 * K0) ^ (m + 1) * G)) := by
            refine Finset.sum_le_sum fun s _ => ?_
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)) (by positivity)
        _ = m * m * C * nh1 * (2 * K0) ^ (m + 1) * G := by simp [mul_assoc]
    have htri4 : ∀ a1 a2 a3 a4 : Out n, ‖a1 + a2 + a3 + a4‖ ≤ ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖a4‖ := fun a1 a2 a3 a4 => by
      linarith [norm_add_le (a1 + a2 + a3) a4, norm_add_le (a1 + a2) a3, norm_add_le a1 a2]
    refine (htri4 _ _ _ _).trans ?_
    linarith
  -- Combine Part A and ∑_r Part B_r
  have hPartB : ‖∑ r : Fin m, (Tb (Function.update (v + w1) r (w2 r)) - Ta (Function.update v r (w2 r)) -
      (Ta1 (Fin.cons h10 (Function.update v r (w2 r))) +
        ∑ s ∈ Finset.univ.erase r, Ta (Function.update (Function.update v r (w2 r)) s (w1 s))))‖ ≤
      m * (εA * B + (C * B + m * C * B + m * m * C) * nh1) * (2 * K0) ^ (m + 1) * G := by
    calc ‖∑ r : Fin m, _‖ ≤ ∑ r : Fin m, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ _r : Fin m, ((εA * B + (C * B + m * C * B + m * m * C) * nh1) * (2 * K0) ^ (m + 1) * G) :=
          Finset.sum_le_sum fun r _ => hPartB_r r
      _ = m * (εA * B + (C * B + m * C * B + m * m * C) * nh1) * (2 * K0) ^ (m + 1) * G := by simp [mul_assoc]
  refine (norm_add_le _ _).trans ((add_le_add hPartA hPartB).trans ?_)
  have hnn : 0 ≤ (2 * K0) ^ (m + 1) * G := by positivity
  have hcoeff : (εA * B + εt * C + (2 * C * B + m * C * B + m * C + m * m * C) * nh1) +
      m * (εA * B + (C * B + m * C * B + m * m * C) * nh1) ≤
      εA * B * (m + 1) + εt * C + (2 * C * B * (m + 1) ^ 2 + C * (m + 1) ^ 3) * nh1 := by
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (2 + 2 * (m : ℝ) + m * m) * C * B ≤ 2 * C * B * (m + 1) ^ 2 := by
      have : 2 + 2 * (m : ℝ) + m * m ≤ 2 * (m + 1) ^ 2 := by nlinarith
      nlinarith [mul_nonneg hC hB]
    have h2 : ((m : ℝ) + m * m + m * m * m) * C ≤ C * (m + 1) ^ 3 := by
      have : (m : ℝ) + m * m + m * m * m ≤ (m + 1) ^ 3 := by nlinarith [sq_nonneg (m : ℝ)]
      nlinarith [hC]
    nlinarith [hnh1_0]
  nlinarith

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- `L²(disk 1)` little-`o` Taylor remainder for `jetD (x + h₁) h₂ w - jetD x h₂ w - jetH x h₁ h₂ w`,
uniform in `h₂ : X` (i.e. `δ` is independent of `h₂`). -/
theorem eLpNorm_jetD_taylor_le {x : X} (hx : x ∈ ball (0 : X) ctx.rad)
    {w : List (Fin 2)} (hw : w.length ≤ k - 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h₁ : X, ‖h₁‖ < δ → x + h₁ ∈ ball (0 : X) ctx.rad → ∀ h₂ : X,
      eLpNorm (fun z => ctx.jetD (x + h₁) h₂ w z - ctx.jetD x h₂ w z - ctx.jetH x h₁ h₂ w z) 2 μ1 ≤
        ENNReal.ofReal (ε * ‖h₁‖ * ‖h₂‖) := by
  have hCpos : 0 < ctx.C := ctx.hC
  have hBpos : 0 < ctx.B := ctx.hB
  have hKpos : 0 < ctx.K0 := ctx.K0_pos
  have hVpos : 0 < ctx.Vfac := ctx.Vfac_pos
  have hk : 6 ≤ k := ctx.hk
  let L : ℝ := ((fdbTerms w).length : ℝ) + 1
  let K_tot : ℝ := L * ((2 * ctx.K0) ^ (w.length + 1) * (3 * ctx.K0 * ctx.Vfac))
  have hK_tot_pos : 0 < K_tot := by positivity
  let εA : ℝ := ε / (3 * ctx.B * (w.length + 1) * K_tot)
  have hεA_pos : 0 < εA := div_pos hε (by positivity)
  obtain ⟨δA, hδA_pos, hδA⟩ := ctx.iteratedFDeriv_A_taylor_unif hx hεA_pos
  let εt : ℝ := ε / (3 * ctx.C * K_tot)
  have hεt_pos : 0 < εt := div_pos hε (by positivity)
  obtain ⟨δt, hδt_pos, hδt⟩ := ctx.h0Arg_taylor_little_o hx hεt_pos
  let C_q : ℝ := 2 * ctx.C * ctx.B * (w.length + 1) ^ 2 + ctx.C * (w.length + 1) ^ 3 + 1
  have hCq_pos : 0 < C_q := by positivity
  let δ : ℝ := min (min (min δA δt) 1) (ε / (3 * C_q * K_tot))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (lt_min hδA_pos hδt_pos) one_pos) (div_pos hε (by positivity))
  refine ⟨δ, hδ_pos, fun h₁ hh₁ hxh₁ h₂ => ?_⟩
  have hh₁_δA : ‖h₁‖ < δA := lt_of_lt_of_le hh₁ (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hh₁_δt : ‖h₁‖ < δt := lt_of_lt_of_le hh₁ (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hh₁_1 : ‖h₁‖ ≤ 1 := (lt_of_lt_of_le hh₁ ((min_le_left _ _).trans (min_le_right _ _))).le
  have hεA_bd : εA * ctx.B * (w.length + 1) * K_tot = ε / 3 := by
    dsimp only [εA]; field_simp [ctx.hB.ne', hK_tot_pos.ne']; ring
  have hεt_bd : εt * ctx.C * K_tot = ε / 3 := by
    dsimp only [εt]; field_simp [ctx.hC.ne', hK_tot_pos.ne']; ring
  have hq_bd : C_q * ‖h₁‖ * K_tot ≤ ε / 3 := by
    have h1 : ‖h₁‖ < ε / (3 * C_q * K_tot) := lt_of_lt_of_le hh₁ (min_le_right _ _)
    have h2 : ‖h₁‖ * (3 * C_q * K_tot) < ε := (lt_div_iff₀ (by positivity)).1 h1
    have h3 : (C_q * ‖h₁‖ * K_tot) * 3 = ‖h₁‖ * (3 * C_q * K_tot) := by ring
    exact ((lt_div_iff₀ (by norm_num : (0 : ℝ) < 3)).2 (h3.symm ▸ h2)).le
  let coeff : ℝ := (εA * ctx.B * (w.length + 1) + εt * ctx.C + C_q * ‖h₁‖) * (2 * ctx.K0) ^ (w.length + 1)
  have hcoeff_nn : 0 ≤ coeff := by positivity
  have hws_bd : ∀ ws ∈ fdbTerms w,
      eLpNorm (fun z =>
        evalTermD ctx.A (ctx.gArg (x + h₁)) (ctx.dgArg (x + h₁)) (ctx.h0Arg (x + h₁) h₂) (ctx.dhArg h₂) ws z -
        evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h₂) (ctx.dhArg h₂) ws z -
        evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h₁) (ctx.dhArg h₁)
          (ctx.h0Arg x h₂) (ctx.dhArg h₂) (ctx.d2Arg x h₁ h₂) ws z) 2 μ1 ≤
      ENNReal.ofReal (coeff * (3 * ctx.K0 * ctx.Vfac) * ‖h₁‖ * ‖h₂‖) := by
    intro ws hws
    have hlen := fdbTerms_length_le hws
    have hws_k : ws.length + 1 ≤ k := by omega
    have hws_k1 : ws.length + 2 ≤ k + 1 := by omega
    have hne := fdbTerms_nonempty w ws hws
    have hdg_eq : ∀ᵐ z ∂μ1, ∀ r : Fin ws.length,
        ctx.dgArg (x + h₁) (ws.get r) z = ctx.dgArg x (ws.get r) z + ctx.dhArg h₁ (ws.get r) z := by
      rw [ae_all_iff]; intro r
      filter_upwards [ctx.dgArg_sub_ae x h₁ (hne (ws.get r) (List.get_mem ws r))
        ((fdbTerms_get_length_le hws r).trans hw)] with z hz
      rw [← hz]; abel
    have hcoeff_ws : (εA * ctx.B * (ws.length + 1) + εt * ctx.C +
        (2 * ctx.C * ctx.B * (ws.length + 1) ^ 2 + ctx.C * (ws.length + 1) ^ 3) * ‖h₁‖) *
        (2 * ctx.K0) ^ (ws.length + 1) ≤ coeff := by
      have hwl : (ws.length : ℝ) ≤ w.length := by exact_mod_cast hlen
      have hpow : (2 * ctx.K0) ^ (ws.length + 1) ≤ (2 * ctx.K0) ^ (w.length + 1) :=
        pow_le_pow_right₀ (by linarith [ctx.one_le_K0]) (Nat.add_le_add_right hlen 1)
      have hsq : (ws.length + 1 : ℝ) ^ 2 ≤ (w.length + 1 : ℝ) ^ 2 := by nlinarith
      have hcb : (ws.length + 1 : ℝ) ^ 3 ≤ (w.length + 1 : ℝ) ^ 3 := by nlinarith
      have h1 : εA * ctx.B * (ws.length + 1) + εt * ctx.C +
          (2 * ctx.C * ctx.B * (ws.length + 1) ^ 2 + ctx.C * (ws.length + 1) ^ 3) * ‖h₁‖ ≤
          εA * ctx.B * (w.length + 1) + εt * ctx.C + C_q * ‖h₁‖ := by
        dsimp only [C_q]
        have ha : εA * ctx.B * (ws.length + 1) ≤ εA * ctx.B * (w.length + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hεA_pos.le ctx.hB.le)
        have hb : 2 * ctx.C * ctx.B * (ws.length + 1) ^ 2 ≤ 2 * ctx.C * ctx.B * (w.length + 1) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        have hc : ctx.C * (ws.length + 1) ^ 3 ≤ ctx.C * (w.length + 1) ^ 3 :=
          mul_le_mul_of_nonneg_left hcb ctx.hC.le
        have hd : (2 * ctx.C * ctx.B * (ws.length + 1) ^ 2 + ctx.C * (ws.length + 1) ^ 3) * ‖h₁‖ ≤
            (2 * ctx.C * ctx.B * (w.length + 1) ^ 2 + ctx.C * (w.length + 1) ^ 3 + 1) * ‖h₁‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h₁)
        linarith
      exact mul_le_mul h1 hpow (by positivity) (by positivity)
    by_cases hbig : ∃ r₀ : Fin ws.length, k - 2 ≤ (ws.get r₀).length
    · rcases hbig with ⟨r₀, hr₀⟩
      let G : PlaneCoord → ℝ := fun z =>
        ‖h₁‖ * ‖h₂‖ * ‖ctx.dgArg x (ws.get r₀) z‖ + ‖h₂‖ * ‖ctx.dhArg h₁ (ws.get r₀) z‖ +
          ‖h₁‖ * ‖ctx.dhArg h₂ (ws.get r₀) z‖
      have hG_bd : eLpNorm G 2 μ1 ≤ ENNReal.ofReal (3 * ctx.K0 * ctx.Vfac * ‖h₁‖ * ‖h₂‖) := by
        have hm1 : AEStronglyMeasurable (fun z => ‖h₁‖ * ‖h₂‖ * ‖ctx.dgArg x (ws.get r₀) z‖) μ1 :=
          (ctx.dgArg_aesm x ((fdbTerms_get_length_le hws r₀).trans hw)).norm.const_mul _
        have hm2 : AEStronglyMeasurable (fun z => ‖h₂‖ * ‖ctx.dhArg h₁ (ws.get r₀) z‖) μ1 :=
          (ctx.dhArg_aesm h₁ ((fdbTerms_get_length_le hws r₀).trans hw)).norm.const_mul _
        have hm3 : AEStronglyMeasurable (fun z => ‖h₁‖ * ‖ctx.dhArg h₂ (ws.get r₀) z‖) μ1 :=
          (ctx.dhArg_aesm h₂ ((fdbTerms_get_length_le hws r₀).trans hw)).norm.const_mul _
        have hV : 1 ≤ ctx.Vfac := le_max_left _ _
        have hKV : ctx.K0 * ‖h₁‖ * ‖h₂‖ ≤ ctx.K0 * ctx.Vfac * ‖h₁‖ * ‖h₂‖ := by
          have hKV0 : ctx.K0 ≤ ctx.K0 * ctx.Vfac := by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hV hKpos.le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKV0 (norm_nonneg h₁)) (norm_nonneg h₂)
        have h1 : eLpNorm (fun z => ‖h₁‖ * ‖h₂‖ * ‖ctx.dgArg x (ws.get r₀) z‖) 2 μ1 ≤
            ENNReal.ofReal (ctx.K0 * ctx.Vfac * ‖h₁‖ * ‖h₂‖) := by
          have hcm : eLpNorm (fun z => (‖h₁‖ * ‖h₂‖) * ‖ctx.dgArg x (ws.get r₀) z‖) 2 μ1 =
              ENNReal.ofReal (‖h₁‖ * ‖h₂‖) * eLpNorm (ctx.dgArg x (ws.get r₀)) 2 μ1 := by
            rw [← eLpNorm_norm]
            simpa [Real.enorm_eq_ofReal (mul_nonneg (norm_nonneg h₁) (norm_nonneg h₂))] using
              eLpNorm_const_smul (‖h₁‖ * ‖h₂‖) (fun z => ‖ctx.dgArg x (ws.get r₀) z‖) 2 μ1
          rw [hcm]
          have h2 : 2 ≤ (ws.get r₀).length := by have := ctx.hk; omega
          have hdg := (ctx.dgArg_eLpNorm_le hx h2 ((fdbTerms_get_length_le hws r₀).trans hw)).trans
            (ENNReal.ofReal_le_ofReal ctx.three_le_K0)
          calc ENNReal.ofReal (‖h₁‖ * ‖h₂‖) * eLpNorm (ctx.dgArg x (ws.get r₀)) 2 μ1
              ≤ ENNReal.ofReal (‖h₁‖ * ‖h₂‖) * ENNReal.ofReal ctx.K0 := by gcongr
            _ = ENNReal.ofReal (ctx.K0 * ‖h₁‖ * ‖h₂‖) := by
                rw [← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _))]; congr 1; ring
            _ ≤ ENNReal.ofReal (ctx.K0 * ctx.Vfac * ‖h₁‖ * ‖h₂‖) :=
                ENNReal.ofReal_le_ofReal hKV
        have h2 : eLpNorm (fun z => ‖h₂‖ * ‖ctx.dhArg h₁ (ws.get r₀) z‖) 2 μ1 ≤
            ENNReal.ofReal (ctx.K0 * ctx.Vfac * ‖h₁‖ * ‖h₂‖) := by
          have hcm : eLpNorm (fun z => ‖h₂‖ * ‖ctx.dhArg h₁ (ws.get r₀) z‖) 2 μ1 =
              ENNReal.ofReal ‖h₂‖ * eLpNorm (ctx.dhArg h₁ (ws.get r₀)) 2 μ1 := by
            rw [← eLpNorm_norm]
            simpa [Real.enorm_eq_ofReal (norm_nonneg h₂)] using
              eLpNorm_const_smul ‖h₂‖ (fun z => ‖ctx.dhArg h₁ (ws.get r₀) z‖) 2 μ1
          rw [hcm]
          have hdh := (ctx.dhArg_eLpNorm_le h₁ ((fdbTerms_get_length_le hws r₀).trans hw)).trans
            (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ctx.three_le_K0 (norm_nonneg _)))
          calc ENNReal.ofReal ‖h₂‖ * eLpNorm (ctx.dhArg h₁ (ws.get r₀)) 2 μ1
              ≤ ENNReal.ofReal ‖h₂‖ * ENNReal.ofReal (ctx.K0 * ‖h₁‖) := by gcongr
            _ = ENNReal.ofReal (ctx.K0 * ‖h₁‖ * ‖h₂‖) := by
                rw [← ENNReal.ofReal_mul (norm_nonneg _)]; congr 1; ring
            _ ≤ ENNReal.ofReal (ctx.K0 * ctx.Vfac * ‖h₁‖ * ‖h₂‖) :=
                ENNReal.ofReal_le_ofReal hKV
        have h3 : eLpNorm (fun z => ‖h₁‖ * ‖ctx.dhArg h₂ (ws.get r₀) z‖) 2 μ1 ≤
            ENNReal.ofReal (ctx.K0 * ctx.Vfac * ‖h₁‖ * ‖h₂‖) := by
          have hcm : eLpNorm (fun z => ‖h₁‖ * ‖ctx.dhArg h₂ (ws.get r₀) z‖) 2 μ1 =
              ENNReal.ofReal ‖h₁‖ * eLpNorm (ctx.dhArg h₂ (ws.get r₀)) 2 μ1 := by
            rw [← eLpNorm_norm]
            simpa [Real.enorm_eq_ofReal (norm_nonneg h₁)] using
              eLpNorm_const_smul ‖h₁‖ (fun z => ‖ctx.dhArg h₂ (ws.get r₀) z‖) 2 μ1
          rw [hcm]
          have hdh := (ctx.dhArg_eLpNorm_le h₂ ((fdbTerms_get_length_le hws r₀).trans hw)).trans
            (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ctx.three_le_K0 (norm_nonneg _)))
          calc ENNReal.ofReal ‖h₁‖ * eLpNorm (ctx.dhArg h₂ (ws.get r₀)) 2 μ1
              ≤ ENNReal.ofReal ‖h₁‖ * ENNReal.ofReal (ctx.K0 * ‖h₂‖) := by gcongr
            _ = ENNReal.ofReal (ctx.K0 * ‖h₁‖ * ‖h₂‖) := by
                rw [← ENNReal.ofReal_mul (norm_nonneg _)]; congr 1; ring
            _ ≤ ENNReal.ofReal (ctx.K0 * ctx.Vfac * ‖h₁‖ * ‖h₂‖) :=
                ENNReal.ofReal_le_ofReal hKV
        have h12 := eLpNorm_add_le (p := (2 : ℝ≥0∞)) hm1 hm2 (by norm_num)
        have h123 := eLpNorm_add_le (p := (2 : ℝ≥0∞)) (hm1.add hm2) hm3 (by norm_num)
        calc eLpNorm G 2 μ1
            ≤ eLpNorm (fun z => ‖h₁‖ * ‖h₂‖ * ‖ctx.dgArg x (ws.get r₀) z‖) 2 μ1 +
              eLpNorm (fun z => ‖h₂‖ * ‖ctx.dhArg h₁ (ws.get r₀) z‖) 2 μ1 +
              eLpNorm (fun z => ‖h₁‖ * ‖ctx.dhArg h₂ (ws.get r₀) z‖) 2 μ1 := h123.trans (add_le_add_right h12 _)
          _ ≤ ENNReal.ofReal (ctx.K0 * ctx.Vfac * ‖h₁‖ * ‖h₂‖) +
              ENNReal.ofReal (ctx.K0 * ctx.Vfac * ‖h₁‖ * ‖h₂‖) +
              ENNReal.ofReal (ctx.K0 * ctx.Vfac * ‖h₁‖ * ‖h₂‖) := add_le_add (add_le_add h1 h2) h3
          _ = ENNReal.ofReal (3 * ctx.K0 * ctx.Vfac * ‖h₁‖ * ‖h₂‖) := by
              have hnn : 0 ≤ ctx.K0 * ctx.Vfac * ‖h₁‖ * ‖h₂‖ := by positivity
              rw [← ENNReal.ofReal_add hnn hnn, ← ENNReal.ofReal_add (by linarith) hnn]
              congr 1; ring
      have hpt : ∀ᵐ z ∂μ1,
          ‖evalTermD ctx.A (ctx.gArg (x + h₁)) (ctx.dgArg (x + h₁)) (ctx.h0Arg (x + h₁) h₂) (ctx.dhArg h₂) ws z -
            evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h₂) (ctx.dhArg h₂) ws z -
            evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h₁) (ctx.dhArg h₁)
              (ctx.h0Arg x h₂) (ctx.dhArg h₂) (ctx.d2Arg x h₁ h₂) ws z‖ ≤ coeff * G z := by
        filter_upwards [ae_restrict_mem (ctx.disk_isOpen 1).measurableSet, hdg_eq] with z hz hdg_z
        have hzcl : z ∈ closedBall (0 : PlaneCoord) 1 := ball_subset_closedBall hz
        have heq_v : (fun r : Fin ws.length => ctx.dgArg (x + h₁) (ws.get r) z) =
            (fun r => ctx.dgArg x (ws.get r) z) + (fun r => ctx.dhArg h₁ (ws.get r) z) := by
          funext r; exact hdg_z r
        simp only [evalTermD, evalTermH, heq_v]
        let Ta : ContinuousMultilinearMap ℝ (fun _ : Fin ws.length => Args P E q n) (Out n) :=
          iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
        let Tb : ContinuousMultilinearMap ℝ (fun _ : Fin ws.length => Args P E q n) (Out n) :=
          iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg (x + h₁) z)
        let Ta1 : ContinuousMultilinearMap ℝ (fun _ : Fin (ws.length + 1) => Args P E q n) (Out n) :=
          iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
        let Tb1 : ContinuousMultilinearMap ℝ (fun _ : Fin (ws.length + 1) => Args P E q n) (Out n) :=
          iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg (x + h₁) z)
        let Ta2 : ContinuousMultilinearMap ℝ (fun _ : Fin (ws.length + 2) => Args P E q n) (Out n) :=
          iteratedFDeriv ℝ (ws.length + 2) ctx.A (ctx.gArg x z)
        let Δg : Args P E q n := ctx.gArg (x + h₁) z - ctx.gArg x z
        have hTtay_z : ‖Tb - Ta - Ta1.curryLeft Δg‖ ≤ εA * ctx.B * ‖h₁‖ := by
          have h0 := hδA h₁ hh₁_δA hxh₁ ws.length (by omega) z hzcl
          have h1 : εA * ‖ctx.gArg (x + h₁) z - ctx.gArg x z‖ ≤ εA * ctx.B * ‖h₁‖ :=
            (mul_le_mul_of_nonneg_left (ctx.norm_gArg_sub_le hx hxh₁ hzcl) hεA_pos.le).trans (le_of_eq (by ring))
          exact h0.trans h1
        have hT1tay_z : ‖Tb1 - Ta1 - Ta2.curryLeft Δg‖ ≤ εA * ctx.B * ‖h₁‖ := by
          have h0 := hδA h₁ hh₁_δA hxh₁ (ws.length + 1) hws_k z hzcl
          have h1 : εA * ‖ctx.gArg (x + h₁) z - ctx.gArg x z‖ ≤ εA * ctx.B * ‖h₁‖ :=
            (mul_le_mul_of_nonneg_left (ctx.norm_gArg_sub_le hx hxh₁ hzcl) hεA_pos.le).trans (le_of_eq (by ring))
          exact h0.trans h1
        have hpw := evalTermD_taylor_pointwise
          Ta Tb Ta1 Tb1 Ta2 Δg (ctx.h0Arg x h₁ z) (ctx.h0Arg x h₂ z)
          (ctx.h0Arg (x + h₁) h₂ z) (ctx.d2Arg x h₁ h₂)
          (fun r => ctx.dgArg x (ws.get r) z) (fun r => ctx.dhArg h₁ (ws.get r) z)
          (fun r => ctx.dhArg h₂ (ws.get r) z)
          ctx.hC.le ctx.hB.le ctx.one_le_K0 ctx.B_le_K0 hεA_pos.le hεt_pos.le
          (norm_nonneg h₁) hh₁_1 (norm_nonneg h₂)
          (ctx.hA_bd _ (ctx.gArg_mem_hood hxh₁ hzcl) ws.length (by omega))
          (ctx.hA_bd _ (ctx.gArg_mem_hood hx hzcl) (ws.length + 1) (by omega))
          (ctx.hA_bd _ (ctx.gArg_mem_hood hxh₁ hzcl) (ws.length + 1) (by omega))
          (ctx.hA_bd _ (ctx.gArg_mem_hood hx hzcl) (ws.length + 2) hws_k1)
          ((ctx.norm_iteratedFDeriv_A_sub_le (ctx.gArg_mem_hood hx hzcl) (ctx.gArg_mem_hood hxh₁ hzcl) (by omega)).trans
            ((mul_le_mul_of_nonneg_left (ctx.norm_gArg_sub_le hx hxh₁ hzcl) ctx.hC.le).trans (le_of_eq (by ring))))
          ((ctx.norm_iteratedFDeriv_A_sub_le (ctx.gArg_mem_hood hx hzcl) (ctx.gArg_mem_hood hxh₁ hzcl) hws_k).trans
            ((mul_le_mul_of_nonneg_left (ctx.norm_gArg_sub_le hx hxh₁ hzcl) ctx.hC.le).trans (le_of_eq (by ring))))
          hTtay_z
          hT1tay_z
          (ctx.norm_gArg_taylor_le hx hxh₁ hzcl)
          ((ctx.norm_h0Arg_le hx h₂ hz).trans (mul_le_mul_of_nonneg_right ctx.B_le_K0 (norm_nonneg _)))
          (ctx.norm_h0Arg_sub_le hx hxh₁ h₂ z)
          (hδt h₁ hh₁_δt h₂ z)
          (some r₀)
          (fun i hi => by
            have hne_i : i ≠ r₀ := fun h => hi (by simp [h])
            have hsum := fdbTerms_two_get_sum_le hws hne_i
            exact (ctx.norm_dgArg_le_Linf hx (by have := ctx.hk; omega) hz).trans ctx.one_add_threeB_le_K0)
          (fun i hi => by
            have hne_i : i ≠ r₀ := fun h => hi (by simp [h])
            have hsum := fdbTerms_two_get_sum_le hws hne_i
            exact (ctx.norm_dhArg_le_Linf h₁ (by have := ctx.hk; omega) hz).trans
              (mul_le_mul_of_nonneg_right ctx.threeB_le_K0 (norm_nonneg _)))
          (fun i hi => by
            have hne_i : i ≠ r₀ := fun h => hi (by simp [h])
            have hsum := fdbTerms_two_get_sum_le hws hne_i
            exact (ctx.norm_dhArg_le_Linf h₂ (by have := ctx.hk; omega) hz).trans
              (mul_le_mul_of_nonneg_right ctx.threeB_le_K0 (norm_nonneg _)))
        dsimp only [Option.elim] at hpw
        exact hpw.trans (mul_le_mul_of_nonneg_right hcoeff_ws (by positivity))
      calc eLpNorm _ 2 μ1
          ≤ eLpNorm (fun z => coeff * G z) 2 μ1 := eLpNorm_mono_ae_real hpt
        _ = ENNReal.ofReal coeff * eLpNorm G 2 μ1 := by
            simpa [Real.enorm_eq_ofReal hcoeff_nn] using eLpNorm_const_smul coeff G 2 μ1
        _ ≤ ENNReal.ofReal coeff * ENNReal.ofReal (3 * ctx.K0 * ctx.Vfac * ‖h₁‖ * ‖h₂‖) := by gcongr
        _ = ENNReal.ofReal (coeff * (3 * ctx.K0 * ctx.Vfac) * ‖h₁‖ * ‖h₂‖) := by
            rw [← ENNReal.ofReal_mul hcoeff_nn]; congr 1; ring
    · push_neg at hbig
      have hpt : ∀ᵐ z ∂μ1,
          ‖evalTermD ctx.A (ctx.gArg (x + h₁)) (ctx.dgArg (x + h₁)) (ctx.h0Arg (x + h₁) h₂) (ctx.dhArg h₂) ws z -
            evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h₂) (ctx.dhArg h₂) ws z -
            evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h₁) (ctx.dhArg h₁)
              (ctx.h0Arg x h₂) (ctx.dhArg h₂) (ctx.d2Arg x h₁ h₂) ws z‖ ≤ coeff * (‖h₁‖ * ‖h₂‖) := by
        filter_upwards [ae_restrict_mem (ctx.disk_isOpen 1).measurableSet, hdg_eq] with z hz hdg_z
        have hzcl : z ∈ closedBall (0 : PlaneCoord) 1 := ball_subset_closedBall hz
        have heq_v : (fun r : Fin ws.length => ctx.dgArg (x + h₁) (ws.get r) z) =
            (fun r => ctx.dgArg x (ws.get r) z) + (fun r => ctx.dhArg h₁ (ws.get r) z) := by
          funext r; exact hdg_z r
        simp only [evalTermD, evalTermH, heq_v]
        let Ta : ContinuousMultilinearMap ℝ (fun _ : Fin ws.length => Args P E q n) (Out n) :=
          iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
        let Tb : ContinuousMultilinearMap ℝ (fun _ : Fin ws.length => Args P E q n) (Out n) :=
          iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg (x + h₁) z)
        let Ta1 : ContinuousMultilinearMap ℝ (fun _ : Fin (ws.length + 1) => Args P E q n) (Out n) :=
          iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
        let Tb1 : ContinuousMultilinearMap ℝ (fun _ : Fin (ws.length + 1) => Args P E q n) (Out n) :=
          iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg (x + h₁) z)
        let Ta2 : ContinuousMultilinearMap ℝ (fun _ : Fin (ws.length + 2) => Args P E q n) (Out n) :=
          iteratedFDeriv ℝ (ws.length + 2) ctx.A (ctx.gArg x z)
        let Δg : Args P E q n := ctx.gArg (x + h₁) z - ctx.gArg x z
        have hTtay_z : ‖Tb - Ta - Ta1.curryLeft Δg‖ ≤ εA * ctx.B * ‖h₁‖ := by
          have h0 := hδA h₁ hh₁_δA hxh₁ ws.length (by omega) z hzcl
          have h1 : εA * ‖ctx.gArg (x + h₁) z - ctx.gArg x z‖ ≤ εA * ctx.B * ‖h₁‖ :=
            (mul_le_mul_of_nonneg_left (ctx.norm_gArg_sub_le hx hxh₁ hzcl) hεA_pos.le).trans (le_of_eq (by ring))
          exact h0.trans h1
        have hT1tay_z : ‖Tb1 - Ta1 - Ta2.curryLeft Δg‖ ≤ εA * ctx.B * ‖h₁‖ := by
          have h0 := hδA h₁ hh₁_δA hxh₁ (ws.length + 1) hws_k z hzcl
          have h1 : εA * ‖ctx.gArg (x + h₁) z - ctx.gArg x z‖ ≤ εA * ctx.B * ‖h₁‖ :=
            (mul_le_mul_of_nonneg_left (ctx.norm_gArg_sub_le hx hxh₁ hzcl) hεA_pos.le).trans (le_of_eq (by ring))
          exact h0.trans h1
        have hpw := evalTermD_taylor_pointwise
          Ta Tb Ta1 Tb1 Ta2 Δg (ctx.h0Arg x h₁ z) (ctx.h0Arg x h₂ z)
          (ctx.h0Arg (x + h₁) h₂ z) (ctx.d2Arg x h₁ h₂)
          (fun r => ctx.dgArg x (ws.get r) z) (fun r => ctx.dhArg h₁ (ws.get r) z)
          (fun r => ctx.dhArg h₂ (ws.get r) z)
          ctx.hC.le ctx.hB.le ctx.one_le_K0 ctx.B_le_K0 hεA_pos.le hεt_pos.le
          (norm_nonneg h₁) hh₁_1 (norm_nonneg h₂)
          (ctx.hA_bd _ (ctx.gArg_mem_hood hxh₁ hzcl) ws.length (by omega))
          (ctx.hA_bd _ (ctx.gArg_mem_hood hx hzcl) (ws.length + 1) (by omega))
          (ctx.hA_bd _ (ctx.gArg_mem_hood hxh₁ hzcl) (ws.length + 1) (by omega))
          (ctx.hA_bd _ (ctx.gArg_mem_hood hx hzcl) (ws.length + 2) hws_k1)
          ((ctx.norm_iteratedFDeriv_A_sub_le (ctx.gArg_mem_hood hx hzcl) (ctx.gArg_mem_hood hxh₁ hzcl) (by omega)).trans
            ((mul_le_mul_of_nonneg_left (ctx.norm_gArg_sub_le hx hxh₁ hzcl) ctx.hC.le).trans (le_of_eq (by ring))))
          ((ctx.norm_iteratedFDeriv_A_sub_le (ctx.gArg_mem_hood hx hzcl) (ctx.gArg_mem_hood hxh₁ hzcl) hws_k).trans
            ((mul_le_mul_of_nonneg_left (ctx.norm_gArg_sub_le hx hxh₁ hzcl) ctx.hC.le).trans (le_of_eq (by ring))))
          hTtay_z
          hT1tay_z
          (ctx.norm_gArg_taylor_le hx hxh₁ hzcl)
          ((ctx.norm_h0Arg_le hx h₂ hz).trans (mul_le_mul_of_nonneg_right ctx.B_le_K0 (norm_nonneg _)))
          (ctx.norm_h0Arg_sub_le hx hxh₁ h₂ z)
          (hδt h₁ hh₁_δt h₂ z)
          none
          (fun i _ => (ctx.norm_dgArg_le_Linf hx (by have := hbig i; omega) hz).trans ctx.one_add_threeB_le_K0)
          (fun i _ => (ctx.norm_dhArg_le_Linf h₁ (by have := hbig i; omega) hz).trans
            (mul_le_mul_of_nonneg_right ctx.threeB_le_K0 (norm_nonneg _)))
          (fun i _ => (ctx.norm_dhArg_le_Linf h₂ (by have := hbig i; omega) hz).trans
            (mul_le_mul_of_nonneg_right ctx.threeB_le_K0 (norm_nonneg _)))
        dsimp only [Option.elim] at hpw
        exact hpw.trans (mul_le_mul_of_nonneg_right hcoeff_ws (mul_nonneg (norm_nonneg h₁) (norm_nonneg h₂)))
      have hvol_le : (volume (disk 1)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal ctx.Vfac := by
        rw [Vfac, Real.sqrt_eq_rpow]
        have h1 : (volume (disk 1)) ^ (1 / 2 : ℝ) = ENNReal.ofReal ((volume (disk 1)).toReal ^ (1 / 2 : ℝ)) := by
          rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
            ENNReal.ofReal_toReal ctx.volume_disk1_lt_top.ne]
        rw [h1]; exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
      calc eLpNorm _ 2 μ1
          ≤ (μ1 Set.univ) ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal (coeff * (‖h₁‖ * ‖h₂‖)) :=
            eLpNorm_le_of_ae_bound hpt
        _ = ENNReal.ofReal (coeff * (‖h₁‖ * ‖h₂‖)) * (volume (disk 1)) ^ (1 / 2 : ℝ) := by
            simp only [ENNReal.toReal_ofNat, ← one_div, μ1, Measure.restrict_apply_univ, mul_comm]
        _ ≤ ENNReal.ofReal (coeff * (‖h₁‖ * ‖h₂‖)) * ENNReal.ofReal ctx.Vfac := by gcongr
        _ ≤ ENNReal.ofReal (coeff * (3 * ctx.K0 * ctx.Vfac) * ‖h₁‖ * ‖h₂‖) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h3K0 : 1 ≤ 3 * ctx.K0 := by linarith [ctx.one_le_K0]
            have hnn : 0 ≤ coeff * (‖h₁‖ * ‖h₂‖) * ctx.Vfac := by positivity
            nlinarith
  -- Sum over `ws ∈ fdbTerms w` via triangle inequality on `eLpNorm`
  have hsum_bd : ∀ l : List (List (List (Fin 2))), (∀ ws ∈ l, ws ∈ fdbTerms w) →
      eLpNorm (fun z =>
        (l.map (fun ws => evalTermD ctx.A (ctx.gArg (x + h₁)) (ctx.dgArg (x + h₁)) (ctx.h0Arg (x + h₁) h₂) (ctx.dhArg h₂) ws z)).sum -
        (l.map (fun ws => evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h₂) (ctx.dhArg h₂) ws z)).sum -
        (l.map (fun ws => evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h₁) (ctx.dhArg h₁)
          (ctx.h0Arg x h₂) (ctx.dhArg h₂) (ctx.d2Arg x h₁ h₂) ws z)).sum) 2 μ1 ≤
      ENNReal.ofReal (l.length * (coeff * (3 * ctx.K0 * ctx.Vfac) * ‖h₁‖ * ‖h₂‖)) := by
    have hm_D : ∀ (y : X) (hy : y ∈ ball (0 : X) ctx.rad) (u : List (List (Fin 2))), u ∈ fdbTerms w →
        AEStronglyMeasurable (evalTermD ctx.A (ctx.gArg y) (ctx.dgArg y) (ctx.h0Arg y h₂) (ctx.dhArg h₂) u) μ1 := by
      intro y hy u hu
      have h1 : AEStronglyMeasurable (fun z => iteratedFDeriv ℝ (u.length + 1) ctx.A (ctx.gArg y z)
          (Fin.cons (ctx.h0Arg y h₂ z) (fun r => ctx.dgArg y (u.get r) z))) μ1 := by
        have heq : (fun z => iteratedFDeriv ℝ (u.length + 1) ctx.A (ctx.gArg y z)
            (Fin.cons (ctx.h0Arg y h₂ z) (fun r => ctx.dgArg y (u.get r) z))) =
            fun z => iteratedFDeriv ℝ (u.length + 1) ctx.A (ctx.gArg y z)
              (fun j => Fin.cases (ctx.h0Arg y h₂) (fun r => ctx.dgArg y (u.get r)) j z) := by
          funext z; congr 1; funext j; cases j using Fin.cases <;> rfl
        rw [heq]; refine ctx.aesm_iteratedFDeriv_apply hy fun j => ?_
        cases j using Fin.cases with
        | zero =>
          exact ((ctx.h0Arg_contDiffOn y h₂).continuousOn.mono ctx.disk1_subset_disk2).aestronglyMeasurable
            (ctx.disk_isOpen 1).measurableSet
        | succ r => exact ctx.dgArg_aesm y ((fdbTerms_get_length_le hu r).trans hw)
      have h2 : AEStronglyMeasurable (fun z => ∑ r : Fin u.length, iteratedFDeriv ℝ u.length ctx.A (ctx.gArg y z)
          (Function.update (fun i => ctx.dgArg y (u.get i) z) r (ctx.dhArg h₂ (u.get r) z))) μ1 := by
        refine Finset.aestronglyMeasurable_sum _ fun r _ => ?_
        have heq : (fun z => iteratedFDeriv ℝ u.length ctx.A (ctx.gArg y z)
            (Function.update (fun i => ctx.dgArg y (u.get i) z) r (ctx.dhArg h₂ (u.get r) z))) =
            fun z => iteratedFDeriv ℝ u.length ctx.A (ctx.gArg y z)
              (fun i => if i = r then ctx.dhArg h₂ (u.get r) z else ctx.dgArg y (u.get i) z) := by
          funext z; congr 1; funext i
          by_cases hi : i = r
          · subst hi; simp
          · simp [hi]
        rw [heq]; refine ctx.aesm_iteratedFDeriv_apply hy fun i => ?_
        by_cases hi : i = r
        · simpa [hi] using ctx.dhArg_aesm h₂ ((fdbTerms_get_length_le hu r).trans hw)
        · simpa [hi] using ctx.dgArg_aesm y ((fdbTerms_get_length_le hu i).trans hw)
      exact h1.add h2
    have hm_H : ∀ u ∈ fdbTerms w, AEStronglyMeasurable (evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x)
        (ctx.h0Arg x h₁) (ctx.dhArg h₁) (ctx.h0Arg x h₂) (ctx.dhArg h₂) (ctx.d2Arg x h₁ h₂) u) μ1 := by
      intro u hu
      have h1 : AEStronglyMeasurable (fun z => iteratedFDeriv ℝ (u.length + 2) ctx.A (ctx.gArg x z)
          (Fin.cons (ctx.h0Arg x h₁ z) (Fin.cons (ctx.h0Arg x h₂ z) (fun r => ctx.dgArg x (u.get r) z)))) μ1 := by
        have heq : (fun z => iteratedFDeriv ℝ (u.length + 2) ctx.A (ctx.gArg x z)
            (Fin.cons (ctx.h0Arg x h₁ z) (Fin.cons (ctx.h0Arg x h₂ z) (fun r => ctx.dgArg x (u.get r) z)))) =
            fun z => iteratedFDeriv ℝ (u.length + 2) ctx.A (ctx.gArg x z)
              (fun j => Fin.cases (ctx.h0Arg x h₁) (Fin.cases (ctx.h0Arg x h₂) (fun r => ctx.dgArg x (u.get r))) j z) := by
          funext z; congr 1; funext j; cases j using Fin.cases with
          | zero => rfl
          | succ j => cases j using Fin.cases <;> rfl
        rw [heq]; refine ctx.aesm_iteratedFDeriv_apply hx fun j => ?_
        cases j using Fin.cases with
        | zero =>
          exact ((ctx.h0Arg_contDiffOn x h₁).continuousOn.mono ctx.disk1_subset_disk2).aestronglyMeasurable
            (ctx.disk_isOpen 1).measurableSet
        | succ j => cases j using Fin.cases with
          | zero =>
            exact ((ctx.h0Arg_contDiffOn x h₂).continuousOn.mono ctx.disk1_subset_disk2).aestronglyMeasurable
              (ctx.disk_isOpen 1).measurableSet
          | succ r => exact ctx.dgArg_aesm x ((fdbTerms_get_length_le hu r).trans hw)
      have h2 : AEStronglyMeasurable (fun z => iteratedFDeriv ℝ (u.length + 1) ctx.A (ctx.gArg x z)
          (Fin.cons (ctx.d2Arg x h₁ h₂) (fun r => ctx.dgArg x (u.get r) z))) μ1 := by
        have heq : (fun z => iteratedFDeriv ℝ (u.length + 1) ctx.A (ctx.gArg x z)
            (Fin.cons (ctx.d2Arg x h₁ h₂) (fun r => ctx.dgArg x (u.get r) z))) =
            fun z => iteratedFDeriv ℝ (u.length + 1) ctx.A (ctx.gArg x z)
              (fun j => Fin.cases (fun _ => ctx.d2Arg x h₁ h₂) (fun r => ctx.dgArg x (u.get r)) j z) := by
          funext z; congr 1; funext j; cases j using Fin.cases <;> rfl
        rw [heq]; refine ctx.aesm_iteratedFDeriv_apply hx fun j => ?_
        cases j using Fin.cases with
        | zero => exact aestronglyMeasurable_const
        | succ r => exact ctx.dgArg_aesm x ((fdbTerms_get_length_le hu r).trans hw)
      have h34 : ∀ ha hb : X, AEStronglyMeasurable (fun z => ∑ r : Fin u.length,
          iteratedFDeriv ℝ (u.length + 1) ctx.A (ctx.gArg x z)
            (Fin.cons (ctx.h0Arg x ha z) (Function.update (fun i => ctx.dgArg x (u.get i) z) r (ctx.dhArg hb (u.get r) z)))) μ1 := by
        intro ha hb; refine Finset.aestronglyMeasurable_sum _ fun r _ => ?_
        have heq : (fun z => iteratedFDeriv ℝ (u.length + 1) ctx.A (ctx.gArg x z)
            (Fin.cons (ctx.h0Arg x ha z) (Function.update (fun i => ctx.dgArg x (u.get i) z) r (ctx.dhArg hb (u.get r) z)))) =
            fun z => iteratedFDeriv ℝ (u.length + 1) ctx.A (ctx.gArg x z)
              (fun j => Fin.cases (ctx.h0Arg x ha) (fun i => if i = r then ctx.dhArg hb (u.get r) else ctx.dgArg x (u.get i)) j z) := by
          funext z; congr 1; funext j; cases j using Fin.cases with
          | zero => rfl
          | succ i =>
            by_cases hi : i = r
            · subst hi; simp
            · simp [hi]
        rw [heq]; refine ctx.aesm_iteratedFDeriv_apply hx fun j => ?_
        cases j using Fin.cases with
        | zero =>
          exact ((ctx.h0Arg_contDiffOn x ha).continuousOn.mono ctx.disk1_subset_disk2).aestronglyMeasurable
            (ctx.disk_isOpen 1).measurableSet
        | succ i =>
          by_cases hi : i = r
          · simpa [hi] using ctx.dhArg_aesm hb ((fdbTerms_get_length_le hu r).trans hw)
          · simpa [hi] using ctx.dgArg_aesm x ((fdbTerms_get_length_le hu i).trans hw)
      have h5 : AEStronglyMeasurable (fun z => ∑ r : Fin u.length, ∑ s ∈ Finset.univ.erase r,
          iteratedFDeriv ℝ u.length ctx.A (ctx.gArg x z)
            (Function.update (Function.update (fun i => ctx.dgArg x (u.get i) z) r (ctx.dhArg h₂ (u.get r) z))
              s (ctx.dhArg h₁ (u.get s) z))) μ1 := by
        refine Finset.aestronglyMeasurable_sum _ fun r _ => Finset.aestronglyMeasurable_sum _ fun s hs => ?_
        have hrs : r ≠ s := (Finset.mem_erase.1 hs).1.symm
        have heq : (fun z => iteratedFDeriv ℝ u.length ctx.A (ctx.gArg x z)
            (Function.update (Function.update (fun i => ctx.dgArg x (u.get i) z) r (ctx.dhArg h₂ (u.get r) z))
              s (ctx.dhArg h₁ (u.get s) z))) =
            fun z => iteratedFDeriv ℝ u.length ctx.A (ctx.gArg x z)
              (fun i => if i = s then ctx.dhArg h₁ (u.get s) z else if i = r then ctx.dhArg h₂ (u.get r) z else ctx.dgArg x (u.get i) z) := by
          funext z; congr 1; funext i
          by_cases his : i = s
          · subst his; simp
          · by_cases hir : i = r
            · subst hir; simp [his]
            · simp [his, hir]
        rw [heq]; refine ctx.aesm_iteratedFDeriv_apply hx fun i => ?_
        by_cases his : i = s
        · simpa [his] using ctx.dhArg_aesm h₁ ((fdbTerms_get_length_le hu s).trans hw)
        · by_cases hir : i = r
          · simpa [his, hir, hrs] using ctx.dhArg_aesm h₂ ((fdbTerms_get_length_le hu r).trans hw)
          · simpa [his, hir] using ctx.dgArg_aesm x ((fdbTerms_get_length_le hu i).trans hw)
      exact (((h1.add h2).add (h34 h₂ h₁)).add (h34 h₁ h₂)).add h5
    intro l hl
    induction l with
    | nil => simp
    | cons ws t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hws := hl ws (List.mem_cons_self ws t)
      have hrew : (fun z =>
          (evalTermD ctx.A (ctx.gArg (x + h₁)) (ctx.dgArg (x + h₁)) (ctx.h0Arg (x + h₁) h₂) (ctx.dhArg h₂) ws z +
            (t.map (fun ws => evalTermD ctx.A (ctx.gArg (x + h₁)) (ctx.dgArg (x + h₁)) (ctx.h0Arg (x + h₁) h₂) (ctx.dhArg h₂) ws z)).sum) -
          (evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h₂) (ctx.dhArg h₂) ws z +
            (t.map (fun ws => evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h₂) (ctx.dhArg h₂) ws z)).sum) -
          (evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h₁) (ctx.dhArg h₁) (ctx.h0Arg x h₂) (ctx.dhArg h₂) (ctx.d2Arg x h₁ h₂) ws z +
            (t.map (fun ws => evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h₁) (ctx.dhArg h₁) (ctx.h0Arg x h₂) (ctx.dhArg h₂) (ctx.d2Arg x h₁ h₂) ws z)).sum)) =
          fun z =>
            (evalTermD ctx.A (ctx.gArg (x + h₁)) (ctx.dgArg (x + h₁)) (ctx.h0Arg (x + h₁) h₂) (ctx.dhArg h₂) ws z -
              evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h₂) (ctx.dhArg h₂) ws z -
              evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h₁) (ctx.dhArg h₁) (ctx.h0Arg x h₂) (ctx.dhArg h₂) (ctx.d2Arg x h₁ h₂) ws z) +
            ((t.map (fun ws => evalTermD ctx.A (ctx.gArg (x + h₁)) (ctx.dgArg (x + h₁)) (ctx.h0Arg (x + h₁) h₂) (ctx.dhArg h₂) ws z)).sum -
              (t.map (fun ws => evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h₂) (ctx.dhArg h₂) ws z)).sum -
              (t.map (fun ws => evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h₁) (ctx.dhArg h₁) (ctx.h0Arg x h₂) (ctx.dhArg h₂) (ctx.d2Arg x h₁ h₂) ws z)).sum) := by
        funext z; abel
      rw [hrew]
      have hm_ws := ((hm_D (x + h₁) hxh₁ ws hws).sub (hm_D x hx ws hws)).sub (hm_H ws hws)
      have hm_list : ∀ l : List (List (List (Fin 2))), (∀ u ∈ l, u ∈ fdbTerms w) →
          AEStronglyMeasurable (fun z =>
            (l.map (fun ws => evalTermD ctx.A (ctx.gArg (x + h₁)) (ctx.dgArg (x + h₁)) (ctx.h0Arg (x + h₁) h₂) (ctx.dhArg h₂) ws z)).sum -
            (l.map (fun ws => evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h₂) (ctx.dhArg h₂) ws z)).sum -
            (l.map (fun ws => evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h₁) (ctx.dhArg h₁) (ctx.h0Arg x h₂) (ctx.dhArg h₂) (ctx.d2Arg x h₁ h₂) ws z)).sum) μ1 := by
        intro l
        induction l with
        | nil => intro _; simp only [List.map_nil, List.sum_nil, sub_self]; exact aestronglyMeasurable_const
        | cons a b ihb =>
          intro hbl
          simp only [List.map_cons, List.sum_cons]
          have ha := hbl a (List.mem_cons_self a b)
          have hrew' : (fun z =>
              (evalTermD ctx.A (ctx.gArg (x + h₁)) (ctx.dgArg (x + h₁)) (ctx.h0Arg (x + h₁) h₂) (ctx.dhArg h₂) a z +
                (b.map (fun ws => evalTermD ctx.A (ctx.gArg (x + h₁)) (ctx.dgArg (x + h₁)) (ctx.h0Arg (x + h₁) h₂) (ctx.dhArg h₂) ws z)).sum) -
              (evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h₂) (ctx.dhArg h₂) a z +
                (b.map (fun ws => evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h₂) (ctx.dhArg h₂) ws z)).sum) -
              (evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h₁) (ctx.dhArg h₁) (ctx.h0Arg x h₂) (ctx.dhArg h₂) (ctx.d2Arg x h₁ h₂) a z +
                (b.map (fun ws => evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h₁) (ctx.dhArg h₁) (ctx.h0Arg x h₂) (ctx.dhArg h₂) (ctx.d2Arg x h₁ h₂) ws z)).sum)) =
              fun z =>
                (evalTermD ctx.A (ctx.gArg (x + h₁)) (ctx.dgArg (x + h₁)) (ctx.h0Arg (x + h₁) h₂) (ctx.dhArg h₂) a z -
                  evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h₂) (ctx.dhArg h₂) a z -
                  evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h₁) (ctx.dhArg h₁) (ctx.h0Arg x h₂) (ctx.dhArg h₂) (ctx.d2Arg x h₁ h₂) a z) +
                ((b.map (fun ws => evalTermD ctx.A (ctx.gArg (x + h₁)) (ctx.dgArg (x + h₁)) (ctx.h0Arg (x + h₁) h₂) (ctx.dhArg h₂) ws z)).sum -
                  (b.map (fun ws => evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h₂) (ctx.dhArg h₂) ws z)).sum -
                  (b.map (fun ws => evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h₁) (ctx.dhArg h₁) (ctx.h0Arg x h₂) (ctx.dhArg h₂) (ctx.d2Arg x h₁ h₂) ws z)).sum) := by
            funext z; abel
          rw [hrew']
          exact (((hm_D (x + h₁) hxh₁ a ha).sub (hm_D x hx a ha)).sub (hm_H a ha)).add
            (ihb fun u hu => hbl u (List.mem_cons_of_mem a hu))
      have hm_t := hm_list t fun u hu => hl u (List.mem_cons_of_mem ws hu)
      calc eLpNorm _ 2 μ1
          ≤ eLpNorm _ 2 μ1 + eLpNorm _ 2 μ1 := eLpNorm_add_le hm_ws hm_t (by norm_num)
        _ ≤ ENNReal.ofReal (coeff * (3 * ctx.K0 * ctx.Vfac) * ‖h₁‖ * ‖h₂‖) +
            ENNReal.ofReal (t.length * (coeff * (3 * ctx.K0 * ctx.Vfac) * ‖h₁‖ * ‖h₂‖)) :=
            add_le_add (hws_bd ws hws) (ih fun u hu => hl u (List.mem_cons_of_mem ws hu))
        _ = ENNReal.ofReal ((t.length + 1 : ℝ) * (coeff * (3 * ctx.K0 * ctx.Vfac) * ‖h₁‖ * ‖h₂‖)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  refine (hsum_bd (fdbTerms w) (fun _ h => h)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hL : ((fdbTerms w).length : ℝ) ≤ L := by dsimp only [L]; linarith
  have h1 : ((fdbTerms w).length : ℝ) * (coeff * (3 * ctx.K0 * ctx.Vfac) * ‖h₁‖ * ‖h₂‖) ≤
      (εA * ctx.B * (w.length + 1) + εt * ctx.C + C_q * ‖h₁‖) * K_tot * ‖h₁‖ * ‖h₂‖ := by
    have hnn : 0 ≤ coeff * (3 * ctx.K0 * ctx.Vfac) * ‖h₁‖ * ‖h₂‖ := by positivity
    calc ((fdbTerms w).length : ℝ) * (coeff * (3 * ctx.K0 * ctx.Vfac) * ‖h₁‖ * ‖h₂‖)
        ≤ L * (coeff * (3 * ctx.K0 * ctx.Vfac) * ‖h₁‖ * ‖h₂‖) := mul_le_mul_of_nonneg_right hL hnn
      _ = (εA * ctx.B * (w.length + 1) + εt * ctx.C + C_q * ‖h₁‖) * K_tot * ‖h₁‖ * ‖h₂‖ := by
          dsimp only [K_tot, coeff]; ring
  have h2 : (εA * ctx.B * (w.length + 1) + εt * ctx.C + C_q * ‖h₁‖) * K_tot ≤ ε := by
    calc (εA * ctx.B * (w.length + 1) + εt * ctx.C + C_q * ‖h₁‖) * K_tot
        = εA * ctx.B * (w.length + 1) * K_tot + εt * ctx.C * K_tot + C_q * ‖h₁‖ * K_tot := by
          rw [add_mul, add_mul]
      _ ≤ ε / 3 + ε / 3 + ε / 3 := add_le_add (add_le_add hεA_bd.le hεt_bd.le) hq_bd
      _ = ε := by ring
  have h3 : (εA * ctx.B * (w.length + 1) + εt * ctx.C + C_q * ‖h₁‖) * K_tot * ‖h₁‖ * ‖h₂‖ ≤ ε * ‖h₁‖ * ‖h₂‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (norm_nonneg h₁)) (norm_nonneg h₂)
  exact h1.trans h3

end InnerCtx

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Compose.Inner
