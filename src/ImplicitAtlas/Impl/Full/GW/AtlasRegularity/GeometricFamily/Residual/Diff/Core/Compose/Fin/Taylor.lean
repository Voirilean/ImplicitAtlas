import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Compose.Fin.Bounds

/-!
# `L²` Taylor Expansions, Linearity, and Bundle Membership for `jetF`, `jetD`, `jetH`

Proves:
- `AEStronglyMeasurable` and `eLpNorm` bounds for `jetF`, `jetD`, `jetH` and their `bundle` lifts,
- a.e. linearity of `jetD` in `h` and a.e. bilinearity of `jetH` in `(h₁, h₂)`,
- `L²(disk 1)` little-`o` Taylor remainder bounds for `jetF (x + h) - jetF x - jetD x h` and
  `jetD (x + h₁) h₂ - jetD x h₂ - jetH x h₁ h₂`.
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

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Compose.Fin

/-! ### 1. Multilinear telescoping identities -/

/-- Interpolation vector: takes `v i + w i` for `i < j` and `v i` for `i ≥ j`. -/
def cmmMix {m : ℕ} {F : Type*} [Add F] (v w : Fin m → F) (j : ℕ) (i : Fin m) : F :=
  if i.val < j then v i + w i else v i

theorem cmmMix_zero {m : ℕ} {F : Type*} [Add F] (v w : Fin m → F) : cmmMix v w 0 = v := by
  funext i; simp [cmmMix]

theorem cmmMix_eq_add {m : ℕ} {F : Type*} [Add F] (v w : Fin m → F) : cmmMix v w m = v + w := by
  funext i; simp [cmmMix, i.isLt]

theorem cmm_mix_step {m : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin m => F) G)
    (v w : Fin m → F) (r : Fin m) :
    L (cmmMix v w (r.val + 1)) - L (cmmMix v w r.val) =
      L (Function.update (cmmMix v w r.val) r (w r)) := by
  have h1 : cmmMix v w (r.val + 1) = Function.update (cmmMix v w r.val) r (v r + w r) := by
    funext i
    by_cases hi : i = r
    · subst hi; simp [cmmMix]
    · simp only [Function.update_of_ne hi, cmmMix]
      have hne : i.val ≠ r.val := fun h => hi (Fin.ext h)
      have hiff : i.val < r.val + 1 ↔ i.val < r.val := by omega
      simp [hiff]
  have h2 : cmmMix v w r.val = Function.update (cmmMix v w r.val) r (v r) := by
    funext i
    by_cases hi : i = r
    · subst hi; simp [cmmMix]
    · simp [Function.update_of_ne hi]
  rw [h1, L.map_update_add, ← h2]
  abel

theorem cmm_add_sub_eq {m : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin m => F) G)
    (v w : Fin m → F) :
    L (v + w) - L v = ∑ r : Fin m, L (Function.update (cmmMix v w r.val) r (w r)) := by
  have htele : ∀ j : ℕ, j ≤ m →
      L (cmmMix v w j) - L v =
        ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.val < j),
          L (Function.update (cmmMix v w r.val) r (w r)) := by
    intro j
    induction j with
    | zero => intro _; simp [cmmMix_zero]
    | succ j ih =>
      intro hj
      let rj : Fin m := ⟨j, hj⟩
      have hfilt : Finset.univ.filter (fun r : Fin m => r.val < j + 1) =
          insert rj (Finset.univ.filter (fun r : Fin m => r.val < j)) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, rj]
        omega
      have hnotmem : rj ∉ Finset.univ.filter (fun r : Fin m => r.val < j) := by
        simp [rj]
      rw [hfilt, Finset.sum_insert hnotmem, ← ih (Nat.le_of_succ_le hj)]
      have hstep := cmm_mix_step L v w rj
      simp only [rj] at hstep
      rw [← hstep]
      abel
  simpa [cmmMix_eq_add] using htele m le_rfl

theorem cmm_add_sub_linear_eq {m : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin m => F) G)
    (v w : Fin m → F) :
    L (v + w) - L v - ∑ r : Fin m, L (Function.update v r (w r)) =
      ∑ r : Fin m, ∑ s ∈ Finset.univ.filter (fun s : Fin m => s.val < r.val),
        L (Function.update (Function.update (cmmMix v w s.val) r (w r)) s (w s)) := by
  rw [cmm_add_sub_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  have htele : ∀ j : ℕ, j ≤ r.val →
      L (Function.update (cmmMix v w j) r (w r)) - L (Function.update v r (w r)) =
        ∑ s ∈ Finset.univ.filter (fun s : Fin m => s.val < j),
          L (Function.update (Function.update (cmmMix v w s.val) r (w r)) s (w s)) := by
    intro j
    induction j with
    | zero => intro _; simp [cmmMix_zero]
    | succ j ih =>
      intro hj
      let sj : Fin m := ⟨j, by have := r.isLt; omega⟩
      have hsj_ne : sj ≠ r := fun h => by have := congrArg Fin.val h; dsimp [sj] at this; omega
      have hfilt : Finset.univ.filter (fun s : Fin m => s.val < j + 1) =
          insert sj (Finset.univ.filter (fun s : Fin m => s.val < j)) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, sj]
        omega
      have hnotmem : sj ∉ Finset.univ.filter (fun s : Fin m => s.val < j) := by simp [sj]
      rw [hfilt, Finset.sum_insert hnotmem, ← ih (Nat.le_of_succ_le hj)]
      have h1 : Function.update (cmmMix v w (j + 1)) r (w r) =
          Function.update (Function.update (cmmMix v w j) r (w r)) sj (v sj + w sj) := by
        funext i
        by_cases hi : i = sj
        · subst hi; simp [Function.update_of_ne hsj_ne, cmmMix, sj]
        · rw [Function.update_of_ne hi]
          by_cases hir : i = r
          · subst hir; simp
          · simp only [Function.update_of_ne hir, cmmMix]
            have hne : i.val ≠ j := fun h => hi (Fin.ext h)
            have hiff : i.val < j + 1 ↔ i.val < j := by omega
            simp [hiff]
      have h2 : Function.update (cmmMix v w j) r (w r) =
          Function.update (Function.update (cmmMix v w j) r (w r)) sj (v sj) := by
        funext i
        by_cases hi : i = sj
        · subst hi; simp [Function.update_of_ne hsj_ne, cmmMix, sj]
        · simp [Function.update_of_ne hi]
      have hstep : L (Function.update (cmmMix v w (j + 1)) r (w r)) -
          L (Function.update (cmmMix v w j) r (w r)) =
          L (Function.update (Function.update (cmmMix v w j) r (w r)) sj (w sj)) := by
        rw [h1, L.map_update_add, ← h2]; abel
      rw [← hstep]; abel
  exact htele r.val le_rfl

namespace InnerCtx

variable {P E X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {q n k : ℕ}
  (ctx : InnerCtx P E X q n k)

/-- Fast instance avoiding typeclass search timeout on `Args P E q n`. -/
instance instSecondCountableTopologyEitherPlaneCoordArgs :
    SecondCountableTopologyEither PlaneCoord (Args P E q n) :=
  ⟨Or.inl inferInstance⟩

/-- Shorthand for the Faà di Bruno jet of `F x`. -/
abbrev jetF (x : X) (w : List (Fin 2)) (z : PlaneCoord) : Out n :=
  jetSumF ctx.A (ctx.gArg x) (ctx.dgArg x) w z

/-- Shorthand for the Faà di Bruno jet of `D x h`. -/
abbrev jetD (x h : X) (w : List (Fin 2)) (z : PlaneCoord) : Out n :=
  jetSumD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h) (ctx.dhArg h) w z

/-- Shorthand for the Faà di Bruno jet of `H x h₁ h₂`. -/
abbrev jetH (x h₁ h₂ : X) (w : List (Fin 2)) (z : PlaneCoord) : Out n :=
  jetSumH ctx.A (ctx.gArg x) (ctx.dgArg x)
    (ctx.h0Arg x h₁) (ctx.dhArg h₁) (ctx.h0Arg x h₂) (ctx.dhArg h₂) (ctx.d2Arg x h₁ h₂) w z

/-! ### 2. Convexity of `Hood` and MVT / Taylor lemmas for `A` -/

theorem hood_convex : Convex ℝ (Hood (P := P) (E := E) q n ctx.ρ) := by
  intro a ha b hb s t hs ht hst
  rcases ha with ⟨ha1, ha2, ha3, ha4, ha5, ha6⟩
  rcases hb with ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩
  have hball : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {r : ℝ}
      {u v : V}, ‖u‖ < r → ‖v‖ < r → ‖s • u + t • v‖ < r := fun hu hv =>
    mem_ball_zero_iff.1 (convex_ball (0 : _) _ (mem_ball_zero_iff.2 hu) (mem_ball_zero_iff.2 hv) hs ht hst)
  dsimp only [Hood, Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply]
  refine ⟨?_, ?_, ?_, fun j => ?_, ?_, ?_⟩
  · try simp only [mem_ball_zero_iff] at ha1 hb1 ⊢
    exact hball ha1 hb1
  · try simp only [mem_ball_zero_iff] at ha2 hb2 ⊢
    exact hball ha2 hb2
  · try simp only [mem_ball_zero_iff] at ha3 hb3 ⊢
    exact hball ha3 hb3
  · have ha4j := ha4 j; have hb4j := hb4 j
    try simp only [mem_ball_zero_iff] at ha4j hb4j ⊢
    exact hball ha4j hb4j
  · try simp only [mem_ball_zero_iff] at ha5 hb5 ⊢
    exact hball ha5 hb5
  · try simp only [mem_ball_zero_iff] at ha6 hb6 ⊢
    exact hball ha6 hb6

set_option maxHeartbeats 800000 in
theorem norm_iteratedFDeriv_A_sub_le {a b : Args P E q n}
    (ha : a ∈ Hood (P := P) (E := E) q n ctx.ρ)
    (hb : b ∈ Hood (P := P) (E := E) q n ctx.ρ)
    {m : ℕ} (hm : m ≤ k) :
    ‖iteratedFDeriv ℝ m ctx.A b - iteratedFDeriv ℝ m ctx.A a‖ ≤ ctx.C * ‖b - a‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg ctx.hC.le (norm_nonneg _)) fun v => ?_
  let γ : ℝ → Args P E q n := fun t => a + t • (b - a)
  let f : ℝ → Out n := fun t => iteratedFDeriv ℝ m ctx.A (γ t) v
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Hood (P := P) (E := E) q n ctx.ρ := by
    intro t ht
    have heq : γ t = (1 - t) • a + t • b := by
      dsimp only [γ]; rw [sub_eq_add_neg (1 : ℝ) t, add_smul, one_smul, neg_smul, smul_sub]; abel
    rw [heq]
    exact ctx.hood_convex ha hb (by linarith [ht.2]) ht.1 (by ring)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt f (iteratedFDeriv ℝ (m + 1) ctx.A (γ t) (Fin.cons (b - a) v)) t := by
    intro t ht
    have hA' := hasFDerivAt_iteratedFDeriv_apply (hood_isOpen q n ctx.ρ) ctx.hA_cd (hγ_mem t ht) m v (by omega)
    have hγd : HasDerivAt γ (b - a) t := by
      simpa using (hasDerivAt_const t a).add ((hasDerivAt_id t).smul_const (b - a))
    have h3 := hA'.comp_hasDerivAt t hγd
    have hupd : Function.update (Fin.cons (α := fun _ => Args P E q n) (0 : Args P E q n) v) 0 (b - a) =
        Fin.cons (b - a) v := by
      funext i; cases i using Fin.cases <;> simp [Fin.succ_ne_zero]
    simpa [f, ContinuousMultilinearMap.toContinuousLinearMap_apply, hupd] using h3
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ (m + 1) ctx.A (γ t) (Fin.cons (b - a) v)‖ ≤
        ctx.C * ‖b - a‖ * ∏ i : Fin m, ‖v i‖ := by
    intro t ht
    let w : Fin (m + 1) → Args P E q n := Fin.cons (b - a) v
    have hprod : ∏ i : Fin (m + 1), ‖w i‖ = ‖b - a‖ * ∏ i : Fin m, ‖v i‖ := by
      rw [Fin.prod_univ_succ]; simp only [w, Fin.cons_zero, Fin.cons_succ]
    calc ‖iteratedFDeriv ℝ (m + 1) ctx.A (γ t) w‖
        ≤ ‖iteratedFDeriv ℝ (m + 1) ctx.A (γ t)‖ * ∏ i : Fin (m + 1), ‖w i‖ :=
          ContinuousMultilinearMap.le_opNorm _ w
      _ = ‖iteratedFDeriv ℝ (m + 1) ctx.A (γ t)‖ * (‖b - a‖ * ∏ i : Fin m, ‖v i‖) := by rw [hprod]
      _ ≤ ctx.C * (‖b - a‖ * ∏ i : Fin m, ‖v i‖) :=
          mul_le_mul_of_nonneg_right (ctx.hA_bd _ (hγ_mem t ht) (m + 1) (by omega))
            (mul_nonneg (norm_nonneg (b - a)) (Finset.prod_nonneg fun i _ => norm_nonneg (v i)))
      _ = ctx.C * ‖b - a‖ * ∏ i : Fin m, ‖v i‖ := by ring
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hderiv t ht).hasDerivWithinAt) hbd
    (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
  have hf1 : f 1 = iteratedFDeriv ℝ m ctx.A b v := by simp [f, γ]
  have hf0 : f 0 = iteratedFDeriv ℝ m ctx.A a v := by simp [f, γ]
  simpa [hf1, hf0, ContinuousMultilinearMap.sub_apply] using hmvt

set_option maxHeartbeats 800000 in
/-- 1st-order Taylor remainder for `iteratedFDeriv ℝ m A` on `Hood` given a bound `ε` on
`‖iteratedFDeriv (m+1) A y - iteratedFDeriv (m+1) A a‖` along the segment `[a, b]`. -/
theorem norm_iteratedFDeriv_A_taylor_le {a b : Args P E q n}
    (ha : a ∈ Hood (P := P) (E := E) q n ctx.ρ)
    (hb : b ∈ Hood (P := P) (E := E) q n ctx.ρ)
    (m : ℕ) (hm' : m + 2 ≤ k + 3) {ε : ℝ} (hε : 0 ≤ ε)
    (hseg : ∀ y ∈ segment ℝ a b,
      ‖iteratedFDeriv ℝ (m + 1) ctx.A y - iteratedFDeriv ℝ (m + 1) ctx.A a‖ ≤ ε) :
    ‖iteratedFDeriv ℝ m ctx.A b - iteratedFDeriv ℝ m ctx.A a -
      (iteratedFDeriv ℝ (m + 1) ctx.A a).curryLeft (b - a)‖ ≤ ε * ‖b - a‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg hε (norm_nonneg _)) fun v => ?_
  let γ : ℝ → Args P E q n := fun t => a + t • (b - a)
  let c0 : Out n := iteratedFDeriv ℝ (m + 1) ctx.A a (Fin.cons (b - a) v)
  let f : ℝ → Out n := fun t => iteratedFDeriv ℝ m ctx.A (γ t) v - t • c0
  have hγ_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ segment ℝ a b := by
    intro t ht
    refine ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, ?_⟩
    dsimp only [γ]; rw [sub_eq_add_neg (1 : ℝ) t, add_smul, one_smul, neg_smul, smul_sub]; abel
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Hood (P := P) (E := E) q n ctx.ρ :=
    fun t ht => ctx.hood_convex.segment_subset ha hb (hγ_seg t ht)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt f ((iteratedFDeriv ℝ (m + 1) ctx.A (γ t) - iteratedFDeriv ℝ (m + 1) ctx.A a)
        (Fin.cons (b - a) v)) t := by
    intro t ht
    have hA' := hasFDerivAt_iteratedFDeriv_apply (hood_isOpen q n ctx.ρ) ctx.hA_cd (hγ_mem t ht) m v (by omega)
    have hγd : HasDerivAt γ (b - a) t := by
      simpa using (hasDerivAt_const t a).add ((hasDerivAt_id t).smul_const (b - a))
    have h3 := hA'.comp_hasDerivAt t hγd
    have h4 : HasDerivAt (fun s : ℝ => s • c0) c0 t := by
      simpa using (hasDerivAt_id t).smul_const c0
    have hupd : Function.update (Fin.cons (α := fun _ => Args P E q n) (0 : Args P E q n) v) 0 (b - a) =
        Fin.cons (b - a) v := by
      funext i; cases i using Fin.cases <;> simp [Fin.succ_ne_zero]
    simpa [f, c0, ContinuousMultilinearMap.sub_apply,
      ContinuousMultilinearMap.toContinuousLinearMap_apply, hupd] using h3.sub h4
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(iteratedFDeriv ℝ (m + 1) ctx.A (γ t) - iteratedFDeriv ℝ (m + 1) ctx.A a)
        (Fin.cons (b - a) v)‖ ≤ ε * ‖b - a‖ * ∏ i : Fin m, ‖v i‖ := by
    intro t ht
    let w : Fin (m + 1) → Args P E q n := Fin.cons (b - a) v
    have hprod : ∏ i : Fin (m + 1), ‖w i‖ = ‖b - a‖ * ∏ i : Fin m, ‖v i‖ := by
      rw [Fin.prod_univ_succ]; simp only [w, Fin.cons_zero, Fin.cons_succ]
    calc ‖(iteratedFDeriv ℝ (m + 1) ctx.A (γ t) - iteratedFDeriv ℝ (m + 1) ctx.A a) w‖
        ≤ ‖iteratedFDeriv ℝ (m + 1) ctx.A (γ t) - iteratedFDeriv ℝ (m + 1) ctx.A a‖ *
            ∏ i : Fin (m + 1), ‖w i‖ :=
          ContinuousMultilinearMap.le_opNorm _ w
      _ = ‖iteratedFDeriv ℝ (m + 1) ctx.A (γ t) - iteratedFDeriv ℝ (m + 1) ctx.A a‖ *
            (‖b - a‖ * ∏ i : Fin m, ‖v i‖) := by rw [hprod]
      _ ≤ ε * (‖b - a‖ * ∏ i : Fin m, ‖v i‖) :=
          mul_le_mul_of_nonneg_right (hseg _ (hγ_seg t ht))
            (mul_nonneg (norm_nonneg (b - a)) (Finset.prod_nonneg fun i _ => norm_nonneg (v i)))
      _ = ε * ‖b - a‖ * ∏ i : Fin m, ‖v i‖ := by ring
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hderiv t ht).hasDerivWithinAt) hbd
    (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
  have hsub : f 1 - f 0 = (iteratedFDeriv ℝ m ctx.A b - iteratedFDeriv ℝ m ctx.A a -
      (iteratedFDeriv ℝ (m + 1) ctx.A a).curryLeft (b - a)) v := by
    simp only [f, γ, c0, one_smul, zero_smul, add_zero, sub_zero, add_sub_cancel,
      ContinuousMultilinearMap.sub_apply, ContinuousMultilinearMap.curryLeft_apply]
    abel
  rw [← hsub]
  simpa using hmvt

set_option maxHeartbeats 800000 in
/-- Compact uniform continuity of `iteratedFDeriv ℝ (m + 1) A` around `gArg x '' closedBall 0 1`. -/
theorem iteratedFDeriv_A_unif_cont {x : X} (hx : x ∈ ball (0 : X) ctx.rad)
    (m : ℕ) (hm' : m + 1 ≤ k + 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ z ∈ closedBall (0 : PlaneCoord) 1,
      ∀ y ∈ Hood (P := P) (E := E) q n ctx.ρ,
        ‖y - ctx.gArg x z‖ < η →
          ‖iteratedFDeriv ℝ (m + 1) ctx.A y - iteratedFDeriv ℝ (m + 1) ctx.A (ctx.gArg x z)‖ ≤ ε := by
  let φ := iteratedFDeriv ℝ (m + 1) ctx.A
  have hg_cont : ContinuousOn (ctx.gArg x) (disk 2) := (ctx.gArg_contDiffOn x).continuousOn
  have hex : ∀ z ∈ closedBall (0 : PlaneCoord) 1,
      ∃ ηz > 0, ∃ δz > 0,
        (∀ y, ‖y - ctx.gArg x z‖ < 2 * ηz → ‖φ y - φ (ctx.gArg x z)‖ < ε / 2) ∧
        (∀ z' ∈ ball z δz, ‖ctx.gArg x z' - ctx.gArg x z‖ < ηz) := by
    intro z hz
    have hmem := ctx.gArg_mem_hood hx hz
    have hcont_at :=
      ((ctx.hA_cd.contDiffAt ((hood_isOpen q n ctx.ρ).mem_nhds hmem)).iteratedFDeriv_right
        (m := (0 : ℕ)) (i := m + 1) (by exact_mod_cast (by omega : 0 + (m + 1) ≤ k + 3))).continuousAt
    obtain ⟨η', hη'pos, hη'⟩ := Metric.continuousAt_iff.1 hcont_at (ε / 2) (half_pos hε)
    have hηz_pos : 0 < η' / 2 := half_pos hη'pos
    have hg_at : ContinuousAt (ctx.gArg x) z :=
      hg_cont.continuousAt ((ctx.disk_isOpen 2).mem_nhds (ctx.closedBall1_subset_disk2 hz))
    obtain ⟨δz, hδz_pos, hδz⟩ := Metric.continuousAt_iff.1 hg_at (η' / 2) hηz_pos
    refine ⟨η' / 2, hηz_pos, δz, hδz_pos, fun y hy => ?_, fun z' hz' => ?_⟩
    · simpa [dist_eq_norm] using hη' (by rw [dist_eq_norm]; linarith)
    · simpa [dist_eq_norm] using hδz (by simpa [mem_ball] using hz')
  choose ηz hηz_pos δz hδz_pos hφz hgz using hex
  have hcomp : IsCompact (closedBall (0 : PlaneCoord) 1) := isCompact_closedBall 0 1
  let U : ∀ z : closedBall (0 : PlaneCoord) 1, Set PlaneCoord := fun z => ball z.1 (δz z.1 z.2)
  have hU_open : ∀ z, IsOpen (U z) := fun _ => isOpen_ball
  have hcov : closedBall (0 : PlaneCoord) 1 ⊆ ⋃ z, U z := fun z hz =>
    Set.mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (hδz_pos z hz)⟩
  obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover U hU_open hcov
  have hs_ne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : (0 : PlaneCoord) ∈ closedBall (0 : PlaneCoord) 1 := mem_closedBall_self zero_le_one
    have := hs h0; simp [hemp] at this
  let η : ℝ := s.inf' hs_ne (fun z => ηz z.1 z.2)
  have hη_pos : 0 < η := (Finset.lt_inf'_iff hs_ne).2 fun z _ => hηz_pos z.1 z.2
  refine ⟨η, hη_pos, fun z hz y _ hy => ?_⟩
  obtain ⟨zi, hzi_mem, hz_in⟩ := Set.mem_iUnion₂.1 (hs hz)
  have hη_le : η ≤ ηz zi.1 zi.2 := Finset.inf'_le (fun z => ηz z.1 z.2) hzi_mem
  have h1 : ‖ctx.gArg x z - ctx.gArg x zi.1‖ < ηz zi.1 zi.2 := hgz zi.1 zi.2 z hz_in
  have h2 : ‖y - ctx.gArg x zi.1‖ < 2 * ηz zi.1 zi.2 := by
    calc ‖y - ctx.gArg x zi.1‖ = ‖(y - ctx.gArg x z) + (ctx.gArg x z - ctx.gArg x zi.1)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ ‖y - ctx.gArg x z‖ + ‖ctx.gArg x z - ctx.gArg x zi.1‖ := norm_add_le _ _
      _ < η + ηz zi.1 zi.2 := add_lt_add hy h1
      _ ≤ 2 * ηz zi.1 zi.2 := by linarith
  have h3 : ‖φ y - φ (ctx.gArg x zi.1)‖ < ε / 2 := hφz zi.1 zi.2 y h2
  have h4 : ‖φ (ctx.gArg x z) - φ (ctx.gArg x zi.1)‖ < ε / 2 :=
    hφz zi.1 zi.2 (ctx.gArg x z) (by linarith [hηz_pos zi.1 zi.2])
  have htri : ‖φ y - φ (ctx.gArg x z)‖ ≤
      ‖φ y - φ (ctx.gArg x zi.1)‖ + ‖φ (ctx.gArg x z) - φ (ctx.gArg x zi.1)‖ := by
    refine ContinuousMultilinearMap.opNorm_le_bound
      (add_nonneg (ContinuousMultilinearMap.opNorm_nonneg _) (ContinuousMultilinearMap.opNorm_nonneg _)) fun v => ?_
    have hv : (φ y - φ (ctx.gArg x z)) v =
        (φ y - φ (ctx.gArg x zi.1)) v - (φ (ctx.gArg x z) - φ (ctx.gArg x zi.1)) v := by
      simp only [ContinuousMultilinearMap.sub_apply]; abel
    rw [hv]
    calc ‖(φ y - φ (ctx.gArg x zi.1)) v - (φ (ctx.gArg x z) - φ (ctx.gArg x zi.1)) v‖
        ≤ ‖(φ y - φ (ctx.gArg x zi.1)) v‖ + ‖(φ (ctx.gArg x z) - φ (ctx.gArg x zi.1)) v‖ :=
          norm_sub_le _ _
      _ ≤ ‖φ y - φ (ctx.gArg x zi.1)‖ * ∏ i, ‖v i‖ +
          ‖φ (ctx.gArg x z) - φ (ctx.gArg x zi.1)‖ * ∏ i, ‖v i‖ :=
          add_le_add (ContinuousMultilinearMap.le_opNorm _ _) (ContinuousMultilinearMap.le_opNorm _ _)
      _ = (‖φ y - φ (ctx.gArg x zi.1)‖ + ‖φ (ctx.gArg x z) - φ (ctx.gArg x zi.1)‖) * ∏ i, ‖v i‖ := by
          ring
  linarith

/-! ### 3. Pointwise `x`-Taylor bounds for `gArg` and `h0Arg` -/

theorem norm_u_closedBall_le (h : X) {z : PlaneCoord} (hz : z ∈ closedBall (0 : PlaneCoord) 1) :
    ‖ctx.u h z‖ ≤ ctx.B * ‖h‖ := by
  have hcl : closedBall (0 : PlaneCoord) 1 = closure (disk 1) :=
    (closure_ball (0 : PlaneCoord) one_ne_zero).symm
  haveI : (𝓝[disk 1] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl ▸ hz)
  have hca : ContinuousAt (fun y => ‖ctx.u h y‖) z :=
    ((ctx.hu_cd_k2 h).continuousOn.continuousAt
      ((ctx.disk_isOpen 2).mem_nhds (ctx.closedBall1_subset_disk2 hz))).norm
  exact le_of_tendsto (hca.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun y hy => by
      simpa [iteratedFDeriv_zero_apply] using ctx.hu_bd h y hy 0 (by have := ctx.hk; omega))

theorem norm_fderiv_u_closedBall_le (h : X) {z : PlaneCoord} (hz : z ∈ closedBall (0 : PlaneCoord) 1) :
    ‖fderiv ℝ (ctx.u h) z‖ ≤ ctx.B * ‖h‖ := by
  have hcl : closedBall (0 : PlaneCoord) 1 = closure (disk 1) :=
    (closure_ball (0 : PlaneCoord) one_ne_zero).symm
  haveI : (𝓝[disk 1] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl ▸ hz)
  have hdu_cont : ContinuousOn (fderiv ℝ (ctx.u h)) (disk 2) :=
    (ctx.hu_cd_k2 h).continuousOn_fderiv_of_isOpen (ctx.disk_isOpen 2) (by have := ctx.hk; norm_cast; omega)
  have hca : ContinuousAt (fun y => ‖fderiv ℝ (ctx.u h) y‖) z :=
    (hdu_cont.continuousAt ((ctx.disk_isOpen 2).mem_nhds (ctx.closedBall1_subset_disk2 hz))).norm
  exact le_of_tendsto (hca.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun y hy => by
      have h1 := ctx.hu_bd h y hy 1 (by have := ctx.hk; omega)
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg ctx.hB.le (norm_nonneg h)) fun v => ?_
      have hle := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 1 (ctx.u h) y) ![v]
      simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero, Fin.prod_univ_one] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg v)))

theorem norm_gArg_sub_le {x h : X} (hx : x ∈ ball (0 : X) ctx.rad)
    (hxh : x + h ∈ ball (0 : X) ctx.rad) {z : PlaneCoord}
    (hz : z ∈ closedBall (0 : PlaneCoord) 1) :
    ‖ctx.gArg (x + h) z - ctx.gArg x z‖ ≤ ctx.B * ‖h‖ := by
  have hxR : x ∈ ball (0 : X) ctx.R := ball_subset_ball ctx.rad_le_R hx
  have hxhR : x + h ∈ ball (0 : X) ctx.R := ball_subset_ball ctx.rad_le_R hxh
  have hdiff_u : fderiv ℝ (ctx.u (x + h)) z - fderiv ℝ (ctx.u x) z = fderiv ℝ (ctx.u h) z := by
    rw [map_add ctx.u x h]
    have hd1 : DifferentiableAt ℝ (ctx.u x) z :=
      ((ctx.hu_cd_k2 x).contDiffAt ((ctx.disk_isOpen 2).mem_nhds (ctx.closedBall1_subset_disk2 hz))).differentiableAt
        (by have := ctx.hk; norm_cast; omega)
    have hd2 : DifferentiableAt ℝ (ctx.u h) z :=
      ((ctx.hu_cd_k2 h).contDiffAt ((ctx.disk_isOpen 2).mem_nhds (ctx.closedBall1_subset_disk2 hz))).differentiableAt
        (by have := ctx.hk; norm_cast; omega)
    have hadd : ctx.u x + ctx.u h = fun y => ctx.u x y + ctx.u h y := rfl
    rw [hadd, fderiv_add hd1 hd2]; abel
  have ht_sub : ∀ j : Fin q, ‖ctx.t j (x + h) - ctx.t j x‖ ≤ ctx.B * ‖h‖ := by
    intro j
    have hdiff : DifferentiableOn ℝ (ctx.t j) (ball (0 : X) ctx.R) :=
      (ctx.ht j).1.differentiableOn (by norm_num)
    have hbd : ∀ y ∈ ball (0 : X) ctx.R, ‖fderivWithin ℝ (ctx.t j) (ball (0 : X) ctx.R) y‖ ≤ ctx.B := by
      intro y hy
      rw [fderivWithin_of_isOpen isOpen_ball hy]
      exact ((ctx.ht j).2 y hy).2.1
    simpa [add_sub_cancel_left] using (convex_ball (0 : X) ctx.R).norm_image_sub_le_of_norm_fderivWithin_le
      hdiff hbd hxR hxhR
  have hBnn : 0 ≤ ctx.B * ‖h‖ := mul_nonneg ctx.hB.le (norm_nonneg h)
  simp only [gArg, arg, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
  refine max_le hBnn (max_le hBnn (max_le ?_ (max_le ?_ (max_le ?_ ?_))))
  · rw [← map_sub]; simpa using ctx.he h
  · rw [pi_norm_le_iff_of_nonneg hBnn]; exact ht_sub
  · have : ctx.u (x + h) z - ctx.u x z = ctx.u h z := by rw [map_add]; simp
    rw [this]; exact ctx.norm_u_closedBall_le h hz
  · rw [hdiff_u]; exact ctx.norm_fderiv_u_closedBall_le h hz

/-- Uniform Taylor remainder for `iteratedFDeriv ℝ m A` across all `m ≤ k` and `z ∈ closedBall 0 1`. -/
theorem iteratedFDeriv_A_taylor_unif {x : X} (hx : x ∈ ball (0 : X) ctx.rad)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h : X, ‖h‖ < δ → x + h ∈ ball (0 : X) ctx.rad →
      ∀ m : ℕ, m ≤ k → ∀ z ∈ closedBall (0 : PlaneCoord) 1,
        ‖iteratedFDeriv ℝ m ctx.A (ctx.gArg (x + h) z) - iteratedFDeriv ℝ m ctx.A (ctx.gArg x z) -
          (iteratedFDeriv ℝ (m + 1) ctx.A (ctx.gArg x z)).curryLeft (ctx.gArg (x + h) z - ctx.gArg x z)‖ ≤
          ε * ‖ctx.gArg (x + h) z - ctx.gArg x z‖ := by
  have hm : ∀ m : Fin (k + 1), ∃ η > 0, ∀ z ∈ closedBall (0 : PlaneCoord) 1,
      ∀ y ∈ Hood (P := P) (E := E) q n ctx.ρ,
        ‖y - ctx.gArg x z‖ < η →
          ‖iteratedFDeriv ℝ (m.val + 1) ctx.A y - iteratedFDeriv ℝ (m.val + 1) ctx.A (ctx.gArg x z)‖ ≤ ε :=
    fun m => ctx.iteratedFDeriv_A_unif_cont hx m.val (by have := m.isLt; omega) hε
  choose η hη_pos hη using hm
  have hne : (Finset.univ : Finset (Fin (k + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
  let η0 : ℝ := Finset.univ.inf' hne η
  have hη0_pos : 0 < η0 := (Finset.lt_inf'_iff hne).2 fun m _ => hη_pos m
  refine ⟨η0 / ctx.B, div_pos hη0_pos ctx.hB, fun h hh hxh m hm_le z hz => ?_⟩
  have ha := ctx.gArg_mem_hood hx hz
  have hb := ctx.gArg_mem_hood hxh hz
  refine ctx.norm_iteratedFDeriv_A_taylor_le ha hb m (by omega) hε.le fun y hy => ?_
  have hseg_mem := ctx.hood_convex.segment_subset ha hb hy
  have hy_dist : ‖y - ctx.gArg x z‖ < η ⟨m, Nat.lt_succ_of_le hm_le⟩ := by
    rcases hy with ⟨s, t, hs, ht, hst, rfl⟩
    have heq : s • ctx.gArg x z + t • ctx.gArg (x + h) z - ctx.gArg x z =
        t • (ctx.gArg (x + h) z - ctx.gArg x z) := by
      have hs1 : s = 1 - t := by linarith
      rw [hs1, sub_eq_add_neg (1 : ℝ) t, add_smul, one_smul, neg_smul, smul_sub]; abel
    rw [heq]
    have hns : ‖t • (ctx.gArg (x + h) z - ctx.gArg x z)‖ =
        t * ‖ctx.gArg (x + h) z - ctx.gArg x z‖ := by
      calc ‖t • (ctx.gArg (x + h) z - ctx.gArg x z)‖
          = ‖t‖ * ‖ctx.gArg (x + h) z - ctx.gArg x z‖ := norm_smul t (ctx.gArg (x + h) z - ctx.gArg x z)
        _ = t * ‖ctx.gArg (x + h) z - ctx.gArg x z‖ := by rw [Real.norm_of_nonneg ht]
    rw [hns]
    have ht1 : t ≤ 1 := by linarith
    have hsub := ctx.norm_gArg_sub_le hx hxh hz
    have hBh : ctx.B * ‖h‖ < η0 := by
      have := mul_lt_mul_of_pos_left hh ctx.hB
      rwa [mul_div_cancel₀ _ ctx.hB.ne'] at this
    calc t * ‖ctx.gArg (x + h) z - ctx.gArg x z‖
        ≤ 1 * (ctx.B * ‖h‖) := mul_le_mul ht1 hsub (norm_nonneg _) zero_le_one
      _ = ctx.B * ‖h‖ := one_mul _
      _ < η0 := hBh
      _ ≤ η ⟨m, Nat.lt_succ_of_le hm_le⟩ := Finset.inf'_le η (Finset.mem_univ _)
  exact hη ⟨m, Nat.lt_succ_of_le hm_le⟩ z hz y hseg_mem hy_dist

theorem norm_gArg_taylor_le {x h : X} (hx : x ∈ ball (0 : X) ctx.rad)
    (hxh : x + h ∈ ball (0 : X) ctx.rad) {z : PlaneCoord}
    (hz : z ∈ closedBall (0 : PlaneCoord) 1) :
    ‖ctx.gArg (x + h) z - ctx.gArg x z - ctx.h0Arg x h z‖ ≤ ctx.B * ‖h‖ ^ 2 := by
  have hxR : x ∈ ball (0 : X) ctx.R := ball_subset_ball ctx.rad_le_R hx
  have hxhR : x + h ∈ ball (0 : X) ctx.R := ball_subset_ball ctx.rad_le_R hxh
  have hdiff_u : fderiv ℝ (ctx.u (x + h)) z - fderiv ℝ (ctx.u x) z - fderiv ℝ (ctx.u h) z = 0 := by
    rw [map_add ctx.u x h]
    have hd1 : DifferentiableAt ℝ (ctx.u x) z :=
      ((ctx.hu_cd_k2 x).contDiffAt ((ctx.disk_isOpen 2).mem_nhds (ctx.closedBall1_subset_disk2 hz))).differentiableAt
        (by have := ctx.hk; norm_cast; omega)
    have hd2 : DifferentiableAt ℝ (ctx.u h) z :=
      ((ctx.hu_cd_k2 h).contDiffAt ((ctx.disk_isOpen 2).mem_nhds (ctx.closedBall1_subset_disk2 hz))).differentiableAt
        (by have := ctx.hk; norm_cast; omega)
    have hadd : ctx.u x + ctx.u h = fun y => ctx.u x y + ctx.u h y := rfl
    rw [hadd, fderiv_add hd1 hd2]; abel
  have ht_tay : ∀ j : Fin q, ‖ctx.t j (x + h) - ctx.t j x - fderiv ℝ (ctx.t j) x h‖ ≤ ctx.B * ‖h‖ ^ 2 := by
    intro j
    let ψ : X → PlaneCoord := fun y => ctx.t j y - fderiv ℝ (ctx.t j) x (y - x)
    have hseg_sub : segment ℝ x (x + h) ⊆ ball (0 : X) ctx.R :=
      (convex_ball (0 : X) ctx.R).segment_subset hxR hxhR
    have hdiff_t : DifferentiableOn ℝ (fderiv ℝ (ctx.t j)) (ball (0 : X) ctx.R) := by
      intro y hy
      have hcd : ContDiffAt ℝ 2 (ctx.t j) y := (ctx.ht j).1.contDiffAt (isOpen_ball.mem_nhds hy)
      have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ (ctx.t j)) y := hcd.fderiv_right (by norm_num)
      exact (hcd1.differentiableAt le_rfl).differentiableWithinAt
    have hbd_fderiv : ∀ y ∈ ball (0 : X) ctx.R,
        ‖fderivWithin ℝ (fderiv ℝ (ctx.t j)) (ball (0 : X) ctx.R) y‖ ≤ ctx.B := by
      intro y hy
      rw [fderivWithin_of_isOpen isOpen_ball hy]
      refine ContinuousLinearMap.opNorm_le_bound _ ctx.hB.le fun d₁ => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg ctx.hB.le (norm_nonneg d₁)) fun d₂ => ?_
      have heq : fderiv ℝ (fderiv ℝ (ctx.t j)) y d₁ d₂ =
          iteratedFDeriv ℝ 2 (ctx.t j) y ![d₁, d₂] := by
        rw [iteratedFDeriv_two_apply]; rfl
      rw [heq]
      calc ‖iteratedFDeriv ℝ 2 (ctx.t j) y ![d₁, d₂]‖
          ≤ ‖iteratedFDeriv ℝ 2 (ctx.t j) y‖ * ∏ i : Fin 2, ‖(![d₁, d₂] : Fin 2 → X) i‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ ≤ ctx.B * (‖d₁‖ * ‖d₂‖) := by
            rw [Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
            exact mul_le_mul_of_nonneg_right ((ctx.ht j).2 y hy).2.2 (by positivity)
        _ = ctx.B * ‖d₁‖ * ‖d₂‖ := by ring
    have hdiff_ψ : ∀ y ∈ segment ℝ x (x + h),
        HasFDerivAt ψ (fderiv ℝ (ctx.t j) y - fderiv ℝ (ctx.t j) x) y := by
      intro y hy
      have h1 : HasFDerivAt (ctx.t j) (fderiv ℝ (ctx.t j) y) y :=
        (((ctx.ht j).1.contDiffAt (isOpen_ball.mem_nhds (hseg_sub hy))).differentiableAt (by norm_num)).hasFDerivAt
      have h2 : HasFDerivAt (fun y => fderiv ℝ (ctx.t j) x (y - x)) (fderiv ℝ (ctx.t j) x) y := by
        have hc := (fderiv ℝ (ctx.t j) x).hasFDerivAt.comp y ((hasFDerivAt_id y).sub (hasFDerivAt_const x y))
        convert hc using 1
        ext v; simp
      exact h1.sub h2
    have hbd_ψ : ∀ y ∈ segment ℝ x (x + h), ‖fderiv ℝ (ctx.t j) y - fderiv ℝ (ctx.t j) x‖ ≤ ctx.B * ‖h‖ := by
      intro y hy
      have h1 := (convex_ball (0 : X) ctx.R).norm_image_sub_le_of_norm_fderivWithin_le
        hdiff_t hbd_fderiv hxR (hseg_sub hy)
      have hy_le : ‖y - x‖ ≤ ‖h‖ := by
        rcases hy with ⟨a, b, ha, hb, hab, rfl⟩
        have heq : a • x + b • (x + h) - x = b • h := by
          rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul]; abel
        rw [heq, norm_smul, Real.norm_of_nonneg hb]
        exact mul_le_of_le_one_left (norm_nonneg h) (by linarith)
      exact h1.trans (mul_le_mul_of_nonneg_left hy_le ctx.hB.le)
    have hmvt := (convex_segment x (x + h)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy => (hdiff_ψ y hy).hasFDerivWithinAt) hbd_ψ
      (left_mem_segment ℝ x (x + h)) (right_mem_segment ℝ x (x + h))
    have hψ : ψ (x + h) - ψ x = ctx.t j (x + h) - ctx.t j x - fderiv ℝ (ctx.t j) x h := by
      dsimp only [ψ]; simp only [add_sub_cancel_left, sub_self, map_zero, sub_zero]; abel
    rw [hψ] at hmvt
    simpa [add_sub_cancel_left, sq, mul_assoc] using hmvt
  have hBnn : 0 ≤ ctx.B * ‖h‖ ^ 2 := mul_nonneg ctx.hB.le (sq_nonneg _)
  have hu_zero : ctx.u (x + h) z - ctx.u x z - ctx.u h z = 0 := by rw [map_add]; simp
  have he_zero : ctx.e (x + h) - ctx.e x - ctx.e h = 0 := by rw [map_add]; abel
  simp only [gArg, h0Arg, arg, darg, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
    sub_self, sub_zero, he_zero, hu_zero, hdiff_u, norm_zero]
  refine max_le hBnn (max_le hBnn (max_le hBnn (max_le ?_ (max_le hBnn hBnn))))
  rw [pi_norm_le_iff_of_nonneg hBnn]
  exact ht_tay

theorem norm_h0Arg_sub_le {x h₁ : X} (hx : x ∈ ball (0 : X) ctx.rad)
    (hxh : x + h₁ ∈ ball (0 : X) ctx.rad) (h₂ : X) (z : PlaneCoord) :
    ‖ctx.h0Arg (x + h₁) h₂ z - ctx.h0Arg x h₂ z‖ ≤ ctx.B * ‖h₁‖ * ‖h₂‖ := by
  have hxR : x ∈ ball (0 : X) ctx.R := ball_subset_ball ctx.rad_le_R hx
  have hxhR : x + h₁ ∈ ball (0 : X) ctx.R := ball_subset_ball ctx.rad_le_R hxh
  have hBnn : 0 ≤ ctx.B * ‖h₁‖ * ‖h₂‖ := mul_nonneg (mul_nonneg ctx.hB.le (norm_nonneg _)) (norm_nonneg _)
  simp only [h0Arg, darg, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
  refine max_le hBnn (max_le hBnn (max_le hBnn (max_le ?_ hBnn)))
  rw [pi_norm_le_iff_of_nonneg hBnn]
  intro j
  have hdiff_t : DifferentiableOn ℝ (fderiv ℝ (ctx.t j)) (ball (0 : X) ctx.R) := by
    intro y hy
    exact (((ctx.ht j).1.contDiffAt (isOpen_ball.mem_nhds hy)).fderiv_right
      (by norm_num)).differentiableAt le_rfl |>.differentiableWithinAt
  have hbd_fderiv : ∀ y ∈ ball (0 : X) ctx.R,
      ‖fderivWithin ℝ (fderiv ℝ (ctx.t j)) (ball (0 : X) ctx.R) y‖ ≤ ctx.B := by
    intro y hy
    rw [fderivWithin_of_isOpen isOpen_ball hy]
    refine ContinuousLinearMap.opNorm_le_bound _ ctx.hB.le fun d₁ => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg ctx.hB.le (norm_nonneg d₁)) fun d₂ => ?_
    have heq : fderiv ℝ (fderiv ℝ (ctx.t j)) y d₁ d₂ = iteratedFDeriv ℝ 2 (ctx.t j) y ![d₁, d₂] := by
      rw [iteratedFDeriv_two_apply]; rfl
    rw [heq]
    calc ‖iteratedFDeriv ℝ 2 (ctx.t j) y ![d₁, d₂]‖
        ≤ ‖iteratedFDeriv ℝ 2 (ctx.t j) y‖ * ∏ i : Fin 2, ‖(![d₁, d₂] : Fin 2 → X) i‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ ≤ ctx.B * (‖d₁‖ * ‖d₂‖) := by
          rw [Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          exact mul_le_mul_of_nonneg_right ((ctx.ht j).2 y hy).2.2 (by positivity)
      _ = ctx.B * ‖d₁‖ * ‖d₂‖ := by ring
  have hmvt : ‖fderiv ℝ (ctx.t j) (x + h₁) - fderiv ℝ (ctx.t j) x‖ ≤ ctx.B * ‖h₁‖ := by
    simpa [add_sub_cancel_left] using (convex_ball (0 : X) ctx.R).norm_image_sub_le_of_norm_fderivWithin_le
      hdiff_t hbd_fderiv hxR hxhR
  calc ‖fderiv ℝ (ctx.t j) (x + h₁) h₂ - fderiv ℝ (ctx.t j) x h₂‖
      = ‖(fderiv ℝ (ctx.t j) (x + h₁) - fderiv ℝ (ctx.t j) x) h₂‖ := rfl
    _ ≤ ‖fderiv ℝ (ctx.t j) (x + h₁) - fderiv ℝ (ctx.t j) x‖ * ‖h₂‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ctx.B * ‖h₁‖ * ‖h₂‖ := mul_le_mul_of_nonneg_right hmvt (norm_nonneg h₂)

theorem h0Arg_taylor_little_o {x : X} (hx : x ∈ ball (0 : X) ctx.rad)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h₁ : X, ‖h₁‖ < δ → ∀ (h₂ : X) (z : PlaneCoord),
      ‖ctx.h0Arg (x + h₁) h₂ z - ctx.h0Arg x h₂ z - ctx.d2Arg x h₁ h₂‖ ≤ ε * ‖h₁‖ * ‖h₂‖ := by
  have hxR : x ∈ ball (0 : X) ctx.R := ball_subset_ball ctx.rad_le_R hx
  have hj : ∀ j : Fin q, ∃ δj > 0, ∀ h₁ : X, ‖h₁‖ < δj →
      ‖fderiv ℝ (ctx.t j) (x + h₁) - fderiv ℝ (ctx.t j) x - fderiv ℝ (fderiv ℝ (ctx.t j)) x h₁‖ ≤
        ε * ‖h₁‖ := by
    intro j
    have hfd : HasFDerivAt (fderiv ℝ (ctx.t j)) (fderiv ℝ (fderiv ℝ (ctx.t j)) x) x :=
      ((((ctx.ht j).1.contDiffAt (isOpen_ball.mem_nhds hxR)).fderiv_right
        (by norm_num)).differentiableAt le_rfl).hasFDerivAt
    have hlo := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hfd).bound hε
    rw [Metric.eventually_nhds_iff] at hlo
    rcases hlo with ⟨δj, hδj, hbound⟩
    exact ⟨δj, hδj, fun h₁ hh₁ => by simpa [dist_zero_right] using hbound (by simpa [dist_zero_right] using hh₁)⟩
  choose δj hδj_pos hδj using hj
  let δ : ℝ := if hq : (Finset.univ : Finset (Fin q)).Nonempty then
    Finset.univ.inf' hq δj else 1
  have hδ_pos : 0 < δ := by
    by_cases hq : (Finset.univ : Finset (Fin q)).Nonempty
    · simp only [δ, hq, ↓reduceDIte]
      exact (Finset.lt_inf'_iff hq).2 fun j _ => hδj_pos j
    · simp [δ, hq]
  refine ⟨δ, hδ_pos, fun h₁ hh₁ h₂ z => ?_⟩
  have hεnn : 0 ≤ ε * ‖h₁‖ * ‖h₂‖ := by positivity
  simp only [h0Arg, d2Arg, darg, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_zero, Prod.snd_zero, sub_self, sub_zero, norm_zero]
  refine max_le hεnn (max_le hεnn (max_le hεnn (max_le ?_ (max_le hεnn hεnn))))
  rw [pi_norm_le_iff_of_nonneg hεnn]
  intro j
  have hq : (Finset.univ : Finset (Fin q)).Nonempty := ⟨j, Finset.mem_univ j⟩
  have hle_j : δ ≤ δj j := by
    simp only [δ, hq, ↓reduceDIte]
    exact Finset.inf'_le δj (Finset.mem_univ j)
  have h1 := hδj j h₁ (lt_of_lt_of_le hh₁ hle_j)
  have heq : fderiv ℝ (ctx.t j) (x + h₁) h₂ - fderiv ℝ (ctx.t j) x h₂ -
      iteratedFDeriv ℝ 2 (ctx.t j) x ![h₁, h₂] =
      (fderiv ℝ (ctx.t j) (x + h₁) - fderiv ℝ (ctx.t j) x - fderiv ℝ (fderiv ℝ (ctx.t j)) x h₁) h₂ := by
    simp [iteratedFDeriv_two_apply]
  simp only [Pi.sub_apply]
  rw [heq]
  calc ‖(fderiv ℝ (ctx.t j) (x + h₁) - fderiv ℝ (ctx.t j) x - fderiv ℝ (fderiv ℝ (ctx.t j)) x h₁) h₂‖
      ≤ ‖fderiv ℝ (ctx.t j) (x + h₁) - fderiv ℝ (ctx.t j) x - fderiv ℝ (fderiv ℝ (ctx.t j)) x h₁‖ * ‖h₂‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ε * ‖h₁‖ * ‖h₂‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg h₂)

/-! ### 4. Measurability, `L²` bounds, and `Memℒp` for `jetF`, `jetD`, `jetH` -/

theorem jetF_aesm {x : X} (hx : x ∈ ball (0 : X) ctx.rad)
    {w : List (Fin 2)} (hw : w.length ≤ k - 1) :
    AEStronglyMeasurable (ctx.jetF x w) μ1 := by
  suffices h : ∀ l : List (List (List (Fin 2))), (∀ ws ∈ l, ws ∈ fdbTerms w) →
      AEStronglyMeasurable (fun z => (l.map (fun ws => evalTerm ctx.A (ctx.gArg x) (ctx.dgArg x) ws z)).sum) μ1 by
    simpa [jetF, jetSumF] using h (fdbTerms w) (fun _ h => h)
  intro l hl
  induction l with
  | nil => exact aestronglyMeasurable_const
  | cons ws t ih =>
    simp only [List.map_cons, List.sum_cons]
    refine (ctx.aesm_iteratedFDeriv_apply hx fun r =>
      ctx.dgArg_aesm x ((fdbTerms_get_length_le (hl ws (List.mem_cons_self ws t)) r).trans hw)).add
      (ih fun u hu => hl u (List.mem_cons_of_mem ws hu))

theorem jetD_aesm {x : X} (hx : x ∈ ball (0 : X) ctx.rad) (h : X)
    {w : List (Fin 2)} (hw : w.length ≤ k - 1) :
    AEStronglyMeasurable (ctx.jetD x h w) μ1 := by
  suffices h' : ∀ l : List (List (List (Fin 2))), (∀ ws ∈ l, ws ∈ fdbTerms w) →
      AEStronglyMeasurable (fun z => (l.map (fun ws => evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x)
        (ctx.h0Arg x h) (ctx.dhArg h) ws z)).sum) μ1 by
    simpa [jetD, jetSumD] using h' (fdbTerms w) (fun _ h => h)
  intro l hl
  induction l with
  | nil => exact aestronglyMeasurable_const
  | cons ws t ih =>
    simp only [List.map_cons, List.sum_cons]
    have hws := hl ws (List.mem_cons_self ws t)
    have h1 : AEStronglyMeasurable (fun z => iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
        (Fin.cons (ctx.h0Arg x h z) (fun r => ctx.dgArg x (ws.get r) z))) μ1 := by
      have heq : (fun z => iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
          (Fin.cons (ctx.h0Arg x h z) (fun r => ctx.dgArg x (ws.get r) z))) =
          fun z => iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
            (fun j => Fin.cases (ctx.h0Arg x h) (fun r => ctx.dgArg x (ws.get r)) j z) := by
        funext z; congr 1; funext j; cases j using Fin.cases <;> rfl
      rw [heq]; refine ctx.aesm_iteratedFDeriv_apply hx fun j => ?_
      cases j using Fin.cases with
      | zero =>
        exact ((ctx.h0Arg_contDiffOn x h).continuousOn.mono ctx.disk1_subset_disk2).aestronglyMeasurable
          (ctx.disk_isOpen 1).measurableSet
      | succ r => exact ctx.dgArg_aesm x ((fdbTerms_get_length_le hws r).trans hw)
    have h2 : AEStronglyMeasurable (fun z => ∑ r : Fin ws.length,
        iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
          (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h (ws.get r) z))) μ1 := by
      refine Finset.aestronglyMeasurable_sum _ fun r _ => ?_
      have heq : (fun z => iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
          (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h (ws.get r) z))) =
          fun z => iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
            (fun i => if i = r then ctx.dhArg h (ws.get r) z else ctx.dgArg x (ws.get i) z) := by
        funext z; congr 1; funext i
        by_cases hi : i = r
        · subst hi; simp
        · simp [hi]
      rw [heq]; refine ctx.aesm_iteratedFDeriv_apply hx fun i => ?_
      by_cases hi : i = r
      · simpa [hi] using ctx.dhArg_aesm h ((fdbTerms_get_length_le hws r).trans hw)
      · simpa [hi] using ctx.dgArg_aesm x ((fdbTerms_get_length_le hws i).trans hw)
    exact (h1.add h2).add (ih fun u hu => hl u (List.mem_cons_of_mem ws hu))

theorem jetH_aesm {x : X} (hx : x ∈ ball (0 : X) ctx.rad) (h₁ h₂ : X)
    {w : List (Fin 2)} (hw : w.length ≤ k - 1) :
    AEStronglyMeasurable (ctx.jetH x h₁ h₂ w) μ1 := by
  suffices h' : ∀ l : List (List (List (Fin 2))), (∀ ws ∈ l, ws ∈ fdbTerms w) →
      AEStronglyMeasurable (fun z => (l.map (fun ws => evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x)
        (ctx.h0Arg x h₁) (ctx.dhArg h₁) (ctx.h0Arg x h₂) (ctx.dhArg h₂) (ctx.d2Arg x h₁ h₂) ws z)).sum) μ1 by
    simpa [jetH, jetSumH] using h' (fdbTerms w) (fun _ h => h)
  intro l hl
  induction l with
  | nil => exact aestronglyMeasurable_const
  | cons ws t ih =>
    simp only [List.map_cons, List.sum_cons]
    have hws := hl ws (List.mem_cons_self ws t)
    have h1 : AEStronglyMeasurable (fun z => iteratedFDeriv ℝ (ws.length + 2) ctx.A (ctx.gArg x z)
        (Fin.cons (ctx.h0Arg x h₁ z) (Fin.cons (ctx.h0Arg x h₂ z) (fun r => ctx.dgArg x (ws.get r) z)))) μ1 := by
      have heq : (fun z => iteratedFDeriv ℝ (ws.length + 2) ctx.A (ctx.gArg x z)
          (Fin.cons (ctx.h0Arg x h₁ z) (Fin.cons (ctx.h0Arg x h₂ z) (fun r => ctx.dgArg x (ws.get r) z)))) =
          fun z => iteratedFDeriv ℝ (ws.length + 2) ctx.A (ctx.gArg x z)
            (fun j => Fin.cases (ctx.h0Arg x h₁) (Fin.cases (ctx.h0Arg x h₂) (fun r => ctx.dgArg x (ws.get r))) j z) := by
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
        | succ r => exact ctx.dgArg_aesm x ((fdbTerms_get_length_le hws r).trans hw)
    have h2 : AEStronglyMeasurable (fun z => iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
        (Fin.cons (ctx.d2Arg x h₁ h₂) (fun r => ctx.dgArg x (ws.get r) z))) μ1 := by
      have heq : (fun z => iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
          (Fin.cons (ctx.d2Arg x h₁ h₂) (fun r => ctx.dgArg x (ws.get r) z))) =
          fun z => iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
            (fun j => Fin.cases (fun _ => ctx.d2Arg x h₁ h₂) (fun r => ctx.dgArg x (ws.get r)) j z) := by
        funext z; congr 1; funext j; cases j using Fin.cases <;> rfl
      rw [heq]; refine ctx.aesm_iteratedFDeriv_apply hx fun j => ?_
      cases j using Fin.cases with
      | zero => exact aestronglyMeasurable_const
      | succ r => exact ctx.dgArg_aesm x ((fdbTerms_get_length_le hws r).trans hw)
    have h34 : ∀ ha hb : X, AEStronglyMeasurable (fun z => ∑ r : Fin ws.length,
        iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
          (Fin.cons (ctx.h0Arg x ha z) (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg hb (ws.get r) z)))) μ1 := by
      intro ha hb; refine Finset.aestronglyMeasurable_sum _ fun r _ => ?_
      have heq : (fun z => iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
          (Fin.cons (ctx.h0Arg x ha z) (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg hb (ws.get r) z)))) =
          fun z => iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
            (fun j => Fin.cases (ctx.h0Arg x ha) (fun i => if i = r then ctx.dhArg hb (ws.get r) else ctx.dgArg x (ws.get i)) j z) := by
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
        · simpa [hi] using ctx.dhArg_aesm hb ((fdbTerms_get_length_le hws r).trans hw)
        · simpa [hi] using ctx.dgArg_aesm x ((fdbTerms_get_length_le hws i).trans hw)
    have h5 : AEStronglyMeasurable (fun z => ∑ r : Fin ws.length, ∑ s ∈ Finset.univ.erase r,
        iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
          (Function.update (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₂ (ws.get r) z))
            s (ctx.dhArg h₁ (ws.get s) z))) μ1 := by
      refine Finset.aestronglyMeasurable_sum _ fun r _ => Finset.aestronglyMeasurable_sum _ fun s _ => ?_
      have heq : (fun z => iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
          (Function.update (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₂ (ws.get r) z))
            s (ctx.dhArg h₁ (ws.get s) z))) =
          fun z => iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
            (fun i => if i = s then ctx.dhArg h₁ (ws.get s) z else if i = r then ctx.dhArg h₂ (ws.get r) z else ctx.dgArg x (ws.get i) z) := by
        funext z; congr 1; funext i
        by_cases his : i = s
        · subst his; simp
        · by_cases hir : i = r
          · subst hir; simp [his]
          · simp [his, hir]
      rw [heq]; refine ctx.aesm_iteratedFDeriv_apply hx fun i => ?_
      by_cases his : i = s
      · simpa [his] using ctx.dhArg_aesm h₁ ((fdbTerms_get_length_le hws s).trans hw)
      · by_cases hir : i = r
        · subst hir; simpa [his] using ctx.dhArg_aesm h₂ ((fdbTerms_get_length_le hws i).trans hw)
        · simpa [his, hir] using ctx.dgArg_aesm x ((fdbTerms_get_length_le hws i).trans hw)
    exact ((((h1.add h2).add (h34 h₂ h₁)).add (h34 h₁ h₂)).add h5).add
      (ih fun u hu => hl u (List.mem_cons_of_mem ws hu))

/-- Reusable regularity helper for `ws ∈ fdbTerms w` (`|w| ≤ k - 1`): at most one slot has `|u| ≥ k - 2`. -/
theorem dg_slot_reg {x : X} (hx : x ∈ ball (0 : X) ctx.rad)
    {w : List (Fin 2)} (hw : w.length ≤ k - 1) {ws : List (List (Fin 2))} (hws : ws ∈ fdbTerms w) :
    (∀ r : Fin ws.length, ∀ z ∈ disk 1, ‖ctx.dgArg x (ws.get r) z‖ ≤ ctx.K0) ∨
    ∃ r₀ : Fin ws.length,
      (∀ r : Fin ws.length, r ≠ r₀ → ∀ z ∈ disk 1, ‖ctx.dgArg x (ws.get r) z‖ ≤ ctx.K0) ∧
      eLpNorm (ctx.dgArg x (ws.get r₀)) 2 μ1 ≤ ENNReal.ofReal ctx.K0 := by
  by_cases hbig : ∃ r₀ : Fin ws.length, k - 2 ≤ (ws.get r₀).length
  · rcases hbig with ⟨r₀, hr₀⟩
    right
    refine ⟨r₀, fun r hr z hz => ?_, ?_⟩
    · have hsum := fdbTerms_two_get_sum_le hws hr
      have hlt : (ws.get r).length ≤ k - 3 := by have := ctx.hk; omega
      exact (ctx.norm_dgArg_le_Linf hx hlt hz).trans ctx.one_add_threeB_le_K0
    · have h2 : 2 ≤ (ws.get r₀).length := by have := ctx.hk; omega
      have hle := (fdbTerms_get_length_le hws r₀).trans hw
      exact (ctx.dgArg_eLpNorm_le hx h2 hle).trans (ENNReal.ofReal_le_ofReal ctx.three_le_K0)
  · push_neg at hbig
    left; intro r z hz
    exact (ctx.norm_dgArg_le_Linf hx (by have := hbig r; omega) hz).trans ctx.one_add_threeB_le_K0

theorem eLpNorm_jetF_le {x : X} (hx : x ∈ ball (0 : X) ctx.rad)
    {w : List (Fin 2)} (hw : w.length ≤ k - 1) :
    eLpNorm (ctx.jetF x w) 2 μ1 ≤
      ENNReal.ofReal ((fdbTerms w).length * (ctx.C * ctx.K0 ^ w.length * ctx.Vfac)) := by
  suffices h : ∀ l : List (List (List (Fin 2))), (∀ ws ∈ l, ws ∈ fdbTerms w) →
      eLpNorm (fun z => (l.map (fun ws => evalTerm ctx.A (ctx.gArg x) (ctx.dgArg x) ws z)).sum) 2 μ1 ≤
      ENNReal.ofReal (l.length * (ctx.C * ctx.K0 ^ w.length * ctx.Vfac)) by
    simpa [jetF, jetSumF] using h (fdbTerms w) (fun _ h => h)
  intro l hl
  induction l with
  | nil => simp
  | cons ws t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hws := hl ws (List.mem_cons_self ws t)
    have hlen := fdbTerms_length_le hws
    have hm_ws : AEStronglyMeasurable (evalTerm ctx.A (ctx.gArg x) (ctx.dgArg x) ws) μ1 :=
      ctx.aesm_iteratedFDeriv_apply hx fun r => ctx.dgArg_aesm x ((fdbTerms_get_length_le hws r).trans hw)
    have hm_t : AEStronglyMeasurable (fun z => (t.map (fun ws => evalTerm ctx.A (ctx.gArg x) (ctx.dgArg x) ws z)).sum) μ1 := by
      have htl : ∀ u ∈ t, u ∈ fdbTerms w := fun u hu => hl u (List.mem_cons_of_mem ws hu)
      clear ih hl hws hlen hm_ws
      induction t with
      | nil => exact aestronglyMeasurable_const
      | cons a b ihb =>
        simp only [List.map_cons, List.sum_cons]
        exact (ctx.aesm_iteratedFDeriv_apply hx fun r =>
          ctx.dgArg_aesm x ((fdbTerms_get_length_le (htl a (List.mem_cons_self a b)) r).trans hw)).add
          (ihb fun u hu => htl u (List.mem_cons_of_mem a hu))
    have hws_bd : eLpNorm (evalTerm ctx.A (ctx.gArg x) (ctx.dgArg x) ws) 2 μ1 ≤
        ENNReal.ofReal (ctx.C * ctx.K0 ^ w.length * ctx.Vfac) := by
      refine (ctx.eLpNorm_cmm_apply_le ctx.hC.le
        (fun z hz => ctx.hA_bd (ctx.gArg x z) (ctx.gArg_mem_hood hx (ball_subset_closedBall hz)) ws.length (by omega))
        (fun _ => ctx.K0_pos.le) (ctx.dg_slot_reg hx hw hws)).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow : ctx.K0 ^ ws.length ≤ ctx.K0 ^ w.length := pow_le_pow_right₀ ctx.one_le_K0 hlen
      have hnn : 0 ≤ ctx.C * ctx.Vfac := mul_nonneg ctx.hC.le ctx.Vfac_pos.le
      change ctx.C * ctx.K0 ^ ws.length * ctx.Vfac ≤ ctx.C * ctx.K0 ^ w.length * ctx.Vfac
      nlinarith
    have hCnn : 0 ≤ ctx.C := ctx.hC.le
    have hKnn : 0 ≤ ctx.K0 := ctx.K0_pos.le
    have hVnn : 0 ≤ ctx.Vfac := ctx.Vfac_pos.le
    calc eLpNorm (fun z => evalTerm ctx.A (ctx.gArg x) (ctx.dgArg x) ws z + _) 2 μ1
        ≤ eLpNorm (evalTerm ctx.A (ctx.gArg x) (ctx.dgArg x) ws) 2 μ1 +
          eLpNorm (fun z => (t.map (fun ws => evalTerm ctx.A (ctx.gArg x) (ctx.dgArg x) ws z)).sum) 2 μ1 :=
          eLpNorm_add_le hm_ws hm_t (by norm_num)
      _ ≤ ENNReal.ofReal (ctx.C * ctx.K0 ^ w.length * ctx.Vfac) +
          ENNReal.ofReal (t.length * (ctx.C * ctx.K0 ^ w.length * ctx.Vfac)) :=
          add_le_add hws_bd (ih fun u hu => hl u (List.mem_cons_of_mem ws hu))
      _ = ENNReal.ofReal ((t.length + 1 : ℝ) * (ctx.C * ctx.K0 ^ w.length * ctx.Vfac)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring

set_option maxHeartbeats 800000 in
theorem eLpNorm_jetD_le {x : X} (hx : x ∈ ball (0 : X) ctx.rad) (h : X)
    {w : List (Fin 2)} (hw : w.length ≤ k - 1) :
    eLpNorm (ctx.jetD x h w) 2 μ1 ≤
      ENNReal.ofReal ((fdbTerms w).length * (2 * ctx.C * (w.length + 1) * ctx.K0 ^ (w.length + 1) * ctx.Vfac * ‖h‖)) := by
  have hCnn : 0 ≤ ctx.C := ctx.hC.le
  have hKnn : 0 ≤ ctx.K0 := ctx.K0_pos.le
  have hVnn : 0 ≤ ctx.Vfac := ctx.Vfac_pos.le
  have heval : ∀ ws ∈ fdbTerms w,
      eLpNorm (evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h) (ctx.dhArg h) ws) 2 μ1 ≤
        ENNReal.ofReal (2 * ctx.C * (w.length + 1) * ctx.K0 ^ (w.length + 1) * ctx.Vfac * ‖h‖) := by
    intro ws hws
    have hlen := fdbTerms_length_le hws
    have hT1 : eLpNorm (fun z => iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
        (Fin.cons (ctx.h0Arg x h z) (fun r => ctx.dgArg x (ws.get r) z))) 2 μ1 ≤
        ENNReal.ofReal (ctx.C * (w.length + 1) * ctx.K0 ^ (w.length + 1) * ctx.Vfac * ‖h‖) := by
      let v : Fin (ws.length + 1) → PlaneCoord → Args P E q n :=
        Fin.cases (ctx.h0Arg x h) (fun r => ctx.dgArg x (ws.get r))
      let Kv : Fin (ws.length + 1) → ℝ := Fin.cases (ctx.K0 * ‖h‖) (fun _ => ctx.K0)
      have hKv_nn : ∀ r, 0 ≤ Kv r := fun r => by
        cases r using Fin.cases with
        | zero => dsimp only [Kv, Fin.cases_zero]; positivity
        | succ _ => exact hKnn
      have hprod : ∏ r : Fin (ws.length + 1), Kv r = ctx.K0 ^ (ws.length + 1) * ‖h‖ := by
        rw [Fin.prod_univ_succ]; simp [Kv, pow_succ']; ring
      have hreg : (∀ r, ∀ z ∈ disk 1, ‖v r z‖ ≤ Kv r) ∨
          ∃ r₀, (∀ r, r ≠ r₀ → ∀ z ∈ disk 1, ‖v r z‖ ≤ Kv r) ∧ eLpNorm (v r₀) 2 μ1 ≤ ENNReal.ofReal (Kv r₀) := by
        rcases ctx.dg_slot_reg hx hw hws with hall | ⟨r₀, hother, hr₀⟩
        · left; intro r z hz
          cases r using Fin.cases with
          | zero =>
            dsimp only [v, Kv, Fin.cases_zero]
            exact (ctx.norm_h0Arg_le hx h hz).trans (mul_le_mul_of_nonneg_right ctx.B_le_K0 (norm_nonneg _))
          | succ r => exact hall r z hz
        · right; refine ⟨r₀.succ, fun r hr z hz => ?_, hr₀⟩
          cases r using Fin.cases with
          | zero =>
            dsimp only [v, Kv, Fin.cases_zero]
            exact (ctx.norm_h0Arg_le hx h hz).trans (mul_le_mul_of_nonneg_right ctx.B_le_K0 (norm_nonneg _))
          | succ r => exact hother r (fun h' => hr (congrArg Fin.succ h')) z hz
      have heq : (fun z => iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
          (Fin.cons (ctx.h0Arg x h z) (fun r => ctx.dgArg x (ws.get r) z))) =
          fun z => iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z) (fun j => v j z) := by
        funext z; congr 1; funext j; cases j using Fin.cases <;> rfl
      rw [heq]
      refine (ctx.eLpNorm_cmm_apply_le hCnn
        (fun z hz => ctx.hA_bd (ctx.gArg x z) (ctx.gArg_mem_hood hx (ball_subset_closedBall hz)) (ws.length + 1) (by omega))
        hKv_nn hreg).trans ?_
      rw [hprod]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow : ctx.K0 ^ (ws.length + 1) ≤ ctx.K0 ^ (w.length + 1) :=
        pow_le_pow_right₀ ctx.one_le_K0 (by omega)
      have h1 : (1 : ℝ) ≤ w.length + 1 := by linarith
      have hnn : 0 ≤ ctx.C * ctx.Vfac * ‖h‖ := by positivity
      have hKpow : 0 ≤ ctx.K0 ^ (w.length + 1) := by positivity
      have hle1 : ctx.C * (ctx.K0 ^ (ws.length + 1) * ‖h‖) * ctx.Vfac ≤
          ctx.C * ctx.K0 ^ (w.length + 1) * ctx.Vfac * ‖h‖ := by nlinarith
      change ctx.C * (ctx.K0 ^ (ws.length + 1) * ‖h‖) * ctx.Vfac ≤
        ctx.C * (w.length + 1) * ctx.K0 ^ (w.length + 1) * ctx.Vfac * ‖h‖
      have hle2 : 0 ≤ ctx.C * ctx.K0 ^ (w.length + 1) * ctx.Vfac * ‖h‖ := by positivity
      nlinarith
    have hT2 : eLpNorm (fun z => ∑ r : Fin ws.length, iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
        (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h (ws.get r) z))) 2 μ1 ≤
        ENNReal.ofReal (ctx.C * (w.length + 1) * ctx.K0 ^ (w.length + 1) * ctx.Vfac * ‖h‖) := by
      have hm_r : ∀ r : Fin ws.length, AEStronglyMeasurable (fun z => iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
          (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h (ws.get r) z))) μ1 := by
        intro r
        have heq : (fun z => iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
            (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h (ws.get r) z))) =
            fun z => iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
              (fun i => if i = r then ctx.dhArg h (ws.get r) z else ctx.dgArg x (ws.get i) z) := by
          funext z; congr 1; funext i
          by_cases hi : i = r
          · subst hi; simp
          · simp [hi]
        rw [heq]; refine ctx.aesm_iteratedFDeriv_apply hx fun i => ?_
        by_cases hi : i = r
        · simpa [hi] using ctx.dhArg_aesm h ((fdbTerms_get_length_le hws r).trans hw)
        · simpa [hi] using ctx.dgArg_aesm x ((fdbTerms_get_length_le hws i).trans hw)
      have hsum_fn : (fun z => ∑ r : Fin ws.length, iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
            (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h (ws.get r) z))) =
          ∑ r : Fin ws.length, fun z => iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
            (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h (ws.get r) z)) := by
        funext z; simp [Finset.sum_apply]
      rw [hsum_fn]
      calc eLpNorm (∑ r : Fin ws.length, fun z => iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
              (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h (ws.get r) z))) 2 μ1
          ≤ ∑ r : Fin ws.length, eLpNorm (fun z => iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
              (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h (ws.get r) z))) 2 μ1 :=
            eLpNorm_sum_le (fun r _ => hm_r r) (by norm_num)
        _ ≤ ∑ _r : Fin ws.length, ENNReal.ofReal (ctx.C * ctx.K0 ^ (w.length + 1) * ctx.Vfac * ‖h‖) := by
            refine Finset.sum_le_sum fun r _ => ?_
            let v : Fin ws.length → PlaneCoord → Args P E q n :=
              fun i => if i = r then ctx.dhArg h (ws.get r) else ctx.dgArg x (ws.get i)
            let Kv : Fin ws.length → ℝ := fun i => if i = r then ctx.K0 * ‖h‖ else ctx.K0
            have hKv_nn : ∀ i, 0 ≤ Kv i := fun i => by
              by_cases hi : i = r
              · simp only [Kv, hi, ↓reduceIte]; positivity
              · simp only [Kv, hi, ↓reduceIte]; exact hKnn
            have hprod : ∏ i : Fin ws.length, Kv i = ctx.K0 ^ ws.length * ‖h‖ := by
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
              have hrest : ∏ i ∈ Finset.univ.erase r, Kv i = ctx.K0 ^ (ws.length - 1) := by
                calc ∏ i ∈ Finset.univ.erase r, Kv i = ∏ _i ∈ Finset.univ.erase r, ctx.K0 :=
                      Finset.prod_congr rfl fun i hi => by simp [Kv, (Finset.mem_erase.1 hi).1]
                  _ = ctx.K0 ^ (ws.length - 1) := by simp
              rw [hrest]; simp only [Kv, ↓reduceIte]
              have hr_pos : 1 ≤ ws.length := Nat.pos_of_ne_zero (Fin.pos r).ne'
              have hpow : ctx.K0 * ctx.K0 ^ (ws.length - 1) = ctx.K0 ^ ws.length := by
                rw [← pow_succ']; congr 1; omega
              linear_combination ‖h‖ * hpow
            have hreg : (∀ i, ∀ z ∈ disk 1, ‖v i z‖ ≤ Kv i) ∨
                ∃ r₀, (∀ i, i ≠ r₀ → ∀ z ∈ disk 1, ‖v i z‖ ≤ Kv i) ∧ eLpNorm (v r₀) 2 μ1 ≤ ENNReal.ofReal (Kv r₀) := by
              by_cases hbig : ∃ r₀ : Fin ws.length, k - 2 ≤ (ws.get r₀).length
              · rcases hbig with ⟨r₀, hr₀⟩
                right; refine ⟨r₀, fun i hi z hz => ?_, ?_⟩
                · have hsum := fdbTerms_two_get_sum_le hws hi
                  have hlt : (ws.get i).length ≤ k - 3 := by have := ctx.hk; omega
                  by_cases hir : i = r
                  · subst hir; simpa [v, Kv] using (ctx.norm_dhArg_le_Linf h hlt hz).trans
                      (mul_le_mul_of_nonneg_right ctx.threeB_le_K0 (norm_nonneg _))
                  · simpa [v, Kv, hir] using (ctx.norm_dgArg_le_Linf hx hlt hz).trans ctx.one_add_threeB_le_K0
                · by_cases hr0r : r₀ = r
                  · subst hr0r; simpa [v, Kv] using (ctx.dhArg_eLpNorm_le h ((fdbTerms_get_length_le hws r₀).trans hw)).trans
                      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ctx.three_le_K0 (norm_nonneg _)))
                  · have h2 : 2 ≤ (ws.get r₀).length := by have := ctx.hk; omega
                    simpa [v, Kv, hr0r] using (ctx.dgArg_eLpNorm_le hx h2 ((fdbTerms_get_length_le hws r₀).trans hw)).trans
                      (ENNReal.ofReal_le_ofReal ctx.three_le_K0)
              · push_neg at hbig
                left; intro i z hz
                have hlt : (ws.get i).length ≤ k - 3 := by have := hbig i; omega
                by_cases hir : i = r
                · subst hir; simpa [v, Kv] using (ctx.norm_dhArg_le_Linf h hlt hz).trans
                    (mul_le_mul_of_nonneg_right ctx.threeB_le_K0 (norm_nonneg _))
                · simpa [v, Kv, hir] using (ctx.norm_dgArg_le_Linf hx hlt hz).trans ctx.one_add_threeB_le_K0
            have heq : (fun z => iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
                (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h (ws.get r) z))) =
                fun z => iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z) (fun i => v i z) := by
              funext z; congr 1; funext i
              by_cases hi : i = r
              · subst hi; simp [v]
              · simp [v, hi]
            rw [heq]
            refine (ctx.eLpNorm_cmm_apply_le hCnn
              (fun z hz => ctx.hA_bd (ctx.gArg x z) (ctx.gArg_mem_hood hx (ball_subset_closedBall hz)) ws.length (by omega))
              hKv_nn hreg).trans ?_
            rw [hprod]
            refine ENNReal.ofReal_le_ofReal ?_
            have hpow : ctx.K0 ^ ws.length ≤ ctx.K0 ^ (w.length + 1) :=
              pow_le_pow_right₀ ctx.one_le_K0 (by omega)
            have hnn : 0 ≤ ctx.C * ctx.Vfac * ‖h‖ := by positivity
            change ctx.C * (ctx.K0 ^ ws.length * ‖h‖) * ctx.Vfac ≤
              ctx.C * ctx.K0 ^ (w.length + 1) * ctx.Vfac * ‖h‖
            nlinarith
        _ ≤ ENNReal.ofReal (ctx.C * (w.length + 1) * ctx.K0 ^ (w.length + 1) * ctx.Vfac * ‖h‖) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hle : (ws.length : ℝ) ≤ w.length + 1 := by exact_mod_cast (hlen.trans (Nat.le_succ _))
            have hnn : 0 ≤ ctx.C * ctx.K0 ^ (w.length + 1) * ctx.Vfac * ‖h‖ := by positivity
            nlinarith
    have hm1 : AEStronglyMeasurable (fun z => iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
        (Fin.cons (ctx.h0Arg x h z) (fun r => ctx.dgArg x (ws.get r) z))) μ1 := by
      have heq : (fun z => iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
          (Fin.cons (ctx.h0Arg x h z) (fun r => ctx.dgArg x (ws.get r) z))) =
          fun z => iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
            (fun j => Fin.cases (ctx.h0Arg x h) (fun r => ctx.dgArg x (ws.get r)) j z) := by
        funext z; congr 1; funext j; cases j using Fin.cases <;> rfl
      rw [heq]; refine ctx.aesm_iteratedFDeriv_apply hx fun j => ?_
      cases j using Fin.cases with
      | zero =>
        exact ((ctx.h0Arg_contDiffOn x h).continuousOn.mono ctx.disk1_subset_disk2).aestronglyMeasurable
          (ctx.disk_isOpen 1).measurableSet
      | succ r => exact ctx.dgArg_aesm x ((fdbTerms_get_length_le hws r).trans hw)
    have hm2 : AEStronglyMeasurable (fun z => ∑ r : Fin ws.length, iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
        (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h (ws.get r) z))) μ1 := by
      refine Finset.aestronglyMeasurable_sum _ fun r _ => ?_
      have heq : (fun z => iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
          (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h (ws.get r) z))) =
          fun z => iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
            (fun i => if i = r then ctx.dhArg h (ws.get r) z else ctx.dgArg x (ws.get i) z) := by
        funext z; congr 1; funext i
        by_cases hi : i = r
        · subst hi; simp
        · simp [hi]
      rw [heq]; refine ctx.aesm_iteratedFDeriv_apply hx fun i => ?_
      by_cases hi : i = r
      · simpa [hi] using ctx.dhArg_aesm h ((fdbTerms_get_length_le hws r).trans hw)
      · simpa [hi] using ctx.dgArg_aesm x ((fdbTerms_get_length_le hws i).trans hw)
    refine (eLpNorm_add_le hm1 hm2 (by norm_num)).trans ((add_le_add hT1 hT2).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  suffices hs : ∀ l : List (List (List (Fin 2))), (∀ ws ∈ l, ws ∈ fdbTerms w) →
      eLpNorm (fun z => (l.map (fun ws => evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x)
        (ctx.h0Arg x h) (ctx.dhArg h) ws z)).sum) 2 μ1 ≤
      ENNReal.ofReal (l.length * (2 * ctx.C * (w.length + 1) * ctx.K0 ^ (w.length + 1) * ctx.Vfac * ‖h‖)) by
    simpa [jetD, jetSumD] using hs (fdbTerms w) (fun _ h => h)
  intro l hl
  induction l with
  | nil => simp
  | cons ws t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hm_evalD : ∀ u ∈ fdbTerms w, AEStronglyMeasurable (evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x)
        (ctx.h0Arg x h) (ctx.dhArg h) u) μ1 := by
      intro u hu
      have h1 : AEStronglyMeasurable (fun z => iteratedFDeriv ℝ (u.length + 1) ctx.A (ctx.gArg x z)
          (Fin.cons (ctx.h0Arg x h z) (fun r => ctx.dgArg x (u.get r) z))) μ1 := by
        have heq : (fun z => iteratedFDeriv ℝ (u.length + 1) ctx.A (ctx.gArg x z)
            (Fin.cons (ctx.h0Arg x h z) (fun r => ctx.dgArg x (u.get r) z))) =
            fun z => iteratedFDeriv ℝ (u.length + 1) ctx.A (ctx.gArg x z)
              (fun j => Fin.cases (ctx.h0Arg x h) (fun r => ctx.dgArg x (u.get r)) j z) := by
          funext z; congr 1; funext j; cases j using Fin.cases <;> rfl
        rw [heq]; refine ctx.aesm_iteratedFDeriv_apply hx fun j => ?_
        cases j using Fin.cases with
        | zero =>
          exact ((ctx.h0Arg_contDiffOn x h).continuousOn.mono ctx.disk1_subset_disk2).aestronglyMeasurable
            (ctx.disk_isOpen 1).measurableSet
        | succ r => exact ctx.dgArg_aesm x ((fdbTerms_get_length_le hu r).trans hw)
      have h2 : AEStronglyMeasurable (fun z => ∑ r : Fin u.length, iteratedFDeriv ℝ u.length ctx.A (ctx.gArg x z)
          (Function.update (fun i => ctx.dgArg x (u.get i) z) r (ctx.dhArg h (u.get r) z))) μ1 := by
        refine Finset.aestronglyMeasurable_sum _ fun r _ => ?_
        have heq : (fun z => iteratedFDeriv ℝ u.length ctx.A (ctx.gArg x z)
            (Function.update (fun i => ctx.dgArg x (u.get i) z) r (ctx.dhArg h (u.get r) z))) =
            fun z => iteratedFDeriv ℝ u.length ctx.A (ctx.gArg x z)
              (fun i => if i = r then ctx.dhArg h (u.get r) z else ctx.dgArg x (u.get i) z) := by
          funext z; congr 1; funext i
          by_cases hi : i = r
          · subst hi; simp
          · simp [hi]
        rw [heq]; refine ctx.aesm_iteratedFDeriv_apply hx fun i => ?_
        by_cases hi : i = r
        · simpa [hi] using ctx.dhArg_aesm h ((fdbTerms_get_length_le hu r).trans hw)
        · simpa [hi] using ctx.dgArg_aesm x ((fdbTerms_get_length_le hu i).trans hw)
      exact h1.add h2
    have hm_ws : AEStronglyMeasurable (evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x)
        (ctx.h0Arg x h) (ctx.dhArg h) ws) μ1 := hm_evalD ws (hl ws (List.mem_cons_self ws t))
    have hm_t : AEStronglyMeasurable (fun z => (t.map (fun ws => evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x)
        (ctx.h0Arg x h) (ctx.dhArg h) ws z)).sum) μ1 := by
      have htl : ∀ u ∈ t, u ∈ fdbTerms w := fun u hu => hl u (List.mem_cons_of_mem ws hu)
      clear ih hl hm_ws
      induction t with
      | nil => exact aestronglyMeasurable_const
      | cons a b ihb =>
        simp only [List.map_cons, List.sum_cons]
        exact (hm_evalD a (htl a (List.mem_cons_self a b))).add (ihb fun u hu => htl u (List.mem_cons_of_mem a hu))
    calc eLpNorm (fun z => evalTermD _ _ _ _ _ ws z + _) 2 μ1
        ≤ eLpNorm (evalTermD _ _ _ _ _ ws) 2 μ1 +
          eLpNorm (fun z => (t.map (fun ws => evalTermD _ _ _ _ _ ws z)).sum) 2 μ1 :=
          eLpNorm_add_le hm_ws hm_t (by norm_num)
      _ ≤ ENNReal.ofReal (2 * ctx.C * (w.length + 1) * ctx.K0 ^ (w.length + 1) * ctx.Vfac * ‖h‖) +
          ENNReal.ofReal (t.length * (2 * ctx.C * (w.length + 1) * ctx.K0 ^ (w.length + 1) * ctx.Vfac * ‖h‖)) :=
          add_le_add (heval ws (hl ws (List.mem_cons_self ws t)))
            (ih fun u hu => hl u (List.mem_cons_of_mem ws hu))
      _ = ENNReal.ofReal ((t.length + 1 : ℝ) * (2 * ctx.C * (w.length + 1) * ctx.K0 ^ (w.length + 1) * ctx.Vfac * ‖h‖)) := by
          have hterm_nn : 0 ≤ 2 * ctx.C * (w.length + 1) * ctx.K0 ^ (w.length + 1) * ctx.Vfac * ‖h‖ := by
            have := ctx.hC.le; have := ctx.K0_pos.le; have := ctx.Vfac_pos.le; positivity
          rw [← ENNReal.ofReal_add hterm_nn (mul_nonneg (Nat.cast_nonneg _) hterm_nn)]
          congr 1; ring

set_option maxHeartbeats 800000 in
theorem memLp_bundle_jetF {x : X} (hx : x ∈ ball (0 : X) ctx.rad) :
    Memℒp (bundle (k - 1) 0 (fun _ => 0) (ctx.jetF x)) 2 μ1 := by
  have hCnn : 0 ≤ ctx.C := ctx.hC.le
  have hKnn : 0 ≤ ctx.K0 := ctx.K0_pos.le
  have hVnn : 0 ≤ ctx.Vfac := ctx.Vfac_pos.le
  obtain ⟨haesm, hle⟩ := ctx.eLpNorm_bundle_le
    (fun _ => by positivity)
    (fun w hw => ctx.jetF_aesm hx hw)
    (fun w hw => ctx.eLpNorm_jetF_le hx hw)
  exact ⟨haesm, lt_of_le_of_lt hle ENNReal.ofReal_lt_top⟩

def boundD : ℝ :=
  Real.sqrt (2 * n + 1) *
    ∑ j : Fin k, ∑ a : Fin j.val → Fin 2,
      ((fdbTerms (List.ofFn a)).length : ℝ) *
        (2 * ctx.C * (j.val + 1) * ctx.K0 ^ (j.val + 1) * ctx.Vfac)

theorem boundD_nonneg : 0 ≤ ctx.boundD := by
  have hCnn : 0 ≤ ctx.C := ctx.hC.le
  have hKnn : 0 ≤ ctx.K0 := ctx.K0_pos.le
  have hVnn : 0 ≤ ctx.Vfac := ctx.Vfac_pos.le
  refine mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_)
  positivity

theorem memLp_and_eLpNorm_bundle_jetD {x : X} (hx : x ∈ ball (0 : X) ctx.rad) (h : X) :
    Memℒp (bundle (k - 1) 0 (fun _ => 0) (ctx.jetD x h)) 2 μ1 ∧
    eLpNorm (bundle (k - 1) 0 (fun _ => 0) (ctx.jetD x h)) 2 μ1 ≤
      ENNReal.ofReal (ctx.boundD * ‖h‖) := by
  have hCnn : 0 ≤ ctx.C := ctx.hC.le
  have hKnn : 0 ≤ ctx.K0 := ctx.K0_pos.le
  have hVnn : 0 ≤ ctx.Vfac := ctx.Vfac_pos.le
  obtain ⟨haesm, hle⟩ := ctx.eLpNorm_bundle_le
    (fun _ => by positivity)
    (fun w hw => ctx.jetD_aesm hx h hw)
    (fun w hw => ctx.eLpNorm_jetD_le hx h hw)
  have hrew : Real.sqrt (2 * n + 1) * ∑ j : Fin k, ∑ a : Fin j.val → Fin 2,
      ((fdbTerms (List.ofFn a)).length : ℝ) *
        (2 * ctx.C * ((List.ofFn a).length + 1) * ctx.K0 ^ ((List.ofFn a).length + 1) * ctx.Vfac * ‖h‖) =
      ctx.boundD * ‖h‖ := by
    simp only [List.length_ofFn, boundD, ← mul_assoc, ← Finset.sum_mul]
  rw [hrew] at hle
  exact ⟨⟨haesm, lt_of_le_of_lt hle ENNReal.ofReal_lt_top⟩, hle⟩

theorem memLp_and_eLpNorm_bundle_jetH {x : X} (hx : x ∈ ball (0 : X) ctx.rad) (h₁ h₂ : X) :
    Memℒp (bundle (k - 1) 0 (fun _ => 0) (ctx.jetH x h₁ h₂)) 2 μ1 ∧
    eLpNorm (bundle (k - 1) 0 (fun _ => 0) (ctx.jetH x h₁ h₂)) 2 μ1 ≤
      ENNReal.ofReal (M_bound n k ctx.C ctx.B * ‖h₁‖ * ‖h₂‖) := by
  have hCnn : 0 ≤ ctx.C := ctx.hC.le
  have hKnn : 0 ≤ ctx.K0 := ctx.K0_pos.le
  have hVnn : 0 ≤ ctx.Vfac := ctx.Vfac_pos.le
  obtain ⟨haesm, hle⟩ := ctx.eLpNorm_bundle_le
    (fun _ => by simp only [wordBoundH]; positivity)
    (fun w hw => ctx.jetH_aesm hx h₁ h₂ hw)
    (fun w hw => ctx.eLpNorm_jetSumH_le hx h₁ h₂ hw)
  have hrew : Real.sqrt (2 * n + 1) * ∑ j : Fin k, ∑ a : Fin j.val → Fin 2,
      ctx.wordBoundH (List.ofFn a) * ‖h₁‖ * ‖h₂‖ ≤ M_bound n k ctx.C ctx.B * ‖h₁‖ * ‖h₂‖ := by
    have hsum : Real.sqrt (2 * n + 1) * ∑ j : Fin k, ∑ a : Fin j.val → Fin 2,
        ctx.wordBoundH (List.ofFn a) * ‖h₁‖ * ‖h₂‖ =
        (Real.sqrt (2 * n + 1) * ∑ j : Fin k, ∑ a : Fin j.val → Fin 2,
          ((fdbTerms (List.ofFn a)).length : ℝ) *
            (5 * ctx.C * (j.val + 1) ^ 2 * ctx.K0 ^ (j.val + 2) * ctx.Vfac)) * ‖h₁‖ * ‖h₂‖ := by
      rw [mul_assoc (Real.sqrt (2 * n + 1)), mul_assoc (Real.sqrt (2 * n + 1))]
      congr 1
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [wordBoundH, List.length_ofFn]
    rw [hsum]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg h₁)) (norm_nonneg h₂)
    dsimp only [M_bound, K0, Vfac]
    linarith
  have hle' := hle.trans (ENNReal.ofReal_le_ofReal hrew)
  exact ⟨⟨haesm, lt_of_le_of_lt hle' ENNReal.ofReal_lt_top⟩, hle'⟩

/-! ### 5. Pointwise & a.e. linearity of `jetD` and bilinearity of `jetH` -/

theorem h0Arg_add (x h₁ h₂ : X) (z : PlaneCoord) (hz : z ∈ disk 1) :
    ctx.h0Arg x (h₁ + h₂) z = ctx.h0Arg x h₁ z + ctx.h0Arg x h₂ z := by
  have hd1 : DifferentiableAt ℝ (ctx.u h₁) z :=
    ((ctx.hu_cd_k2 h₁).contDiffAt ((ctx.disk_isOpen 2).mem_nhds (ctx.disk1_subset_disk2 hz))).differentiableAt
      (by have := ctx.hk; norm_cast; omega)
  have hd2 : DifferentiableAt ℝ (ctx.u h₂) z :=
    ((ctx.hu_cd_k2 h₂).contDiffAt ((ctx.disk_isOpen 2).mem_nhds (ctx.disk1_subset_disk2 hz))).differentiableAt
      (by have := ctx.hk; norm_cast; omega)
  have hadd : ctx.u h₁ + ctx.u h₂ = fun y => ctx.u h₁ y + ctx.u h₂ y := rfl
  simp only [h0Arg, darg, map_add, hadd, fderiv_add hd1 hd2, Prod.mk_add_mk, add_zero]
  rfl

theorem h0Arg_smul (x : X) (c : ℝ) (h : X) (z : PlaneCoord) (hz : z ∈ disk 1) :
    ctx.h0Arg x (c • h) z = c • ctx.h0Arg x h z := by
  have hd : DifferentiableAt ℝ (ctx.u h) z :=
    ((ctx.hu_cd_k2 h).contDiffAt ((ctx.disk_isOpen 2).mem_nhds (ctx.disk1_subset_disk2 hz))).differentiableAt
      (by have := ctx.hk; norm_cast; omega)
  have hsm : c • ctx.u h = fun y => c • ctx.u h y := rfl
  simp only [h0Arg, darg, _root_.map_smul, hsm, fderiv_const_smul hd, Prod.smul_mk, smul_zero]
  rfl

theorem d2Arg_add_left (x h₁ h₁' h₂ : X) :
    ctx.d2Arg x (h₁ + h₁') h₂ = ctx.d2Arg x h₁ h₂ + ctx.d2Arg x h₁' h₂ := by
  have hmat : ∀ j : Fin q,
      iteratedFDeriv ℝ 2 (ctx.t j) x ![h₁ + h₁', h₂] =
        iteratedFDeriv ℝ 2 (ctx.t j) x ![h₁, h₂] + iteratedFDeriv ℝ 2 (ctx.t j) x ![h₁', h₂] := by
    intro j
    have h1 : (![h₁ + h₁', h₂] : Fin 2 → X) = Function.update ![h₁, h₂] 0 (h₁ + h₁') := by
      ext i; fin_cases i <;> rfl
    have h2 : Function.update ![h₁, h₂] 0 h₁ = ![h₁, h₂] := by ext i; fin_cases i <;> rfl
    have h3 : Function.update ![h₁, h₂] 0 h₁' = ![h₁', h₂] := by ext i; fin_cases i <;> rfl
    rw [h1, (iteratedFDeriv ℝ 2 (ctx.t j) x).map_update_add, h2, h3]
  simp only [d2Arg, hmat, Prod.mk_add_mk, add_zero]
  rfl

theorem d2Arg_smul_left (x : X) (c : ℝ) (h₁ h₂ : X) :
    ctx.d2Arg x (c • h₁) h₂ = c • ctx.d2Arg x h₁ h₂ := by
  have hmat : ∀ j : Fin q,
      iteratedFDeriv ℝ 2 (ctx.t j) x ![c • h₁, h₂] =
        c • iteratedFDeriv ℝ 2 (ctx.t j) x ![h₁, h₂] := by
    intro j
    have h1 : (![c • h₁, h₂] : Fin 2 → X) = Function.update ![h₁, h₂] 0 (c • h₁) := by
      ext i; fin_cases i <;> rfl
    have h2 : Function.update ![h₁, h₂] 0 h₁ = ![h₁, h₂] := by ext i; fin_cases i <;> rfl
    rw [h1, (iteratedFDeriv ℝ 2 (ctx.t j) x).map_update_smul, h2]
  simp only [d2Arg, hmat, Prod.smul_mk, smul_zero]
  rfl

theorem d2Arg_add_right (x h₁ h₂ h₂' : X) :
    ctx.d2Arg x h₁ (h₂ + h₂') = ctx.d2Arg x h₁ h₂ + ctx.d2Arg x h₁ h₂' := by
  have hmat : ∀ j : Fin q,
      iteratedFDeriv ℝ 2 (ctx.t j) x ![h₁, h₂ + h₂'] =
        iteratedFDeriv ℝ 2 (ctx.t j) x ![h₁, h₂] + iteratedFDeriv ℝ 2 (ctx.t j) x ![h₁, h₂'] := by
    intro j
    have h1 : (![h₁, h₂ + h₂'] : Fin 2 → X) = Function.update ![h₁, h₂] 1 (h₂ + h₂') := by
      ext i; fin_cases i <;> rfl
    have h2 : Function.update ![h₁, h₂] 1 h₂ = ![h₁, h₂] := by ext i; fin_cases i <;> rfl
    have h3 : Function.update ![h₁, h₂] 1 h₂' = ![h₁, h₂'] := by ext i; fin_cases i <;> rfl
    rw [h1, (iteratedFDeriv ℝ 2 (ctx.t j) x).map_update_add, h2, h3]
  simp only [d2Arg, hmat, Prod.mk_add_mk, add_zero]
  rfl

theorem d2Arg_smul_right (x : X) (c : ℝ) (h₁ h₂ : X) :
    ctx.d2Arg x h₁ (c • h₂) = c • ctx.d2Arg x h₁ h₂ := by
  have hmat : ∀ j : Fin q,
      iteratedFDeriv ℝ 2 (ctx.t j) x ![h₁, c • h₂] =
        c • iteratedFDeriv ℝ 2 (ctx.t j) x ![h₁, h₂] := by
    intro j
    have h1 : (![h₁, c • h₂] : Fin 2 → X) = Function.update ![h₁, h₂] 1 (c • h₂) := by
      ext i; fin_cases i <;> rfl
    have h2 : Function.update ![h₁, h₂] 1 h₂ = ![h₁, h₂] := by ext i; fin_cases i <;> rfl
    rw [h1, (iteratedFDeriv ℝ 2 (ctx.t j) x).map_update_smul, h2]
  simp only [d2Arg, hmat, Prod.smul_mk, smul_zero]
  rfl

private theorem cmm_cons_add {m : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => F) G)
    (a b : F) (v : Fin m → F) :
    L (Fin.cons (a + b) v) = L (Fin.cons a v) + L (Fin.cons b v) := by
  change L.curryLeft (a + b) v = L.curryLeft a v + L.curryLeft b v
  simp

private theorem cmm_cons_sub {m : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => F) G)
    (a b : F) (v : Fin m → F) :
    L (Fin.cons (a - b) v) = L (Fin.cons a v) - L (Fin.cons b v) := by
  change L.curryLeft (a - b) v = L.curryLeft a v - L.curryLeft b v
  simp

private theorem cmm_cons_smul {m : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => F) G)
    (c : ℝ) (a : F) (v : Fin m → F) :
    L (Fin.cons (c • a) v) = c • L (Fin.cons a v) := by
  change L.curryLeft (c • a) v = c • L.curryLeft a v
  simp

private theorem cmm_cons_cons_add_right {m : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 2) => F) G)
    (a b c : F) (v : Fin m → F) :
    L (Fin.cons a (Fin.cons (b + c) v)) = L (Fin.cons a (Fin.cons b v)) + L (Fin.cons a (Fin.cons c v)) :=
  cmm_cons_add (L.curryLeft a) b c v

private theorem cmm_cons_cons_smul_right {m : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 2) => F) G)
    (s : ℝ) (a b : F) (v : Fin m → F) :
    L (Fin.cons a (Fin.cons (s • b) v)) = s • L (Fin.cons a (Fin.cons b v)) :=
  cmm_cons_smul (L.curryLeft a) s b v

theorem jetD_add_ae (x h₁ h₂ : X) {w : List (Fin 2)} (hw : w.length ≤ k - 1) :
    ctx.jetD x (h₁ + h₂) w =ᵐ[μ1] fun z => ctx.jetD x h₁ w z + ctx.jetD x h₂ w z := by
  have hdh : ∀ᵐ z ∂μ1, ∀ ws ∈ fdbTerms w, ∀ r : Fin ws.length,
      ctx.dhArg (h₁ + h₂) (ws.get r) z = ctx.dhArg h₁ (ws.get r) z + ctx.dhArg h₂ (ws.get r) z := by
    change ∀ᵐ z ∂μ1, ∀ ws ∈ {u | u ∈ fdbTerms w}, ∀ r : Fin ws.length,
      ctx.dhArg (h₁ + h₂) (ws.get r) z = ctx.dhArg h₁ (ws.get r) z + ctx.dhArg h₂ (ws.get r) z
    rw [ae_ball_iff (Set.to_countable _)]
    intro ws hws; rw [ae_all_iff]; intro r
    exact ctx.dhArg_add_ae h₁ h₂ ((fdbTerms_get_length_le hws r).trans hw)
  filter_upwards [ae_restrict_mem (ctx.disk_isOpen 1).measurableSet, hdh] with z hz hdh_z
  simp only [jetD, jetSumD]
  have hsum_add : ∀ l : List (List (List (Fin 2))), (∀ ws ∈ l, ws ∈ fdbTerms w) →
      (l.map (fun ws => evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x (h₁ + h₂)) (ctx.dhArg (h₁ + h₂)) ws z)).sum =
      (l.map (fun ws => evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h₁) (ctx.dhArg h₁) ws z)).sum +
      (l.map (fun ws => evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h₂) (ctx.dhArg h₂) ws z)).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons ws t ih =>
      simp only [List.map_cons, List.sum_cons]
      have hws := hl ws (List.mem_cons_self ws t)
      have heval : evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x (h₁ + h₂)) (ctx.dhArg (h₁ + h₂)) ws z =
          evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h₁) (ctx.dhArg h₁) ws z +
          evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h₂) (ctx.dhArg h₂) ws z := by
        simp only [evalTermD, ctx.h0Arg_add x h₁ h₂ z hz, cmm_cons_add]
        have hr : ∀ r : Fin ws.length,
            iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
              (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg (h₁ + h₂) (ws.get r) z)) =
            iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
              (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₁ (ws.get r) z)) +
            iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
              (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₂ (ws.get r) z)) := by
          intro r; rw [hdh_z ws hws r, ContinuousMultilinearMap.map_update_add]
        simp_rw [hr, Finset.sum_add_distrib]; abel
      rw [heval, ih fun u hu => hl u (List.mem_cons_of_mem ws hu)]; abel
  exact hsum_add (fdbTerms w) (fun _ h => h)

theorem jetD_smul_ae (x : X) (c : ℝ) (h : X) {w : List (Fin 2)} (hw : w.length ≤ k - 1) :
    ctx.jetD x (c • h) w =ᵐ[μ1] fun z => c • ctx.jetD x h w z := by
  have hdh : ∀ᵐ z ∂μ1, ∀ ws ∈ fdbTerms w, ∀ r : Fin ws.length,
      ctx.dhArg (c • h) (ws.get r) z = c • ctx.dhArg h (ws.get r) z := by
    change ∀ᵐ z ∂μ1, ∀ ws ∈ {u | u ∈ fdbTerms w}, ∀ r : Fin ws.length,
      ctx.dhArg (c • h) (ws.get r) z = c • ctx.dhArg h (ws.get r) z
    rw [ae_ball_iff (Set.to_countable _)]
    intro ws hws; rw [ae_all_iff]; intro r
    exact ctx.dhArg_smul_ae c h ((fdbTerms_get_length_le hws r).trans hw)
  filter_upwards [ae_restrict_mem (ctx.disk_isOpen 1).measurableSet, hdh] with z hz hdh_z
  simp only [jetD, jetSumD]
  have hsum_smul : ∀ l : List (List (List (Fin 2))), (∀ ws ∈ l, ws ∈ fdbTerms w) →
      (l.map (fun ws => evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x (c • h)) (ctx.dhArg (c • h)) ws z)).sum =
      c • (l.map (fun ws => evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h) (ctx.dhArg h) ws z)).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons ws t ih =>
      simp only [List.map_cons, List.sum_cons, smul_add]
      have hws := hl ws (List.mem_cons_self ws t)
      have heval : evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x (c • h)) (ctx.dhArg (c • h)) ws z =
          c • evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h) (ctx.dhArg h) ws z := by
        simp only [evalTermD, ctx.h0Arg_smul x c h z hz, cmm_cons_smul, smul_add]
        congr 1
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hdh_z ws hws r, ContinuousMultilinearMap.map_update_smul]
      rw [heval, ih fun u hu => hl u (List.mem_cons_of_mem ws hu)]
  exact hsum_smul (fdbTerms w) (fun _ h => h)

theorem jetH_add_left_ae (x h₁ h₁' h₂ : X) {w : List (Fin 2)} (hw : w.length ≤ k - 1) :
    ctx.jetH x (h₁ + h₁') h₂ w =ᵐ[μ1] fun z => ctx.jetH x h₁ h₂ w z + ctx.jetH x h₁' h₂ w z := by
  have hdh : ∀ᵐ z ∂μ1, ∀ ws ∈ fdbTerms w, ∀ r : Fin ws.length,
      ctx.dhArg (h₁ + h₁') (ws.get r) z = ctx.dhArg h₁ (ws.get r) z + ctx.dhArg h₁' (ws.get r) z := by
    change ∀ᵐ z ∂μ1, ∀ ws ∈ {u | u ∈ fdbTerms w}, ∀ r : Fin ws.length,
      ctx.dhArg (h₁ + h₁') (ws.get r) z = ctx.dhArg h₁ (ws.get r) z + ctx.dhArg h₁' (ws.get r) z
    rw [ae_ball_iff (Set.to_countable _)]
    intro ws hws; rw [ae_all_iff]; intro r
    exact ctx.dhArg_add_ae h₁ h₁' ((fdbTerms_get_length_le hws r).trans hw)
  filter_upwards [ae_restrict_mem (ctx.disk_isOpen 1).measurableSet, hdh] with z hz hdh_z
  simp only [jetH, jetSumH]
  suffices hs : ∀ l : List (List (List (Fin 2))), (∀ ws ∈ l, ws ∈ fdbTerms w) →
      (l.map (fun ws => evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x)
        (ctx.h0Arg x (h₁ + h₁')) (ctx.dhArg (h₁ + h₁')) (ctx.h0Arg x h₂) (ctx.dhArg h₂) (ctx.d2Arg x (h₁ + h₁') h₂) ws z)).sum =
      (l.map (fun ws => evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x)
        (ctx.h0Arg x h₁) (ctx.dhArg h₁) (ctx.h0Arg x h₂) (ctx.dhArg h₂) (ctx.d2Arg x h₁ h₂) ws z)).sum +
      (l.map (fun ws => evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x)
        (ctx.h0Arg x h₁') (ctx.dhArg h₁') (ctx.h0Arg x h₂) (ctx.dhArg h₂) (ctx.d2Arg x h₁' h₂) ws z)).sum by
    exact hs (fdbTerms w) (fun _ h => h)
  intro l hl
  induction l with
  | nil => simp
  | cons ws t ih =>
    simp only [List.map_cons, List.sum_cons]
    have hws := hl ws (List.mem_cons_self ws t)
    have heval : evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x)
        (ctx.h0Arg x (h₁ + h₁')) (ctx.dhArg (h₁ + h₁')) (ctx.h0Arg x h₂) (ctx.dhArg h₂) (ctx.d2Arg x (h₁ + h₁') h₂) ws z =
        evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x)
          (ctx.h0Arg x h₁) (ctx.dhArg h₁) (ctx.h0Arg x h₂) (ctx.dhArg h₂) (ctx.d2Arg x h₁ h₂) ws z +
        evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x)
          (ctx.h0Arg x h₁') (ctx.dhArg h₁') (ctx.h0Arg x h₂) (ctx.dhArg h₂) (ctx.d2Arg x h₁' h₂) ws z := by
      simp only [evalTermH, ctx.h0Arg_add x h₁ h₁' z hz, ctx.d2Arg_add_left x h₁ h₁' h₂, cmm_cons_add]
      have h3 : ∀ r : Fin ws.length,
          iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
            (Fin.cons (ctx.h0Arg x h₂ z) (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg (h₁ + h₁') (ws.get r) z))) =
          iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
            (Fin.cons (ctx.h0Arg x h₂ z) (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₁ (ws.get r) z))) +
          iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
            (Fin.cons (ctx.h0Arg x h₂ z) (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₁' (ws.get r) z))) := by
        intro r
        rw [hdh_z ws hws r]
        exact ((iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)).curryLeft (ctx.h0Arg x h₂ z)).map_update_add _ r _ _
      have h5 : ∀ r : Fin ws.length, ∀ s : Fin ws.length,
          iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
            (Function.update (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₂ (ws.get r) z))
              s (ctx.dhArg (h₁ + h₁') (ws.get s) z)) =
          iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
            (Function.update (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₂ (ws.get r) z))
              s (ctx.dhArg h₁ (ws.get s) z)) +
          iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
            (Function.update (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₂ (ws.get r) z))
              s (ctx.dhArg h₁' (ws.get s) z)) := by
        intro r s; rw [hdh_z ws hws s, ContinuousMultilinearMap.map_update_add]
      simp_rw [h3, h5, Finset.sum_add_distrib]; abel
    rw [heval, ih fun u hu => hl u (List.mem_cons_of_mem ws hu)]; abel

theorem jetH_smul_left_ae (x : X) (c : ℝ) (h₁ h₂ : X) {w : List (Fin 2)} (hw : w.length ≤ k - 1) :
    ctx.jetH x (c • h₁) h₂ w =ᵐ[μ1] fun z => c • ctx.jetH x h₁ h₂ w z := by
  have hdh : ∀ᵐ z ∂μ1, ∀ ws ∈ fdbTerms w, ∀ r : Fin ws.length,
      ctx.dhArg (c • h₁) (ws.get r) z = c • ctx.dhArg h₁ (ws.get r) z := by
    change ∀ᵐ z ∂μ1, ∀ ws ∈ {u | u ∈ fdbTerms w}, ∀ r : Fin ws.length,
      ctx.dhArg (c • h₁) (ws.get r) z = c • ctx.dhArg h₁ (ws.get r) z
    rw [ae_ball_iff (Set.to_countable _)]
    intro ws hws; rw [ae_all_iff]; intro r
    exact ctx.dhArg_smul_ae c h₁ ((fdbTerms_get_length_le hws r).trans hw)
  filter_upwards [ae_restrict_mem (ctx.disk_isOpen 1).measurableSet, hdh] with z hz hdh_z
  simp only [jetH, jetSumH]
  suffices hs : ∀ l : List (List (List (Fin 2))), (∀ ws ∈ l, ws ∈ fdbTerms w) →
      (l.map (fun ws => evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x)
        (ctx.h0Arg x (c • h₁)) (ctx.dhArg (c • h₁)) (ctx.h0Arg x h₂) (ctx.dhArg h₂) (ctx.d2Arg x (c • h₁) h₂) ws z)).sum =
      c • (l.map (fun ws => evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x)
        (ctx.h0Arg x h₁) (ctx.dhArg h₁) (ctx.h0Arg x h₂) (ctx.dhArg h₂) (ctx.d2Arg x h₁ h₂) ws z)).sum by
    exact hs (fdbTerms w) (fun _ h => h)
  intro l hl
  induction l with
  | nil => simp
  | cons ws t ih =>
    simp only [List.map_cons, List.sum_cons, smul_add]
    have hws := hl ws (List.mem_cons_self ws t)
    have heval : evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x)
        (ctx.h0Arg x (c • h₁)) (ctx.dhArg (c • h₁)) (ctx.h0Arg x h₂) (ctx.dhArg h₂) (ctx.d2Arg x (c • h₁) h₂) ws z =
        c • evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x)
          (ctx.h0Arg x h₁) (ctx.dhArg h₁) (ctx.h0Arg x h₂) (ctx.dhArg h₂) (ctx.d2Arg x h₁ h₂) ws z := by
      simp only [evalTermH, ctx.h0Arg_smul x c h₁ z hz, ctx.d2Arg_smul_left x c h₁ h₂, cmm_cons_smul, smul_add]
      have h3 : (∑ r : Fin ws.length, iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
          (Fin.cons (ctx.h0Arg x h₂ z) (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg (c • h₁) (ws.get r) z)))) =
          c • ∑ r : Fin ws.length, iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
          (Fin.cons (ctx.h0Arg x h₂ z) (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₁ (ws.get r) z))) := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [hdh_z ws hws r]
        exact ((iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)).curryLeft (ctx.h0Arg x h₂ z)).map_update_smul _ r _ _
      have h4 : (∑ r : Fin ws.length, c • iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
          (Fin.cons (ctx.h0Arg x h₁ z) (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₂ (ws.get r) z)))) =
          c • ∑ r : Fin ws.length, iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
          (Fin.cons (ctx.h0Arg x h₁ z) (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₂ (ws.get r) z))) :=
        (Finset.smul_sum).symm
      have h5 : (∑ r : Fin ws.length, ∑ s ∈ Finset.univ.erase r, iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
          (Function.update (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₂ (ws.get r) z))
            s (ctx.dhArg (c • h₁) (ws.get s) z))) =
          c • ∑ r : Fin ws.length, ∑ s ∈ Finset.univ.erase r, iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
          (Function.update (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₂ (ws.get r) z))
            s (ctx.dhArg h₁ (ws.get s) z)) := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
        rw [hdh_z ws hws s, ContinuousMultilinearMap.map_update_smul]
      rw [h3, h4, h5]
    rw [heval, ih fun u hu => hl u (List.mem_cons_of_mem ws hu)]

theorem jetH_add_right_ae (x h₁ h₂ h₂' : X) {w : List (Fin 2)} (hw : w.length ≤ k - 1) :
    ctx.jetH x h₁ (h₂ + h₂') w =ᵐ[μ1] fun z => ctx.jetH x h₁ h₂ w z + ctx.jetH x h₁ h₂' w z := by
  have hdh : ∀ᵐ z ∂μ1, ∀ ws ∈ fdbTerms w, ∀ r : Fin ws.length,
      ctx.dhArg (h₂ + h₂') (ws.get r) z = ctx.dhArg h₂ (ws.get r) z + ctx.dhArg h₂' (ws.get r) z := by
    change ∀ᵐ z ∂μ1, ∀ ws ∈ {u | u ∈ fdbTerms w}, ∀ r : Fin ws.length,
      ctx.dhArg (h₂ + h₂') (ws.get r) z = ctx.dhArg h₂ (ws.get r) z + ctx.dhArg h₂' (ws.get r) z
    rw [ae_ball_iff (Set.to_countable _)]
    intro ws hws; rw [ae_all_iff]; intro r
    exact ctx.dhArg_add_ae h₂ h₂' ((fdbTerms_get_length_le hws r).trans hw)
  filter_upwards [ae_restrict_mem (ctx.disk_isOpen 1).measurableSet, hdh] with z hz hdh_z
  simp only [jetH, jetSumH]
  suffices hs : ∀ l : List (List (List (Fin 2))), (∀ ws ∈ l, ws ∈ fdbTerms w) →
      (l.map (fun ws => evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x)
        (ctx.h0Arg x h₁) (ctx.dhArg h₁) (ctx.h0Arg x (h₂ + h₂')) (ctx.dhArg (h₂ + h₂')) (ctx.d2Arg x h₁ (h₂ + h₂')) ws z)).sum =
      (l.map (fun ws => evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x)
        (ctx.h0Arg x h₁) (ctx.dhArg h₁) (ctx.h0Arg x h₂) (ctx.dhArg h₂) (ctx.d2Arg x h₁ h₂) ws z)).sum +
      (l.map (fun ws => evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x)
        (ctx.h0Arg x h₁) (ctx.dhArg h₁) (ctx.h0Arg x h₂') (ctx.dhArg h₂') (ctx.d2Arg x h₁ h₂') ws z)).sum by
    exact hs (fdbTerms w) (fun _ h => h)
  intro l hl
  induction l with
  | nil => simp
  | cons ws t ih =>
    simp only [List.map_cons, List.sum_cons]
    have hws := hl ws (List.mem_cons_self ws t)
    have heval : evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x)
        (ctx.h0Arg x h₁) (ctx.dhArg h₁) (ctx.h0Arg x (h₂ + h₂')) (ctx.dhArg (h₂ + h₂')) (ctx.d2Arg x h₁ (h₂ + h₂')) ws z =
        evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x)
          (ctx.h0Arg x h₁) (ctx.dhArg h₁) (ctx.h0Arg x h₂) (ctx.dhArg h₂) (ctx.d2Arg x h₁ h₂) ws z +
        evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x)
          (ctx.h0Arg x h₁) (ctx.dhArg h₁) (ctx.h0Arg x h₂') (ctx.dhArg h₂') (ctx.d2Arg x h₁ h₂') ws z := by
      simp only [evalTermH, ctx.h0Arg_add x h₂ h₂' z hz, ctx.d2Arg_add_right x h₁ h₂ h₂',
        cmm_cons_cons_add_right, cmm_cons_add]
      have h4 : ∀ r : Fin ws.length,
          iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
            (Fin.cons (ctx.h0Arg x h₁ z) (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg (h₂ + h₂') (ws.get r) z))) =
          iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
            (Fin.cons (ctx.h0Arg x h₁ z) (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₂ (ws.get r) z))) +
          iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
            (Fin.cons (ctx.h0Arg x h₁ z) (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₂' (ws.get r) z))) := by
        intro r
        rw [hdh_z ws hws r]
        exact ((iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)).curryLeft (ctx.h0Arg x h₁ z)).map_update_add _ r _ _
      have h5 : ∀ r : Fin ws.length, ∀ s ∈ Finset.univ.erase r,
          iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
            (Function.update (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg (h₂ + h₂') (ws.get r) z))
              s (ctx.dhArg h₁ (ws.get s) z)) =
          iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
            (Function.update (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₂ (ws.get r) z))
              s (ctx.dhArg h₁ (ws.get s) z)) +
          iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
            (Function.update (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₂' (ws.get r) z))
              s (ctx.dhArg h₁ (ws.get s) z)) := by
        intro r s hs
        have hsr : s ≠ r := (Finset.mem_erase.1 hs).1
        rw [hdh_z ws hws r, Function.update_comm hsr.symm, Function.update_comm hsr.symm, Function.update_comm hsr.symm,
          ContinuousMultilinearMap.map_update_add]
      have h5_sum : (∑ r : Fin ws.length, ∑ s ∈ Finset.univ.erase r,
          iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
            (Function.update (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg (h₂ + h₂') (ws.get r) z))
              s (ctx.dhArg h₁ (ws.get s) z))) =
          (∑ r : Fin ws.length, ∑ s ∈ Finset.univ.erase r,
            iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
              (Function.update (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₂ (ws.get r) z))
                s (ctx.dhArg h₁ (ws.get s) z))) +
          (∑ r : Fin ws.length, ∑ s ∈ Finset.univ.erase r,
            iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
              (Function.update (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₂' (ws.get r) z))
                s (ctx.dhArg h₁ (ws.get s) z))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s hs => h5 r s hs
      simp_rw [h4, Finset.sum_add_distrib, h5_sum]; abel
    rw [heval, ih fun u hu => hl u (List.mem_cons_of_mem ws hu)]; abel

theorem jetH_smul_right_ae (x : X) (c : ℝ) (h₁ h₂ : X) {w : List (Fin 2)} (hw : w.length ≤ k - 1) :
    ctx.jetH x h₁ (c • h₂) w =ᵐ[μ1] fun z => c • ctx.jetH x h₁ h₂ w z := by
  have hdh : ∀ᵐ z ∂μ1, ∀ ws ∈ fdbTerms w, ∀ r : Fin ws.length,
      ctx.dhArg (c • h₂) (ws.get r) z = c • ctx.dhArg h₂ (ws.get r) z := by
    change ∀ᵐ z ∂μ1, ∀ ws ∈ {u | u ∈ fdbTerms w}, ∀ r : Fin ws.length,
      ctx.dhArg (c • h₂) (ws.get r) z = c • ctx.dhArg h₂ (ws.get r) z
    rw [ae_ball_iff (Set.to_countable _)]
    intro ws hws; rw [ae_all_iff]; intro r
    exact ctx.dhArg_smul_ae c h₂ ((fdbTerms_get_length_le hws r).trans hw)
  filter_upwards [ae_restrict_mem (ctx.disk_isOpen 1).measurableSet, hdh] with z hz hdh_z
  simp only [jetH, jetSumH]
  suffices hs : ∀ l : List (List (List (Fin 2))), (∀ ws ∈ l, ws ∈ fdbTerms w) →
      (l.map (fun ws => evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x)
        (ctx.h0Arg x h₁) (ctx.dhArg h₁) (ctx.h0Arg x (c • h₂)) (ctx.dhArg (c • h₂)) (ctx.d2Arg x h₁ (c • h₂)) ws z)).sum =
      c • (l.map (fun ws => evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x)
        (ctx.h0Arg x h₁) (ctx.dhArg h₁) (ctx.h0Arg x h₂) (ctx.dhArg h₂) (ctx.d2Arg x h₁ h₂) ws z)).sum by
    exact hs (fdbTerms w) (fun _ h => h)
  intro l hl
  induction l with
  | nil => simp
  | cons ws t ih =>
    simp only [List.map_cons, List.sum_cons, smul_add]
    have hws := hl ws (List.mem_cons_self ws t)
    have heval : evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x)
        (ctx.h0Arg x h₁) (ctx.dhArg h₁) (ctx.h0Arg x (c • h₂)) (ctx.dhArg (c • h₂)) (ctx.d2Arg x h₁ (c • h₂)) ws z =
        c • evalTermH ctx.A (ctx.gArg x) (ctx.dgArg x)
          (ctx.h0Arg x h₁) (ctx.dhArg h₁) (ctx.h0Arg x h₂) (ctx.dhArg h₂) (ctx.d2Arg x h₁ h₂) ws z := by
      simp only [evalTermH, ctx.h0Arg_smul x c h₂ z hz, ctx.d2Arg_smul_right x c h₁ h₂,
        cmm_cons_cons_smul_right, cmm_cons_smul, smul_add]
      have h3 : (∑ r : Fin ws.length, c • iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
          (Fin.cons (ctx.h0Arg x h₂ z) (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₁ (ws.get r) z)))) =
          c • ∑ r : Fin ws.length, iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
          (Fin.cons (ctx.h0Arg x h₂ z) (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₁ (ws.get r) z))) :=
        (Finset.smul_sum).symm
      have h4 : (∑ r : Fin ws.length, iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
          (Fin.cons (ctx.h0Arg x h₁ z) (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg (c • h₂) (ws.get r) z)))) =
          c • ∑ r : Fin ws.length, iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)
          (Fin.cons (ctx.h0Arg x h₁ z) (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₂ (ws.get r) z))) := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [hdh_z ws hws r]
        exact ((iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z)).curryLeft (ctx.h0Arg x h₁ z)).map_update_smul _ r _ _
      have h5 : (∑ r : Fin ws.length, ∑ s ∈ Finset.univ.erase r, iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
          (Function.update (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg (c • h₂) (ws.get r) z))
            s (ctx.dhArg h₁ (ws.get s) z))) =
          c • ∑ r : Fin ws.length, ∑ s ∈ Finset.univ.erase r, iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z)
          (Function.update (Function.update (fun i => ctx.dgArg x (ws.get i) z) r (ctx.dhArg h₂ (ws.get r) z))
            s (ctx.dhArg h₁ (ws.get s) z)) := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun s hs => ?_
        have hsr : s ≠ r := (Finset.mem_erase.1 hs).1
        rw [hdh_z ws hws r, Function.update_comm hsr.symm, ContinuousMultilinearMap.map_update_smul, Function.update_comm hsr]
      rw [h3, h4, h5]
    rw [heval, ih fun u hu => hl u (List.mem_cons_of_mem ws hu)]

/-! ### 6. Pointwise algebraic identities and `L²` Taylor remainder bounds -/

/-- Exact 4-piece algebraic decomposition for `T_m(b)(v + w) - T_m(a)(v) - T_{m+1}(a)(h₀ :: v) - ∑_r T_m(a)(v[r := w_r])`. -/
private theorem evalTermF_taylor_decomp {m : ℕ}
    (Ta Tb : ContinuousMultilinearMap ℝ (fun _ : Fin m => Args P E q n) (Out n))
    (Ta1 : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => Args P E q n) (Out n))
    (Δg h₀ : Args P E q n) (v w : Fin m → Args P E q n) :
    Tb (v + w) - Ta v - (Ta1 (Fin.cons h₀ v) + ∑ r : Fin m, Ta (Function.update v r (w r))) =
      (Tb - Ta - Ta1.curryLeft Δg) v +
      Ta1 (Fin.cons (Δg - h₀) v) +
      (∑ r : Fin m, (Tb - Ta) (Function.update v r (w r))) +
      (∑ r : Fin m, ∑ s ∈ Finset.univ.filter (fun s : Fin m => s.val < r.val),
        Tb (Function.update (Function.update (cmmMix v w s.val) r (w r)) s (w s))) := by
  rw [← cmm_add_sub_linear_eq Tb v w]
  simp only [ContinuousMultilinearMap.sub_apply, ContinuousMultilinearMap.curryLeft_apply,
    cmm_cons_sub, Finset.sum_sub_distrib]
  abel

set_option maxHeartbeats 2000000 in
/-- Pointwise norm bound on `evalTermF_taylor_decomp`: given `‖Tb‖ ≤ C`, `‖Tb - Ta‖ ≤ C * B * ‖h‖`,
`‖Tb - Ta - Ta1.curryLeft Δg‖ ≤ εA * B * ‖h‖`, `‖Δg - h₀‖ ≤ B * ‖h‖²`, and `‖h‖ ≤ 1`,
returns a uniform bound using `K := 2 * K0` on all slots except possibly one special slot `r₀`. -/
private theorem evalTermF_taylor_pointwise {m : ℕ}
    (Ta Tb : ContinuousMultilinearMap ℝ (fun _ : Fin m => Args P E q n) (Out n))
    (Ta1 : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => Args P E q n) (Out n))
    (Δg h₀ : Args P E q n) (v w : Fin m → Args P E q n)
    {C B K0 εA nh : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hK0 : 1 ≤ K0) (hεA : 0 ≤ εA)
    (hnh0 : 0 ≤ nh) (hnh1 : nh ≤ 1)
    (hTb : ‖Tb‖ ≤ C) (hTa1 : ‖Ta1‖ ≤ C) (hTsub : ‖Tb - Ta‖ ≤ C * B * nh)
    (hTtay : ‖Tb - Ta - Ta1.curryLeft Δg‖ ≤ εA * B * nh)
    (hr0 : ‖Δg - h₀‖ ≤ B * nh ^ 2)
    (r₀ : Option (Fin m))
    (hother_v : ∀ i : Fin m, r₀ ≠ some i → ‖v i‖ ≤ K0)
    (hother_w : ∀ i : Fin m, r₀ ≠ some i → ‖w i‖ ≤ K0 * nh) :
    ‖Tb (v + w) - Ta v - (Ta1 (Fin.cons h₀ v) + ∑ r : Fin m, Ta (Function.update v r (w r)))‖ ≤
      ((εA * B + (C * B + m * C * B + m * m * C) * nh) * (2 * K0) ^ m) *
        Option.elim r₀ nh (fun i₀ => nh * (K0 + ‖v i₀‖) + ‖w i₀‖) := by
  rw [evalTermF_taylor_decomp Ta Tb Ta1 Δg h₀ v w]
  set G : ℝ := Option.elim r₀ nh (fun i₀ => nh * (K0 + ‖v i₀‖) + ‖w i₀‖) with hG_def
  have hG_nn : 0 ≤ G := by
    rw [hG_def]
    cases r₀ with
    | none => exact hnh0
    | some i₀ => dsimp only [Option.elim]; positivity
  have h2K0_ge1 : 1 ≤ 2 * K0 := by linarith
  have hK0_pos : 0 ≤ K0 := by linarith
  -- Bound a product `∏ i : Fin m, a i` where `a i ≤ 2 * K0` for `i ≠ r₀` and `a i₀ ≤ A₀` for `i₀ = r₀`.
  have hprod_le : ∀ (a : Fin m → ℝ) (A₀ : ℝ), (∀ i, 0 ≤ a i) → (0 ≤ A₀) →
      (∀ i, r₀ ≠ some i → a i ≤ 2 * K0) →
      (∀ i₀, r₀ = some i₀ → a i₀ ≤ A₀) →
      (∏ i : Fin m, a i) ≤ (2 * K0) ^ m * Option.elim r₀ (1 : ℝ) (fun _ => A₀) := by
    intro a A₀ ha hA0 hoth hsp
    cases hr : r₀ with
    | none =>
      simp only [Option.elim]
      calc ∏ i : Fin m, a i ≤ ∏ _i : Fin m, (2 * K0) :=
            Finset.prod_le_prod (fun i _ => ha i) (fun i _ => hoth i (by simp [hr]))
        _ = (2 * K0) ^ m * 1 := by simp
    | some i₀ =>
      simp only [Option.elim]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
      have hrest : ∏ i ∈ Finset.univ.erase i₀, a i ≤ (2 * K0) ^ (m - 1) := by
        calc ∏ i ∈ Finset.univ.erase i₀, a i ≤ ∏ _i ∈ Finset.univ.erase i₀, (2 * K0) :=
              Finset.prod_le_prod (fun i _ => ha i) fun i hi => hoth i (by simp [hr, (Finset.mem_erase.1 hi).1.symm])
          _ = (2 * K0) ^ (m - 1) := by simp
      have hpow : (2 * K0) ^ (m - 1) ≤ (2 * K0) ^ m := pow_le_pow_right₀ h2K0_ge1 (Nat.sub_le _ _)
      calc a i₀ * ∏ i ∈ Finset.univ.erase i₀, a i
          ≤ A₀ * (2 * K0) ^ m := mul_le_mul (hsp i₀ hr) (hrest.trans hpow) (Finset.prod_nonneg fun i _ => ha i) hA0
        _ = (2 * K0) ^ m * A₀ := mul_comm _ _
  have hv_le : nh * ∏ i : Fin m, ‖v i‖ ≤ (2 * K0) ^ m * G := by
    cases hr : r₀ with
    | none =>
      have h1 := hprod_le (fun i => ‖v i‖) 1 (fun _ => norm_nonneg _) zero_le_one
        (fun i hi => (hother_v i hi).trans (by linarith)) (fun i₀ hi₀ => by simp [hr] at hi₀)
      simp only [hr, Option.elim] at h1
      rw [hG_def, hr]; dsimp only [Option.elim]
      nlinarith [pow_nonneg (by linarith : 0 ≤ 2 * K0) m]
    | some i₀ =>
      have h1 := hprod_le (fun i => ‖v i‖) (K0 + ‖v i₀‖) (fun _ => norm_nonneg _) (by positivity)
        (fun i hi => (hother_v i hi).trans (by linarith))
        (fun j hj => by have : j = i₀ := Option.some.inj (hj.symm.trans hr); subst this; linarith)
      simp only [hr, Option.elim] at h1
      rw [hG_def, hr]; dsimp only [Option.elim]
      have h2 := mul_le_mul_of_nonneg_left h1 hnh0
      have h3 : nh * ((2 * K0) ^ m * (K0 + ‖v i₀‖)) = (2 * K0) ^ m * (nh * (K0 + ‖v i₀‖)) := by ring
      have h4 : (2 * K0) ^ m * (nh * (K0 + ‖v i₀‖)) ≤ (2 * K0) ^ m * (nh * (K0 + ‖v i₀‖) + ‖w i₀‖) :=
        mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (w i₀)]) (by positivity)
      linarith
  have hP1 : ‖(Tb - Ta - Ta1.curryLeft Δg) v‖ ≤ εA * B * (2 * K0) ^ m * G := by
    calc ‖(Tb - Ta - Ta1.curryLeft Δg) v‖
        ≤ ‖Tb - Ta - Ta1.curryLeft Δg‖ * ∏ i : Fin m, ‖v i‖ := ContinuousMultilinearMap.le_opNorm _ _
      _ ≤ (εA * B * nh) * ∏ i : Fin m, ‖v i‖ := mul_le_mul_of_nonneg_right hTtay (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      _ = (εA * B) * (nh * ∏ i : Fin m, ‖v i‖) := by ring
      _ ≤ (εA * B) * ((2 * K0) ^ m * G) := mul_le_mul_of_nonneg_left hv_le (mul_nonneg hεA hB)
      _ = εA * B * (2 * K0) ^ m * G := by ring
  have hP2 : ‖Ta1 (Fin.cons (Δg - h₀) v)‖ ≤ C * B * nh * (2 * K0) ^ m * G := by
    have hP2_op : ‖Ta1 (Fin.cons (Δg - h₀) v)‖ ≤ ‖Ta1‖ * (‖Δg - h₀‖ * ∏ i : Fin m, ‖v i‖) := by
      have hle := ContinuousMultilinearMap.le_opNorm Ta1 (Fin.cons (Δg - h₀) v)
      rw [Fin.prod_univ_succ] at hle
      simpa only [Fin.cons_zero, Fin.cons_succ] using hle
    calc ‖Ta1 (Fin.cons (Δg - h₀) v)‖
        ≤ ‖Ta1‖ * (‖Δg - h₀‖ * ∏ i : Fin m, ‖v i‖) := hP2_op
      _ ≤ C * (B * nh ^ 2 * ∏ i : Fin m, ‖v i‖) := by
          refine mul_le_mul hTa1 (mul_le_mul_of_nonneg_right hr0 (Finset.prod_nonneg fun _ _ => norm_nonneg _))
            (by positivity) hC
      _ = (C * B * nh) * (nh * ∏ i : Fin m, ‖v i‖) := by ring
      _ ≤ (C * B * nh) * ((2 * K0) ^ m * G) := mul_le_mul_of_nonneg_left hv_le (by positivity)
      _ = C * B * nh * (2 * K0) ^ m * G := by ring
  have hP3 : ‖∑ r : Fin m, (Tb - Ta) (Function.update v r (w r))‖ ≤ m * C * B * nh * (2 * K0) ^ m * G := by
    calc ‖∑ r : Fin m, (Tb - Ta) (Function.update v r (w r))‖
        ≤ ∑ r : Fin m, ‖(Tb - Ta) (Function.update v r (w r))‖ := norm_sum_le _ _
      _ ≤ ∑ _r : Fin m, (C * B * nh * (2 * K0) ^ m * G) := by
          refine Finset.sum_le_sum fun r _ => ?_
          have hupd_le : ∏ i : Fin m, ‖Function.update v r (w r) i‖ ≤ (2 * K0) ^ m * G := by
            cases hr : r₀ with
            | none =>
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
              simp only [Function.update_self]
              have hwr : ‖w r‖ ≤ (2 * K0) * nh := (hother_w r (by simp [hr])).trans (by nlinarith)
              have hrest : ∏ i ∈ Finset.univ.erase r, ‖Function.update v r (w r) i‖ ≤ (2 * K0) ^ (m - 1) := by
                calc ∏ i ∈ Finset.univ.erase r, ‖Function.update v r (w r) i‖
                    ≤ ∏ _i ∈ Finset.univ.erase r, (2 * K0) :=
                      Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => by
                        rw [Function.update_of_ne (Finset.mem_erase.1 hi).1]
                        exact (hother_v i (by simp [hr])).trans (by linarith)
                  _ = (2 * K0) ^ (m - 1) := by simp
              have hpow : (2 * K0) * (2 * K0) ^ (m - 1) = (2 * K0) ^ m := by
                rw [← pow_succ']; congr 1; have := Fin.pos r; omega
              rw [hG_def, hr]; dsimp only [Option.elim]
              calc ‖w r‖ * ∏ i ∈ Finset.univ.erase r, ‖Function.update v r (w r) i‖
                  ≤ ((2 * K0) * nh) * (2 * K0) ^ (m - 1) := mul_le_mul hwr hrest (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
                _ = ((2 * K0) * (2 * K0) ^ (m - 1)) * nh := by ring
                _ = (2 * K0) ^ m * nh := by rw [hpow]
            | some i₀ =>
              by_cases hir : r = i₀
              · subst hir
                have h1 := hprod_le (fun i => ‖Function.update v r (w r) i‖) ‖w r‖
                  (fun _ => norm_nonneg _) (norm_nonneg _)
                  (fun i hi => by
                    have hne : i ≠ r := fun h => hi (by simp [hr, h])
                    dsimp only; rw [Function.update_of_ne hne]; exact (hother_v i hi).trans (by linarith))
                  (fun j hj => by have : j = r := Option.some.inj (hj.symm.trans hr); subst this; simp)
                simp only [hr, Option.elim] at h1
                rw [hG_def, hr]; dsimp only [Option.elim]
                exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hnh0 (by positivity : 0 ≤ K0 + ‖v r‖)]) (by positivity))
              · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
                rw [Function.update_of_ne (Ne.symm hir)]
                have hr_in : r ∈ Finset.univ.erase i₀ := Finset.mem_erase.2 ⟨hir, Finset.mem_univ r⟩
                rw [← Finset.mul_prod_erase _ _ hr_in, Function.update_self]
                have hwr : ‖w r‖ ≤ (2 * K0) * nh := (hother_w r (by simp [hr, Ne.symm hir])).trans (by nlinarith)
                have hrest : ∏ i ∈ (Finset.univ.erase i₀).erase r, ‖Function.update v r (w r) i‖ ≤ (2 * K0) ^ (m - 2) := by
                  calc ∏ i ∈ (Finset.univ.erase i₀).erase r, ‖Function.update v r (w r) i‖
                      ≤ ∏ _i ∈ (Finset.univ.erase i₀).erase r, (2 * K0) :=
                        Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => by
                          have hne_r : i ≠ r := (Finset.mem_erase.1 hi).1
                          have hne_i0 : i ≠ i₀ := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
                          rw [Function.update_of_ne hne_r]
                          exact (hother_v i (by simp [hr, hne_i0.symm])).trans (by linarith)
                    _ = (2 * K0) ^ ((Finset.univ.erase i₀).erase r).card := by simp
                    _ = (2 * K0) ^ (m - 2) := by
                        rw [Finset.card_erase_of_mem hr_in, Finset.card_erase_of_mem (Finset.mem_univ i₀),
                          Finset.card_univ, Fintype.card_fin]; rfl
                have hpow : (2 * K0) * (2 * K0) ^ (m - 2) ≤ (2 * K0) ^ m := by
                  rw [← pow_succ']; exact pow_le_pow_right₀ h2K0_ge1 (by omega)
                rw [hG_def, hr]; dsimp only [Option.elim]
                calc ‖v i₀‖ * (‖w r‖ * ∏ i ∈ (Finset.univ.erase i₀).erase r, ‖Function.update v r (w r) i‖)
                    ≤ (K0 + ‖v i₀‖) * (((2 * K0) * nh) * (2 * K0) ^ (m - 2)) := by
                      refine mul_le_mul (by linarith) (mul_le_mul hwr hrest (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity))
                        (by positivity) (by positivity)
                  _ = ((2 * K0) * (2 * K0) ^ (m - 2)) * (nh * (K0 + ‖v i₀‖)) := by ring
                  _ ≤ (2 * K0) ^ m * (nh * (K0 + ‖v i₀‖) + ‖w i₀‖) := by
                      refine mul_le_mul hpow (by linarith [norm_nonneg (w i₀)]) (by positivity) (by positivity)
          calc ‖(Tb - Ta) (Function.update v r (w r))‖
              ≤ ‖Tb - Ta‖ * ∏ i : Fin m, ‖Function.update v r (w r) i‖ := ContinuousMultilinearMap.le_opNorm _ _
            _ ≤ (C * B * nh) * ((2 * K0) ^ m * G) := mul_le_mul hTsub hupd_le (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
            _ = C * B * nh * (2 * K0) ^ m * G := by ring
      _ = m * C * B * nh * (2 * K0) ^ m * G := by simp [mul_assoc]
  have hP4 : ‖∑ r : Fin m, ∑ s ∈ Finset.univ.filter (fun s : Fin m => s.val < r.val),
      Tb (Function.update (Function.update (cmmMix v w s.val) r (w r)) s (w s))‖ ≤
      m * m * C * nh * (2 * K0) ^ m * G := by
    calc ‖∑ r : Fin m, ∑ s ∈ Finset.univ.filter (fun s : Fin m => s.val < r.val),
            Tb (Function.update (Function.update (cmmMix v w s.val) r (w r)) s (w s))‖
        ≤ ∑ r : Fin m, ∑ s ∈ Finset.univ.filter (fun s : Fin m => s.val < r.val),
            ‖Tb (Function.update (Function.update (cmmMix v w s.val) r (w r)) s (w s))‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ _r : Fin m, ∑ _s ∈ Finset.univ.filter (fun s : Fin m => s.val < _r.val),
            (C * nh * (2 * K0) ^ m * G) := by
          refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s hs => ?_
          have hsr_lt : s.val < r.val := (Finset.mem_filter.1 hs).2
          have hsr : s ≠ r := fun h => by rw [h] at hsr_lt; exact lt_irrefl _ hsr_lt
          let u : Fin m → Args P E q n := Function.update (Function.update (cmmMix v w s.val) r (w r)) s (w s)
          have hu_mix : ∀ i, r₀ ≠ some i → ‖cmmMix v w s.val i‖ ≤ 2 * K0 := fun i hi => by
            simp only [cmmMix]; split_ifs
            · calc ‖v i + w i‖ ≤ ‖v i‖ + ‖w i‖ := norm_add_le _ _
                _ ≤ K0 + K0 * nh := add_le_add (hother_v i hi) (hother_w i hi)
                _ ≤ 2 * K0 := by nlinarith
            · exact (hother_v i hi).trans (by linarith)
          have hu_prod : ∏ i : Fin m, ‖u i‖ ≤ nh * (2 * K0) ^ m * G := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
            have hr_in : r ∈ Finset.univ.erase s := Finset.mem_erase.2 ⟨hsr.symm, Finset.mem_univ r⟩
            rw [← Finset.mul_prod_erase _ _ hr_in]
            have hus : u s = w s := by simp [u]
            have hur : u r = w r := by simp [u, Function.update_of_ne hsr.symm]
            rw [hus, hur]
            cases hr : r₀ with
            | none =>
              have hws : ‖w s‖ ≤ (2 * K0) * nh := (hother_w s (by simp [hr])).trans (by nlinarith)
              have hwr : ‖w r‖ ≤ (2 * K0) * nh := (hother_w r (by simp [hr])).trans (by nlinarith)
              have hrest : ∏ i ∈ (Finset.univ.erase s).erase r, ‖u i‖ ≤ (2 * K0) ^ (m - 2) := by
                calc ∏ i ∈ (Finset.univ.erase s).erase r, ‖u i‖
                    ≤ ∏ _i ∈ (Finset.univ.erase s).erase r, (2 * K0) :=
                      Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => by
                        have hne_r := (Finset.mem_erase.1 hi).1
                        have hne_s := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
                        simp only [u, Function.update_of_ne hne_s, Function.update_of_ne hne_r]
                        exact hu_mix i (by simp [hr])
                  _ = (2 * K0) ^ (m - 2) := by
                      rw [Finset.prod_const, Finset.card_erase_of_mem hr_in, Finset.card_erase_of_mem (Finset.mem_univ s),
                        Finset.card_univ, Fintype.card_fin]; rfl
              have hpow : (2 * K0) * (2 * K0) * (2 * K0) ^ (m - 2) = (2 * K0) ^ m := by
                rw [mul_assoc, ← pow_succ', ← pow_succ']; congr 1; omega
              rw [hG_def, hr]; dsimp only [Option.elim]
              calc ‖w s‖ * (‖w r‖ * ∏ i ∈ (Finset.univ.erase s).erase r, ‖u i‖)
                  ≤ ((2 * K0) * nh) * (((2 * K0) * nh) * (2 * K0) ^ (m - 2)) :=
                    mul_le_mul hws (mul_le_mul hwr hrest (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity))
                      (by positivity) (by positivity)
                _ = nh * ((2 * K0) * (2 * K0) * (2 * K0) ^ (m - 2)) * nh := by ring
                _ = nh * (2 * K0) ^ m * nh := by rw [hpow]
            | some i₀ =>
              by_cases hi0s : i₀ = s
              · subst hi0s
                have hwr : ‖w r‖ ≤ (2 * K0) * nh := (hother_w r (by simp [hr, hsr])).trans (by nlinarith)
                have hrest : ∏ i ∈ (Finset.univ.erase i₀).erase r, ‖u i‖ ≤ (2 * K0) ^ (m - 2) := by
                  calc ∏ i ∈ (Finset.univ.erase i₀).erase r, ‖u i‖
                      ≤ ∏ _i ∈ (Finset.univ.erase i₀).erase r, (2 * K0) :=
                        Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => by
                          have hne_r := (Finset.mem_erase.1 hi).1
                          have hne_s := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
                          simp only [u, Function.update_of_ne hne_s, Function.update_of_ne hne_r]
                          exact hu_mix i (by simp [hr, hne_s.symm])
                    _ = (2 * K0) ^ (m - 2) := by
                        rw [Finset.prod_const, Finset.card_erase_of_mem hr_in, Finset.card_erase_of_mem (Finset.mem_univ i₀),
                          Finset.card_univ, Fintype.card_fin]; rfl
                have hpow : (2 * K0) * (2 * K0) ^ (m - 2) ≤ (2 * K0) ^ m := by
                  rw [← pow_succ']; exact pow_le_pow_right₀ h2K0_ge1 (by omega)
                rw [hG_def, hr]; dsimp only [Option.elim]
                calc ‖w i₀‖ * (‖w r‖ * ∏ i ∈ (Finset.univ.erase i₀).erase r, ‖u i‖)
                    ≤ ‖w i₀‖ * (((2 * K0) * nh) * (2 * K0) ^ (m - 2)) :=
                      mul_le_mul_of_nonneg_left (mul_le_mul hwr hrest (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)) (norm_nonneg _)
                  _ = nh * ((2 * K0) * (2 * K0) ^ (m - 2)) * ‖w i₀‖ := by ring
                  _ ≤ nh * (2 * K0) ^ m * (nh * (K0 + ‖v i₀‖) + ‖w i₀‖) := by
                      refine mul_le_mul (mul_le_mul_of_nonneg_left hpow hnh0) (by linarith [mul_nonneg hnh0 (by positivity : 0 ≤ K0 + ‖v i₀‖)]) (norm_nonneg _) (by positivity)
              · by_cases hi0r : i₀ = r
                · subst hi0r
                  have hws : ‖w s‖ ≤ (2 * K0) * nh := (hother_w s (by simp [hr, hi0s])).trans (by nlinarith)
                  have hrest : ∏ i ∈ (Finset.univ.erase s).erase i₀, ‖u i‖ ≤ (2 * K0) ^ (m - 2) := by
                    calc ∏ i ∈ (Finset.univ.erase s).erase i₀, ‖u i‖
                        ≤ ∏ _i ∈ (Finset.univ.erase s).erase i₀, (2 * K0) :=
                          Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => by
                            have hne_r := (Finset.mem_erase.1 hi).1
                            have hne_s := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
                            simp only [u, Function.update_of_ne hne_s, Function.update_of_ne hne_r]
                            exact hu_mix i (by simp [hr, hne_r.symm])
                      _ = (2 * K0) ^ (m - 2) := by
                          rw [Finset.prod_const, Finset.card_erase_of_mem hr_in, Finset.card_erase_of_mem (Finset.mem_univ s),
                            Finset.card_univ, Fintype.card_fin]; rfl
                  have hpow : (2 * K0) * (2 * K0) ^ (m - 2) ≤ (2 * K0) ^ m := by
                    rw [← pow_succ']; exact pow_le_pow_right₀ h2K0_ge1 (by omega)
                  rw [hG_def, hr]; dsimp only [Option.elim]
                  calc ‖w s‖ * (‖w i₀‖ * ∏ i ∈ (Finset.univ.erase s).erase i₀, ‖u i‖)
                      ≤ ((2 * K0) * nh) * (‖w i₀‖ * (2 * K0) ^ (m - 2)) :=
                        mul_le_mul hws (mul_le_mul_of_nonneg_left hrest (norm_nonneg _)) (by positivity) (by positivity)
                    _ = nh * ((2 * K0) * (2 * K0) ^ (m - 2)) * ‖w i₀‖ := by ring
                    _ ≤ nh * (2 * K0) ^ m * (nh * (K0 + ‖v i₀‖) + ‖w i₀‖) := by
                        refine mul_le_mul (mul_le_mul_of_nonneg_left hpow hnh0) (by linarith [mul_nonneg hnh0 (by positivity : 0 ≤ K0 + ‖v i₀‖)]) (norm_nonneg _) (by positivity)
                · have hi0_in : i₀ ∈ (Finset.univ.erase s).erase r :=
                    Finset.mem_erase.2 ⟨hi0r, Finset.mem_erase.2 ⟨hi0s, Finset.mem_univ i₀⟩⟩
                  rw [← Finset.mul_prod_erase _ _ hi0_in]
                  have hws : ‖w s‖ ≤ (2 * K0) * nh := (hother_w s (by simp [hr, hi0s])).trans (by nlinarith)
                  have hwr : ‖w r‖ ≤ (2 * K0) * nh := (hother_w r (by simp [hr, hi0r])).trans (by nlinarith)
                  have hui0_eq : u i₀ = cmmMix v w s.val i₀ := by
                    dsimp only [u]; rw [Function.update_of_ne hi0s, Function.update_of_ne hi0r]
                  have hui0 : ‖u i₀‖ ≤ ‖v i₀‖ + ‖w i₀‖ := by
                    rw [hui0_eq]; dsimp only [cmmMix]
                    split_ifs
                    · exact norm_add_le _ _
                    · linarith [norm_nonneg (w i₀)]
                  have hrest : ∏ i ∈ ((Finset.univ.erase s).erase r).erase i₀, ‖u i‖ ≤ (2 * K0) ^ (m - 3) := by
                    calc ∏ i ∈ ((Finset.univ.erase s).erase r).erase i₀, ‖u i‖
                        ≤ ∏ _i ∈ ((Finset.univ.erase s).erase r).erase i₀, (2 * K0) :=
                          Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => by
                            have hne_i0 := (Finset.mem_erase.1 hi).1
                            have hne_r := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
                            have hne_s := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).2).1
                            simp only [u, Function.update_of_ne hne_s, Function.update_of_ne hne_r]
                            exact hu_mix i (by simp [hr, hne_i0.symm])
                      _ = (2 * K0) ^ (m - 3) := by
                          rw [Finset.prod_const, Finset.card_erase_of_mem hi0_in,
                            Finset.card_erase_of_mem hr_in, Finset.card_erase_of_mem (Finset.mem_univ s),
                            Finset.card_univ, Fintype.card_fin]; rfl
                  have hpow : (2 * K0) * (2 * K0) * (2 * K0) ^ (m - 3) ≤ (2 * K0) ^ m := by
                    rw [mul_assoc, ← pow_succ', ← pow_succ']; exact pow_le_pow_right₀ h2K0_ge1 (by omega)
                  have hnh_G : nh * (‖v i₀‖ + ‖w i₀‖) ≤ G := by
                    rw [hG_def, hr]; dsimp only [Option.elim]
                    have h1 : nh * ‖w i₀‖ ≤ ‖w i₀‖ := mul_le_of_le_one_left (norm_nonneg _) hnh1
                    nlinarith [hnh0, hK0_pos]
                  calc ‖w s‖ * (‖w r‖ * (‖u i₀‖ * ∏ i ∈ ((Finset.univ.erase s).erase r).erase i₀, ‖u i‖))
                      ≤ ((2 * K0) * nh) * (((2 * K0) * nh) * ((‖v i₀‖ + ‖w i₀‖) * (2 * K0) ^ (m - 3))) := by
                        refine mul_le_mul hws (mul_le_mul hwr (mul_le_mul hui0 hrest (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity))
                          (by positivity) (by positivity)) (by positivity) (by positivity)
                    _ = nh * ((2 * K0) * (2 * K0) * (2 * K0) ^ (m - 3)) * (nh * (‖v i₀‖ + ‖w i₀‖)) := by ring
                    _ ≤ nh * (2 * K0) ^ m * G :=
                        mul_le_mul (mul_le_mul_of_nonneg_left hpow hnh0) hnh_G (by positivity) (by positivity)
          calc ‖Tb u‖ ≤ ‖Tb‖ * ∏ i : Fin m, ‖u i‖ := ContinuousMultilinearMap.le_opNorm _ _
            _ ≤ C * (nh * (2 * K0) ^ m * G) := mul_le_mul hTb hu_prod (Finset.prod_nonneg fun _ _ => norm_nonneg _) hC
            _ = C * nh * (2 * K0) ^ m * G := by ring
      _ ≤ ∑ _r : Fin m, (m * (C * nh * (2 * K0) ^ m * G)) := by
          refine Finset.sum_le_sum fun r _ => ?_
          simp only [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      _ = m * m * C * nh * (2 * K0) ^ m * G := by simp [mul_assoc]
  have htri4 : ∀ a b c d : Out n, ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := fun a b c d => by
    calc ‖a + b + c + d‖ ≤ ‖a + b + c‖ + ‖d‖ := norm_add_le _ _
      _ ≤ ‖a + b‖ + ‖c‖ + ‖d‖ := by linarith [norm_add_le (a + b) c]
      _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by linarith [norm_add_le a b]
  calc ‖(Tb - Ta - Ta1.curryLeft Δg) v + Ta1 (Fin.cons (Δg - h₀) v) +
          (∑ r : Fin m, (Tb - Ta) (Function.update v r (w r))) +
          (∑ r : Fin m, ∑ s ∈ Finset.univ.filter (fun s : Fin m => s.val < r.val),
            Tb (Function.update (Function.update (cmmMix v w s.val) r (w r)) s (w s)))‖
      ≤ ‖(Tb - Ta - Ta1.curryLeft Δg) v‖ + ‖Ta1 (Fin.cons (Δg - h₀) v)‖ +
          ‖∑ r : Fin m, (Tb - Ta) (Function.update v r (w r))‖ +
          ‖∑ r : Fin m, ∑ s ∈ Finset.univ.filter (fun s : Fin m => s.val < r.val),
            Tb (Function.update (Function.update (cmmMix v w s.val) r (w r)) s (w s))‖ :=
        htri4 _ _ _ _
    _ ≤ εA * B * (2 * K0) ^ m * G + C * B * nh * (2 * K0) ^ m * G +
          m * C * B * nh * (2 * K0) ^ m * G + m * m * C * nh * (2 * K0) ^ m * G := by linarith
    _ = ((εA * B + (C * B + m * C * B + m * m * C) * nh) * (2 * K0) ^ m) * G := by ring

set_option maxHeartbeats 1600000 in
/-- `L²(disk 1)` little-`o` Taylor remainder for `jetF (x + h) w - jetF x w - jetD x h w`. -/
theorem eLpNorm_jetF_taylor_le {x : X} (hx : x ∈ ball (0 : X) ctx.rad)
    {w : List (Fin 2)} (hw : w.length ≤ k - 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h : X, ‖h‖ < δ → x + h ∈ ball (0 : X) ctx.rad →
      eLpNorm (fun z => ctx.jetF (x + h) w z - ctx.jetF x w z - ctx.jetD x h w z) 2 μ1 ≤
        ENNReal.ofReal (ε * ‖h‖) := by
  have hCpos : 0 < ctx.C := ctx.hC
  have hBpos : 0 < ctx.B := ctx.hB
  have hKpos : 0 < ctx.K0 := ctx.K0_pos
  have hVpos : 0 < ctx.Vfac := ctx.Vfac_pos
  let L : ℝ := ((fdbTerms w).length : ℝ) + 1
  let K_tot : ℝ := L * ((2 * ctx.K0) ^ w.length * (3 * ctx.K0 * ctx.Vfac))
  have hK_tot_pos : 0 < K_tot := by positivity
  let εA : ℝ := ε / (2 * ctx.B * K_tot)
  have hεA_pos : 0 < εA := div_pos hε (by positivity)
  obtain ⟨δA, hδA_pos, hδA⟩ := ctx.iteratedFDeriv_A_taylor_unif hx hεA_pos
  let C_q : ℝ := ctx.C * ctx.B + w.length * ctx.C * ctx.B + w.length * w.length * ctx.C + 1
  have hCq_pos : 0 < C_q := by positivity
  let δ : ℝ := min (min δA 1) (ε / (2 * C_q * K_tot))
  have hδ_pos : 0 < δ := lt_min (lt_min hδA_pos one_pos) (div_pos hε (by positivity))
  refine ⟨δ, hδ_pos, fun h hh hxh => ?_⟩
  have hh_δA : ‖h‖ < δA := lt_of_lt_of_le hh ((min_le_left _ _).trans (min_le_left _ _))
  have hh_1 : ‖h‖ ≤ 1 := (lt_of_lt_of_le hh ((min_le_left _ _).trans (min_le_right _ _))).le
  have hh_q : C_q * ‖h‖ * K_tot ≤ ε / 2 := by
    have h1 : ‖h‖ < ε / (2 * C_q * K_tot) := lt_of_lt_of_le hh (min_le_right _ _)
    have h2 : ‖h‖ * (2 * C_q * K_tot) < ε := (lt_div_iff₀ (by positivity)).1 h1
    have h3 : (C_q * ‖h‖ * K_tot) * 2 = ‖h‖ * (2 * C_q * K_tot) := by ring
    exact ((lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2 (h3.symm ▸ h2)).le
  have hεA_bd : εA * ctx.B * K_tot = ε / 2 := by
    dsimp only [εA]; field_simp [ctx.hB.ne', hK_tot_pos.ne']; ring
  have hws_bd : ∀ ws ∈ fdbTerms w,
      eLpNorm (fun z => evalTerm ctx.A (ctx.gArg (x + h)) (ctx.dgArg (x + h)) ws z -
        evalTerm ctx.A (ctx.gArg x) (ctx.dgArg x) ws z -
        evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h) (ctx.dhArg h) ws z) 2 μ1 ≤
      ENNReal.ofReal ((εA * ctx.B + C_q * ‖h‖) * (2 * ctx.K0) ^ w.length * (3 * ctx.K0 * ctx.Vfac) * ‖h‖) := by
    intro ws hws
    have hlen := fdbTerms_length_le hws
    have hne := fdbTerms_nonempty w ws hws
    have hdg_eq : ∀ᵐ z ∂μ1, ∀ r : Fin ws.length,
        ctx.dgArg (x + h) (ws.get r) z = ctx.dgArg x (ws.get r) z + ctx.dhArg h (ws.get r) z := by
      rw [ae_all_iff]; intro r
      filter_upwards [ctx.dgArg_sub_ae x h (hne (ws.get r) (List.get_mem ws r))
        ((fdbTerms_get_length_le hws r).trans hw)] with z hz
      rw [← hz]; abel
    by_cases hbig : ∃ r₀ : Fin ws.length, k - 2 ≤ (ws.get r₀).length
    · rcases hbig with ⟨r₀, hr₀⟩
      let G : PlaneCoord → ℝ := fun z => ‖h‖ * (ctx.K0 + ‖ctx.dgArg x (ws.get r₀) z‖) + ‖ctx.dhArg h (ws.get r₀) z‖
      have hG_bd : eLpNorm G 2 μ1 ≤ ENNReal.ofReal (3 * ctx.K0 * ctx.Vfac * ‖h‖) := by
        have hm1 : AEStronglyMeasurable (fun z => ‖h‖ * (ctx.K0 + ‖ctx.dgArg x (ws.get r₀) z‖)) μ1 :=
          (aestronglyMeasurable_const.add (ctx.dgArg_aesm x ((fdbTerms_get_length_le hws r₀).trans hw)).norm).const_mul _
        have hm2 : AEStronglyMeasurable (fun z => ‖ctx.dhArg h (ws.get r₀) z‖) μ1 :=
          (ctx.dhArg_aesm h ((fdbTerms_get_length_le hws r₀).trans hw)).norm
        have hvol_le : (volume (disk 1)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal ctx.Vfac := by
          rw [Vfac, Real.sqrt_eq_rpow]
          have h1 : (volume (disk 1)) ^ (1 / 2 : ℝ) = ENNReal.ofReal ((volume (disk 1)).toReal ^ (1 / 2 : ℝ)) := by
            rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
              ENNReal.ofReal_toReal ctx.volume_disk1_lt_top.ne]
          rw [h1]; exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
        have h1 : eLpNorm (fun z => ‖h‖ * (ctx.K0 + ‖ctx.dgArg x (ws.get r₀) z‖)) 2 μ1 ≤
            ENNReal.ofReal (2 * ctx.K0 * ctx.Vfac * ‖h‖) := by
          have hcm : eLpNorm (fun z => ‖h‖ * (ctx.K0 + ‖ctx.dgArg x (ws.get r₀) z‖)) 2 μ1 =
              ENNReal.ofReal ‖h‖ * eLpNorm (fun z => ctx.K0 + ‖ctx.dgArg x (ws.get r₀) z‖) 2 μ1 := by
            simpa [Real.enorm_eq_ofReal (norm_nonneg h)] using
              eLpNorm_const_smul ‖h‖ (fun z => ctx.K0 + ‖ctx.dgArg x (ws.get r₀) z‖) 2 μ1
          rw [hcm]
          have hadd := eLpNorm_add_le (p := (2 : ℝ≥0∞)) (f := fun _ : PlaneCoord => ctx.K0)
            (g := fun z => ‖ctx.dgArg x (ws.get r₀) z‖) aestronglyMeasurable_const
            (ctx.dgArg_aesm x ((fdbTerms_get_length_le hws r₀).trans hw)).norm (by norm_num)
          have hc_bd : eLpNorm (fun _ : PlaneCoord => ctx.K0) 2 μ1 ≤ ENNReal.ofReal (ctx.K0 * ctx.Vfac) := by
            refine (eLpNorm_le_of_ae_bound (C := ctx.K0) (Filter.Eventually.of_forall fun _ => by
              simp [Real.norm_of_nonneg ctx.K0_pos.le])).trans ?_
            simp only [ENNReal.toReal_ofNat, ← one_div, μ1, Measure.restrict_apply_univ]
            rw [mul_comm, ENNReal.ofReal_mul ctx.K0_pos.le]
            exact mul_le_mul_left' hvol_le _
          have hdg_bd : eLpNorm (fun z => ‖ctx.dgArg x (ws.get r₀) z‖) 2 μ1 ≤ ENNReal.ofReal (ctx.K0 * ctx.Vfac) := by
            rw [eLpNorm_norm]
            have h2 : 2 ≤ (ws.get r₀).length := by have := ctx.hk; omega
            refine (ctx.dgArg_eLpNorm_le hx h2 ((fdbTerms_get_length_le hws r₀).trans hw)).trans ?_
            exact ENNReal.ofReal_le_ofReal (ctx.three_le_K0.trans (le_mul_of_one_le_right ctx.K0_pos.le (le_max_left _ _)))
          calc ENNReal.ofReal ‖h‖ * eLpNorm (fun z => ctx.K0 + ‖ctx.dgArg x (ws.get r₀) z‖) 2 μ1
              ≤ ENNReal.ofReal ‖h‖ * (ENNReal.ofReal (ctx.K0 * ctx.Vfac) + ENNReal.ofReal (ctx.K0 * ctx.Vfac)) := by
                gcongr; exact hadd.trans (add_le_add hc_bd hdg_bd)
            _ = ENNReal.ofReal (2 * ctx.K0 * ctx.Vfac * ‖h‖) := by
                rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                  ← ENNReal.ofReal_mul (norm_nonneg _)]
                congr 1; ring
        have h2 : eLpNorm (fun z => ‖ctx.dhArg h (ws.get r₀) z‖) 2 μ1 ≤ ENNReal.ofReal (ctx.K0 * ctx.Vfac * ‖h‖) := by
          rw [eLpNorm_norm]
          refine (ctx.dhArg_eLpNorm_le h ((fdbTerms_get_length_le hws r₀).trans hw)).trans ?_
          exact ENNReal.ofReal_le_ofReal (by
            have h3 := mul_le_mul_of_nonneg_right ctx.three_le_K0 (norm_nonneg h)
            have hV : 1 ≤ ctx.Vfac := le_max_left _ _
            nlinarith [ctx.K0_pos.le, norm_nonneg h])
        calc eLpNorm G 2 μ1
            ≤ eLpNorm (fun z => ‖h‖ * (ctx.K0 + ‖ctx.dgArg x (ws.get r₀) z‖)) 2 μ1 +
              eLpNorm (fun z => ‖ctx.dhArg h (ws.get r₀) z‖) 2 μ1 := eLpNorm_add_le hm1 hm2 (by norm_num)
          _ ≤ ENNReal.ofReal (2 * ctx.K0 * ctx.Vfac * ‖h‖) + ENNReal.ofReal (ctx.K0 * ctx.Vfac * ‖h‖) := add_le_add h1 h2
          _ = ENNReal.ofReal (3 * ctx.K0 * ctx.Vfac * ‖h‖) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
      have hpt : ∀ᵐ z ∂μ1,
          ‖evalTerm ctx.A (ctx.gArg (x + h)) (ctx.dgArg (x + h)) ws z -
            evalTerm ctx.A (ctx.gArg x) (ctx.dgArg x) ws z -
            evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h) (ctx.dhArg h) ws z‖ ≤
          ((εA * ctx.B + C_q * ‖h‖) * (2 * ctx.K0) ^ w.length) * G z := by
        filter_upwards [ae_restrict_mem (ctx.disk_isOpen 1).measurableSet, hdg_eq] with z hz hdg_z
        have hzcl : z ∈ closedBall (0 : PlaneCoord) 1 := ball_subset_closedBall hz
        have heq_v : (fun r : Fin ws.length => ctx.dgArg (x + h) (ws.get r) z) =
            (fun r => ctx.dgArg x (ws.get r) z) + (fun r => ctx.dhArg h (ws.get r) z) := by
          funext r; exact hdg_z r
        simp only [evalTerm, evalTermD, heq_v]
        have hpw := evalTermF_taylor_pointwise
          (iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z))
          (iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg (x + h) z))
          (iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z))
          (ctx.gArg (x + h) z - ctx.gArg x z) (ctx.h0Arg x h z)
          (fun r => ctx.dgArg x (ws.get r) z) (fun r => ctx.dhArg h (ws.get r) z)
          ctx.hC.le ctx.hB.le ctx.one_le_K0 hεA_pos.le (norm_nonneg h) hh_1
          (ctx.hA_bd _ (ctx.gArg_mem_hood hxh hzcl) ws.length (by omega))
          (ctx.hA_bd _ (ctx.gArg_mem_hood hx hzcl) (ws.length + 1) (by omega))
          ((ctx.norm_iteratedFDeriv_A_sub_le (ctx.gArg_mem_hood hx hzcl) (ctx.gArg_mem_hood hxh hzcl) (by omega)).trans
            (mul_le_mul_of_nonneg_left (ctx.norm_gArg_sub_le hx hxh hzcl) ctx.hC.le |>.trans (le_of_eq (by ring))))
          ((hδA h hh_δA hxh ws.length (by omega) z hzcl).trans
            (mul_le_mul_of_nonneg_left (ctx.norm_gArg_sub_le hx hxh hzcl) hεA_pos.le |>.trans (le_of_eq (by ring))))
          (ctx.norm_gArg_taylor_le hx hxh hzcl)
          (some r₀)
          (fun i hi => by
            have hne_i : i ≠ r₀ := fun h => hi (by simp [h])
            have hsum := fdbTerms_two_get_sum_le hws hne_i
            exact (ctx.norm_dgArg_le_Linf hx (by have := ctx.hk; omega) hz).trans ctx.one_add_threeB_le_K0)
          (fun i hi => by
            have hne_i : i ≠ r₀ := fun h => hi (by simp [h])
            have hsum := fdbTerms_two_get_sum_le hws hne_i
            exact (ctx.norm_dhArg_le_Linf h (by have := ctx.hk; omega) hz).trans
              (mul_le_mul_of_nonneg_right ctx.threeB_le_K0 (norm_nonneg _)))
        refine hpw.trans ?_
        have hGnn : 0 ≤ G z := by positivity
        refine mul_le_mul_of_nonneg_right ?_ hGnn
        have hpow : (2 * ctx.K0) ^ ws.length ≤ (2 * ctx.K0) ^ w.length :=
          pow_le_pow_right₀ (by linarith [ctx.one_le_K0]) hlen
        have hc_le : ctx.C * ctx.B + ws.length * ctx.C * ctx.B + ws.length * ws.length * ctx.C ≤ C_q := by
          have hwl : (ws.length : ℝ) ≤ w.length := by exact_mod_cast hlen
          have hws_nn : (0 : ℝ) ≤ ws.length := Nat.cast_nonneg _
          have hsq : (ws.length : ℝ) * ws.length ≤ (w.length : ℝ) * w.length := by nlinarith
          dsimp only [C_q]
          nlinarith [ctx.hC.le, ctx.hB.le, mul_nonneg ctx.hC.le ctx.hB.le]
        exact mul_le_mul (by nlinarith [norm_nonneg h]) hpow (by positivity) (by positivity)
      calc eLpNorm _ 2 μ1
          ≤ eLpNorm (fun z => ((εA * ctx.B + C_q * ‖h‖) * (2 * ctx.K0) ^ w.length) * G z) 2 μ1 :=
            eLpNorm_mono_ae_real hpt
        _ = ENNReal.ofReal ((εA * ctx.B + C_q * ‖h‖) * (2 * ctx.K0) ^ w.length) * eLpNorm G 2 μ1 := by
            simpa [Real.enorm_eq_ofReal (by positivity : 0 ≤ (εA * ctx.B + C_q * ‖h‖) * (2 * ctx.K0) ^ w.length)] using
              eLpNorm_const_smul ((εA * ctx.B + C_q * ‖h‖) * (2 * ctx.K0) ^ w.length) G 2 μ1
        _ ≤ ENNReal.ofReal ((εA * ctx.B + C_q * ‖h‖) * (2 * ctx.K0) ^ w.length) *
              ENNReal.ofReal (3 * ctx.K0 * ctx.Vfac * ‖h‖) := by gcongr
        _ = ENNReal.ofReal ((εA * ctx.B + C_q * ‖h‖) * (2 * ctx.K0) ^ w.length * (3 * ctx.K0 * ctx.Vfac) * ‖h‖) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    · push_neg at hbig
      have hpt : ∀ᵐ z ∂μ1,
          ‖evalTerm ctx.A (ctx.gArg (x + h)) (ctx.dgArg (x + h)) ws z -
            evalTerm ctx.A (ctx.gArg x) (ctx.dgArg x) ws z -
            evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h) (ctx.dhArg h) ws z‖ ≤
          (εA * ctx.B + C_q * ‖h‖) * (2 * ctx.K0) ^ w.length * ‖h‖ := by
        filter_upwards [ae_restrict_mem (ctx.disk_isOpen 1).measurableSet, hdg_eq] with z hz hdg_z
        have hzcl : z ∈ closedBall (0 : PlaneCoord) 1 := ball_subset_closedBall hz
        have heq_v : (fun r : Fin ws.length => ctx.dgArg (x + h) (ws.get r) z) =
            (fun r => ctx.dgArg x (ws.get r) z) + (fun r => ctx.dhArg h (ws.get r) z) := by
          funext r; exact hdg_z r
        simp only [evalTerm, evalTermD, heq_v]
        have hpw := evalTermF_taylor_pointwise
          (iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg x z))
          (iteratedFDeriv ℝ ws.length ctx.A (ctx.gArg (x + h) z))
          (iteratedFDeriv ℝ (ws.length + 1) ctx.A (ctx.gArg x z))
          (ctx.gArg (x + h) z - ctx.gArg x z) (ctx.h0Arg x h z)
          (fun r => ctx.dgArg x (ws.get r) z) (fun r => ctx.dhArg h (ws.get r) z)
          ctx.hC.le ctx.hB.le ctx.one_le_K0 hεA_pos.le (norm_nonneg h) hh_1
          (ctx.hA_bd _ (ctx.gArg_mem_hood hxh hzcl) ws.length (by omega))
          (ctx.hA_bd _ (ctx.gArg_mem_hood hx hzcl) (ws.length + 1) (by omega))
          ((ctx.norm_iteratedFDeriv_A_sub_le (ctx.gArg_mem_hood hx hzcl) (ctx.gArg_mem_hood hxh hzcl) (by omega)).trans
            (mul_le_mul_of_nonneg_left (ctx.norm_gArg_sub_le hx hxh hzcl) ctx.hC.le |>.trans (le_of_eq (by ring))))
          ((hδA h hh_δA hxh ws.length (by omega) z hzcl).trans
            (mul_le_mul_of_nonneg_left (ctx.norm_gArg_sub_le hx hxh hzcl) hεA_pos.le |>.trans (le_of_eq (by ring))))
          (ctx.norm_gArg_taylor_le hx hxh hzcl)
          none
          (fun i _ => (ctx.norm_dgArg_le_Linf hx (by have := hbig i; omega) hz).trans ctx.one_add_threeB_le_K0)
          (fun i _ => (ctx.norm_dhArg_le_Linf h (by have := hbig i; omega) hz).trans
            (mul_le_mul_of_nonneg_right ctx.threeB_le_K0 (norm_nonneg _)))
        refine hpw.trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
        have hpow : (2 * ctx.K0) ^ ws.length ≤ (2 * ctx.K0) ^ w.length :=
          pow_le_pow_right₀ (by linarith [ctx.one_le_K0]) hlen
        have hc_le : ctx.C * ctx.B + ws.length * ctx.C * ctx.B + ws.length * ws.length * ctx.C ≤ C_q := by
          have hwl : (ws.length : ℝ) ≤ w.length := by exact_mod_cast hlen
          have hws_nn : (0 : ℝ) ≤ ws.length := Nat.cast_nonneg _
          have hsq : (ws.length : ℝ) * ws.length ≤ (w.length : ℝ) * w.length := by nlinarith
          dsimp only [C_q]; nlinarith [ctx.hC.le, ctx.hB.le, mul_nonneg ctx.hC.le ctx.hB.le]
        exact mul_le_mul (by nlinarith [norm_nonneg h]) hpow (by positivity) (by positivity)
      have hvol_le : (volume (disk 1)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal ctx.Vfac := by
        rw [Vfac, Real.sqrt_eq_rpow]
        have h1 : (volume (disk 1)) ^ (1 / 2 : ℝ) = ENNReal.ofReal ((volume (disk 1)).toReal ^ (1 / 2 : ℝ)) := by
          rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
            ENNReal.ofReal_toReal ctx.volume_disk1_lt_top.ne]
        rw [h1]; exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
      calc eLpNorm _ 2 μ1
          ≤ (μ1 Set.univ) ^ (2 : ℝ≥0∞).toReal⁻¹ *
              ENNReal.ofReal ((εA * ctx.B + C_q * ‖h‖) * (2 * ctx.K0) ^ w.length * ‖h‖) :=
            eLpNorm_le_of_ae_bound hpt
        _ = ENNReal.ofReal ((εA * ctx.B + C_q * ‖h‖) * (2 * ctx.K0) ^ w.length * ‖h‖) *
              (volume (disk 1)) ^ (1 / 2 : ℝ) := by
            simp only [ENNReal.toReal_ofNat, ← one_div, μ1, Measure.restrict_apply_univ, mul_comm]
        _ ≤ ENNReal.ofReal ((εA * ctx.B + C_q * ‖h‖) * (2 * ctx.K0) ^ w.length * ‖h‖) * ENNReal.ofReal ctx.Vfac := by gcongr
        _ ≤ ENNReal.ofReal ((εA * ctx.B + C_q * ‖h‖) * (2 * ctx.K0) ^ w.length * (3 * ctx.K0 * ctx.Vfac) * ‖h‖) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h3K0 : 1 ≤ 3 * ctx.K0 := by linarith [ctx.one_le_K0]
            have hnn : 0 ≤ (εA * ctx.B + C_q * ‖h‖) * (2 * ctx.K0) ^ w.length * ‖h‖ * ctx.Vfac := by positivity
            nlinarith
  -- Sum over `ws ∈ fdbTerms w`
  have hsum_bd : ∀ l : List (List (List (Fin 2))), (∀ ws ∈ l, ws ∈ fdbTerms w) →
      eLpNorm (fun z =>
        (l.map (fun ws => evalTerm ctx.A (ctx.gArg (x + h)) (ctx.dgArg (x + h)) ws z)).sum -
        (l.map (fun ws => evalTerm ctx.A (ctx.gArg x) (ctx.dgArg x) ws z)).sum -
        (l.map (fun ws => evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h) (ctx.dhArg h) ws z)).sum) 2 μ1 ≤
      ENNReal.ofReal (l.length * ((εA * ctx.B + C_q * ‖h‖) * (2 * ctx.K0) ^ w.length * (3 * ctx.K0 * ctx.Vfac) * ‖h‖)) := by
    intro l hl
    induction l with
    | nil => simp
    | cons ws t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hws := hl ws (List.mem_cons_self ws t)
      have heq_sub : (fun z => (evalTerm ctx.A (ctx.gArg (x + h)) (ctx.dgArg (x + h)) ws z +
            (t.map (fun ws => evalTerm ctx.A (ctx.gArg (x + h)) (ctx.dgArg (x + h)) ws z)).sum) -
          (evalTerm ctx.A (ctx.gArg x) (ctx.dgArg x) ws z +
            (t.map (fun ws => evalTerm ctx.A (ctx.gArg x) (ctx.dgArg x) ws z)).sum) -
          (evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h) (ctx.dhArg h) ws z +
            (t.map (fun ws => evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h) (ctx.dhArg h) ws z)).sum)) =
          fun z => (evalTerm ctx.A (ctx.gArg (x + h)) (ctx.dgArg (x + h)) ws z -
            evalTerm ctx.A (ctx.gArg x) (ctx.dgArg x) ws z -
            evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h) (ctx.dhArg h) ws z) +
          ((t.map (fun ws => evalTerm ctx.A (ctx.gArg (x + h)) (ctx.dgArg (x + h)) ws z)).sum -
            (t.map (fun ws => evalTerm ctx.A (ctx.gArg x) (ctx.dgArg x) ws z)).sum -
            (t.map (fun ws => evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h) (ctx.dhArg h) ws z)).sum) := by
        funext z; abel
      rw [heq_sub]
      have hm_evalF : ∀ (y : X) (hy : y ∈ ball (0 : X) ctx.rad) (u : List (List (Fin 2))), u ∈ fdbTerms w →
          AEStronglyMeasurable (evalTerm ctx.A (ctx.gArg y) (ctx.dgArg y) u) μ1 :=
        fun y hy u hu => ctx.aesm_iteratedFDeriv_apply hy fun r => ctx.dgArg_aesm y ((fdbTerms_get_length_le hu r).trans hw)
      have hm_evalD : ∀ u ∈ fdbTerms w, AEStronglyMeasurable (evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x)
          (ctx.h0Arg x h) (ctx.dhArg h) u) μ1 := by
        intro u hu
        have h1 : AEStronglyMeasurable (fun z => iteratedFDeriv ℝ (u.length + 1) ctx.A (ctx.gArg x z)
            (Fin.cons (ctx.h0Arg x h z) (fun r => ctx.dgArg x (u.get r) z))) μ1 := by
          have heq : (fun z => iteratedFDeriv ℝ (u.length + 1) ctx.A (ctx.gArg x z)
              (Fin.cons (ctx.h0Arg x h z) (fun r => ctx.dgArg x (u.get r) z))) =
              fun z => iteratedFDeriv ℝ (u.length + 1) ctx.A (ctx.gArg x z)
                (fun j => Fin.cases (ctx.h0Arg x h) (fun r => ctx.dgArg x (u.get r)) j z) := by
            funext z; congr 1; funext j; cases j using Fin.cases <;> rfl
          rw [heq]; refine ctx.aesm_iteratedFDeriv_apply hx fun j => ?_
          cases j using Fin.cases with
          | zero =>
            exact ((ctx.h0Arg_contDiffOn x h).continuousOn.mono ctx.disk1_subset_disk2).aestronglyMeasurable
              (ctx.disk_isOpen 1).measurableSet
          | succ r => exact ctx.dgArg_aesm x ((fdbTerms_get_length_le hu r).trans hw)
        have h2 : AEStronglyMeasurable (fun z => ∑ r : Fin u.length, iteratedFDeriv ℝ u.length ctx.A (ctx.gArg x z)
            (Function.update (fun i => ctx.dgArg x (u.get i) z) r (ctx.dhArg h (u.get r) z))) μ1 := by
          refine Finset.aestronglyMeasurable_sum _ fun r _ => ?_
          have heq : (fun z => iteratedFDeriv ℝ u.length ctx.A (ctx.gArg x z)
              (Function.update (fun i => ctx.dgArg x (u.get i) z) r (ctx.dhArg h (u.get r) z))) =
              fun z => iteratedFDeriv ℝ u.length ctx.A (ctx.gArg x z)
                (fun i => if i = r then ctx.dhArg h (u.get r) z else ctx.dgArg x (u.get i) z) := by
            funext z; congr 1; funext i
            by_cases hi : i = r
            · subst hi; simp
            · simp [hi]
          rw [heq]; refine ctx.aesm_iteratedFDeriv_apply hx fun i => ?_
          by_cases hi : i = r
          · simpa [hi] using ctx.dhArg_aesm h ((fdbTerms_get_length_le hu r).trans hw)
          · simpa [hi] using ctx.dgArg_aesm x ((fdbTerms_get_length_le hu i).trans hw)
        exact h1.add h2
      have hm_ws : AEStronglyMeasurable (fun z => evalTerm ctx.A (ctx.gArg (x + h)) (ctx.dgArg (x + h)) ws z -
          evalTerm ctx.A (ctx.gArg x) (ctx.dgArg x) ws z -
          evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h) (ctx.dhArg h) ws z) μ1 :=
        ((hm_evalF (x + h) hxh ws hws).sub (hm_evalF x hx ws hws)).sub (hm_evalD ws hws)
      have hm_t : AEStronglyMeasurable (fun z =>
          (t.map (fun ws => evalTerm ctx.A (ctx.gArg (x + h)) (ctx.dgArg (x + h)) ws z)).sum -
          (t.map (fun ws => evalTerm ctx.A (ctx.gArg x) (ctx.dgArg x) ws z)).sum -
          (t.map (fun ws => evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h) (ctx.dhArg h) ws z)).sum) μ1 := by
        have hm_list : ∀ l : List (List (List (Fin 2))), (∀ u ∈ l, u ∈ fdbTerms w) →
            AEStronglyMeasurable (fun z =>
              (l.map (fun ws => evalTerm ctx.A (ctx.gArg (x + h)) (ctx.dgArg (x + h)) ws z)).sum -
              (l.map (fun ws => evalTerm ctx.A (ctx.gArg x) (ctx.dgArg x) ws z)).sum -
              (l.map (fun ws => evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h) (ctx.dhArg h) ws z)).sum) μ1 := by
          intro l
          induction l with
          | nil => intro _; simp only [List.map_nil, List.sum_nil, sub_self]; exact aestronglyMeasurable_const
          | cons a b ihb =>
            intro hbl
            simp only [List.map_cons, List.sum_cons]
            have ha := hbl a (List.mem_cons_self a b)
            have hrew : (fun z => (evalTerm ctx.A (ctx.gArg (x + h)) (ctx.dgArg (x + h)) a z +
                  (b.map (fun ws => evalTerm ctx.A (ctx.gArg (x + h)) (ctx.dgArg (x + h)) ws z)).sum) -
                (evalTerm ctx.A (ctx.gArg x) (ctx.dgArg x) a z +
                  (b.map (fun ws => evalTerm ctx.A (ctx.gArg x) (ctx.dgArg x) ws z)).sum) -
                (evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h) (ctx.dhArg h) a z +
                  (b.map (fun ws => evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h) (ctx.dhArg h) ws z)).sum)) =
                fun z => (evalTerm ctx.A (ctx.gArg (x + h)) (ctx.dgArg (x + h)) a z -
                  evalTerm ctx.A (ctx.gArg x) (ctx.dgArg x) a z -
                  evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h) (ctx.dhArg h) a z) +
                ((b.map (fun ws => evalTerm ctx.A (ctx.gArg (x + h)) (ctx.dgArg (x + h)) ws z)).sum -
                  (b.map (fun ws => evalTerm ctx.A (ctx.gArg x) (ctx.dgArg x) ws z)).sum -
                  (b.map (fun ws => evalTermD ctx.A (ctx.gArg x) (ctx.dgArg x) (ctx.h0Arg x h) (ctx.dhArg h) ws z)).sum) := by
              funext z; abel
            rw [hrew]
            exact (((hm_evalF (x + h) hxh a ha).sub (hm_evalF x hx a ha)).sub (hm_evalD a ha)).add
              (ihb fun u hu => hbl u (List.mem_cons_of_mem a hu))
        exact hm_list t fun u hu => hl u (List.mem_cons_of_mem ws hu)
      calc eLpNorm _ 2 μ1
          ≤ eLpNorm _ 2 μ1 + eLpNorm _ 2 μ1 := eLpNorm_add_le hm_ws hm_t (by norm_num)
        _ ≤ ENNReal.ofReal ((εA * ctx.B + C_q * ‖h‖) * (2 * ctx.K0) ^ w.length * (3 * ctx.K0 * ctx.Vfac) * ‖h‖) +
            ENNReal.ofReal (t.length * ((εA * ctx.B + C_q * ‖h‖) * (2 * ctx.K0) ^ w.length * (3 * ctx.K0 * ctx.Vfac) * ‖h‖)) :=
            add_le_add (hws_bd ws hws) (ih fun u hu => hl u (List.mem_cons_of_mem ws hu))
        _ = ENNReal.ofReal ((t.length + 1 : ℝ) * ((εA * ctx.B + C_q * ‖h‖) * (2 * ctx.K0) ^ w.length * (3 * ctx.K0 * ctx.Vfac) * ‖h‖)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
  refine (hsum_bd (fdbTerms w) (fun _ h => h)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hL : ((fdbTerms w).length : ℝ) ≤ L := by dsimp only [L]; linarith
  have h1 : ((fdbTerms w).length : ℝ) * ((εA * ctx.B + C_q * ‖h‖) * (2 * ctx.K0) ^ w.length * (3 * ctx.K0 * ctx.Vfac) * ‖h‖) ≤
      (εA * ctx.B + C_q * ‖h‖) * K_tot * ‖h‖ := by
    have hnn : 0 ≤ (εA * ctx.B + C_q * ‖h‖) * (2 * ctx.K0) ^ w.length * (3 * ctx.K0 * ctx.Vfac) * ‖h‖ := by positivity
    dsimp only [K_tot]
    nlinarith [hL]
  have h2 : (εA * ctx.B + C_q * ‖h‖) * K_tot ≤ ε := by
    calc (εA * ctx.B + C_q * ‖h‖) * K_tot
        = εA * ctx.B * K_tot + C_q * ‖h‖ * K_tot := add_mul _ _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add hεA_bd.le hh_q
      _ = ε := add_halves ε
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg h))

end InnerCtx

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Compose.Fin
