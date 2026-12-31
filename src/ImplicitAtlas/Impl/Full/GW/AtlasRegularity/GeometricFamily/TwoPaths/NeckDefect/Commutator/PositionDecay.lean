import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Commutator.Decay

/-!
# Decay of Preglued Positions and Smoothness of Parallel-Transport Germ (Pardon B.7.3–4)

Proves:
1. Compact-ball composition decay `exists_comp_decay_on_ball` from `ContDiffOn ℝ ∞ F (Metric.ball 0 r)`.
2. Uniform `O(exp (-y 1))` derivative bounds on `position g 0 j b` and `position g p j b`
   on `{y | 1 ≤ y 1 ∧ y 1 < 5 * length (p.1 j) - 1}`.
3. Smoothness of the fixed parallel-transport germ `transportGerm g j : I.V × I.V → (I.R →L[ℝ] I.R)`
   on a ball around `0`, and `T g p j b y = transportGerm g j (position g 0 j b y, position g p j b y)`.
-/

set_option maxHeartbeats 800000

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyNeck ImplicitAtlas.Full.GW.AtlasPlumbing
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Basic
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open Set Filter AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Commutator

variable {I : Context} {g : G I}

/-! ### 1. Compact-ball bounds and composition decay -/

theorem exists_bound_iteratedFDeriv_closedBall {E G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E → G} {r r' : ℝ} (hr' : 0 < r') (hrr : r' < r)
    (hF : ContDiffOn ℝ ∞ F (Metric.ball 0 r)) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m ≤ n, ∀ x ∈ Metric.closedBall (0 : E) r',
      ‖iteratedFDeriv ℝ m F x‖ ≤ M := by
  have hsub : Metric.closedBall (0 : E) r' ⊆ Metric.ball (0 : E) r :=
    Metric.closedBall_subset_ball hrr
  have hcomp : IsCompact (Metric.closedBall (0 : E) r') := isCompact_closedBall 0 r'
  have hbm : ∀ m : Fin (n + 1), ∃ M : ℝ, ∀ x ∈ Metric.closedBall (0 : E) r',
      ‖iteratedFDeriv ℝ m.1 F x‖ ≤ M := by
    intro m
    have hcont : ContinuousOn (fun x => iteratedFDeriv ℝ m.1 F x) (Metric.ball 0 r) :=
      (hF.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top)
        Metric.isOpen_ball.uniqueDiffOn).congr fun x hx =>
        (iteratedFDerivWithin_of_isOpen m.1 Metric.isOpen_ball hx).symm
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (hcont.mono hsub)
    exact ⟨M, hM⟩
  choose M_arr hM_arr using hbm
  refine ⟨∑ m : Fin (n + 1), max (M_arr m) 0,
    Finset.sum_nonneg fun m _ => le_max_right _ _, ?_⟩
  intro m hm x hx
  have hle := hM_arr ⟨m, Nat.lt_succ_of_le hm⟩ x hx
  have h1 : ‖iteratedFDeriv ℝ m F x‖ ≤ max (M_arr ⟨m, Nat.lt_succ_of_le hm⟩) 0 :=
    le_trans hle (le_max_left _ _)
  exact le_trans h1 (Finset.single_le_sum (f := fun k : Fin (n + 1) => max (M_arr k) 0)
    (fun k _ => le_max_right _ _) (Finset.mem_univ _))

theorem exists_comp_decay_on_ball {E G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E → G} {r r' : ℝ} (hr' : 0 < r') (hrr : r' < r)
    (hF : ContDiffOn ℝ ∞ F (Metric.ball 0 r)) (n : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    ∃ C M₀ : ℝ, 0 ≤ C ∧ 0 ≤ M₀ ∧
      ∀ {γ : PlaneCoord → E} {y : PlaneCoord} {t : ℝ},
        0 ≤ t → t ≤ 1 → ContDiffAt ℝ ∞ γ y →
        ‖γ y‖ ≤ A * t → A * t ≤ r' →
        (∀ m, 1 ≤ m → m ≤ n → ‖iteratedFDeriv ℝ m γ y‖ ≤ A * t) →
        ContDiffAt ℝ ∞ (F ∘ γ) y ∧
        ‖(F ∘ γ) y‖ ≤ M₀ ∧
        (F 0 = 0 → ‖(F ∘ γ) y‖ ≤ C * t) ∧
        (∀ l, 1 ≤ l → l ≤ n → ‖iteratedFDeriv ℝ l (F ∘ γ) y‖ ≤ C * t) := by
  obtain ⟨M, hM_nn, hM⟩ := exists_bound_iteratedFDeriv_closedBall hr' hrr hF (max n 1)
  have hK : ∀ l : Fin n, ∃ K : ℝ, 0 ≤ K ∧
      ∀ {γ : PlaneCoord → E} {y : PlaneCoord} {t : ℝ},
        0 ≤ t → t ≤ 1 → ContDiffAt ℝ ∞ F (γ y) → ContDiffAt ℝ ∞ γ y →
        (∀ m, 1 ≤ m → m ≤ l.1 + 1 → ‖iteratedFDeriv ℝ m F (γ y)‖ ≤ M) →
        (∀ m, 1 ≤ m → m ≤ l.1 + 1 → ‖iteratedFDeriv ℝ m γ y‖ ≤ A * t) →
        ‖iteratedFDeriv ℝ (l.1 + 1) (F ∘ γ) y‖ ≤ K * M * A ^ (l.1 + 1) * t := by
    intro l
    obtain ⟨K, hK_nn, hK_b⟩ := norm_iteratedFDeriv_comp_decay (l.1 + 1) (Nat.succ_pos l.1)
    exact ⟨K, hK_nn, fun ht ht1 hFa hγ hFb hγb => hK_b hM_nn hA ht ht1 hFa hγ hFb hγb⟩
  choose K_arr hK_nn hK_b using hK
  let C : ℝ := M * A + ∑ l : Fin n, K_arr l * M * A ^ (l.1 + 1)
  have hC_nn : 0 ≤ C := add_nonneg (mul_nonneg hM_nn (by linarith))
    (Finset.sum_nonneg fun l _ => mul_nonneg (mul_nonneg (hK_nn l) hM_nn) (by positivity))
  refine ⟨C, M, hC_nn, hM_nn, ?_⟩
  intro γ y t ht ht1 hγ hγ0 hAt hγm
  have hmem_cb : γ y ∈ Metric.closedBall (0 : E) r' := by
    rw [mem_closedBall_zero_iff]; linarith
  have hmem_b : γ y ∈ Metric.ball (0 : E) r := Metric.closedBall_subset_ball hrr hmem_cb
  have hFa : ContDiffAt ℝ ∞ F (γ y) := hF.contDiffAt (Metric.isOpen_ball.mem_nhds hmem_b)
  refine ⟨hFa.comp y hγ, ?_, ?_, ?_⟩
  · simpa [norm_iteratedFDeriv_zero] using hM 0 (Nat.zero_le _) (γ y) hmem_cb
  · intro hF0
    have hdiff : ∀ x ∈ Metric.closedBall (0 : E) r', DifferentiableAt ℝ F x :=
      fun x hx => (hF.contDiffAt (Metric.isOpen_ball.mem_nhds
        (Metric.closedBall_subset_ball hrr hx))).differentiableAt (by exact_mod_cast le_top)
    have hfd_le : ∀ x ∈ Metric.closedBall (0 : E) r', ‖fderiv ℝ F x‖ ≤ M := by
      intro x hx
      rw [← norm_iteratedFDeriv_one']
      exact hM 1 (le_max_right n 1) x hx
    have h0mem : (0 : E) ∈ Metric.closedBall (0 : E) r' := Metric.mem_closedBall_self hr'.le
    have hmv := (convex_closedBall (0 : E) r').norm_image_sub_le_of_norm_fderiv_le
      hdiff hfd_le h0mem hmem_cb
    simp only [hF0, sub_zero] at hmv
    calc ‖(F ∘ γ) y‖ ≤ M * ‖γ y‖ := hmv
      _ ≤ M * (A * t) := mul_le_mul_of_nonneg_left hγ0 hM_nn
      _ = M * A * t := by ring
      _ ≤ C * t := by
          refine mul_le_mul_of_nonneg_right ?_ ht
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun l _ =>
            mul_nonneg (mul_nonneg (hK_nn l) hM_nn) (by positivity))
  · intro l hl1 hln
    cases l with
    | zero => omega
    | succ l' =>
      have hl'_lt : l' < n := by omega
      let idx : Fin n := ⟨l', hl'_lt⟩
      have hFb : ∀ m, 1 ≤ m → m ≤ idx.1 + 1 → ‖iteratedFDeriv ℝ m F (γ y)‖ ≤ M :=
        fun m _ hm => hM m (le_trans hm (le_trans hln (le_max_left n 1))) (γ y) hmem_cb
      have hγ_sub : ∀ m, 1 ≤ m → m ≤ idx.1 + 1 → ‖iteratedFDeriv ℝ m γ y‖ ≤ A * t :=
        fun m hm1 hm => hγm m hm1 (le_trans hm hln)
      have hb := hK_b idx ht ht1 hFa hγ hFb hγ_sub
      calc ‖iteratedFDeriv ℝ (l' + 1) (F ∘ γ) y‖
          ≤ K_arr idx * M * A ^ (idx.1 + 1) * t := hb
        _ ≤ C * t := by
            refine mul_le_mul_of_nonneg_right ?_ ht
            have h1 : K_arr idx * M * A ^ (idx.1 + 1) ≤
                ∑ k : Fin n, K_arr k * M * A ^ (k.1 + 1) :=
              Finset.single_le_sum (f := fun k : Fin n => K_arr k * M * A ^ (k.1 + 1))
                (fun k _ => mul_nonneg (mul_nonneg (hK_nn k) hM_nn) (by positivity))
                (Finset.mem_univ idx)
            dsimp only [C]
            linarith [mul_nonneg hM_nn (show 0 ≤ A by linarith)]

/-! ### 2. Exponential decay of `position g 0 j b` and `position g p j b` -/

theorem position_zero_decay (hg : g.Good) (j : Fin g.D.N) (b : Bool) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ y : PlaneCoord, 1 ≤ y 1 →
      ContDiffAt ℝ ∞ (position g 0 j b) y ∧
      ∀ l ≤ n, ‖iteratedFDeriv ℝ l (position g 0 j b) y‖ ≤ C * Real.exp (-y 1) := by
  haveI : FiniteDimensional ℝ I.V := I.J.ac.finite
  obtain ⟨A, hA1, hA⟩ := norm_iteratedFDeriv_disc_le n
  -- Choose `s₀ ≥ 1` so `A * exp (-s₀) ≤ 1/2`, and handle `1 ≤ y 1` by splitting on `y 1 ≥ s₀`
  -- Actually simpler: `‖disc y‖ = exp (-y 1) ≤ exp (-1) < 1/2` already! We only need `r' = 1/2`
  -- and scale `t` by `exp (-y 1)`? Wait: `exists_comp_decay_on_ball` needs `A * t ≤ r'`.
  -- Better: directly use `r' = 1/2` on `y 1 ≥ 1`? `‖disc y‖ = exp (-y 1) ≤ 1/2` holds for ALL `y 1 ≥ 1`!
  -- Let's apply `norm_iteratedFDeriv_comp_decay` directly with `t = exp (-y 1) ≤ 1`!
  obtain ⟨M, hM_nn, hM⟩ := exists_bound_iteratedFDeriv_closedBall (r := (1 : ℝ)) (r' := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (contDiffOn_branchLog hg j b) (max n 1)
  have hK : ∀ l : Fin n, ∃ K : ℝ, 0 ≤ K ∧
      ∀ {y : PlaneCoord}, 1 ≤ y 1 →
        ‖iteratedFDeriv ℝ (l.1 + 1) (branchLog g j b ∘ disc) y‖ ≤
          K * M * A ^ (l.1 + 1) * Real.exp (-y 1) := by
    intro l
    obtain ⟨K, hK_nn, hK_b⟩ := norm_iteratedFDeriv_comp_decay (l.1 + 1) (Nat.succ_pos l.1)
    refine ⟨K, hK_nn, ?_⟩
    intro y hy1
    have hnorm : ‖disc y‖ ≤ 1 / 2 := by
      rw [norm_disc]
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      have hexp : Real.exp (-y 1) ≤ (Real.exp 1)⁻¹ := by
        rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr (by linarith)
      have : (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
      linarith
    have hmem_cb : disc y ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
      rw [mem_closedBall_zero_iff]; exact hnorm
    have hFa : ContDiffAt ℝ ∞ (branchLog g j b) (disc y) :=
      (contDiffOn_branchLog hg j b).contDiffAt
        (Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball (by norm_num) hmem_cb))
    exact hK_b hM_nn hA1 (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))
      hFa contDiff_disc.contDiffAt
      (fun m _ hm => hM m (le_trans hm (le_trans (Nat.succ_le_of_lt l.2) (le_max_left n 1)))
        (disc y) hmem_cb)
      (fun m _ hm => hA m (le_trans hm (Nat.succ_le_of_lt l.2)) y)
  choose K_arr hK_nn hK_b using hK
  let C : ℝ := 1 + M + ∑ l : Fin n, K_arr l * M * A ^ (l.1 + 1)
  have hsum_nn : 0 ≤ ∑ l : Fin n, K_arr l * M * A ^ (l.1 + 1) :=
    Finset.sum_nonneg fun l _ => mul_nonneg (mul_nonneg (hK_nn l) hM_nn) (by positivity)
  refine ⟨C, by dsimp only [C]; linarith, ?_⟩
  intro y hy1
  have hopen : IsOpen {z : PlaneCoord | 0 < z 1} :=
    isOpen_lt continuous_const (ContinuousLinearMap.continuous (EuclideanSpace.proj 1))
  have hev : position g 0 j b =ᶠ[𝓝 y] branchLog g j b ∘ disc := by
    filter_upwards [hopen.mem_nhds (by linarith : (0 : ℝ) < y 1)] with z hz
    exact position_zero_eq_branchLog_disc hg j b hz
  have hnorm : ‖disc y‖ ≤ 1 / 2 := by
    rw [norm_disc]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp : Real.exp (-y 1) ≤ (Real.exp 1)⁻¹ := by
      rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr (by linarith)
    have : (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
    linarith
  have hmem_cb : disc y ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
    rw [mem_closedBall_zero_iff]; exact hnorm
  have hFa : ContDiffAt ℝ ∞ (branchLog g j b) (disc y) :=
    (contDiffOn_branchLog hg j b).contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball (by norm_num) hmem_cb))
  refine ⟨(hFa.comp y contDiff_disc.contDiffAt).congr_of_eventuallyEq hev, ?_⟩
  intro l hl
  rw [eventuallyEq_iteratedFDeriv hev l]
  cases l with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    have hdiff : ∀ x ∈ Metric.closedBall (0 : ℂ) (1 / 2),
        DifferentiableAt ℝ (branchLog g j b) x :=
      fun x hx => ((contDiffOn_branchLog hg j b).contDiffAt
        (Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball (by norm_num) hx))).differentiableAt
        (by exact_mod_cast le_top)
    have hfd_le : ∀ x ∈ Metric.closedBall (0 : ℂ) (1 / 2),
        ‖fderiv ℝ (branchLog g j b) x‖ ≤ M := by
      intro x hx
      rw [← norm_iteratedFDeriv_one']
      exact hM 1 (le_max_right n 1) x hx
    have hmv := (convex_closedBall (0 : ℂ) (1 / 2)).norm_image_sub_le_of_norm_fderiv_le
      hdiff hfd_le (Metric.mem_closedBall_self (by norm_num)) hmem_cb
    simp only [branchLog_zero hg j b, sub_zero, norm_disc] at hmv
    calc ‖(branchLog g j b ∘ disc) y‖ ≤ M * Real.exp (-y 1) := hmv
      _ ≤ C * Real.exp (-y 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          dsimp only [C]
          linarith
  | succ l' =>
    let idx : Fin n := ⟨l', by omega⟩
    have hb := hK_b idx hy1
    calc ‖iteratedFDeriv ℝ (l' + 1) (branchLog g j b ∘ disc) y‖
        ≤ K_arr idx * M * A ^ (idx.1 + 1) * Real.exp (-y 1) := hb
      _ ≤ C * Real.exp (-y 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have h1 : K_arr idx * M * A ^ (idx.1 + 1) ≤
              ∑ k : Fin n, K_arr k * M * A ^ (k.1 + 1) :=
            Finset.single_le_sum (f := fun k : Fin n => K_arr k * M * A ^ (k.1 + 1))
              (fun k _ => mul_nonneg (mul_nonneg (hK_nn k) hM_nn) (by positivity))
              (Finset.mem_univ idx)
          dsimp only [C]
          linarith

/-- Uniform derivative bound for shifted cutoff `y ↦ g.blend.χ (c - y 1)` independent of `c`. -/
theorem norm_iteratedFDeriv_blend_shift_le (g : G I) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℝ) (m : ℕ), m ≤ n → ∀ y : PlaneCoord,
      ‖iteratedFDeriv ℝ m (fun z : PlaneCoord => g.blend.χ (c - z 1)) y‖ ≤ C := by
  have hbm : ∀ m : Fin (n + 1), ∃ M : ℝ, ∀ t ∈ Metric.closedBall (0 : ℝ) 2,
      ‖iteratedFDeriv ℝ m.1 g.blend.χ t‖ ≤ M := by
    intro m
    have hcont : Continuous (iteratedFDeriv ℝ m.1 g.blend.χ) :=
      g.blend.smooth.continuous_iteratedFDeriv (hm := by exact_mod_cast le_top)
    exact (isCompact_closedBall (0 : ℝ) 2).exists_bound_of_continuousOn hcont.continuousOn
  choose M_arr hM_arr using hbm
  have hMsum_nn : 0 ≤ ∑ m : Fin (n + 1), max (M_arr m) 0 :=
    Finset.sum_nonneg fun m _ => le_max_right (M_arr m) 0
  refine ⟨1 + ∑ m : Fin (n + 1), max (M_arr m) 0, by linarith, ?_⟩
  intro c m hm y
  have haff : (fun z : PlaneCoord => g.blend.χ (c - z 1)) =
      g.blend.χ ∘ (fun z : PlaneCoord => c + (-(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) z) := by
    ext z; simp [sub_eq_add_neg]
  rw [haff]
  let L : PlaneCoord →L[ℝ] ℝ := -(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
  have hL_norm : ‖L‖ ≤ 1 := by
    rw [norm_neg]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      change ‖v 1‖ ≤ 1 * ‖v‖
      rw [one_mul, EuclideanSpace.norm_eq]
      refine Real.le_sqrt_of_sq_le ?_
      exact Finset.single_le_sum (f := fun i : Fin 2 => ‖v i‖ ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ (1 : Fin 2))
  have hifd : ‖iteratedFDeriv ℝ m (fun z : PlaneCoord => g.blend.χ (c + L z)) y‖ ≤
      ‖iteratedFDeriv ℝ m g.blend.χ (c + L y)‖ * ‖L‖ ^ m := by
    have h1 : iteratedFDeriv ℝ m (fun z : PlaneCoord => g.blend.χ (c + L z)) y =
        (iteratedFDeriv ℝ m g.blend.χ (c + L y)).compContinuousLinearMap (fun _ => L) := by
      have hcomp := L.iteratedFDeriv_comp_right
        (f := fun t => g.blend.χ (c + t)) (g.blend.smooth.comp (contDiff_const.add contDiff_id))
        y (i := m) (by exact_mod_cast le_top)
      have hshift : iteratedFDeriv ℝ m (fun t => g.blend.χ (c + t)) (L y) =
          iteratedFDeriv ℝ m g.blend.χ (c + L y) := by
        simp [iteratedFDeriv_comp_add_left]
      rw [← hshift]
      exact hcomp
    rw [h1]
    calc ‖(iteratedFDeriv ℝ m g.blend.χ (c + L y)).compContinuousLinearMap (fun _ => L)‖
        ≤ ‖iteratedFDeriv ℝ m g.blend.χ (c + L y)‖ * ∏ _i : Fin m, ‖L‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ = ‖iteratedFDeriv ℝ m g.blend.χ (c + L y)‖ * ‖L‖ ^ m := by simp
  have hpow1 : ‖L‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) hL_norm
  have hχ_le : ‖iteratedFDeriv ℝ m g.blend.χ (c + L y)‖ ≤
      1 + ∑ k : Fin (n + 1), max (M_arr k) 0 := by
    set t := c + L y
    by_cases ht : t ∈ Metric.closedBall (0 : ℝ) 2
    · have h1 := hM_arr ⟨m, Nat.lt_succ_of_le hm⟩ t ht
      have h2 : max (M_arr ⟨m, Nat.lt_succ_of_le hm⟩) 0 ≤ ∑ k : Fin (n + 1), max (M_arr k) 0 :=
        Finset.single_le_sum (f := fun k : Fin (n + 1) => max (M_arr k) 0)
          (fun k _ => le_max_right _ _) (Finset.mem_univ _)
      linarith [le_max_left (M_arr ⟨m, Nat.lt_succ_of_le hm⟩) 0]
    · have hgt : t < 0 ∨ 1 < t := by
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs, not_le] at ht
        rcases lt_or_gt_of_ne (show t ≠ 0 by intro h0; rw [h0] at ht; norm_num at ht) with h | h
        · left; exact h
        · right; rw [abs_of_pos h] at ht; linarith
      cases m with
      | zero =>
        rw [norm_iteratedFDeriv_zero]
        have hval : g.blend.χ t = 0 ∨ g.blend.χ t = 1 :=
          hgt.imp (fun h => g.blend.zero_of_nonpos t h.le) (fun h => g.blend.one_of_one_le t h.le)
        rcases hval with h0 | h1
        · rw [h0, norm_zero]; linarith
        · rw [h1, norm_one]; linarith
      | succ m' =>
        have hzero : iteratedFDeriv ℝ (m' + 1) g.blend.χ t = 0 := by
          rcases hgt with hlt | hgt1
          · have hev : g.blend.χ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
              filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
              exact g.blend.zero_of_nonpos s hs.le
            rw [eventuallyEq_iteratedFDeriv hev (m' + 1), iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m')]
            rfl
          · have hev : g.blend.χ =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
              filter_upwards [isOpen_Ioi.mem_nhds hgt1] with s hs
              exact g.blend.one_of_one_le s hs.le
            rw [eventuallyEq_iteratedFDeriv hev (m' + 1), iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m')]
            rfl
        rw [hzero, norm_zero]; linarith
  calc ‖iteratedFDeriv ℝ m (fun z : PlaneCoord => g.blend.χ (c + L z)) y‖
      ≤ ‖iteratedFDeriv ℝ m g.blend.χ (c + L y)‖ * ‖L‖ ^ m := hifd
    _ ≤ ‖iteratedFDeriv ℝ m g.blend.χ (c + L y)‖ * 1 :=
        mul_le_mul_of_nonneg_left hpow1 (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ m g.blend.χ (c + L y)‖ := mul_one _
    _ ≤ 1 + ∑ k : Fin (n + 1), max (M_arr k) 0 := hχ_le

theorem position_p_decay (hg : g.Good) (j : Fin g.D.N) (b : Bool) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : g.D.P), p ∈ g.D.Ω → p.1 j ≠ 0 →
      ∀ y : PlaneCoord, 1 ≤ y 1 → y 1 < 5 * length (p.1 j) - 1 →
        ContDiffAt ℝ ∞ (position g p j b) y ∧
        ∀ l ≤ n, ‖iteratedFDeriv ℝ l (position g p j b) y‖ ≤ C * Real.exp (-y 1) := by
  obtain ⟨C₀, hC₀1, hC₀⟩ := position_zero_decay hg j b n
  obtain ⟨Cχ, hCχ_nn, hCχ⟩ := norm_iteratedFDeriv_blend_shift_le g n
  let C : ℝ := 1 + (2 ^ n : ℝ) * Cχ * C₀
  have hC_ge : 1 ≤ C := by
    dsimp only [C]
    have hnn : 0 ≤ (2 ^ n : ℝ) * Cχ * C₀ := by positivity
    linarith
  refine ⟨C, hC_ge, ?_⟩
  intro p hp ha y hy1 hy5
  have hS : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have hopen : IsOpen {z : PlaneCoord | 0 < z 1 ∧ z 1 < 5 * length (p.1 j) - 1} :=
    (isOpen_lt continuous_const (ContinuousLinearMap.continuous (EuclideanSpace.proj 1))).inter
      (isOpen_lt (ContinuousLinearMap.continuous (EuclideanSpace.proj 1)) continuous_const)
  have hev : position g p j b =ᶠ[𝓝 y] fun z =>
      ContinuousLinearMap.lsmul ℝ ℝ (g.blend.χ (length (p.1 j) - z 1)) (position g 0 j b z) := by
    filter_upwards [hopen.mem_nhds ⟨by linarith, hy5⟩] with z hz
    unfold position G.flat
    simp only [ha, ↓reduceIte, show (0 : g.D.P).1 j = 0 from rfl, ContinuousLinearMap.lsmul_apply]
    rw [preglue_eq_sum g.blend (by linarith)]
    have hseam_le : length (p.1 j) - (bubbleSeamPoint (length (p.1 j)) (twist (p.1 j)) (z 1, z 0)).1 ≤ 0 := by
      simp only [bubbleSeamPoint, bubbleSeam]; linarith [hz.2]
    rw [g.blend.zero_of_nonpos _ hseam_le, zero_smul, add_zero]
  have hχ_sm : ContDiffAt ℝ ∞ (fun z : PlaneCoord => g.blend.χ (length (p.1 j) - z 1)) y :=
    (g.blend.smooth.comp (contDiff_const.sub
      (ContinuousLinearMap.contDiff (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))))).contDiffAt
  have hx0_sm : ContDiffAt ℝ ∞ (position g 0 j b) y := (hC₀ y hy1).1
  refine ⟨((ContinuousLinearMap.lsmul ℝ ℝ).isBoundedBilinearMap.contDiff.comp_contDiffAt y
      (hχ_sm.prod hx0_sm)).congr_of_eventuallyEq hev, ?_⟩
  intro l hl
  rw [eventuallyEq_iteratedFDeriv hev l]
  have hbil := norm_iteratedFDeriv_bilinear_le l (ContinuousLinearMap.lsmul ℝ ℝ (E := I.V))
    zero_le_one (fun c v => by simp [norm_smul]) hχ_sm hx0_sm
  have hsum : ∑ i ∈ Finset.range (l + 1),
      (l.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z : PlaneCoord => g.blend.χ (length (p.1 j) - z 1)) y‖ *
        ‖iteratedFDeriv ℝ (l - i) (position g 0 j b) y‖ ≤
      (2 ^ n : ℝ) * (Cχ * (C₀ * Real.exp (-y 1))) := by
    calc ∑ i ∈ Finset.range (l + 1),
          (l.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z : PlaneCoord => g.blend.χ (length (p.1 j) - z 1)) y‖ *
            ‖iteratedFDeriv ℝ (l - i) (position g 0 j b) y‖
        ≤ ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * Cχ * (C₀ * Real.exp (-y 1)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hil : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have h1 := hCχ (length (p.1 j)) i (le_trans hil hl) y
          have h2 := (hC₀ y hy1).2 (l - i) (by omega)
          have hnn : 0 ≤ (l.choose i : ℝ) := Nat.cast_nonneg _
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hnn) h2 (norm_nonneg _) (mul_nonneg hnn hCχ_nn)
      _ = (∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ)) * (Cχ * (C₀ * Real.exp (-y 1))) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = (2 ^ l : ℝ) * (Cχ * (C₀ * Real.exp (-y 1))) := by
          rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ (2 ^ n : ℝ) * (Cχ * (C₀ * Real.exp (-y 1))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact pow_le_pow_right₀ (by norm_num) hl
  calc ‖iteratedFDeriv ℝ l (fun z => ContinuousLinearMap.lsmul ℝ ℝ
          (g.blend.χ (length (p.1 j) - z 1)) (position g 0 j b z)) y‖
      ≤ 1 * ∑ i ∈ Finset.range (l + 1),
            (l.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z : PlaneCoord => g.blend.χ (length (p.1 j) - z 1)) y‖ *
              ‖iteratedFDeriv ℝ (l - i) (position g 0 j b) y‖ := hbil
    _ = ∑ i ∈ Finset.range (l + 1),
          (l.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z : PlaneCoord => g.blend.χ (length (p.1 j) - z 1)) y‖ *
            ‖iteratedFDeriv ℝ (l - i) (position g 0 j b) y‖ := one_mul _
    _ ≤ (2 ^ n : ℝ) * (Cχ * (C₀ * Real.exp (-y 1))) := hsum
    _ = ((2 ^ n : ℝ) * Cχ * C₀) * Real.exp (-y 1) := by ring
    _ ≤ C * Real.exp (-y 1) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        dsimp only [C]; linarith

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Commutator
