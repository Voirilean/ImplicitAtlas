import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize.ChartStokes
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize.Homology

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1200000

/-!
# Local Stokes Energy Identity for Autonomous Floer Cylinders

Proves `autonomous_floer_const_of_small_tube`: around any continuous loop `γ : S¹ → X` at a fixed
vertex `v`, there is an open tube `W_tube ⊆ X × S¹` containing the graph of `γ` such that any
autonomous Floer cylinder piece of any solved Floer trajectory staying inside `W_tube` and
uniformly asymptotic to `γ` at both ends `s → ±∞` has zero energy, hence is `s`-independent.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Filter Set MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize

section AutonomousTubeStokes

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}

/-- **Main Local Stokes Theorem**: around any continuous loop `γ : S¹ → X` at a fixed vertex `v`,
there is an open tube `W_tube ⊆ X × S¹` containing the graph of `γ` such that any autonomous
Floer cylinder piece of any solved Floer trajectory staying inside `W_tube` and uniformly
asymptotic to `γ` at both ends `s → ±∞` has zero energy, hence is `s`-independent. -/
theorem autonomous_floer_const_of_small_tube {n : ℕ}
    (σ : AN.FloerHamiltonianSimplex M.symp n) {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (v : Fin (n + 1)) (γ : AN.AngleCircle → X) (hγ_cont : Continuous γ) :
    ∃ W_tube : Set (X × AN.AngleCircle),
      IsOpen W_tube ∧ (∀ t : AN.AngleCircle, (γ t, t) ∈ W_tube) ∧
      ∀ {k : ℕ} (a : FloerTrajectory σ γm γp k) (i : Fin k),
        a.line.vertex i.castSucc = v →
        a.line.vertex i.succ = v →
        AN.TendstoLoopUniformly (a.tree.mainCylinderMap a.building.map i) γ atBot →
        AN.TendstoLoopUniformly (a.tree.mainCylinderMap a.building.map i) γ atTop →
        (∀ (t : AN.AngleCircle) (s : ℝ), (a.tree.mainCylinderMap a.building.map i (t, s), t) ∈ W_tube) →
        ∀ (t : AN.AngleCircle) (s₁ s₂ : ℝ),
          a.tree.mainCylinderMap a.building.map i (t, s₁) =
            a.tree.mainCylinderMap a.building.map i (t, s₂) := by
  letI := M.symp.manifold
  letI : T2Space X := M.hausdorff
  letI : T2Space AN.AngleCircle :=
    T2Space.of_injective_continuous angleCircleHomeoCircle.injective angleCircleHomeoCircle.continuous
  haveI : T2Space E := ⟨fun {a b} hab => by
    have hd : 0 < dist a b := dist_pos.mpr hab
    refine ⟨Metric.ball a (dist a b / 2), Metric.ball b (dist a b / 2),
      Metric.isOpen_ball, Metric.isOpen_ball, Metric.mem_ball_self (half_pos hd),
      Metric.mem_ball_self (half_pos hd), Set.disjoint_left.mpr fun z hza hzb => ?_⟩
    have htri := dist_triangle_right a b z
    rw [Metric.mem_ball] at hza hzb; rw [dist_comm] at hza hzb; linarith⟩
  haveI : T2Space ℝ := ⟨fun {a b} hab => by
    have hd : 0 < dist a b := dist_pos.mpr hab
    refine ⟨Metric.ball a (dist a b / 2), Metric.ball b (dist a b / 2),
      Metric.isOpen_ball, Metric.isOpen_ball, Metric.mem_ball_self (half_pos hd),
      Metric.mem_ball_self (half_pos hd), Set.disjoint_left.mpr fun z hza hzb => ?_⟩
    have htri := dist_triangle_right a b z
    rw [Metric.mem_ball] at hza hzb; rw [dist_comm] at hza hzb; linarith⟩
  -- Step 1: Cover compact `[0, 2π]` by equal-length subintervals `[t_l, t_{l+1}]` mapping into chart balls.
  have hchart_rad : ∀ x : X, ∃ ρ > 0,
      Metric.closedBall (extChartAt 𝓘(ℝ, E) x x) ρ ⊆ (extChartAt 𝓘(ℝ, E) x).target := by
    intro x
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (isOpen_extChartAt_target x)
      (extChartAt 𝓘(ℝ, E) x x) (mem_extChartAt_target x)
    exact ⟨r / 2, half_pos hr, (Metric.closedBall_subset_ball (by linarith only [hr])).trans hsub⟩
  choose radX hradX_pos hradX_sub using hchart_rad
  let UX : X → Set X := fun x =>
    (extChartAt 𝓘(ℝ, E) x).source ∩
      (extChartAt 𝓘(ℝ, E) x) ⁻¹' Metric.ball (extChartAt 𝓘(ℝ, E) x x) (radX x)
  have hUX_open : ∀ x, IsOpen (UX x) := fun x =>
    (continuousOn_extChartAt (I := 𝓘(ℝ, E)) x).isOpen_inter_preimage
      (isOpen_extChartAt_source x) Metric.isOpen_ball
  have hUX_mem : ∀ x, x ∈ UX x := fun x =>
    ⟨mem_extChartAt_source x, Metric.mem_ball_self (hradX_pos x)⟩
  let γR : ℝ → X := fun t => γ (t : AN.AngleCircle)
  have hγR_cont : Continuous γR := hγ_cont.comp (QuotientAddGroup.continuous_mk)
  -- Lebesgue number on compact `[0, 2π]` for the open cover `{γR ⁻¹' UX x | x : X}`.
  obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))
    (fun x : X => (hUX_open x).preimage hγR_cont)
    (fun t _ => Set.mem_iUnion.mpr ⟨γR t, hUX_mem (γR t)⟩)
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * Real.pi / δ)
  let N : ℕ := N0 + 1
  have hN_pos : 0 < N := Nat.succ_pos N0
  have hstep_lt : 2 * Real.pi / (N : ℝ) < δ := by
    have hNgt : 2 * Real.pi / δ < (N : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast Nat.le_succ N0)
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ_pos] at hNgt
    linarith only [hNgt]
  let tCut : ℕ → ℝ := fun l => (l : ℝ) * (2 * Real.pi / (N : ℝ))
  have htCut_0 : tCut 0 = 0 := by simp [tCut]
  have htCut_N : tCut N = 2 * Real.pi := by
    dsimp only [tCut]; field_simp [show (N : ℝ) ≠ 0 by positivity]
  have htCut_mono : ∀ l : Fin N, tCut l.val ≤ tCut (l.val + 1) := fun l => by
    dsimp only [tCut]; push_cast; have : (0 : ℝ) < 2 * Real.pi / (N : ℝ) := by positivity
    linarith only [this]
  have hsub_chart : ∀ l : Fin N, ∃ x : X, ∀ t ∈ Set.Icc (tCut l.val) (tCut (l.val + 1)), γR t ∈ UX x := by
    intro l
    have hmem_Icc : tCut l.val ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      refine ⟨by dsimp only [tCut]; positivity, ?_⟩
      dsimp only [tCut]
      have hl : (l.val : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr l.isLt.le
      have h1 := mul_le_mul_of_nonneg_right hl (show (0 : ℝ) ≤ 2 * Real.pi / (N : ℝ) by positivity)
      have h2 : (N : ℝ) * (2 * Real.pi / (N : ℝ)) = 2 * Real.pi := by
        field_simp [show (N : ℝ) ≠ 0 by positivity]
      linarith only [h1, h2]
    obtain ⟨x, hx⟩ := hleb (tCut l.val) hmem_Icc
    refine ⟨x, fun t ht => ?_⟩
    apply hx
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have hdiff : tCut (l.val + 1) - tCut l.val = 2 * Real.pi / (N : ℝ) := by
      dsimp only [tCut]; push_cast; ring
    linarith only [ht.2, hdiff, hstep_lt]
  choose xC hxC using hsub_chart
  let φC : Fin N → PartialEquiv X E := fun l => extChartAt 𝓘(ℝ, E) (xC l)
  let cC : Fin N → E := fun l => φC l (xC l)
  let ρC : Fin N → ℝ := fun l => radX (xC l)
  let prev : Fin N → Fin N := fun l => ⟨(l.val + N - 1) % N, Nat.mod_lt _ hN_pos⟩
  -- For every `l : Fin N`, `γR (tCut l.val)` belongs to BOTH `UX (xC l)` and `UX (xC (prev l))`.
  have hcut_in_both : ∀ l : Fin N, γR (tCut l.val) ∈ UX (xC l) ∧ γR (tCut l.val) ∈ UX (xC (prev l)) := by
    intro l
    refine ⟨hxC l (tCut l.val) ⟨le_rfl, htCut_mono l⟩, ?_⟩
    by_cases h0 : l.val = 0
    · have hprev : (prev l).val = N - 1 := by
        dsimp only [prev]; rw [h0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
      have hper : γR (tCut l.val) = γR (tCut ((prev l).val + 1)) := by
        rw [h0, hprev, show N - 1 + 1 = N by omega, htCut_0, htCut_N]
        dsimp only [γR]
        congr 1
        exact (QuotientAddGroup.eq_zero_iff (2 * Real.pi)).mpr (by simp) |>.symm
      rw [hper]
      exact hxC (prev l) (tCut ((prev l).val + 1)) ⟨htCut_mono (prev l), le_rfl⟩
    · have hprev : (prev l).val + 1 = l.val := by
        dsimp only [prev]
        have hlt : l.val - 1 < N := by omega
        have heq : (l.val + N - 1) % N = l.val - 1 := by
          rw [show l.val + N - 1 = (l.val - 1) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        rw [heq]; omega
      rw [← hprev]
      exact hxC (prev l) (tCut ((prev l).val + 1)) ⟨htCut_mono (prev l), le_rfl⟩
  -- Choose overlap ball `Metric.ball (yOv l) (ρOv l)` at each cut `l : Fin N`.
  let yOv : Fin N → E := fun l => φC l (γR (tCut l.val))
  have hov_rad : ∀ l : Fin N, ∃ ρ' > 0,
      Metric.ball (yOv l) ρ' ⊆ Metric.ball (cC l) (ρC l) ∧
      (∀ y ∈ Metric.ball (yOv l) ρ', (φC l).symm y ∈ (φC (prev l)).source) ∧
      (∀ y ∈ Metric.ball (yOv l) ρ', (φC (prev l)) ((φC l).symm y) ∈ Metric.ball (cC (prev l)) (ρC (prev l))) := by
    intro l
    let S_ov : Set E := Metric.ball (cC l) (ρC l) ∩
      ((φC l).symm ⁻¹' UX (xC (prev l)))
    have hS_open : IsOpen S_ov :=
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) (xC l)).continuousOn.mono
        (Metric.ball_subset_closedBall.trans (hradX_sub (xC l)))).isOpen_inter_preimage
        Metric.isOpen_ball (hUX_open (xC (prev l)))
    have hyOv_mem : yOv l ∈ S_ov := by
      refine ⟨(hcut_in_both l).1.2, ?_⟩
      show (φC l).symm (φC l (γR (tCut l.val))) ∈ UX (xC (prev l))
      rw [(φC l).left_inv (hcut_in_both l).1.1]
      exact (hcut_in_both l).2
    obtain ⟨ρ', hρ', hsub⟩ := Metric.isOpen_iff.mp hS_open (yOv l) hyOv_mem
    exact ⟨ρ', hρ', fun y hy => (hsub hy).1, fun y hy => (hsub hy).2.1, fun y hy => (hsub hy).2.2⟩
  choose ρOv hρOv_pos hρOv_sub2 hρOv_src1 hρOv_img1 using hov_rad
  -- Obtain the overlap potentials `fOv l` from `overlap_stokes_diff`.
  have hov_pot : ∀ l : Fin N,
      ∃ f : E → ℝ, ContinuousOn f (Metric.ball (yOv l) (ρOv l)) ∧
        ∀ (η : ℝ → X), ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ η →
          (∀ s : ℝ, η s ∈ (φC l).source ∧ φC l (η s) ∈ Metric.ball (yOv l) (ρOv l)) →
          ∀ a₀ b₀ : ℝ,
            ∫ s in a₀..b₀,
              (poincarePrim (AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega (xC l)) (cC l)
                  (φC l (η s)) (deriv (fun s' => φC l (η s')) s) -
               poincarePrim (AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega (xC (prev l))) (cC (prev l))
                  (φC (prev l) (η s)) (deriv (fun s' => φC (prev l) (η s')) s)) =
              f (φC l (η b₀)) - f (φC l (η a₀)) := fun l =>
    overlap_stokes_diff (M := M) (xC (prev l)) (xC l)
      (Metric.ball_subset_closedBall.trans (hradX_sub (xC (prev l))))
      (Metric.ball_subset_closedBall.trans (hradX_sub (xC l)))
      (hρOv_sub2 l) (hρOv_src1 l) (hρOv_img1 l)
  choose fOv hfOv_cont hfOv_eq using hov_pot
  -- Reusable continuity of `poincarePrim` on each chart ball `Metric.ball (cC l) (ρC l) ×ˢ univ`.
  have hpp_ball_cont : ∀ l : Fin N, ContinuousOn (fun q : E × E =>
      poincarePrim (AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega (xC l)) (cC l) q.1 q.2)
      (Metric.ball (cC l) (ρC l) ×ˢ Set.univ) := by
    intro l
    unfold poincarePrim
    refine continuousOn_intervalIntegral (F := fun q : (E × E) × ℝ =>
      q.2 * AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega (xC l)
        (cC l + q.2 • (q.1.1 - cC l)) (q.1.1 - cC l) q.1.2) ?_
    refine continuousOn_snd.mul (continuousOn_bilin_eval (chartTwoForm_add_left (xC l))
      (chartTwoForm_smul_left (xC l)) (chartTwoForm_skew (xC l)) (M.symp.smooth (xC l))
      (continuousOn_const.add (continuousOn_snd.smul
        ((continuousOn_fst.comp continuousOn_fst (fun _ h => h.1)).sub continuousOn_const)))
      (fun q hq => by
        apply (Metric.ball_subset_closedBall.trans (hradX_sub (xC l)))
        have hr : 0 ≤ q.2 ∧ q.2 ≤ 1 := by simpa [Set.uIcc_of_le zero_le_one] using hq.2
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : cC l + q.2 • (q.1.1 - cC l) - cC l = q.2 • (q.1.1 - cC l) := by abel
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
        have h1 : ‖q.1.1 - cC l‖ < ρC l := by simpa [Metric.mem_ball, dist_eq_norm] using hq.1.1
        calc q.2 * ‖q.1.1 - cC l‖ ≤ 1 * ‖q.1.1 - cC l‖ := mul_le_mul_of_nonneg_right hr.2 (norm_nonneg _)
          _ = ‖q.1.1 - cC l‖ := one_mul _
          _ < ρC l := h1)
      ((continuousOn_fst.comp continuousOn_fst (fun _ h => h.1)).sub continuousOn_const)
      (continuousOn_snd.comp continuousOn_fst (fun _ h => h.1)))
  -- Coercivity constants `cCoer l` and linear bounds `CPrim l` on each chart ball `closedBall (cC l) (ρC l)`.
  choose cCoer hcCoer_pos hcCoer_le using fun l : Fin N =>
    exists_coercive_const_at_vertex σ v (xC l) (hradX_sub (xC l))
  have hprim_bound : ∀ l : Fin N, ∃ C > 0, ∀ y ∈ Metric.closedBall (cC l) (ρC l), ∀ w : E,
      |poincarePrim (AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega (xC l)) (cC l) y w| ≤ C * ‖w‖ := by
    intro l
    let b := Module.finBasis ℝ E
    let coordL : Fin (Module.finrank ℝ E) → (E →L[ℝ] ℝ) := fun j =>
      ((LinearMap.proj j).comp b.equivFun.toLinearMap).toContinuousLinearMap
    let ωl := AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega (xC l)
    have hlin : ∀ y ∈ Metric.closedBall (cC l) (ρC l), ∀ w : E,
        poincarePrim ωl (cC l) y w = ∑ j, coordL j w * poincarePrim ωl (cC l) y (b j) := by
      intro y hy w
      have hint : ∀ j, IntervalIntegrable (fun r => r * ωl (cC l + r • (y - cC l)) (y - cC l) (b j)) volume 0 1 := by
        intro j
        have hcont : ContinuousOn (fun r : ℝ => r * ωl (cC l + r • (y - cC l)) (y - cC l) (b j)) (Set.uIcc 0 1) := by
          refine continuousOn_id.mul (continuousOn_bilin_eval (chartTwoForm_add_left (xC l))
            (chartTwoForm_smul_left (xC l)) (chartTwoForm_skew (xC l)) (M.symp.smooth (xC l))
            (continuousOn_const.add (continuousOn_id.smul continuousOn_const))
            (fun r hr => by
              apply hradX_sub (xC l)
              rw [Set.uIcc_of_le zero_le_one] at hr
              rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
              have hdiff : cC l + r • (y - cC l) - cC l = r • (y - cC l) := by abel
              rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
              calc r * ‖y - cC l‖ ≤ 1 * ‖y - cC l‖ := mul_le_mul_of_nonneg_right hr.2 (norm_nonneg _)
                _ = ‖y - cC l‖ := one_mul _
                _ ≤ ρC l := hy)
            continuousOn_const continuousOn_const)
        exact hcont.intervalIntegrable
      dsimp only [poincarePrim]
      have harg : (fun r => r * ωl (cC l + r • (y - cC l)) (y - cC l) w) =
          fun r => ∑ j, coordL j w * (r * ωl (cC l + r • (y - cC l)) (y - cC l) (b j)) := by
        funext r
        conv_lhs => rw [← b.sum_repr w]
        dsimp only [ωl]
        rw [bilin_sum_right (chartTwoForm_add_left (xC l)) (chartTwoForm_smul_left (xC l))
            (chartTwoForm_skew (xC l)), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [bilin_smul_right (chartTwoForm_smul_left (xC l)) (chartTwoForm_skew (xC l))]
        have hcoord : coordL j w = (b.repr w) j := rfl
        rw [hcoord]; ring
      rw [harg, intervalIntegral.integral_finset_sum (fun j _ => (hint j).const_mul _)]
      refine Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
    have hbd_j : ∀ j, ∃ Mj : ℝ, 0 ≤ Mj ∧ ∀ y ∈ Metric.closedBall (cC l) (ρC l),
        |poincarePrim ωl (cC l) y (b j)| ≤ Mj := by
      intro j
      have hcont_j : ContinuousOn (fun y => poincarePrim ωl (cC l) y (b j)) (Metric.closedBall (cC l) (ρC l)) := by
        unfold poincarePrim
        refine continuousOn_intervalIntegral (F := fun q : E × ℝ =>
          q.2 * ωl (cC l + q.2 • (q.1 - cC l)) (q.1 - cC l) (b j)) ?_
        refine continuousOn_snd.mul (continuousOn_bilin_eval (chartTwoForm_add_left (xC l))
          (chartTwoForm_smul_left (xC l)) (chartTwoForm_skew (xC l)) (M.symp.smooth (xC l))
          (continuousOn_const.add (continuousOn_snd.smul (continuousOn_fst.sub continuousOn_const)))
          (fun q hq => by
            apply hradX_sub (xC l)
            have hr : 0 ≤ q.2 ∧ q.2 ≤ 1 := by simpa [Set.uIcc_of_le zero_le_one] using hq.2
            rw [Metric.mem_closedBall, dist_eq_norm]
            have hdiff : cC l + q.2 • (q.1 - cC l) - cC l = q.2 • (q.1 - cC l) := by abel
            rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
            have h1 : ‖q.1 - cC l‖ ≤ ρC l := by simpa [Metric.mem_closedBall, dist_eq_norm] using hq.1
            calc q.2 * ‖q.1 - cC l‖ ≤ 1 * ‖q.1 - cC l‖ := mul_le_mul_of_nonneg_right hr.2 (norm_nonneg _)
              _ = ‖q.1 - cC l‖ := one_mul _
              _ ≤ ρC l := h1)
          (continuousOn_fst.sub continuousOn_const) continuousOn_const)
      obtain ⟨Mj, hMj⟩ := (isCompact_closedBall (cC l) (ρC l)).exists_bound_of_continuousOn hcont_j
      exact ⟨max Mj 0, le_max_right _ _, fun y hy =>
        (show |poincarePrim ωl (cC l) y (b j)| ≤ Mj by simpa [Real.norm_eq_abs] using hMj y hy).trans (le_max_left _ _)⟩
    choose Mj hMj_nn hMj_le using hbd_j
    refine ⟨(∑ j, ‖coordL j‖ * Mj j) + 1, by
      have hsum_nn : 0 ≤ ∑ j, ‖coordL j‖ * Mj j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (hMj_nn j)
      linarith, fun y hy w => ?_⟩
    rw [hlin y hy w]
    calc |∑ j, coordL j w * poincarePrim ωl (cC l) y (b j)|
        ≤ ∑ j, |coordL j w * poincarePrim ωl (cC l) y (b j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |coordL j w| * |poincarePrim ωl (cC l) y (b j)| := by
          refine Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ j, (‖coordL j‖ * ‖w‖) * Mj j := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul
            (by simpa [Real.norm_eq_abs] using (coordL j).le_opNorm w) (hMj_le j y hy)
            (abs_nonneg _) (by positivity)
      _ = (∑ j, ‖coordL j‖ * Mj j) * ‖w‖ := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_; ring
      _ ≤ ((∑ j, ‖coordL j‖ * Mj j) + 1) * ‖w‖ := by nlinarith [norm_nonneg w]
  choose CPrim hCPrim_pos hCPrim_le using hprim_bound
  -- Step 2: Build the open tube `W_tube ⊆ X × S¹`.
  let Karc : Fin N → Set AN.AngleCircle := fun l =>
    ((↑) : ℝ → AN.AngleCircle) '' Set.Icc (tCut l.val) (tCut (l.val + 1))
  have hKarc_closed : ∀ l : Fin N, IsClosed (Karc l) := fun l =>
    (isCompact_Icc.image QuotientAddGroup.continuous_mk).isClosed
  let UOv : Fin N → Set X := fun l =>
    (φC l).source ∩ (φC l) ⁻¹' Metric.ball (yOv l) (ρOv l)
  have hUOv_open : ∀ l, IsOpen (UOv l) := fun l =>
    (continuousOn_extChartAt (I := 𝓘(ℝ, E)) (xC l)).isOpen_inter_preimage
      (isOpen_extChartAt_source (xC l)) Metric.isOpen_ball
  let W_arc : Fin N → Set (X × AN.AngleCircle) := fun l =>
    (UX (xC l) ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Karc l)ᶜ)
  let W_ov : Fin N → Set (X × AN.AngleCircle) := fun l =>
    (UOv l ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({(tCut l.val : AN.AngleCircle)} : Set AN.AngleCircle)ᶜ)
  let W_tube : Set (X × AN.AngleCircle) := (⋂ l : Fin N, W_arc l) ∩ (⋂ l : Fin N, W_ov l)
  have hW_open : IsOpen W_tube :=
    (isOpen_iInter_of_finite fun l => ((hUX_open (xC l)).prod isOpen_univ).union
      (isOpen_univ.prod (hKarc_closed l).isOpen_compl)).inter
    (isOpen_iInter_of_finite fun l => ((hUOv_open l).prod isOpen_univ).union
      (isOpen_univ.prod isClosed_singleton.isOpen_compl))
  have hγ_in_W : ∀ t : AN.AngleCircle, (γ t, t) ∈ W_tube := by
    intro t
    refine ⟨Set.mem_iInter.mpr fun l => ?_, Set.mem_iInter.mpr fun l => ?_⟩
    · by_cases ht : t ∈ Karc l
      · left
        obtain ⟨r, hr, rfl⟩ := ht
        exact ⟨hxC l r hr, trivial⟩
      · right; exact ⟨trivial, ht⟩
    · by_cases ht : t = (tCut l.val : AN.AngleCircle)
      · left; rw [ht]
        exact ⟨⟨(hcut_in_both l).1.1, Metric.mem_ball_self (hρOv_pos l)⟩, trivial⟩
      · right; exact ⟨trivial, ht⟩
  -- Step 3: Prove zero energy & `s`-independence for any autonomous Floer piece inside `W_tube`.
  refine ⟨W_tube, hW_open, hγ_in_W, ?_⟩
  intro k a i hvm hvp hasym_neg hasym_pos hU_in
  have hline_const : ∀ s : ℝ, a.line.line i s = AN.FloerSimplex.vertex v := by
    intro s
    rw [morseLine_const_of_vertex_eq a.line i (hvm.trans hvp.symm) s, hvm]
  let U : AN.Cylinder → X := a.tree.mainCylinderMap a.building.map i
  let uTS : ℝ × ℝ → X := fun p => U ((p.1 : AN.AngleCircle), p.2)
  let uC : ℂ → X := fun w => U ((w.im : AN.AngleCircle), w.re)
  have hfloerC : IsRescaledFloerOn σ (a.line.line i) 0 1 uC Set.univ :=
    main_equation a.tree a.line a.building.map a.building.map_smooth a.equation i Set.univ
  have huC_smooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ uC :=
    contMDiffOn_univ.mp hfloerC.1
  have huTS_smooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ uTS := by
    have hmap : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.2 : ℂ) + (p.1 : ℂ) * Complex.I) :=
      (Complex.ofRealCLM.contDiff.comp contDiff_snd).add
        ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)
    have heq : uTS = fun p : ℝ × ℝ => uC ((p.2 : ℂ) + (p.1 : ℂ) * Complex.I) := by
      funext ⟨t, s⟩; simp [uTS, uC]
    rw [heq]
    exact huC_smooth.comp hmap.contMDiff
  -- Floer equation in `(t, s)` coordinates at fixed vertex `v`: `vt = J_v vs`.
  let Hv : Hamiltonian M := vertexHamiltonian σ v
  have hPDE : ∀ t s : ℝ,
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => uTS (t', s)) t (1 : ℝ) -
        (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
          (fun y => σ.hamiltonian (AN.FloerSimplex.vertex v) y ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))
          (uTS (t, s)) =
      (σ.almostComplex (AN.FloerSimplex.vertex v)).endo (uTS (t, s))
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' => uTS (t, s')) s (1 : ℝ)) := by
    intro t s
    let w : ℂ := (s : ℂ) + (t : ℂ) * Complex.I
    have hw_re : w.re = s := by simp [w]
    have hw_im : w.im = t := by simp [w]
    have h1 := hfloerC.2 w trivial
    rw [hw_re, hw_im, hline_const s, zero_add, one_mul] at h1
    have hds : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' => uTS (t, s')) s (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w (1 : ℂ) := by
      have hcomp : (fun s' : ℝ => uTS (t, s')) = uC ∘ (fun s' : ℝ => (s' : ℂ) + (t : ℂ) * Complex.I) := by
        funext s'; simp [uTS, uC]
      have h1le : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤)
      have hline_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun s' : ℝ => (s' : ℂ) + (t : ℂ) * Complex.I) s :=
        ((Complex.ofRealCLM.contDiff.add contDiff_const).contMDiff s).mdifferentiableAt h1le
      rw [hcomp, mfderiv_comp s ((huC_smooth w).mdifferentiableAt h1le) hline_md]
      have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun s' : ℝ => (s' : ℂ) + (t : ℂ) * Complex.I) s (1 : ℝ) = (1 : ℂ) := by
        have hh : HasDerivAt (fun s' : ℝ => (s' : ℂ) + (t : ℂ) * Complex.I) (1 : ℂ) s := by
          simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id s)).add_const _
        rw [mfderiv_eq_fderiv]
        change fderiv ℝ (fun s' : ℝ => (s' : ℂ) + (t : ℂ) * Complex.I) s (1 : ℝ) = (1 : ℂ)
        rw [hh.hasFDerivAt.fderiv]
        simp [ContinuousLinearMap.smulRight_apply]
      change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun s' : ℝ => (s' : ℂ) + (t : ℂ) * Complex.I) s (1 : ℝ)) = _
      rw [hd]
    have hdt : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => uTS (t', s)) t (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w Complex.I := by
      have hcomp : (fun t' : ℝ => uTS (t', s)) = uC ∘ (fun t' : ℝ => (s : ℂ) + (t' : ℂ) * Complex.I) := by
        funext t'; simp [uTS, uC]
      have h1le : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤)
      have hline_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t' : ℝ => (s : ℂ) + (t' : ℂ) * Complex.I) t :=
        ((contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)).contMDiff t).mdifferentiableAt h1le
      rw [hcomp, mfderiv_comp t ((huC_smooth w).mdifferentiableAt h1le) hline_md]
      have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t' : ℝ => (s : ℂ) + (t' : ℂ) * Complex.I) t (1 : ℝ) = Complex.I := by
        have hh : HasDerivAt (fun t' : ℝ => (s : ℂ) + (t' : ℂ) * Complex.I) Complex.I t := by
          simpa using (hasDerivAt_const t (s : ℂ)).add
            ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).mul_const Complex.I)
        rw [mfderiv_eq_fderiv]
        change fderiv ℝ (fun t' : ℝ => (s : ℂ) + (t' : ℂ) * Complex.I) t (1 : ℝ) = Complex.I
        rw [hh.hasFDerivAt.fderiv]
        simp [ContinuousLinearMap.smulRight_apply]
      change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t' : ℝ => (s : ℂ) + (t' : ℂ) * Complex.I) t (1 : ℝ)) = _
      rw [hd]
    have hu_eq : uTS (t, s) = uC w := by simp [uTS, uC, w]
    change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => uTS (t', s)) t (1 : ℝ) : E) -
        (1 / (2 * Real.pi)) • (AN.hamiltonianField M.symp
          (fun y => σ.hamiltonian (AN.FloerSimplex.vertex v) y ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))
          (uTS (t, s)) : E) =
      ((σ.almostComplex (AN.FloerSimplex.vertex v)).endo (uTS (t, s))
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' => uTS (t, s')) s (1 : ℝ)) : E)
    rw [hds, hdt, hu_eq, ← h1]
    abel
  -- Express `floerEnergyDensity` as `ω(∂_s u, ∂_t u) + (1/2π) ∂_s(H_v(u, t/2π))`!
  let e : ℝ → ℝ → ℝ := fun t s => AN.floerEnergyDensity σ (a.line.line i) uTS t s
  have he_eq_form : ∀ (l : Fin N) (t s : ℝ), uTS (t, s) ∈ (φC l).source →
      e t s =
        AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega (xC l) (φC l (uTS (t, s)))
          (deriv (fun s' => φC l (uTS (t, s'))) s)
          (deriv (fun t' => φC l (uTS (t', s))) t) +
        (1 / (2 * Real.pi)) *
          deriv (fun s' => Hv.value (uTS (t, s')) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) s := by
    intro l t s hsrc
    let x := uTS (t, s)
    let J := (σ.almostComplex (AN.FloerSimplex.vertex v)).endo x
    let vs : TangentSpace 𝓘(ℝ, E) x := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' => uTS (t, s')) s (1 : ℝ)
    let vt : TangentSpace 𝓘(ℝ, E) x := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => uTS (t', s)) t (1 : ℝ) -
      (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
        (fun y => σ.hamiltonian (AN.FloerSimplex.vertex v) y ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) x
    have hvt_eq : vt = J vs := hPDE t s
    have hcomp_v := (σ.compatible v).2 x vs (J vs)
    rw [(σ.almostComplex (AN.FloerSimplex.vertex v)).sq x vs, map_neg, M.symp.skew x (J vs) vs, neg_neg] at hcomp_v
    have he_val : e t s = M.symp.omega x vs (J vs) := by
      dsimp only [e]; unfold AN.floerEnergyDensity
      rw [hline_const s]
      change (M.symp.omega x vs (J vs) + M.symp.omega x vt (J vt)) / 2 = _
      rw [hvt_eq, (σ.almostComplex (AN.FloerSimplex.vertex v)).sq x vs, map_neg,
          M.symp.skew x (J vs) vs, neg_neg]
      ring
    rw [he_val, ← hvt_eq]
    dsimp only [vt]
    rw [map_sub, _root_.map_smul, smul_eq_mul, M.symp.skew x vs (AN.hamiltonianField M.symp _ x),
        AN.hamiltonianField_spec]
    -- Identify `ω(vs, ∂_t u)` with `chartTwoForm` and `dH(vs)` with `deriv (s' ↦ Hv(u(t, s'), t/2π)) s`.
    have hφ_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (φC l) x :=
      mdifferentiableAt_extChartAt (by simpa [φC, extChartAt_source] using hsrc)
    have hψ_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (φC l).symm (φC l x) :=
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) (xC l)).contMDiffAt
        ((isOpen_extChartAt_target (xC l)).mem_nhds ((φC l).map_source hsrc))).mdifferentiableAt (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
    have hid : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φC l).symm (φC l x)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φC l) x) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x) := by
      rw [← mfderiv_comp x hψ_md hφ_md]
      have hev : ((φC l).symm ∘ (φC l)) =ᶠ[𝓝 x] id := by
        filter_upwards [(isOpen_extChartAt_source (xC l)).mem_nhds hsrc] with z hz
        exact (φC l).left_inv hz
      rw [hev.mfderiv_eq, mfderiv_id]
    have hus_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' => uTS (t, s')) s :=
      (huTS_smooth.comp ((contDiff_const.prod contDiff_id).contMDiff) s).mdifferentiableAt (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
    have hut_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => uTS (t', s)) t :=
      (huTS_smooth.comp ((contDiff_id.prod contDiff_const).contMDiff) t).mdifferentiableAt (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
    have hd_s : deriv (fun s' => φC l (uTS (t, s'))) s = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φC l) x vs := by
      have h1 := mfderiv_comp s hφ_md hus_md
      have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ((φC l) ∘ fun s' => uTS (t, s')) s (1 : ℝ) =
          deriv (fun s' => φC l (uTS (t, s'))) s := by
        rw [mfderiv_eq_fderiv]; exact (fderiv_deriv (f := fun s' => φC l (uTS (t, s')))).symm
      rw [← h2, h1]; rfl
    have hd_t : deriv (fun t' => φC l (uTS (t', s))) t =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φC l) x (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => uTS (t', s)) t (1 : ℝ)) := by
      have h1 := mfderiv_comp t hφ_md hut_md
      have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ((φC l) ∘ fun t' => uTS (t', s)) t (1 : ℝ) =
          deriv (fun t' => φC l (uTS (t', s))) t := by
        rw [mfderiv_eq_fderiv]; exact (fderiv_deriv (f := fun t' => φC l (uTS (t', s)))).symm
      rw [← h2, h1]; rfl
    have hω_eq : M.symp.omega x vs (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => uTS (t', s)) t (1 : ℝ)) =
        AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega (xC l) (φC l x)
          (deriv (fun s' => φC l (uTS (t, s'))) s)
          (deriv (fun t' => φC l (uTS (t', s))) t) := by
      unfold AN.chartTwoForm
      dsimp only [φC]
      rw [mfderivWithin_of_isOpen (isOpen_extChartAt_target (xC l)) ((φC l).map_source hsrc),
          (φC l).left_inv hsrc, hd_s, hd_t]
      have h1 := DFunLike.congr_fun hid vs
      have h2 := DFunLike.congr_fun hid (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => uTS (t', s)) t (1 : ℝ))
      change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φC l).symm (φC l x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φC l) x vs) = vs at h1
      change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φC l).symm (φC l x)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φC l) x (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => uTS (t', s)) t (1 : ℝ))) =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => uTS (t', s)) t (1 : ℝ) at h2
      exact congrArg₂ (fun a b => M.symp.omega x a b) h1.symm h2.symm
    have hdH_eq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
          (fun y => σ.hamiltonian (AN.FloerSimplex.vertex v) y ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) x vs =
        deriv (fun s' => Hv.value (uTS (t, s')) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) s := by
      have hH_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
          (fun y => Hv.value y ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) x :=
        ((Hv.smooth.comp (contMDiff_id.prod_mk contMDiff_const)) x).mdifferentiableAt (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
      have h1 := mfderiv_comp s hH_md hus_md
      have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
            ((fun y => Hv.value y ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) ∘ fun s' => uTS (t, s')) s (1 : ℝ) =
          deriv (fun s' => Hv.value (uTS (t, s')) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) s := by
        rw [mfderiv_eq_fderiv]; exact (fderiv_deriv (f := fun s' => Hv.value (uTS (t, s')) _)).symm
      rw [← h2, h1]; rfl
    rw [hω_eq, hdH_eq]; ring
  -- Tube membership for `uTS` on each subinterval and each cut!
  have hu_in_arc : ∀ (l : Fin N) (t : ℝ) (s : ℝ), t ∈ Set.Icc (tCut l.val) (tCut (l.val + 1)) →
      uTS (t, s) ∈ UX (xC l) := by
    intro l t s ht
    have h1 := Set.mem_iInter.mp (hU_in (t : AN.AngleCircle) s).1 l
    rcases h1 with ⟨hx, _⟩ | ⟨_, hnot⟩
    · exact hx
    · exact absurd ⟨t, ht, rfl⟩ hnot
  have hu_in_ov : ∀ (l : Fin N) (s : ℝ), uTS (tCut l.val, s) ∈ UOv l := by
    intro l s
    have h1 := Set.mem_iInter.mp (hU_in (tCut l.val : AN.AngleCircle) s).2 l
    rcases h1 with ⟨hx, _⟩ | ⟨_, hnot⟩
    · exact hx
    · exact absurd rfl hnot
  -- Continuity of `e` on `ℝ × ℝ` (using local chart expression on open neighborhoods).
  have he_cont : Continuous (Function.uncurry e) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t₀, s₀⟩
    let x₀ := uTS (t₀, s₀)
    -- Use `extChartAt x₀` to express `e` continuously on `uTS ⁻¹' (extChartAt x₀).source`.
    let φ₀ := extChartAt 𝓘(ℝ, E) x₀
    let O : Set (ℝ × ℝ) := uTS ⁻¹' φ₀.source
    have hO_open : IsOpen O := (isOpen_extChartAt_source x₀).preimage huTS_smooth.continuous
    have hp₀ : (t₀, s₀) ∈ O := mem_extChartAt_source x₀
    have hφu_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => φ₀ (uTS p)) O := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := x₀)).comp huTS_smooth.contMDiffOn
        (fun _ hp => by simpa [O, φ₀, extChartAt_source] using hp)
    have hHu_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Hv.value (uTS p) ((p.1 / (2 * Real.pi) : ℝ) : AN.FloerTime)) := by
      rw [← contMDiff_iff_contDiff]
      have harg : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞
          (fun p : ℝ × ℝ => (uTS p, p.1 / (2 * Real.pi))) :=
        huTS_smooth.prod_mk ((contDiff_fst.div_const (2 * Real.pi)).contMDiff)
      exact Hv.smooth.comp harg
    have hce : ContinuousOn (fun p : ℝ × ℝ =>
          AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega x₀ (φ₀ (uTS p))
            (fderiv ℝ (fun q => φ₀ (uTS q)) p (0, 1))
            (fderiv ℝ (fun q => φ₀ (uTS q)) p (1, 0)) +
          (1 / (2 * Real.pi)) *
            fderiv ℝ (fun q : ℝ × ℝ => Hv.value (uTS q) ((q.1 / (2 * Real.pi) : ℝ) : AN.FloerTime)) p (0, 1)) O := by
      refine (continuousOn_bilin_eval (chartTwoForm_add_left x₀) (chartTwoForm_smul_left x₀)
        (chartTwoForm_skew x₀) (M.symp.smooth x₀) hφu_cd.continuousOn
        (fun p hp => φ₀.map_source hp)
        ((ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
          (hφu_cd.continuousOn_fderiv_of_isOpen hO_open (by simp)))
        ((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
          (hφu_cd.continuousOn_fderiv_of_isOpen hO_open (by simp)))).add ?_
      exact continuousOn_const.mul ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
        (hHu_cd.continuous_fderiv (by simp)).continuousOn)
    have hev : (fun p : ℝ × ℝ => e p.1 p.2) =ᶠ[𝓝 (t₀, s₀)]
        fun p : ℝ × ℝ =>
          AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega x₀ (φ₀ (uTS p))
            (fderiv ℝ (fun q => φ₀ (uTS q)) p (0, 1))
            (fderiv ℝ (fun q => φ₀ (uTS q)) p (1, 0)) +
          (1 / (2 * Real.pi)) *
            fderiv ℝ (fun q : ℝ × ℝ => Hv.value (uTS q) ((q.1 / (2 * Real.pi) : ℝ) : AN.FloerTime)) p (0, 1) := by
      filter_upwards [hO_open.mem_nhds hp₀] with ⟨t, s⟩ hp
      -- Same computation as `he_eq_form` in chart `φ₀`!
      let x := uTS (t, s)
      let J := (σ.almostComplex (AN.FloerSimplex.vertex v)).endo x
      let vs := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' => uTS (t, s')) s (1 : ℝ)
      let vt := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => uTS (t', s)) t (1 : ℝ) -
        (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
          (fun y => σ.hamiltonian (AN.FloerSimplex.vertex v) y ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) x
      have hvt_eq : vt = J vs := hPDE t s
      have he_val : e t s = M.symp.omega x vs vt := by
        dsimp only [e]; unfold AN.floerEnergyDensity; rw [hline_const s]
        change (M.symp.omega x vs (J vs) + M.symp.omega x vt (J vt)) / 2 = M.symp.omega x vs vt
        rw [hvt_eq, (σ.almostComplex (AN.FloerSimplex.vertex v)).sq x vs, map_neg,
            M.symp.skew x (J vs) vs, neg_neg]; ring
      rw [he_val]; dsimp only [vt]
      rw [map_sub, _root_.map_smul, smul_eq_mul, M.symp.skew x vs (AN.hamiltonianField M.symp _ x),
          AN.hamiltonianField_spec]
      have hφ_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ₀ x :=
        mdifferentiableAt_extChartAt (by simpa [O, φ₀, extChartAt_source] using hp)
      have hψ_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ₀.symm (φ₀ x) :=
        ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀).contMDiffAt
          ((isOpen_extChartAt_target x₀).mem_nhds (φ₀.map_source hp))).mdifferentiableAt (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
      have hid : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ₀.symm (φ₀ x)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ₀ x) =
          ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x) := by
        rw [← mfderiv_comp x hψ_md hφ_md]
        have hev' : (φ₀.symm ∘ φ₀) =ᶠ[𝓝 x] id := by
          filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hp] with z hz; exact φ₀.left_inv hz
        rw [hev'.mfderiv_eq, mfderiv_id]
      have hfd_φ : DifferentiableAt ℝ (fun q : ℝ × ℝ => φ₀ (uTS q)) (t, s) :=
        (hφu_cd.contDiffAt (hO_open.mem_nhds hp)).differentiableAt (by simp)
      have hus_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' => uTS (t, s')) s :=
        (huTS_smooth.comp ((contDiff_const.prod contDiff_id).contMDiff) s).mdifferentiableAt (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
      have hut_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => uTS (t', s)) t :=
        (huTS_smooth.comp ((contDiff_id.prod contDiff_const).contMDiff) t).mdifferentiableAt (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
      have hd_s : fderiv ℝ (fun q => φ₀ (uTS q)) (t, s) (0, 1) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ₀ x vs := by
        have h1 := (hfd_φ.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_pair_right t s)).deriv
        change deriv (fun s' => φ₀ (uTS (t, s'))) s = fderiv ℝ (fun q => φ₀ (uTS q)) (t, s) (0, 1) at h1
        rw [← h1]
        have h2 := mfderiv_comp s hφ_md hus_md
        have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (φ₀ ∘ fun s' => uTS (t, s')) s (1 : ℝ) =
            deriv (fun s' => φ₀ (uTS (t, s'))) s := by
          rw [mfderiv_eq_fderiv]; exact (fderiv_deriv (f := fun s' => φ₀ (uTS (t, s')))).symm
        rw [← h3, h2]; rfl
      have hd_t : fderiv ℝ (fun q => φ₀ (uTS q)) (t, s) (1, 0) =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ₀ x (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => uTS (t', s)) t (1 : ℝ)) := by
        have h1 := (hfd_φ.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pair_left t s)).deriv
        change deriv (fun t' => φ₀ (uTS (t', s))) t = fderiv ℝ (fun q => φ₀ (uTS q)) (t, s) (1, 0) at h1
        rw [← h1]
        have h2 := mfderiv_comp t hφ_md hut_md
        have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (φ₀ ∘ fun t' => uTS (t', s)) t (1 : ℝ) =
            deriv (fun t' => φ₀ (uTS (t', s))) t := by
          rw [mfderiv_eq_fderiv]; exact (fderiv_deriv (f := fun t' => φ₀ (uTS (t', s)))).symm
        rw [← h3, h2]; rfl
      have hω_eq : M.symp.omega x vs (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => uTS (t', s)) t (1 : ℝ)) =
          AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega x₀ (φ₀ x)
            (fderiv ℝ (fun q => φ₀ (uTS q)) (t, s) (0, 1))
            (fderiv ℝ (fun q => φ₀ (uTS q)) (t, s) (1, 0)) := by
        unfold AN.chartTwoForm
        dsimp only [φ₀]
        rw [mfderivWithin_of_isOpen (isOpen_extChartAt_target x₀) (φ₀.map_source hp),
            φ₀.left_inv hp, hd_s, hd_t]
        have h1 := DFunLike.congr_fun hid vs
        have h2 := DFunLike.congr_fun hid (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => uTS (t', s)) t (1 : ℝ))
        change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ₀.symm (φ₀ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ₀ x vs) = vs at h1
        change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ₀.symm (φ₀ x)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ₀ x (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => uTS (t', s)) t (1 : ℝ))) =
            mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => uTS (t', s)) t (1 : ℝ) at h2
        exact congrArg₂ (fun a b => M.symp.omega x a b) h1.symm h2.symm
      have hdH_eq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
            (fun y => σ.hamiltonian (AN.FloerSimplex.vertex v) y ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) x vs =
          fderiv ℝ (fun q : ℝ × ℝ => Hv.value (uTS q) ((q.1 / (2 * Real.pi) : ℝ) : AN.FloerTime)) (t, s) (0, 1) := by
        have hH_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
            (fun y => Hv.value y ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) x :=
          ((Hv.smooth.comp (contMDiff_id.prod_mk contMDiff_const)) x).mdifferentiableAt (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
        have h1 := mfderiv_comp s hH_md hus_md
        have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
              ((fun y => Hv.value y ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) ∘ fun s' => uTS (t, s')) s (1 : ℝ) =
            deriv (fun s' => Hv.value (uTS (t, s')) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) s := by
          rw [mfderiv_eq_fderiv]; exact (fderiv_deriv (f := fun s' => Hv.value (uTS (t, s')) _)).symm
        have h3 := (((hHu_cd.differentiable (by simp)) (t, s)).hasFDerivAt.comp_hasDerivAt s
          (hasDerivAt_pair_right t s)).deriv
        change deriv (fun s' => Hv.value (uTS (t, s')) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) s =
          fderiv ℝ (fun q : ℝ × ℝ => Hv.value (uTS q) ((q.1 / (2 * Real.pi) : ℝ) : AN.FloerTime)) (t, s) (0, 1) at h3
        rw [← h3, ← h2, h1]; rfl
      rw [hω_eq, hdH_eq]; ring
    exact (hce.continuousAt (hO_open.mem_nhds hp₀)).congr hev.symm
  -- Step 4: Global Stokes identity on `[0, 2π] × [a₀, b₀]` for ANY `a₀ ≤ b₀`!
  let Xchart : Fin N → ℝ → E → E := fun l t y =>
    (1 / (2 * Real.pi)) • GlobalFlow.chartHamField M Hv (xC l) (t / (2 * Real.pi), y)
  let Bterm : Fin N → ℝ → ℝ → ℝ := fun l t s =>
    poincarePrim (AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega (xC l)) (cC l)
      (φC l (uTS (t, s))) (Xchart l t (φC l (uTS (t, s)))) +
    (1 / (2 * Real.pi)) * Hv.value (uTS (t, s)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)
  let Rterm : Fin N → ℝ → ℝ → ℝ := fun l t s =>
    poincarePrim (AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega (xC l)) (cC l)
      (φC l (uTS (t, s))) (deriv (fun t' => φC l (uTS (t', s))) t - Xchart l t (φC l (uTS (t, s))))
  have hGlobalStokes : ∀ a₀ b₀ : ℝ,
      (∫ t in (0 : ℝ)..(2 * Real.pi), ∫ s in a₀..b₀, e t s) =
      (∑ l : Fin N, ∫ t in (tCut l.val)..(tCut (l.val + 1)), (Bterm l t b₀ - Bterm l t a₀)) +
      (∑ l : Fin N, ∫ t in (tCut l.val)..(tCut (l.val + 1)), (Rterm l t b₀ - Rterm l t a₀)) +
      (∑ l : Fin N, (fOv l (φC l (uTS (tCut l.val, b₀))) - fOv l (φC l (uTS (tCut l.val, a₀))))) := by
    intro a₀ b₀
    -- Partition `[0, 2π]` into `[tCut l, tCut (l+1)]`.
    have hsplit : (∫ t in (0 : ℝ)..(2 * Real.pi), ∫ s in a₀..b₀, e t s) =
        ∑ l : Fin N, ∫ t in (tCut l.val)..(tCut (l.val + 1)), ∫ s in a₀..b₀, e t s := by
      rw [← htCut_0, ← htCut_N]
      have hcont_t : Continuous (fun t => ∫ s in a₀..b₀, e t s) := by
        rw [continuous_iff_continuousOn_univ]
        exact continuousOn_intervalIntegral he_cont.continuousOn
      rw [Fin.sum_univ_eq_sum_range (fun k => ∫ t in (tCut k)..(tCut (k + 1)), ∫ s in a₀..b₀, e t s) N]
      exact (intervalIntegral.sum_integral_adjacent_intervals (fun l _ => hcont_t.intervalIntegrable _ _)).symm
    rw [hsplit]
    -- Apply `stokes_ball_rect` + Hamiltonian FTC on each piece `l : Fin N`.
    have hpiece : ∀ l : Fin N,
        (∫ t in (tCut l.val)..(tCut (l.val + 1)), ∫ s in a₀..b₀, e t s) =
        (∫ t in (tCut l.val)..(tCut (l.val + 1)), (Bterm l t b₀ - Bterm l t a₀)) +
        (∫ t in (tCut l.val)..(tCut (l.val + 1)), (Rterm l t b₀ - Rterm l t a₀)) -
        (∫ s in a₀..b₀,
          (poincarePrim (AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega (xC l)) (cC l)
              (φC l (uTS (tCut (l.val + 1), s))) (deriv (fun s' => φC l (uTS (tCut (l.val + 1), s'))) s) -
           poincarePrim (AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega (xC l)) (cC l)
              (φC l (uTS (tCut l.val, s))) (deriv (fun s' => φC l (uTS (tCut l.val, s'))) s))) := by
      intro l
      let Ωl : Set (ℝ × ℝ) := uTS ⁻¹' UX (xC l)
      have hΩl_open : IsOpen Ωl := (hUX_open (xC l)).preimage huTS_smooth.continuous
      have hRect_l : Set.uIcc (tCut l.val) (tCut (l.val + 1)) ×ˢ Set.uIcc a₀ b₀ ⊆ Ωl := by
        rintro ⟨t, s⟩ ⟨ht, _⟩
        rw [Set.uIcc_of_le (htCut_mono l)] at ht
        exact hu_in_arc l t s ht
      have hu_l_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => φC l (uTS p)) Ωl := by
        rw [← contMDiffOn_iff_contDiffOn]
        exact (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := xC l)).comp
          huTS_smooth.contMDiffOn (fun p hp => by simpa [φC, extChartAt_source] using hp.1)
      have hS := stokes_ball_rect (isOpen_extChartAt_target (xC l))
        (Metric.ball_subset_closedBall.trans (hradX_sub (xC l)))
        (chartTwoForm_add_left (xC l)) (chartTwoForm_smul_left (xC l)) (chartTwoForm_skew (xC l))
        (M.symp.smooth (xC l)) (M.symp.closed (xC l))
        hΩl_open hRect_l hu_l_cd (fun p hp => hp.2)
      -- Hamiltonian FTC on `[tCut l, tCut (l+1)] × [a₀, b₀]`.
      have hHu_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Hv.value (uTS p) ((p.1 / (2 * Real.pi) : ℝ) : AN.FloerTime)) := by
        rw [← contMDiff_iff_contDiff]
        exact Hv.smooth.comp (huTS_smooth.prod_mk ((contDiff_fst.div_const (2 * Real.pi)).contMDiff))
      have hH_ftc : ∀ t ∈ Set.uIcc (tCut l.val) (tCut (l.val + 1)),
          (∫ s in a₀..b₀, (1 / (2 * Real.pi)) *
            deriv (fun s' => Hv.value (uTS (t, s')) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) s) =
          (1 / (2 * Real.pi)) * Hv.value (uTS (t, b₀)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) -
          (1 / (2 * Real.pi)) * Hv.value (uTS (t, a₀)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) := by
        intro t _
        rw [intervalIntegral.integral_const_mul]
        have hd_s : ∀ s ∈ Set.uIcc a₀ b₀,
            HasDerivAt (fun s' => Hv.value (uTS (t, s')) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))
              (deriv (fun s' => Hv.value (uTS (t, s')) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) s) s :=
          fun s _ => ((hHu_cd.comp (contDiff_const.prod contDiff_id)).differentiable (by simp) s).hasDerivAt
        have hint : IntervalIntegrable (fun s => deriv (fun s' => Hv.value (uTS (t, s')) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) s) volume a₀ b₀ :=
          ((hHu_cd.comp (contDiff_const.prod contDiff_id)).continuous_deriv (by simp)).intervalIntegrable _ _
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_s hint]; ring
      -- Split `∫_t ∫_s e t s` into `hS + ∫_t hH_ftc`.
      have hsum_int : (∫ t in (tCut l.val)..(tCut (l.val + 1)), ∫ s in a₀..b₀, e t s) =
          (∫ t in (tCut l.val)..(tCut (l.val + 1)), ∫ s in a₀..b₀,
            AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega (xC l) (φC l (uTS (t, s)))
              (deriv (fun s' => φC l (uTS (t, s'))) s) (deriv (fun t' => φC l (uTS (t', s))) t)) +
          (∫ t in (tCut l.val)..(tCut (l.val + 1)),
            ((1 / (2 * Real.pi)) * Hv.value (uTS (t, b₀)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) -
             (1 / (2 * Real.pi)) * Hv.value (uTS (t, a₀)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))) := by
        have hint1 : IntervalIntegrable (fun t => ∫ s in a₀..b₀,
            AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega (xC l) (φC l (uTS (t, s)))
              (deriv (fun s' => φC l (uTS (t, s'))) s) (deriv (fun t' => φC l (uTS (t', s))) t))
            volume (tCut l.val) (tCut (l.val + 1)) := by
          have hcont : ContinuousOn (fun p : ℝ × ℝ =>
              AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega (xC l) (φC l (uTS p))
                (deriv (fun s' => φC l (uTS (p.1, s'))) p.2) (deriv (fun t' => φC l (uTS (t', p.2))) p.1))
              (Set.uIcc (tCut l.val) (tCut (l.val + 1)) ×ˢ Set.uIcc a₀ b₀) := by
            have hfd_s : EqOn (fun p : ℝ × ℝ => deriv (fun s' => φC l (uTS (p.1, s'))) p.2)
                (fun p => fderiv ℝ (fun q => φC l (uTS q)) p (0, 1)) Ωl := fun p hp => by
              have h := (((hu_l_cd.contDiffAt (hΩl_open.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.2
                (hasDerivAt_pair_right p.1 p.2)).deriv
              exact h
            have hfd_t : EqOn (fun p : ℝ × ℝ => deriv (fun t' => φC l (uTS (t', p.2))) p.1)
                (fun p => fderiv ℝ (fun q => φC l (uTS q)) p (1, 0)) Ωl := fun p hp => by
              have h := (((hu_l_cd.contDiffAt (hΩl_open.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.1
                (hasDerivAt_pair_left p.1 p.2)).deriv
              exact h
            exact (continuousOn_bilin_eval (chartTwoForm_add_left (xC l)) (chartTwoForm_smul_left (xC l))
              (chartTwoForm_skew (xC l)) (M.symp.smooth (xC l)) hu_l_cd.continuousOn
              (fun p hp => (φC l).map_source hp.1)
              (((ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
                (hu_l_cd.continuousOn_fderiv_of_isOpen hΩl_open (by simp))).congr (fun p hp => hfd_s hp))
              (((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
                (hu_l_cd.continuousOn_fderiv_of_isOpen hΩl_open (by simp))).congr (fun p hp => hfd_t hp))).mono hRect_l
          exact (continuousOn_intervalIntegral hcont).intervalIntegrable
        have hint2 : IntervalIntegrable (fun t =>
            (1 / (2 * Real.pi)) * Hv.value (uTS (t, b₀)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) -
            (1 / (2 * Real.pi)) * Hv.value (uTS (t, a₀)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))
            volume (tCut l.val) (tCut (l.val + 1)) :=
          ((continuous_const.mul (hHu_cd.continuous.comp (continuous_id.prod_mk continuous_const))).sub
           (continuous_const.mul (hHu_cd.continuous.comp (continuous_id.prod_mk continuous_const)))).intervalIntegrable _ _
        rw [← intervalIntegral.integral_add hint1 hint2]
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [← hH_ftc t ht]
        have hint_a : IntervalIntegrable (fun s =>
            AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega (xC l) (φC l (uTS (t, s)))
              (deriv (fun s' => φC l (uTS (t, s'))) s) (deriv (fun t' => φC l (uTS (t', s))) t))
            volume a₀ b₀ := by
          have hfd_s : EqOn (fun p : ℝ × ℝ => deriv (fun s' => φC l (uTS (p.1, s'))) p.2)
              (fun p => fderiv ℝ (fun q => φC l (uTS q)) p (0, 1)) Ωl := fun p hp => by
            have h := (((hu_l_cd.contDiffAt (hΩl_open.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.2
              (hasDerivAt_pair_right p.1 p.2)).deriv
            exact h
          have hfd_t : EqOn (fun p : ℝ × ℝ => deriv (fun t' => φC l (uTS (t', p.2))) p.1)
              (fun p => fderiv ℝ (fun q => φC l (uTS q)) p (1, 0)) Ωl := fun p hp => by
            have h := (((hu_l_cd.contDiffAt (hΩl_open.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.1
              (hasDerivAt_pair_left p.1 p.2)).deriv
            exact h
          have hc := (continuousOn_bilin_eval (chartTwoForm_add_left (xC l)) (chartTwoForm_smul_left (xC l))
            (chartTwoForm_skew (xC l)) (M.symp.smooth (xC l)) hu_l_cd.continuousOn
            (fun p hp => (φC l).map_source hp.1)
            (((ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
              (hu_l_cd.continuousOn_fderiv_of_isOpen hΩl_open (by simp))).congr (fun p hp => hfd_s hp))
            (((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
              (hu_l_cd.continuousOn_fderiv_of_isOpen hΩl_open (by simp))).congr (fun p hp => hfd_t hp))).mono hRect_l
          exact (hc.comp (continuousOn_const.prod continuousOn_id) (fun s hs => ⟨ht, hs⟩)).intervalIntegrable
        have hint_b : IntervalIntegrable (fun s => (1 / (2 * Real.pi)) *
            deriv (fun s' => Hv.value (uTS (t, s')) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) s) volume a₀ b₀ :=
          ((hHu_cd.comp (contDiff_const.prod contDiff_id)).continuous_deriv (by simp)).intervalIntegrable a₀ b₀ |>.const_mul _
        rw [← intervalIntegral.integral_add hint_a hint_b]
        refine intervalIntegral.integral_congr fun s hs => he_eq_form l t s (hRect_l ⟨ht, hs⟩).1
      -- Split `poincarePrim (∂_t u_l)` into `poincarePrim (Xchart) + poincarePrim (∂_t u_l - Xchart)`.
      have hpp_add : ∀ s_fix ∈ Set.uIcc a₀ b₀, ∀ t ∈ Set.uIcc (tCut l.val) (tCut (l.val + 1)),
          poincarePrim (AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega (xC l)) (cC l)
              (φC l (uTS (t, s_fix))) (deriv (fun t' => φC l (uTS (t', s_fix))) t) +
            (1 / (2 * Real.pi)) * Hv.value (uTS (t, s_fix)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) =
          Bterm l t s_fix + Rterm l t s_fix := by
        intro s_fix hsf t ht
        have hmem := hRect_l (show (t, s_fix) ∈ _ from ⟨ht, hsf⟩)
        have hsplit_pp : ∀ v₁ v₂ : E,
            poincarePrim (AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega (xC l)) (cC l) (φC l (uTS (t, s_fix))) (v₁ + v₂) =
            poincarePrim (AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega (xC l)) (cC l) (φC l (uTS (t, s_fix))) v₁ +
            poincarePrim (AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega (xC l)) (cC l) (φC l (uTS (t, s_fix))) v₂ := by
          intro v₁ v₂
          have hint_v : ∀ v' : E, IntervalIntegrable
              (fun r => r * AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega (xC l)
                (cC l + r • (φC l (uTS (t, s_fix)) - cC l)) (φC l (uTS (t, s_fix)) - cC l) v') volume 0 1 := by
            intro v'
            exact (continuousOn_id.mul (continuousOn_bilin_eval (chartTwoForm_add_left (xC l))
              (chartTwoForm_smul_left (xC l)) (chartTwoForm_skew (xC l)) (M.symp.smooth (xC l))
              (continuousOn_const.add (continuousOn_id.smul continuousOn_const))
              (fun r hr => by
                apply (Metric.ball_subset_closedBall.trans (hradX_sub (xC l)))
                rw [Set.uIcc_of_le zero_le_one] at hr
                rw [Metric.mem_ball, dist_eq_norm]
                dsimp only [id, cC, ρC]
                have hdiff : φC l (xC l) + r • (φC l (uTS (t, s_fix)) - φC l (xC l)) - φC l (xC l) =
                    r • (φC l (uTS (t, s_fix)) - φC l (xC l)) := by abel
                rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
                have h1 : ‖φC l (uTS (t, s_fix)) - φC l (xC l)‖ < radX (xC l) := by
                  simpa [Metric.mem_ball, dist_eq_norm, cC, ρC] using hmem.2
                calc r * ‖φC l (uTS (t, s_fix)) - φC l (xC l)‖ ≤ 1 * ‖φC l (uTS (t, s_fix)) - φC l (xC l)‖ :=
                      mul_le_mul_of_nonneg_right hr.2 (norm_nonneg _)
                  _ = ‖φC l (uTS (t, s_fix)) - φC l (xC l)‖ := one_mul _
                  _ < radX (xC l) := h1)
              continuousOn_const continuousOn_const)).intervalIntegrable
          dsimp only [poincarePrim]
          rw [← intervalIntegral.integral_add (hint_v v₁) (hint_v v₂)]
          refine intervalIntegral.integral_congr fun r _ => ?_
          rw [bilin_add_right (chartTwoForm_add_left (xC l)) (chartTwoForm_skew (xC l))]; ring
        have hdecomp : deriv (fun t' => φC l (uTS (t', s_fix))) t =
            Xchart l t (φC l (uTS (t, s_fix))) +
            (deriv (fun t' => φC l (uTS (t', s_fix))) t - Xchart l t (φC l (uTS (t, s_fix)))) := by abel
        dsimp only [Bterm, Rterm]
        conv_lhs => rw [hdecomp, hsplit_pp]
        ring
      -- Integrability of `Bterm` and `Rterm` on `[tCut l, tCut (l+1)]`.
      have hBR_int : ∀ s_fix ∈ Set.uIcc a₀ b₀,
          IntervalIntegrable (fun t => Bterm l t s_fix) volume (tCut l.val) (tCut (l.val + 1)) ∧
          IntervalIntegrable (fun t => Rterm l t s_fix) volume (tCut l.val) (tCut (l.val + 1)) := by
        intro s_fix hsf
        have hpp_c := hpp_ball_cont l
        have hu_t_c : ContinuousOn (fun t => φC l (uTS (t, s_fix))) (Set.uIcc (tCut l.val) (tCut (l.val + 1))) :=
          hu_l_cd.continuousOn.comp (continuousOn_id.prod continuousOn_const) (fun t ht => hRect_l ⟨ht, hsf⟩)
        have hX_c : ContinuousOn (fun t => Xchart l t (φC l (uTS (t, s_fix)))) (Set.uIcc (tCut l.val) (tCut (l.val + 1))) :=
          continuousOn_const.smul ((GlobalFlow.contDiffOn_chartHamField M Hv (xC l)).continuousOn.comp
            ((continuousOn_id.div_const (2 * Real.pi)).prod hu_t_c)
            (fun t ht => ⟨trivial, (φC l).map_source (hRect_l ⟨ht, hsf⟩).1⟩))
        have hdt_c : ContinuousOn (fun t => deriv (fun t' => φC l (uTS (t', s_fix))) t)
            (Set.uIcc (tCut l.val) (tCut (l.val + 1))) := by
          have hfd_t : EqOn (fun t => deriv (fun t' => φC l (uTS (t', s_fix))) t)
              (fun t => fderiv ℝ (fun q => φC l (uTS q)) (t, s_fix) (1, 0))
              (Set.uIcc (tCut l.val) (tCut (l.val + 1))) := fun t ht =>
            (((hu_l_cd.contDiffAt (hΩl_open.mem_nhds (hRect_l ⟨ht, hsf⟩))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
              (hasDerivAt_pair_left t s_fix)).deriv
          exact (((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
            (hu_l_cd.continuousOn_fderiv_of_isOpen hΩl_open (by simp))).comp
              (continuousOn_id.prod continuousOn_const) (fun t ht => hRect_l ⟨ht, hsf⟩)).congr
              (fun t ht => hfd_t ht)
        refine ⟨?_, ?_⟩
        · exact ((hpp_c.comp (hu_t_c.prod hX_c) (fun t ht => ⟨(hRect_l ⟨ht, hsf⟩).2, trivial⟩)).add
            (continuousOn_const.mul (hHu_cd.continuous.comp (continuous_id.prod_mk continuous_const)).continuousOn)).intervalIntegrable
        · exact (hpp_c.comp (hu_t_c.prod (hdt_c.sub hX_c))
            (fun t ht => ⟨(hRect_l ⟨ht, hsf⟩).2, trivial⟩)).intervalIntegrable
      obtain ⟨hBb, hRb⟩ := hBR_int b₀ Set.right_mem_uIcc
      obtain ⟨hBa, hRa⟩ := hBR_int a₀ Set.left_mem_uIcc
      rw [hsum_int, hS]
      have htop_eq :
          (∫ t in (tCut l.val)..(tCut (l.val + 1)),
            (poincarePrim (AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega (xC l)) (cC l)
                (φC l (uTS (t, b₀))) (deriv (fun t' => φC l (uTS (t', b₀))) t) -
             poincarePrim (AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega (xC l)) (cC l)
                (φC l (uTS (t, a₀))) (deriv (fun t' => φC l (uTS (t', a₀))) t))) +
          (∫ t in (tCut l.val)..(tCut (l.val + 1)),
            ((1 / (2 * Real.pi)) * Hv.value (uTS (t, b₀)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) -
             (1 / (2 * Real.pi)) * Hv.value (uTS (t, a₀)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))) =
          (∫ t in (tCut l.val)..(tCut (l.val + 1)), (Bterm l t b₀ - Bterm l t a₀)) +
          (∫ t in (tCut l.val)..(tCut (l.val + 1)), (Rterm l t b₀ - Rterm l t a₀)) := by
        have hint_top1 : IntervalIntegrable (fun t =>
            poincarePrim (AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega (xC l)) (cC l)
                (φC l (uTS (t, b₀))) (deriv (fun t' => φC l (uTS (t', b₀))) t) -
             poincarePrim (AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega (xC l)) (cC l)
                (φC l (uTS (t, a₀))) (deriv (fun t' => φC l (uTS (t', a₀))) t))
            volume (tCut l.val) (tCut (l.val + 1)) := by
          have hint_H : IntervalIntegrable (fun t =>
              (1 / (2 * Real.pi)) * Hv.value (uTS (t, b₀)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) -
              (1 / (2 * Real.pi)) * Hv.value (uTS (t, a₀)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))
              volume (tCut l.val) (tCut (l.val + 1)) :=
            ((continuous_const.mul (hHu_cd.continuous.comp (continuous_id.prod_mk continuous_const))).sub
             (continuous_const.mul (hHu_cd.continuous.comp (continuous_id.prod_mk continuous_const)))).intervalIntegrable _ _
          have hsub_eq : EqOn (fun t =>
              poincarePrim (AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega (xC l)) (cC l)
                  (φC l (uTS (t, b₀))) (deriv (fun t' => φC l (uTS (t', b₀))) t) -
               poincarePrim (AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega (xC l)) (cC l)
                  (φC l (uTS (t, a₀))) (deriv (fun t' => φC l (uTS (t', a₀))) t))
              (fun t => ((Bterm l t b₀ - Bterm l t a₀) + (Rterm l t b₀ - Rterm l t a₀)) -
                ((1 / (2 * Real.pi)) * Hv.value (uTS (t, b₀)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) -
                 (1 / (2 * Real.pi)) * Hv.value (uTS (t, a₀)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)))
              (Set.uIcc (tCut l.val) (tCut (l.val + 1))) := fun t ht => by
            have hb := hpp_add b₀ Set.right_mem_uIcc t ht
            have ha := hpp_add a₀ Set.left_mem_uIcc t ht
            linarith only [hb, ha]
          exact (((hBb.sub hBa).add (hRb.sub hRa)).sub hint_H).congr
            (ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => (hsub_eq (Set.Ioc_subset_Icc_self ht)).symm)
        have hint_top2 : IntervalIntegrable (fun t =>
            (1 / (2 * Real.pi)) * Hv.value (uTS (t, b₀)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) -
            (1 / (2 * Real.pi)) * Hv.value (uTS (t, a₀)) ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))
            volume (tCut l.val) (tCut (l.val + 1)) :=
          ((continuous_const.mul (hHu_cd.continuous.comp (continuous_id.prod_mk continuous_const))).sub
           (continuous_const.mul (hHu_cd.continuous.comp (continuous_id.prod_mk continuous_const)))).intervalIntegrable _ _
        rw [← intervalIntegral.integral_add hint_top1 hint_top2,
            ← intervalIntegral.integral_add (hBb.sub hBa) (hRb.sub hRa)]
        refine intervalIntegral.integral_congr fun t ht => ?_
        have hb := hpp_add b₀ Set.right_mem_uIcc t ht
        have ha := hpp_add a₀ Set.left_mem_uIcc t ht
        linarith only [hb, ha]
      linarith only [htop_eq]
    simp_rw [hpiece]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    -- Telescope the vertical boundary sum cyclically via `hfOv_eq`!
    let Vplus : Fin N → ℝ := fun l =>
      ∫ s in a₀..b₀, poincarePrim (AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega (xC l)) (cC l)
        (φC l (uTS (tCut (l.val + 1), s))) (deriv (fun s' => φC l (uTS (tCut (l.val + 1), s'))) s)
    let Vminus : Fin N → ℝ := fun l =>
      ∫ s in a₀..b₀, poincarePrim (AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega (xC l)) (cC l)
        (φC l (uTS (tCut l.val, s))) (deriv (fun s' => φC l (uTS (tCut l.val, s'))) s)
    have hV_split : ∀ l : Fin N,
        (∫ s in a₀..b₀,
          (poincarePrim (AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega (xC l)) (cC l)
              (φC l (uTS (tCut (l.val + 1), s))) (deriv (fun s' => φC l (uTS (tCut (l.val + 1), s'))) s) -
           poincarePrim (AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega (xC l)) (cC l)
              (φC l (uTS (tCut l.val, s))) (deriv (fun s' => φC l (uTS (tCut l.val, s'))) s))) =
        Vplus l - Vminus l := by
      intro l
      have hint_cut : ∀ t_fix ∈ Set.Icc (tCut l.val) (tCut (l.val + 1)),
          IntervalIntegrable (fun s => poincarePrim (AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega (xC l)) (cC l)
            (φC l (uTS (t_fix, s))) (deriv (fun s' => φC l (uTS (t_fix, s'))) s)) volume a₀ b₀ := by
        intro t_fix htf
        have hγ_cd : ContDiff ℝ ∞ (fun s => φC l (uTS (t_fix, s))) := by
          rw [← contMDiff_iff_contDiff]; intro s
          exact ((contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := xC l)).contMDiffAt
            ((chartAt E (xC l)).open_source.mem_nhds (by simpa [φC, extChartAt_source] using (hu_in_arc l t_fix s htf).1))).comp s
            (huTS_smooth.comp ((contDiff_const.prod contDiff_id).contMDiff) s)
        have hpp_c := hpp_ball_cont l
        exact (hpp_c.comp (hγ_cd.continuous.continuousOn.prod (hγ_cd.continuous_deriv (by simp)).continuousOn)
          (fun s _ => ⟨(hu_in_arc l t_fix s htf).2, trivial⟩)).intervalIntegrable
      exact intervalIntegral.integral_sub
        (hint_cut _ ⟨htCut_mono l, le_rfl⟩) (hint_cut _ ⟨le_rfl, htCut_mono l⟩)
    -- Reindex `∑ l, Vplus l` via the bijection `prev : Fin N → Fin N`!
    have hprev_bij : Function.Bijective prev := by
      refine (Fintype.bijective_iff_injective_and_card prev).mpr ⟨?_, rfl⟩
      intro l₁ l₂ h
      have hv := congrArg Fin.val h
      dsimp only [prev] at hv
      apply Fin.ext
      by_cases h1 : l₁.val = 0 <;> by_cases h2 : l₂.val = 0
      · omega
      · have h1m : (l₁.val + N - 1) % N = N - 1 := by rw [h1, zero_add]; exact Nat.mod_eq_of_lt (by omega)
        have h2m : (l₂.val + N - 1) % N = l₂.val - 1 := by
          rw [show l₂.val + N - 1 = (l₂.val - 1) + N by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
        omega
      · have h1m : (l₁.val + N - 1) % N = l₁.val - 1 := by
          rw [show l₁.val + N - 1 = (l₁.val - 1) + N by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
        have h2m : (l₂.val + N - 1) % N = N - 1 := by rw [h2, zero_add]; exact Nat.mod_eq_of_lt (by omega)
        omega
      · have h1m : (l₁.val + N - 1) % N = l₁.val - 1 := by
          rw [show l₁.val + N - 1 = (l₁.val - 1) + N by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
        have h2m : (l₂.val + N - 1) % N = l₂.val - 1 := by
          rw [show l₂.val + N - 1 = (l₂.val - 1) + N by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
        omega
    have hVplus_sum : (∑ l : Fin N, Vplus l) = ∑ l : Fin N, Vplus (prev l) :=
      (Equiv.sum_comp (Equiv.ofBijective prev hprev_bij) Vplus).symm
    have hVdiff : ∀ l : Fin N, Vminus l - Vplus (prev l) =
        fOv l (φC l (uTS (tCut l.val, b₀))) - fOv l (φC l (uTS (tCut l.val, a₀))) := by
      intro l
      -- Notice `uTS (tCut ((prev l).val + 1), s) = uTS (tCut l.val, s)` by `2π`-periodicity!
      have hcut_eq : (fun s => uTS (tCut ((prev l).val + 1), s)) = fun s => uTS (tCut l.val, s) := by
        funext s
        dsimp only [uTS]
        by_cases h0 : l.val = 0
        · have hpr : (prev l).val = N - 1 := by
            dsimp only [prev]; rw [h0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
          rw [h0, hpr, show N - 1 + 1 = N by omega, htCut_0, htCut_N]
          congr 2
          exact (QuotientAddGroup.eq_zero_iff (2 * Real.pi)).mpr (by simp)
        · have hpr : (prev l).val + 1 = l.val := by
            dsimp only [prev]
            rw [show l.val + N - 1 = (l.val - 1) + N by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]; omega
          rw [hpr]
      have hVplus_eq : Vplus (prev l) =
          ∫ s in a₀..b₀, poincarePrim (AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega (xC (prev l))) (cC (prev l))
            (φC (prev l) (uTS (tCut l.val, s))) (deriv (fun s' => φC (prev l) (uTS (tCut l.val, s'))) s) := by
        dsimp only [Vplus]
        refine intervalIntegral.integral_congr fun s _ => ?_
        have hfun : (fun s' => φC (prev l) (uTS (tCut ((prev l).val + 1), s'))) =
            fun s' => φC (prev l) (uTS (tCut l.val, s')) := funext fun s' => congrArg (φC (prev l)) (congrFun hcut_eq s')
        rw [congrFun hcut_eq s, hfun]
      rw [hVplus_eq]
      have hγ_l_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun s => uTS (tCut l.val, s)) :=
        huTS_smooth.comp (contDiff_const.prod contDiff_id).contMDiff
      have hOv := hfOv_eq l (fun s => uTS (tCut l.val, s)) hγ_l_sm (fun s => hu_in_ov l s) a₀ b₀
      rw [← hOv]
      -- Split `∫ (a - b) = ∫ a - ∫ b`.
      have hint1 : IntervalIntegrable (fun s => poincarePrim (AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega (xC l)) (cC l)
          (φC l (uTS (tCut l.val, s))) (deriv (fun s' => φC l (uTS (tCut l.val, s'))) s)) volume a₀ b₀ := by
        have hγ_cd : ContDiff ℝ ∞ (fun s => φC l (uTS (tCut l.val, s))) := by
          rw [← contMDiff_iff_contDiff]; intro s
          exact ((contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := xC l)).contMDiffAt
            ((chartAt E (xC l)).open_source.mem_nhds (by simpa [φC, extChartAt_source] using (hu_in_ov l s).1))).comp s (hγ_l_sm s)
        have hpp_c := hpp_ball_cont l
        exact (hpp_c.comp (hγ_cd.continuous.continuousOn.prod (hγ_cd.continuous_deriv (by simp)).continuousOn)
          (fun s _ => ⟨hρOv_sub2 l (hu_in_ov l s).2, trivial⟩)).intervalIntegrable
      have hint2 : IntervalIntegrable (fun s =>
          poincarePrim (AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega (xC (prev l))) (cC (prev l))
            (φC (prev l) (uTS (tCut l.val, s))) (deriv (fun s' => φC (prev l) (uTS (tCut l.val, s'))) s)) volume a₀ b₀ := by
        have hγ_cd : ContDiff ℝ ∞ (fun s => φC (prev l) (uTS (tCut l.val, s))) := by
          rw [← contMDiff_iff_contDiff]; intro s
          have hmem_p : uTS (tCut l.val, s) ∈ (φC (prev l)).source := by
            have := hρOv_src1 l (φC l (uTS (tCut l.val, s))) (hu_in_ov l s).2
            rwa [(φC l).left_inv (hu_in_ov l s).1] at this
          exact ((contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := xC (prev l))).contMDiffAt
            ((chartAt E (xC (prev l))).open_source.mem_nhds (by simpa [φC, extChartAt_source] using hmem_p))).comp s (hγ_l_sm s)
        have hpp_c := hpp_ball_cont (prev l)
        exact (hpp_c.comp (hγ_cd.continuous.continuousOn.prod (hγ_cd.continuous_deriv (by simp)).continuousOn)
          (fun s _ => ⟨by
            have := hρOv_img1 l (φC l (uTS (tCut l.val, s))) (hu_in_ov l s).2
            rwa [(φC l).left_inv (hu_in_ov l s).1] at this, trivial⟩)).intervalIntegrable
      exact (intervalIntegral.integral_sub hint1 hint2).symm
    have hVtel : -(∑ l : Fin N, (Vplus l - Vminus l)) =
        ∑ l : Fin N, (fOv l (φC l (uTS (tCut l.val, b₀))) - fOv l (φC l (uTS (tCut l.val, a₀)))) := by
      rw [Finset.sum_sub_distrib, hVplus_sum, neg_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => hVdiff l
    simp_rw [hV_split]
    linarith only [hVtel]
  -- Step 5: Pick sequences `aSeq → -∞`, `bSeq → +∞` with `∫_0^{2π} e t (aSeq m) → 0` and `∫_0^{2π} e t (bSeq m) → 0`.
  have hfin_e : (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ (Set.univ : Set ℝ),
      ENNReal.ofReal (e q.1 q.2)) < ⊤ := a.building.finite_energy i
  obtain ⟨⟨aSeq, ha_bot, ha_e0⟩, ⟨bSeq, hb_top, hb_e0⟩⟩ :=
    exists_seq_energy_tendsto_zero he_cont (fun t s => floerEnergyDensity_nonneg σ _ _ t s) hfin_e
  -- Show each of the 3 boundary sums tends to 0 as `m → ∞`!
  have hOv_zero : Tendsto (fun m => ∑ l : Fin N,
      (fOv l (φC l (uTS (tCut l.val, bSeq m))) - fOv l (φC l (uTS (tCut l.val, aSeq m))))) atTop (𝓝 0) := by
    have hzero : (0 : ℝ) = ∑ _l : Fin N, ((0 : ℝ)) := by simp
    rw [hzero]
    refine tendsto_finset_sum _ fun l _ => ?_
    have hlim_b : Tendsto (fun m => uTS (tCut l.val, bSeq m)) atTop (𝓝 (γR (tCut l.val))) :=
      (tendstoLoopUniformly_eval hasym_pos (tCut l.val : AN.AngleCircle)).comp hb_top
    have hlim_a : Tendsto (fun m => uTS (tCut l.val, aSeq m)) atTop (𝓝 (γR (tCut l.val))) :=
      (tendstoLoopUniformly_eval hasym_neg (tCut l.val : AN.AngleCircle)).comp ha_bot
    have hφ_c : ContinuousAt (φC l) (γR (tCut l.val)) :=
      (continuousOn_extChartAt (I := 𝓘(ℝ, E)) (xC l)).continuousAt
        ((isOpen_extChartAt_source (xC l)).mem_nhds (hcut_in_both l).1.1)
    have hf_c : ContinuousAt (fOv l) (yOv l) :=
      (hfOv_cont l).continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hρOv_pos l)))
    have hb_f := (ContinuousAt.comp (g := fOv l) (f := φC l) hf_c hφ_c).tendsto.comp hlim_b
    have ha_f := (ContinuousAt.comp (g := fOv l) (f := φC l) hf_c hφ_c).tendsto.comp hlim_a
    simpa only [sub_self] using hb_f.sub ha_f
  have hB_zero : Tendsto (fun m => ∑ l : Fin N,
      ∫ t in (tCut l.val)..(tCut (l.val + 1)), (Bterm l t (bSeq m) - Bterm l t (aSeq m))) atTop (𝓝 0) := by
    have hzero : (0 : ℝ) = ∑ _l : Fin N, (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_finset_sum _ fun l _ => ?_
    -- `Bterm l t s = G_l (uTS (t, s), t)` for a continuous function `G_l` on `UX (xC l) ×ˢ [tCut l, tCut (l+1)]`.
    let Gl : X × ℝ → ℝ := fun q =>
      poincarePrim (AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega (xC l)) (cC l)
        (φC l q.1) (Xchart l q.2 (φC l q.1)) +
      (1 / (2 * Real.pi)) * Hv.value q.1 ((q.2 / (2 * Real.pi) : ℝ) : AN.FloerTime)
    have hGl_cont : ContinuousOn Gl (UX (xC l) ×ˢ Set.Icc (tCut l.val) (tCut (l.val + 1))) := by
      have hpp_c := hpp_ball_cont l
      have hφ_c : ContinuousOn (fun q : X × ℝ => φC l q.1) (UX (xC l) ×ˢ Set.Icc (tCut l.val) (tCut (l.val + 1))) :=
        (continuousOn_extChartAt (I := 𝓘(ℝ, E)) (xC l)).comp continuousOn_fst (fun _ h => h.1.1)
      have hX_c : ContinuousOn (fun q : X × ℝ => Xchart l q.2 (φC l q.1))
          (UX (xC l) ×ˢ Set.Icc (tCut l.val) (tCut (l.val + 1))) :=
        continuousOn_const.smul ((GlobalFlow.contDiffOn_chartHamField M Hv (xC l)).continuousOn.comp
          ((continuousOn_snd.div_const (2 * Real.pi)).prod hφ_c)
          (fun q hq => ⟨trivial, (φC l).map_source hq.1.1⟩))
      refine (hpp_c.comp (hφ_c.prod hX_c) (fun _ h => ⟨h.1.2, trivial⟩)).add ?_
      exact continuousOn_const.mul (Hv.smooth.continuous.comp
        (continuous_fst.prod_mk (continuous_snd.div_const (2 * Real.pi)))).continuousOn
    -- Uniform convergence `|Gl (uTS (t, s), t) - Gl (γR t, t)| < ε` for `s → ±∞`!
    have hUnif : ∀ (L : Filter ℝ), AN.TendstoLoopUniformly U γ L →
        Tendsto (fun s => ∫ t in (tCut l.val)..(tCut (l.val + 1)), Gl (uTS (t, s), t)) L
          (𝓝 (∫ t in (tCut l.val)..(tCut (l.val + 1)), Gl (γR t, t))) := by
      intro L hL
      rw [Metric.tendsto_nhds]
      intro ε hε
      let len : ℝ := tCut (l.val + 1) - tCut l.val
      have hlen_nn : 0 ≤ len := sub_nonneg.mpr (htCut_mono l)
      let δ : ℝ := ε / (len + 1)
      have hδ : 0 < δ := div_pos hε (by linarith only [hlen_nn])
      -- Build an open neighborhood `W_ε ⊆ X × S¹` of `graph(γ)` where `t ∈ [tCut l, tCut (l+1)] → |Gl(x, t) - Gl(γR t, t)| < δ`.
      let Wε : Set (X × AN.AngleCircle) :=
        {p | ∀ t ∈ Set.Icc (tCut l.val) (tCut (l.val + 1)), (t : AN.AngleCircle) = p.2 →
          p.1 ∈ UX (xC l) ∧ |Gl (p.1, t) - Gl (γR t, t)| < δ}
      have hWε_open : IsOpen Wε := by
        -- Complement of `Wε` is the projection of a closed subset of `(X × AngleCircle) × Icc` (compact fiber `Icc`).
        rw [← isClosed_compl_iff]
        have hcompl_eq : Wεᶜ = Prod.fst '' {q : (X × AN.AngleCircle) × Set.Icc (tCut l.val) (tCut (l.val + 1)) |
            (q.2.1 : AN.AngleCircle) = q.1.2 ∧
            ¬(q.1.1 ∈ UX (xC l) ∧ |Gl (q.1.1, q.2.1) - Gl (γR q.2.1, q.2.1)| < δ)} := by
          ext p
          constructor
          · intro hp
            simp only [Wε, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall] at hp
            obtain ⟨t, ht, hθ, hbad⟩ := hp
            exact ⟨(p, ⟨t, ht⟩), ⟨hθ, hbad⟩, rfl⟩
          · rintro ⟨⟨p', ⟨t, ht⟩⟩, ⟨hθ, hbad⟩, rfl⟩ hp
            exact hbad (hp t ht hθ)
        rw [hcompl_eq]
        have hcl : IsClosed {q : (X × AN.AngleCircle) × Set.Icc (tCut l.val) (tCut (l.val + 1)) |
            (q.2.1 : AN.AngleCircle) = q.1.2 ∧
            ¬(q.1.1 ∈ UX (xC l) ∧ |Gl (q.1.1, q.2.1) - Gl (γR q.2.1, q.2.1)| < δ)} := by
          have h1 : IsClosed {q : (X × AN.AngleCircle) × Set.Icc (tCut l.val) (tCut (l.val + 1)) |
              (q.2.1 : AN.AngleCircle) = q.1.2} :=
            isClosed_eq (QuotientAddGroup.continuous_mk.comp (continuous_subtype_val.comp continuous_snd))
              (continuous_snd.comp continuous_fst)
          have h2 : IsOpen {q : (X × AN.AngleCircle) × Set.Icc (tCut l.val) (tCut (l.val + 1)) |
              q.1.1 ∈ UX (xC l) ∧ |Gl (q.1.1, q.2.1) - Gl (γR q.2.1, q.2.1)| < δ} := by
            have hU_op : IsOpen {q : (X × AN.AngleCircle) × Set.Icc (tCut l.val) (tCut (l.val + 1)) |
                q.1.1 ∈ UX (xC l)} :=
              (hUX_open (xC l)).preimage (continuous_fst.comp continuous_fst)
            have hGl_sub : ContinuousOn (fun q : (X × AN.AngleCircle) × Set.Icc (tCut l.val) (tCut (l.val + 1)) =>
                |Gl (q.1.1, q.2.1) - Gl (γR q.2.1, q.2.1)|)
                {q | q.1.1 ∈ UX (xC l)} := by
              have hA : ContinuousOn (fun q : (X × AN.AngleCircle) × Set.Icc (tCut l.val) (tCut (l.val + 1)) =>
                  Gl (q.1.1, q.2.1)) {q | q.1.1 ∈ UX (xC l)} :=
                hGl_cont.comp ((continuous_fst.comp continuous_fst).prod_mk
                  (continuous_subtype_val.comp continuous_snd)).continuousOn
                  (fun q hq => ⟨hq, q.2.2⟩)
              have hB : ContinuousOn (fun q : (X × AN.AngleCircle) × Set.Icc (tCut l.val) (tCut (l.val + 1)) =>
                  Gl (γR q.2.1, q.2.1)) {q | q.1.1 ∈ UX (xC l)} :=
                hGl_cont.comp ((hγR_cont.comp (continuous_subtype_val.comp continuous_snd)).prod_mk
                  (continuous_subtype_val.comp continuous_snd)).continuousOn
                  (fun q _ => ⟨hxC l q.2.1 q.2.2, q.2.2⟩)
              exact (hA.sub hB).abs
            exact hGl_sub.isOpen_inter_preimage hU_op isOpen_Iio
          exact h1.inter h2.isClosed_compl
        haveI : CompactSpace (Set.Icc (tCut l.val) (tCut (l.val + 1))) := isCompact_iff_compactSpace.mp isCompact_Icc
        exact isClosedMap_fst_of_compactSpace _ hcl
      have hγ_Wε : ∀ θ : AN.AngleCircle, (γ θ, θ) ∈ Wε := by
        intro θ t ht hθ
        dsimp only at hθ ⊢
        refine ⟨by rw [← hθ]; exact hxC l t ht, ?_⟩
        dsimp only [γR]; rw [← hθ, sub_self, abs_zero]; exact hδ
      filter_upwards [hL Wε hWε_open hγ_Wε] with s hs
      have hdiff_le : ∀ t ∈ Set.uIcc (tCut l.val) (tCut (l.val + 1)),
          ‖Gl (uTS (t, s), t) - Gl (γR t, t)‖ ≤ δ := by
        intro t ht
        rw [Set.uIcc_of_le (htCut_mono l)] at ht
        rw [Real.norm_eq_abs]
        exact (hs (t : AN.AngleCircle) t ht rfl).2.le
      have hint_u : IntervalIntegrable (fun t => Gl (uTS (t, s), t)) volume (tCut l.val) (tCut (l.val + 1)) :=
        (hGl_cont.comp ((huTS_smooth.continuous.comp (continuous_id.prod_mk continuous_const)).continuousOn.prod
          continuousOn_id) (fun t ht => by
            rw [Set.uIcc_of_le (htCut_mono l)] at ht; exact ⟨hu_in_arc l t s ht, ht⟩)).intervalIntegrable
      have hint_γ : IntervalIntegrable (fun t => Gl (γR t, t)) volume (tCut l.val) (tCut (l.val + 1)) :=
        (hGl_cont.comp (hγR_cont.continuousOn.prod continuousOn_id) (fun t ht => by
          rw [Set.uIcc_of_le (htCut_mono l)] at ht; exact ⟨hxC l t ht, ht⟩)).intervalIntegrable
      rw [Real.dist_eq, ← Real.norm_eq_abs, ← intervalIntegral.integral_sub hint_u hint_γ]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht =>
        hdiff_le t (Set.Ioc_subset_Icc_self ht))
      rw [abs_of_nonneg hlen_nn] at hle
      have hlt : δ * len < ε := by
        dsimp only [δ]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith only [hlen_nn])]
        nlinarith only [hε, hlen_nn]
      exact lt_of_le_of_lt hle hlt
    have hlim_b := (hUnif atTop hasym_pos).comp hb_top
    have hlim_a := (hUnif atBot hasym_neg).comp ha_bot
    have hsub_eq : ∀ m, (∫ t in (tCut l.val)..(tCut (l.val + 1)), (Bterm l t (bSeq m) - Bterm l t (aSeq m))) =
        (∫ t in (tCut l.val)..(tCut (l.val + 1)), Gl (uTS (t, bSeq m), t)) -
        (∫ t in (tCut l.val)..(tCut (l.val + 1)), Gl (uTS (t, aSeq m), t)) := by
      intro m
      have hint_m : ∀ s : ℝ, IntervalIntegrable (fun t => Gl (uTS (t, s), t)) volume (tCut l.val) (tCut (l.val + 1)) :=
        fun s => (hGl_cont.comp ((huTS_smooth.continuous.comp (continuous_id.prod_mk continuous_const)).continuousOn.prod
          continuousOn_id) (fun t ht => by
            rw [Set.uIcc_of_le (htCut_mono l)] at ht; exact ⟨hu_in_arc l t s ht, ht⟩)).intervalIntegrable
      exact intervalIntegral.integral_sub (hint_m (bSeq m)) (hint_m (aSeq m))
    simp_rw [hsub_eq]
    simpa only [sub_self] using hlim_b.sub hlim_a
  have hR_zero : Tendsto (fun m => ∑ l : Fin N,
      ∫ t in (tCut l.val)..(tCut (l.val + 1)), (Rterm l t (bSeq m) - Rterm l t (aSeq m))) atTop (𝓝 0) := by
    -- Show `|∫_{tCut l}^{tCut (l+1)} Rterm l t s| → 0` whenever `∫_0^{2π} e t s → 0`!
    have hR_bound : ∀ (l : Fin N) (s : ℝ) (η : ℝ), 0 < η →
        |∫ t in (tCut l.val)..(tCut (l.val + 1)), Rterm l t s| ≤
          CPrim l * (η * (tCut (l.val + 1) - tCut l.val) +
            (1 / (4 * η * cCoer l)) * (∫ t in (0 : ℝ)..(2 * Real.pi), e t s)) := by
      intro l s η hη
      -- Pointwise bound `|Rterm l t s| ≤ CPrim l * ‖vt_chart‖` and `cCoer l * ‖vt_chart‖^2 ≤ e t s`!
      have hpt : ∀ t ∈ Set.uIcc (tCut l.val) (tCut (l.val + 1)),
          |Rterm l t s| ≤ CPrim l * (η + (1 / (4 * η * cCoer l)) * e t s) := by
        intro t ht
        rw [Set.uIcc_of_le (htCut_mono l)] at ht
        have hmem := hu_in_arc l t s ht
        let y := φC l (uTS (t, s))
        let w : E := deriv (fun t' => φC l (uTS (t', s))) t - Xchart l t y
        have h1 : |Rterm l t s| ≤ CPrim l * ‖w‖ :=
          hCPrim_le l y (Metric.ball_subset_closedBall hmem.2) w
        -- Identify `mfderiv φC.symm y w` with `vt(t, s)`!
        have hψ_w : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φC l).symm y w =
            mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => uTS (t', s)) t (1 : ℝ) -
              (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
                (fun z => σ.hamiltonian (AN.FloerSimplex.vertex v) z ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))
                (uTS (t, s)) := by
          have hy_t : y ∈ (φC l).target := (φC l).map_source hmem.1
          have hφ_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (φC l) (uTS (t, s)) :=
            mdifferentiableAt_extChartAt (by simpa [φC, extChartAt_source] using hmem.1)
          have hψ_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (φC l).symm y :=
            ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) (xC l)).contMDiffAt
              ((isOpen_extChartAt_target (xC l)).mem_nhds hy_t)).mdifferentiableAt (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
          have hid : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φC l).symm y).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φC l) (uTS (t, s))) =
              ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) (uTS (t, s))) := by
            have hcomp := mfderiv_comp (uTS (t, s)) hψ_md hφ_md
            have hev : ((φC l).symm ∘ φC l) =ᶠ[𝓝 (uTS (t, s))] id := by
              filter_upwards [(isOpen_extChartAt_source (xC l)).mem_nhds hmem.1] with z hz; exact (φC l).left_inv hz
            exact hcomp.symm.trans (hev.mfderiv_eq.trans mfderiv_id)
          have hut_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => uTS (t', s)) t :=
            (huTS_smooth.comp ((contDiff_id.prod contDiff_const).contMDiff) t).mdifferentiableAt (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
          have hd_t : deriv (fun t' => φC l (uTS (t', s))) t =
              mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φC l) (uTS (t, s))
                (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => uTS (t', s)) t (1 : ℝ)) := by
            have h1' := mfderiv_comp t hφ_md hut_md
            have h2' : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (φC l ∘ fun t' => uTS (t', s)) t (1 : ℝ) =
                deriv (fun t' => φC l (uTS (t', s))) t := by
              rw [mfderiv_eq_fderiv]; exact (fderiv_deriv (f := fun t' => φC l (uTS (t', s)))).symm
            rw [← h2', h1']; rfl
          have hX_push : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φC l).symm y (Xchart l t y) =
              (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
                (fun z => σ.hamiltonian (AN.FloerSimplex.vertex v) z ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))
                (uTS (t, s)) := by
            dsimp only [Xchart]
            rw [_root_.map_smul]
            congr 1
            rw [GlobalFlow.chartHamField_eq_tangentCoordChange M Hv (xC l) (t / (2 * Real.pi)) y hy_t]
            have hpsi := ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.psi_coord (xC l) y hy_t
              (AN.hamiltonianField M.symp (fun z => Hv.value z ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) ((φC l).symm y))
            have hleft : (φC l).symm y = uTS (t, s) := (φC l).left_inv hmem.1
            change ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.psi (xC l) y _ = _
            dsimp only [φC] at hpsi hleft ⊢
            rw [hpsi, hleft]; rfl
          dsimp only [w]
          rw [map_sub, hd_t, hX_push]
          have h2 := DFunLike.congr_fun hid (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => uTS (t', s)) t (1 : ℝ))
          change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φC l).symm y
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φC l) (uTS (t, s))
                (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => uTS (t', s)) t (1 : ℝ))) =
              mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => uTS (t', s)) t (1 : ℝ) at h2
          rw [h2]
        have hcoer := hcCoer_le l y (Metric.ball_subset_closedBall hmem.2) w
        rw [hψ_w, (φC l).left_inv hmem.1] at hcoer
        -- `ω(vt, J_v vt) = e t s` because `vt = J_v vs`!
        have he_vt : e t s = M.symp.omega (uTS (t, s))
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => uTS (t', s)) t (1 : ℝ) -
              (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
                (fun z => σ.hamiltonian (AN.FloerSimplex.vertex v) z ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))
                (uTS (t, s)))
            ((σ.almostComplex (AN.FloerSimplex.vertex v)).endo (uTS (t, s))
              (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => uTS (t', s)) t (1 : ℝ) -
                (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
                  (fun z => σ.hamiltonian (AN.FloerSimplex.vertex v) z ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))
                  (uTS (t, s)))) := by
          dsimp only [e]; unfold AN.floerEnergyDensity; rw [hline_const s]
          let vs := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' => uTS (t, s')) s (1 : ℝ)
          let vt := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => uTS (t', s)) t (1 : ℝ) -
            (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
              (fun z => σ.hamiltonian (AN.FloerSimplex.vertex v) z ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))
              (uTS (t, s))
          let J := (σ.almostComplex (AN.FloerSimplex.vertex v)).endo (uTS (t, s))
          change (M.symp.omega (uTS (t, s)) vs (J vs) + M.symp.omega (uTS (t, s)) vt (J vt)) / 2 =
            M.symp.omega (uTS (t, s)) vt (J vt)
          have hvt : vt = J vs := hPDE t s
          have hJsq : J (J vs) = -vs := (σ.almostComplex (AN.FloerSimplex.vertex v)).sq (uTS (t, s)) vs
          have hEq : M.symp.omega (uTS (t, s)) vt (J vt) = M.symp.omega (uTS (t, s)) vs (J vs) := by
            rw [hvt, hJsq, map_neg, M.symp.skew (uTS (t, s)) (J vs) vs, neg_neg]
          rw [hEq]; ring
        rw [← he_vt] at hcoer
        have hamgm : ‖w‖ ≤ η + (1 / (4 * η)) * ‖w‖ ^ 2 := by
          have hsq : 0 ≤ (‖w‖ - 2 * η) ^ 2 := sq_nonneg _
          have hmul : 4 * η * ‖w‖ ≤ 4 * η ^ 2 + ‖w‖ ^ 2 := by nlinarith only [hsq]
          have hdiv := div_le_div_of_nonneg_right hmul (show (0 : ℝ) ≤ 4 * η by linarith only [hη])
          have hL : 4 * η * ‖w‖ / (4 * η) = ‖w‖ := by field_simp [hη.ne']
          have hR : (4 * η ^ 2 + ‖w‖ ^ 2) / (4 * η) = η + (1 / (4 * η)) * ‖w‖ ^ 2 := by
            field_simp [hη.ne']; ring
          linarith only [hdiv, hL, hR]
        have hsq_le : (1 / (4 * η)) * ‖w‖ ^ 2 ≤ (1 / (4 * η * cCoer l)) * e t s := by
          have hc0 := hcCoer_pos l
          have h1 : (1 / (4 * η * cCoer l)) * (cCoer l * ‖w‖ ^ 2) = (1 / (4 * η)) * ‖w‖ ^ 2 := by
            field_simp [hη.ne', hc0.ne']; ring
          rw [← h1]
          exact mul_le_mul_of_nonneg_left hcoer (by positivity)
        have hC := hCPrim_pos l
        nlinarith only [h1, hamgm, hsq_le, hC]
      have hsub_le : (∫ t in (tCut l.val)..(tCut (l.val + 1)), e t s) ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), e t s := by
        have h1 : Set.Icc (tCut l.val) (tCut (l.val + 1)) ⊆ Set.Icc (0 : ℝ) (2 * Real.pi) := by
          intro t ht
          refine ⟨le_trans (by dsimp only [tCut]; positivity) ht.1, le_trans ht.2 ?_⟩
          dsimp only [tCut]
          have hl : ((l.val + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr l.isLt
          have hmul := mul_le_mul_of_nonneg_right hl (show (0 : ℝ) ≤ 2 * Real.pi / (N : ℝ) by positivity)
          have h2 : (N : ℝ) * (2 * Real.pi / (N : ℝ)) = 2 * Real.pi := by
            field_simp [show (N : ℝ) ≠ 0 by positivity]
          linarith only [hmul, h2]
        rw [intervalIntegral.integral_of_le (htCut_mono l), intervalIntegral.integral_of_le (by positivity)]
        refine setIntegral_mono_set
          ((he_cont.comp (continuous_id.prod_mk continuous_const)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          (ae_of_all _ fun t => floerEnergyDensity_nonneg σ _ _ t s)
          (Eventually.of_forall fun t ht => ⟨lt_of_le_of_lt (by dsimp only [tCut]; positivity) ht.1,
            (h1 ⟨ht.1.le, ht.2⟩).2⟩)
      have hR_int : IntervalIntegrable (fun t => Rterm l t s) volume (tCut l.val) (tCut (l.val + 1)) := by
        have hpp_c := hpp_ball_cont l
        let Ωl := uTS ⁻¹' UX (xC l)
        have hΩl_open : IsOpen Ωl := (hUX_open (xC l)).preimage huTS_smooth.continuous
        have hu_l_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => φC l (uTS p)) Ωl := by
          rw [← contMDiffOn_iff_contDiffOn]
          exact (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := xC l)).comp huTS_smooth.contMDiffOn
            (fun p hp => by simpa [φC, extChartAt_source] using hp.1)
        have hu_t_c : ContinuousOn (fun t => φC l (uTS (t, s))) (Set.uIcc (tCut l.val) (tCut (l.val + 1))) :=
          hu_l_cd.continuousOn.comp (continuousOn_id.prod continuousOn_const)
            (fun t ht => by rw [Set.uIcc_of_le (htCut_mono l)] at ht; exact hu_in_arc l t s ht)
        have hX_c : ContinuousOn (fun t => Xchart l t (φC l (uTS (t, s)))) (Set.uIcc (tCut l.val) (tCut (l.val + 1))) :=
          continuousOn_const.smul ((GlobalFlow.contDiffOn_chartHamField M Hv (xC l)).continuousOn.comp
            ((continuousOn_id.div_const (2 * Real.pi)).prod hu_t_c)
            (fun t ht => ⟨trivial, (φC l).map_source (by rw [Set.uIcc_of_le (htCut_mono l)] at ht; exact (hu_in_arc l t s ht).1)⟩))
        have hdt_c : ContinuousOn (fun t => deriv (fun t' => φC l (uTS (t', s))) t)
            (Set.uIcc (tCut l.val) (tCut (l.val + 1))) := by
          have hfd_t : EqOn (fun t => deriv (fun t' => φC l (uTS (t', s))) t)
              (fun t => fderiv ℝ (fun q => φC l (uTS q)) (t, s) (1, 0))
              (Set.uIcc (tCut l.val) (tCut (l.val + 1))) := fun t ht => by
            rw [Set.uIcc_of_le (htCut_mono l)] at ht
            exact (((hu_l_cd.contDiffAt (hΩl_open.mem_nhds (hu_in_arc l t s ht))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
              (hasDerivAt_pair_left t s)).deriv
          exact (((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
            (hu_l_cd.continuousOn_fderiv_of_isOpen hΩl_open (by simp))).comp
              (continuousOn_id.prod continuousOn_const)
              (fun t ht => by rw [Set.uIcc_of_le (htCut_mono l)] at ht; exact hu_in_arc l t s ht)).congr
              (fun t ht => hfd_t ht)
        exact (hpp_c.comp (hu_t_c.prod (hdt_c.sub hX_c))
          (fun t ht => ⟨by rw [Set.uIcc_of_le (htCut_mono l)] at ht; exact (hu_in_arc l t s ht).2, trivial⟩)).intervalIntegrable
      have habs : |∫ t in (tCut l.val)..(tCut (l.val + 1)), Rterm l t s| ≤
          ∫ t in (tCut l.val)..(tCut (l.val + 1)), |Rterm l t s| :=
        intervalIntegral.abs_integral_le_integral_abs (htCut_mono l)
      have hint_rhs : IntervalIntegrable (fun t => CPrim l * (η + (1 / (4 * η * cCoer l)) * e t s))
          volume (tCut l.val) (tCut (l.val + 1)) :=
        ((intervalIntegrable_const.add
          (((he_cont.comp (continuous_id.prod_mk continuous_const)).intervalIntegrable _ _).const_mul _)).const_mul _)
      have hmono := intervalIntegral.integral_mono_on (htCut_mono l) hR_int.abs hint_rhs
        (fun t ht => hpt t (by rwa [Set.uIcc_of_le (htCut_mono l)]))
      have hrhs_eval : (∫ t in (tCut l.val)..(tCut (l.val + 1)), CPrim l * (η + (1 / (4 * η * cCoer l)) * e t s)) =
          CPrim l * (η * (tCut (l.val + 1) - tCut l.val) +
            (1 / (4 * η * cCoer l)) * (∫ t in (tCut l.val)..(tCut (l.val + 1)), e t s)) := by
        have he_int : IntervalIntegrable (fun t => e t s) volume (tCut l.val) (tCut (l.val + 1)) :=
          (he_cont.comp (continuous_id.prod_mk continuous_const)).intervalIntegrable _ _
        rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add intervalIntegrable_const (he_int.const_mul _),
            intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
        ring
      have hC := hCPrim_pos l
      have hfac : 0 ≤ CPrim l * (1 / (4 * η * cCoer l)) := by have := hcCoer_pos l; positivity
      have hstep := mul_le_mul_of_nonneg_left hsub_le hfac
      linarith only [habs, hmono, hrhs_eval, hstep]
    have hR_one : ∀ (l : Fin N) (sSeq : ℕ → ℝ),
        Tendsto (fun m => ∫ t in (0 : ℝ)..(2 * Real.pi), e t (sSeq m)) atTop (𝓝 0) →
        Tendsto (fun m => ∫ t in (tCut l.val)..(tCut (l.val + 1)), Rterm l t (sSeq m)) atTop (𝓝 0) := by
      intro l sSeq hlim
      rw [Metric.tendsto_nhds]
      intro ε hε
      let len : ℝ := tCut (l.val + 1) - tCut l.val
      have hlen_nn : 0 ≤ len := sub_nonneg.mpr (htCut_mono l)
      let η : ℝ := ε / (2 * CPrim l * (len + 1))
      have hη : 0 < η := div_pos hε (by have := hCPrim_pos l; positivity)
      have hhalf : CPrim l * (η * len) < ε / 2 := by
        dsimp only [η]
        have hC := hCPrim_pos l
        have hden : 0 < 2 * CPrim l * (len + 1) := by positivity
        rw [show CPrim l * (ε / (2 * CPrim l * (len + 1)) * len) = (ε * len) / (2 * (len + 1)) by
              field_simp [hC.ne', (show len + 1 ≠ 0 by linarith only [hlen_nn])]; ring]
        rw [div_lt_div_iff₀ (by linarith only [hlen_nn]) zero_lt_two]
        nlinarith only [hε, hlen_nn]
      let K : ℝ := CPrim l * (1 / (4 * η * cCoer l))
      have hK_pos : 0 < K := by have := hCPrim_pos l; have := hcCoer_pos l; positivity
      filter_upwards [(Metric.tendsto_nhds.mp hlim) (ε / (2 * K)) (div_pos hε (by positivity))] with m hm
      rw [Real.dist_eq, sub_zero] at hm ⊢
      have hbd := hR_bound l (sSeq m) η hη
      have he_nn_int : 0 ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), e t (sSeq m) :=
        intervalIntegral.integral_nonneg (by positivity) (fun t _ => floerEnergyDensity_nonneg σ _ _ t (sSeq m))
      rw [abs_of_nonneg he_nn_int] at hm
      have hKmul : K * (∫ t in (0 : ℝ)..(2 * Real.pi), e t (sSeq m)) < ε / 2 := by
        have h1 := mul_lt_mul_of_pos_left hm hK_pos
        have h2 : K * (ε / (2 * K)) = ε / 2 := by field_simp [hK_pos.ne']; ring
        linarith only [h1, h2]
      dsimp only [K] at hKmul
      linarith only [hbd, hhalf, hKmul]
    have hzero : (0 : ℝ) = ∑ _l : Fin N, (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_finset_sum _ fun l _ => ?_
    have hsub : ∀ m, (∫ t in (tCut l.val)..(tCut (l.val + 1)), (Rterm l t (bSeq m) - Rterm l t (aSeq m))) =
        (∫ t in (tCut l.val)..(tCut (l.val + 1)), Rterm l t (bSeq m)) -
        (∫ t in (tCut l.val)..(tCut (l.val + 1)), Rterm l t (aSeq m)) := by
      intro m
      -- Both `Rterm` terms are continuous on `[tCut l, tCut (l+1)]` (already shown in `hR_bound`).
      have hint_s : ∀ s : ℝ, IntervalIntegrable (fun t => Rterm l t s) volume (tCut l.val) (tCut (l.val + 1)) := by
        intro s
        have hpp_c := hpp_ball_cont l
        let Ωl := uTS ⁻¹' UX (xC l)
        have hΩl_open : IsOpen Ωl := (hUX_open (xC l)).preimage huTS_smooth.continuous
        have hu_l_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => φC l (uTS p)) Ωl := by
          rw [← contMDiffOn_iff_contDiffOn]
          exact (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := xC l)).comp huTS_smooth.contMDiffOn
            (fun p hp => by simpa [φC, extChartAt_source] using hp.1)
        have hu_t_c : ContinuousOn (fun t => φC l (uTS (t, s))) (Set.uIcc (tCut l.val) (tCut (l.val + 1))) :=
          hu_l_cd.continuousOn.comp (continuousOn_id.prod continuousOn_const)
            (fun t ht => by rw [Set.uIcc_of_le (htCut_mono l)] at ht; exact hu_in_arc l t s ht)
        have hX_c : ContinuousOn (fun t => Xchart l t (φC l (uTS (t, s)))) (Set.uIcc (tCut l.val) (tCut (l.val + 1))) :=
          continuousOn_const.smul ((GlobalFlow.contDiffOn_chartHamField M Hv (xC l)).continuousOn.comp
            ((continuousOn_id.div_const (2 * Real.pi)).prod hu_t_c)
            (fun t ht => ⟨trivial, (φC l).map_source (by rw [Set.uIcc_of_le (htCut_mono l)] at ht; exact (hu_in_arc l t s ht).1)⟩))
        have hdt_c : ContinuousOn (fun t => deriv (fun t' => φC l (uTS (t', s))) t)
            (Set.uIcc (tCut l.val) (tCut (l.val + 1))) := by
          have hfd_t : EqOn (fun t => deriv (fun t' => φC l (uTS (t', s))) t)
              (fun t => fderiv ℝ (fun q => φC l (uTS q)) (t, s) (1, 0))
              (Set.uIcc (tCut l.val) (tCut (l.val + 1))) := fun t ht => by
            rw [Set.uIcc_of_le (htCut_mono l)] at ht
            exact (((hu_l_cd.contDiffAt (hΩl_open.mem_nhds (hu_in_arc l t s ht))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
              (hasDerivAt_pair_left t s)).deriv
          exact (((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
            (hu_l_cd.continuousOn_fderiv_of_isOpen hΩl_open (by simp))).comp
              (continuousOn_id.prod continuousOn_const)
              (fun t ht => by rw [Set.uIcc_of_le (htCut_mono l)] at ht; exact hu_in_arc l t s ht)).congr
              (fun t ht => hfd_t ht)
        exact (hpp_c.comp (hu_t_c.prod (hdt_c.sub hX_c))
          (fun t ht => ⟨by rw [Set.uIcc_of_le (htCut_mono l)] at ht; exact (hu_in_arc l t s ht).2, trivial⟩)).intervalIntegrable
      exact intervalIntegral.integral_sub (hint_s (bSeq m)) (hint_s (aSeq m))
    simp_rw [hsub]
    simpa only [sub_self] using (hR_one l bSeq hb_e0).sub (hR_one l aSeq ha_e0)
  -- Therefore `∫_0^{2π} ∫_{aSeq m}^{bSeq m} e t s ds dt → 0`!
  have hTotal_zero : Tendsto (fun m => ∫ t in (0 : ℝ)..(2 * Real.pi), ∫ s in (aSeq m)..(bSeq m), e t s)
      atTop (𝓝 0) := by
    have hsum := ((hB_zero.add hR_zero).add hOv_zero)
    simpa only [add_zero, ← hGlobalStokes] using hsum
  -- Step 6: Deduce `e t s = 0` for ALL `(t, s) ∈ ℝ × ℝ`!
  have he_eq_zero : ∀ t s : ℝ, e t s = 0 := by
    intro t₀ s₀
    -- Shift `t₀` into `[0, 2π)` by periodicity of `e` in `t`.
    have he_per : ∀ t s : ℝ, e (t + 2 * Real.pi) s = e t s := by
      intro t s
      have hu_per : ∀ t' s', uTS (t' + 2 * Real.pi, s') = uTS (t', s') := fun t' s' => by
        dsimp only [uTS]
        congr 2
        exact QuotientAddGroup.eq.mpr (by simp)
      dsimp only [e]; unfold AN.floerEnergyDensity
      have h1 : (fun s' => uTS (t + 2 * Real.pi, s')) = fun s' => uTS (t, s') :=
        funext fun s' => hu_per t s'
      have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => uTS (t', s)) (t + 2 * Real.pi) (1 : ℝ) =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => uTS (t', s)) t (1 : ℝ) := by
        have hcomp : (fun t' => uTS (t', s)) ∘ (fun r => r + 2 * Real.pi) = fun t' => uTS (t', s) :=
          funext fun r => hu_per r s
        have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => uTS (t', s)) (t + 2 * Real.pi) :=
          (huTS_smooth.comp ((contDiff_id.prod contDiff_const).contMDiff) (t + 2 * Real.pi)).mdifferentiableAt (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
        have hsh_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => r + 2 * Real.pi) t :=
          ((contDiff_id.add contDiff_const).contMDiff t).mdifferentiableAt (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
        have hshift := mfderiv_comp t hmd hsh_md
        rw [hcomp] at hshift
        have hd1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => r + 2 * Real.pi) t (1 : ℝ) = (1 : ℝ) := by
          have hadd : HasDerivAt (fun r : ℝ => r + 2 * Real.pi) (1 : ℝ) t := by
            simpa using (hasDerivAt_id t).add_const (2 * Real.pi)
          rw [mfderiv_eq_fderiv]
          change fderiv ℝ (fun r : ℝ => r + 2 * Real.pi) t (1 : ℝ) = (1 : ℝ)
          rw [hadd.hasFDerivAt.fderiv]
          simp [ContinuousLinearMap.smulRight_apply]
        have h1' := DFunLike.congr_fun hshift (1 : ℝ)
        change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => uTS (t', s)) t (1 : ℝ) =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => uTS (t', s)) (t + 2 * Real.pi)
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => r + 2 * Real.pi) t (1 : ℝ)) at h1'
        rw [hd1] at h1'; exact h1'.symm
      have htime : (((t + 2 * Real.pi) / (2 * Real.pi) : ℝ) : AN.FloerTime) =
          ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) := by
        have hdiv : (t + 2 * Real.pi) / (2 * Real.pi) = t / (2 * Real.pi) + 1 := by
          field_simp [Real.pi_ne_zero]
        rw [hdiv]; exact QuotientAddGroup.eq.mpr (by simp)
      rw [h1, h2, htime, hu_per t s]
    have he_per_z : ∀ (m : ℤ) (t s : ℝ), e (t + (m : ℝ) * (2 * Real.pi)) s = e t s := by
      intro m
      induction m using Int.induction_on with
      | hz => intro t s; simp
      | hp n ih =>
        intro t s
        rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, he_per, ih t s]
      | hn n ih =>
        intro t s
        have h3 := he_per (t + (((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))) s
        rw [show t + (((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
            t + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring] at h3
        exact h3.symm.trans (ih t s)
    -- Reduce `t₀` to `t₁ ∈ [0, 2π]` via `⌊t₀ / (2π)⌋`.
    let q : ℤ := Int.floor (t₀ / (2 * Real.pi))
    let t₁ : ℝ := t₀ - (q : ℝ) * (2 * Real.pi)
    have ht₁_mem : t₁ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      have hfl := Int.floor_le (t₀ / (2 * Real.pi))
      have hlt := Int.lt_floor_add_one (t₀ / (2 * Real.pi))
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      refine ⟨?_, ?_⟩
      · dsimp only [t₁]; rw [le_div_iff₀ h2pi] at hfl; linarith only [hfl]
      · dsimp only [t₁]; rw [div_lt_iff₀ h2pi] at hlt; linarith only [hlt]
    have he_t₁ : e t₁ s₀ = e t₀ s₀ := by
      have h1 := he_per_z q t₁ s₀
      rw [show t₁ + (q : ℝ) * (2 * Real.pi) = t₀ by dsimp only [t₁]; ring] at h1
      exact h1.symm
    rw [← he_t₁]
    clear_value t₁
    by_contra hne
    have hpos : 0 < e t₁ s₀ := lt_of_le_of_ne (floerEnergyDensity_nonneg σ _ _ t₁ s₀) (Ne.symm hne)
    -- By continuity of `e`, there is a small box `[u₀, u₁] × [s₀ - δ, s₀ + δ] ⊆ [0, 2π] × ℝ` on which `e ≥ e(t₁, s₀)/2`.
    obtain ⟨δe, hδe_pos, hδe_bd⟩ := Metric.continuousAt_iff.mp (he_cont.continuousAt (x := (t₁, s₀)))
      (e t₁ s₀ / 2) (half_pos hpos)
    let u₀ : ℝ := max 0 (t₁ - δe / 2)
    let u₁ : ℝ := min (2 * Real.pi) (t₁ + δe / 2)
    have hu_lt : u₀ < u₁ := by
      dsimp only [u₀, u₁]
      have ht1_0 : (0 : ℝ) ≤ t₁ := ht₁_mem.1
      have ht1_2 : t₁ ≤ 2 * Real.pi := ht₁_mem.2
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      exact lt_min
        (max_lt h2pi (by linarith only [ht1_2, hδe_pos]))
        (max_lt (by linarith only [ht1_0, hδe_pos]) (by linarith only [hδe_pos]))
    let v₀ : ℝ := s₀ - δe / 2
    let v₁ : ℝ := s₀ + δe / 2
    have hv_lt : v₀ < v₁ := by dsimp only [v₀, v₁]; linarith only [hδe_pos]
    have hbox_pos : 0 < (u₁ - u₀) * (v₁ - v₀) * (e t₁ s₀ / 2) := by
      have : 0 < u₁ - u₀ := sub_pos.mpr hu_lt
      have : 0 < v₁ - v₀ := sub_pos.mpr hv_lt
      positivity
    -- For large `m`, `aSeq m ≤ v₀ < v₁ ≤ bSeq m`, so `∫_0^{2π} ∫_{aSeq m}^{bSeq m} e ≥ hbox_pos`!
    have hev_m : ∀ᶠ m in atTop, aSeq m ≤ v₀ ∧ v₁ ≤ bSeq m :=
      (ha_bot.eventually (eventually_le_atBot v₀)).and (hb_top.eventually (eventually_ge_atTop v₁))
    have hev_small := (Metric.tendsto_nhds.mp hTotal_zero) ((u₁ - u₀) * (v₁ - v₀) * (e t₁ s₀ / 2)) hbox_pos
    obtain ⟨m, ⟨ha_le, hb_ge⟩, hsmall⟩ := (hev_m.and hev_small).exists
    have hlow : (u₁ - u₀) * (v₁ - v₀) * (e t₁ s₀ / 2) ≤
        ∫ t in (0 : ℝ)..(2 * Real.pi), ∫ s in (aSeq m)..(bSeq m), e t s := by
      have h1 : (∫ t in u₀..u₁, ∫ s in v₀..v₁, e t s) ≤
          ∫ t in (0 : ℝ)..(2 * Real.pi), ∫ s in (aSeq m)..(bSeq m), e t s := by
        have hinner : ∀ t ∈ Set.Icc u₀ u₁,
            (∫ s in v₀..v₁, e t s) ≤ ∫ s in (aSeq m)..(bSeq m), e t s := by
          intro t _
          rw [intervalIntegral.integral_of_le hv_lt.le,
              intervalIntegral.integral_of_le (le_trans ha_le (le_trans hv_lt.le hb_ge))]
          refine setIntegral_mono_set
            ((he_cont.comp (continuous_const.prod_mk continuous_id)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
            (ae_of_all _ fun s => floerEnergyDensity_nonneg σ _ _ t s)
            (Eventually.of_forall fun s hs => ⟨lt_of_le_of_lt ha_le hs.1, le_trans hs.2 hb_ge⟩)
        have hstep1 : (∫ t in u₀..u₁, ∫ s in v₀..v₁, e t s) ≤
            ∫ t in u₀..u₁, ∫ s in (aSeq m)..(bSeq m), e t s := by
          refine intervalIntegral.integral_mono_on hu_lt.le
            (continuousOn_intervalIntegral he_cont.continuousOn).intervalIntegrable
            (continuousOn_intervalIntegral he_cont.continuousOn).intervalIntegrable
            (fun t ht => hinner t ht)
        have hstep2 : (∫ t in u₀..u₁, ∫ s in (aSeq m)..(bSeq m), e t s) ≤
            ∫ t in (0 : ℝ)..(2 * Real.pi), ∫ s in (aSeq m)..(bSeq m), e t s := by
          rw [intervalIntegral.integral_of_le hu_lt.le, intervalIntegral.integral_of_le (by positivity)]
          refine setIntegral_mono_set
            ((continuousOn_intervalIntegral he_cont.continuousOn).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
            (ae_of_all _ fun t => intervalIntegral.integral_nonneg (le_trans ha_le (le_trans hv_lt.le hb_ge))
              (fun s _ => floerEnergyDensity_nonneg σ _ _ t s))
            (Eventually.of_forall fun t ht => ⟨lt_of_le_of_lt (le_max_left 0 _) ht.1,
              le_trans ht.2 (min_le_left _ _)⟩)
        exact hstep1.trans hstep2
      have h2 : (u₁ - u₀) * (v₁ - v₀) * (e t₁ s₀ / 2) ≤ ∫ t in u₀..u₁, ∫ s in v₀..v₁, e t s := by
        have hinner : ∀ t ∈ Set.Icc u₀ u₁, (v₁ - v₀) * (e t₁ s₀ / 2) ≤ ∫ s in v₀..v₁, e t s := by
          intro t ht
          have hge : ∀ s ∈ Set.Icc v₀ v₁, e t₁ s₀ / 2 ≤ e t s := by
            intro s hs
            have hd : dist (t, s) (t₁, s₀) < δe := by
              rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
              dsimp only
              have ht1 : t₁ - δe / 2 ≤ t := le_trans (le_max_right (0 : ℝ) (t₁ - δe / 2)) ht.1
              have ht2 : t ≤ t₁ + δe / 2 := le_trans ht.2 (min_le_right (2 * Real.pi) (t₁ + δe / 2))
              have hs1 : s₀ - δe / 2 ≤ s := by simpa [v₀] using hs.1
              have hs2 : s ≤ s₀ + δe / 2 := by simpa [v₁] using hs.2
              refine max_lt (abs_lt.mpr ⟨?_, ?_⟩) (abs_lt.mpr ⟨?_, ?_⟩)
              · linarith only [ht1, hδe_pos]
              · linarith only [ht2, hδe_pos]
              · linarith only [hs1, hδe_pos]
              · linarith only [hs2, hδe_pos]
            have hbd := hδe_bd hd
            rw [Real.dist_eq] at hbd
            dsimp only [Function.uncurry] at hbd
            linarith only [(abs_lt.mp hbd).1]
          have hle := intervalIntegral.integral_mono_on hv_lt.le (intervalIntegrable_const (μ := MeasureTheory.volume))
            ((he_cont.comp (continuous_const.prod_mk continuous_id)).intervalIntegrable _ _) hge
          rw [intervalIntegral.integral_const, smul_eq_mul] at hle
          exact hle
        have hle := intervalIntegral.integral_mono_on hu_lt.le (intervalIntegrable_const (μ := MeasureTheory.volume))
          (continuousOn_intervalIntegral he_cont.continuousOn).intervalIntegrable hinner
        rw [intervalIntegral.integral_const, smul_eq_mul] at hle
        rw [mul_assoc]
        exact hle
      exact h2.trans h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith only [hlow, hbox_pos])] at hsmall
    linarith only [hlow, hsmall]
  -- Step 7: `e = 0` everywhere implies `∂_s uTS = 0` everywhere, hence `s ↦ uTS(t, s)` is constant!
  intro t_ang s₁ s₂
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t_ang
  have hds_zero : ∀ s : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' => uTS (t, s')) s (1 : ℝ) = 0 := by
    intro s
    by_contra hne
    have hpos : 0 < M.symp.omega (uTS (t, s))
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' => uTS (t, s')) s (1 : ℝ))
        ((σ.almostComplex (AN.FloerSimplex.vertex v)).endo (uTS (t, s))
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' => uTS (t, s')) s (1 : ℝ))) :=
      (σ.tame (AN.FloerSimplex.vertex v)) (uTS (t, s)) _ hne
    have h0 := he_eq_zero t s
    dsimp only [e] at h0; unfold AN.floerEnergyDensity at h0
    rw [hline_const s] at h0
    let vt : TangentSpace 𝓘(ℝ, E) (uTS (t, s)) :=
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' => uTS (t', s)) t (1 : ℝ) -
        (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
          (fun y => σ.hamiltonian (AN.FloerSimplex.vertex v) y ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))
          (uTS (t, s))
    have hvt_nn : 0 ≤ M.symp.omega (uTS (t, s)) vt
        ((σ.almostComplex (AN.FloerSimplex.vertex v)).endo (uTS (t, s)) vt) := by
      by_cases h0' : vt = 0
      · simp [h0']
      · exact ((σ.tame (AN.FloerSimplex.vertex v)) (uTS (t, s)) vt h0').le
    dsimp only at h0
    linarith only [h0, hpos, hvt_nn]
  -- Locally constant on connected `ℝ` ⇒ globally constant!
  have hloc : IsLocallyConstant (fun s : ℝ => uTS (t, s)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s₀
    let x₀ := uTS (t, s₀)
    let φ₀ := extChartAt 𝓘(ℝ, E) x₀
    have hcont : Continuous (fun s : ℝ => uTS (t, s)) :=
      huTS_smooth.continuous.comp (continuous_const.prod_mk continuous_id)
    have hmem : (fun s => uTS (t, s)) ⁻¹' φ₀.source ∈ 𝓝 s₀ :=
      hcont.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) x₀)
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hmem
    filter_upwards [Metric.ball_mem_nhds s₀ hr] with s hs
    have hderiv_zero : ∀ r' ∈ Metric.ball s₀ r, deriv (fun s' => φ₀ (uTS (t, s'))) r' = 0 := by
      intro r' hr'
      have hsrc : uTS (t, r') ∈ φ₀.source := hsub hr'
      have hφ_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ₀ (uTS (t, r')) :=
        mdifferentiableAt_extChartAt (by simpa [φ₀, extChartAt_source] using hsrc)
      have hu_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' => uTS (t, s')) r' :=
        (huTS_smooth.comp ((contDiff_const.prod contDiff_id).contMDiff) r').mdifferentiableAt (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
      have h1 := mfderiv_comp r' hφ_md hu_md
      have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (φ₀ ∘ fun s' => uTS (t, s')) r' (1 : ℝ) =
          deriv (fun s' => φ₀ (uTS (t, s'))) r' := by
        rw [mfderiv_eq_fderiv]; exact (fderiv_deriv (f := fun s' => φ₀ (uTS (t, s')))).symm
      rw [← h2]
      have h1' := DFunLike.congr_fun h1 (1 : ℝ)
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (φ₀ ∘ fun s' => uTS (t, s')) r' (1 : ℝ) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ₀ (uTS (t, r'))
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' => uTS (t, s')) r' (1 : ℝ)) at h1'
      rw [h1', hds_zero r', map_zero]
    have hdiff : DifferentiableOn ℝ (fun s' => φ₀ (uTS (t, s'))) (Metric.ball s₀ r) := by
      intro r' hr'
      have hsrc : uTS (t, r') ∈ φ₀.source := hsub hr'
      have hφ_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ₀ (uTS (t, r')) :=
        mdifferentiableAt_extChartAt (by simpa [φ₀, extChartAt_source] using hsrc)
      have hu_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' => uTS (t, s')) r' :=
        (huTS_smooth.comp ((contDiff_const.prod contDiff_id).contMDiff) r').mdifferentiableAt (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
      exact ((hφ_md.comp r' hu_md).differentiableAt).differentiableWithinAt
    have hφ_eq := Convex.is_const_of_fderivWithin_eq_zero (convex_ball s₀ r) hdiff
      (fun r' hr' => by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hr']
        apply ContinuousLinearMap.ext
        intro rv
        rw [ContinuousLinearMap.zero_apply, show rv = rv • (1 : ℝ) by simp, _root_.map_smul,
            fderiv_deriv, hderiv_zero r' hr', smul_zero])
      hs (Metric.mem_ball_self hr)
    have hleft1 : φ₀.symm (φ₀ (uTS (t, s))) = uTS (t, s) := φ₀.left_inv (hsub hs)
    have hleft0 : φ₀.symm (φ₀ (uTS (t, s₀))) = uTS (t, s₀) := φ₀.left_inv (hsub (Metric.mem_ball_self hr))
    rw [← hleft1, hφ_eq, hleft0]
  exact hloc.apply_eq_of_isPreconnected isPreconnected_univ trivial trivial

end AutonomousTubeStokes

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize
end
