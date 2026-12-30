import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.EndpointL2Metric
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.RightInv
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.L3.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.L2Lower.Basic

/-!
# Endpoint `L²` kernel closeness along the tube deformation family (`EndpointL2.lean`)

Combines:
1. `preglue_match`: under `D.F.transport`, preglued sections at `d₁` and `d₂` coincide identically.
2. `exists_preglue_norm_bound`: `L`-independent `C_g > 0` bounding `‖g₁_L x‖ ≤ C_g * ‖x‖`.
3. `exists_preglue_defect_small`: via `floer_cutoff_commutator_norm` and
   `floerTailNorm_window_tendsto_zero` on a finite basis of `K₁ × K₂`, the stabilized operator
   defect `‖A₀ (g₁_L x)‖_{Y_L} ≤ η * ‖x‖` becomes arbitrarily small as `L → ∞`.
4. `build_analytic_bound`: given `L` above all thresholds (so `R₀` exists with `‖R₀‖ ≤ C₀`,
   `pert_small`, `L3` matches, `L2Lower` holds for `A₁` and `A₂`, `uniform_l2_bounds` holds,
   and `η₀`, `δ_op` are sufficiently small), assembles `FloerTubeAnalyticBound D.F S₁ S₂ κ₁ κ₂`.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 250000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

open MeasureTheory Set Filter Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped ENNReal ContDiff Manifold

section EndpointL2Section

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

private lemma mem_l2Sub_of_eq_top' {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {d : FloerGluingDiagram m₁ m₂} (h : d.L2Sub = ⊤) (w : d.glued.W) : w ∈ d.L2Sub := by
  rw [h]; trivial

/-- Smooth window `bumpUnit (-3/4) (3/4)`: equals `1` on `|s| ≤ 3/4` and `0` on `|s| ≥ 7/4`
(hence `0` on `|s| ≥ 2`). -/
private def winCut (s : ℝ) : ℝ := bumpUnit (-3 / 4) (3 / 4) s

private theorem winCut_contDiff : ContDiff ℝ ∞ winCut := bumpUnit_contDiff _ _

private theorem winCut_eq_one {s : ℝ} (hs : |s| ≤ 3 / 4) : winCut s = 1 :=
  bumpUnit_eq_one (by linarith [(abs_le.1 hs).1]) (by linarith [(abs_le.1 hs).2])

private theorem winCut_eq_zero {s : ℝ} (hs : 7 / 4 ≤ |s|) : winCut s = 0 := by
  by_cases h : 0 ≤ s
  · rw [abs_of_nonneg h] at hs; exact bumpUnit_eq_zero_right (by linarith)
  · rw [abs_of_neg (not_le.1 h)] at hs; exact bumpUnit_eq_zero_left (by linarith)

private theorem floerCut_contDiff' : ContDiff ℝ ∞ floerCut :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

private theorem floerCut_eq_zero_of_le_one {s : ℝ} (hs : s ≤ 1) : floerCut s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem floerCut_eq_one_of_two_le {s : ℝ} (hs : 2 ≤ s) : floerCut s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem iteratedDeriv_add_const_eq' {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    ∀ (n : ℕ) (s : ℝ), iteratedDeriv n (fun x => f (x + c)) s = iteratedDeriv n f (s + c) := by
  intro n; induction n with
  | zero => intro s; simp only [iteratedDeriv_zero]
  | succ n ih =>
    intro s
    rw [iteratedDeriv_succ, show iteratedDeriv n (fun x => f (x + c)) = fun x => iteratedDeriv n f (x + c) from funext ih]
    have hd : HasDerivAt (fun x => iteratedDeriv n f (x + c)) (deriv (iteratedDeriv n f) (s + c)) s := by
      simpa only [mul_one] using
        ((contDiff_iteratedDeriv_axis hf n).differentiable (by norm_num) (s + c)).hasDerivAt.comp s
          ((hasDerivAt_id s).add_const c)
    rw [hd.deriv, iteratedDeriv_succ]

private theorem iteratedDeriv_neg_eq' {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ (n : ℕ) (s : ℝ), iteratedDeriv n (fun x => f (-x)) s = (-1 : ℝ) ^ n * iteratedDeriv n f (-s) := by
  intro n; induction n with
  | zero => intro s; simp only [iteratedDeriv_zero, pow_zero, one_mul]
  | succ n ih =>
    intro s
    rw [iteratedDeriv_succ, show iteratedDeriv n (fun x => f (-x)) =
        fun x => (-1 : ℝ) ^ n * iteratedDeriv n f (-x) from funext ih]
    have hd : HasDerivAt (fun x => (-1 : ℝ) ^ n * iteratedDeriv n f (-x))
        ((-1 : ℝ) ^ n * (deriv (iteratedDeriv n f) (-s) * (-1 : ℝ))) s :=
      (((contDiff_iteratedDeriv_axis hf n).differentiable (by norm_num) (-s)).hasDerivAt.comp s
        (hasDerivAt_id s).neg).const_mul _
    rw [hd.deriv, iteratedDeriv_succ, pow_succ]; ring

/-- Shift-invariant `C^k` derivative bound for `floerCut (· + c)` and `floerCut (-(· - c))`. -/
private theorem exists_floerCut_deriv_bound' (m : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧
      (∀ c : ℝ, ∀ j ≤ m, ∀ s : ℝ, |iteratedDeriv j (fun x => floerCut (x + c)) s| ≤ M) ∧
      (∀ c : ℝ, ∀ j ≤ m, ∀ s : ℝ, |iteratedDeriv j (fun x => floerCut (-(x - c))) s| ≤ M) := by
  obtain ⟨M₀, hM₀, hbd⟩ := exists_deriv_bound_of_const_outside floerCut_contDiff'
    (R := 3) (cPos := 1) (cNeg := 0)
    (fun s hs => floerCut_eq_one_of_two_le (by linarith))
    (fun s hs => floerCut_eq_zero_of_le_one (by linarith)) m
  refine ⟨max 1 (M₀ + 1), le_max_left _ _, fun c j hj s => ?_, fun c j hj s => ?_⟩
  · rw [iteratedDeriv_add_const_eq' floerCut_contDiff' c j s]
    exact (hbd j hj _).trans (le_trans (by linarith) (le_max_right 1 (M₀ + 1)))
  · have h1 : (fun x : ℝ => floerCut (-(x - c))) = (fun x : ℝ => (fun y => floerCut (y + c)) (-x)) := by
      ext x; congr 1; ring
    rw [h1, iteratedDeriv_neg_eq' (f := fun y => floerCut (y + c))
        (floerCut_contDiff'.comp (contDiff_id.add contDiff_const)) j s,
      iteratedDeriv_add_const_eq' floerCut_contDiff' c j (-s),
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact (hbd j hj _).trans (le_trans (by linarith) (le_max_right 1 (M₀ + 1)))

/-- For any fixed `w : m.W`, multiplying by a sliding window `winCut (s - L)` (positive end) or
`winCut (-s - L)` (negative end) tends to `0` in `‖·‖_{m.W}` as `L → ∞`. -/
private theorem sliding_window_tendsto_zero {p' q' : FloerEnd T}
    (m : FloerModelledDatum T p' q' k δ) (b : Bool) (w : m.W) :
    ∃ M_w : ℝ, 0 ≤ M_w ∧
      ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L →
        ∃ mulW : m.W →L[ℝ] m.W,
          (∀ (u : m.W) (ξ : PlaneCoord → T.E), m.src.rel u ξ →
            m.src.rel (mulW u) (fun z => winCut ((if b then z 1 else -z 1) - L) • ξ z)) ∧
          ‖mulW w‖ < ε := by
  obtain ⟨M₀, hM₀, hbd⟩ := exists_deriv_bound_of_const_outside winCut_contDiff
    (R := 2) (cPos := 0) (cNeg := 0)
    (fun s hs => winCut_eq_zero (by rw [abs_of_nonneg (by linarith)]; linarith))
    (fun s hs => winCut_eq_zero (by rw [abs_of_nonpos (by linarith)]; linarith)) k
  obtain ⟨ξ, hξ⟩ := m.src.isRealization.exists_rep w
  let c₀ := m.src.choice
  -- Uniform bound `R_patch` on `|y 1|` over all patches of `c₀`
  have hp_bd : ∀ j : Fin c₀.m, ∃ R_j : ℝ, 0 ≤ R_j ∧ ∀ y ∈ (c₀.patch j).region, |y 1| ≤ R_j := fun j => by
    obtain ⟨C, hC⟩ := (c₀.patch j).isCompact_closure.exists_bound_of_continuousOn
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.continuousOn
    exact ⟨max C 0, le_max_right _ _, fun y hy => by
      have h1 : |y 1| ≤ C := by simpa only [Real.norm_eq_abs] using hC y (subset_closure hy)
      exact h1.trans (le_max_left _ _)⟩
  choose R_p hRp_nn hRp_bd using hp_bd
  let R_core : ℝ := max c₀.cut (∑ j : Fin c₀.m, R_p j) + 2
  have hRc_cut : c₀.cut + 2 ≤ R_core := by
    dsimp [R_core]; linarith [le_max_left c₀.cut (∑ j : Fin c₀.m, R_p j)]
  have hRc_p : ∀ j : Fin c₀.m, R_p j + 2 ≤ R_core := fun j => by
    have h1 : R_p j ≤ ∑ i : Fin c₀.m, R_p i := Finset.single_le_sum (fun i _ => hRp_nn i) (Finset.mem_univ j)
    dsimp [R_core]; linarith [le_max_right c₀.cut (∑ i : Fin c₀.m, R_p i)]
  have hmem := m.src.isRealization.rep_mem w ξ hξ
  have hft : IsFloerTail k δ c₀.cut (m.stage.includeData.1.raw.tubeExpr b (c₀.tube b) ξ) := hmem.2.2 b
  have htend := floerTailNorm_window_tendsto_zero hft winCut_contDiff (fun s hs => winCut_eq_zero (by linarith))
  refine ⟨M₀, hM₀, fun ε hε => ?_⟩
  obtain ⟨L_t, hLt⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 htend) ε hε)
  refine ⟨max L_t (R_core + 4), fun L hL => ?_⟩
  have hL_t : L_t ≤ L := (le_max_left _ _).trans hL
  have hL_c : R_core + 4 ≤ L := (le_max_right _ _).trans hL
  let φ : ℝ → ℝ := fun s => winCut ((if b then s else -s) - L)
  have hφ_cd : ContDiff ℝ ∞ φ := by
    cases b <;> dsimp only [φ]
    · exact winCut_contDiff.comp (contDiff_id.neg.sub contDiff_const)
    · exact winCut_contDiff.comp (contDiff_id.sub contDiff_const)
  have hφ_bd : ∀ j ≤ k, ∀ s : ℝ, |iteratedDeriv j φ s| ≤ M₀ := fun j hj s => by
    cases b with
    | true =>
      change |iteratedDeriv j (fun x => winCut (x - L)) s| ≤ M₀
      have h1 : (fun x : ℝ => winCut (x - L)) = fun x => winCut (x + (-L)) := by ext x; rw [sub_eq_add_neg]
      rw [h1, iteratedDeriv_add_const_eq' winCut_contDiff (-L) j s]; exact hbd j hj _
    | false =>
      change |iteratedDeriv j (fun x => winCut (-x - L)) s| ≤ M₀
      have h1 : (fun x : ℝ => winCut (-x - L)) = fun x => (fun y => winCut (y + (-L))) (-x) := by
        ext x; rw [sub_eq_add_neg]
      rw [h1, iteratedDeriv_neg_eq' (f := fun y => winCut (y + (-L)))
          (winCut_contDiff.comp (contDiff_id.add contDiff_const)) j s,
        iteratedDeriv_add_const_eq' winCut_contDiff (-L) j (-s),
        abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hbd j hj _
  have hφ_pos : ∀ s : ℝ, |L| + 3 ≤ s → φ s = 0 := fun s hs => by
    cases b <;> simp only [φ, Bool.false_eq_true, ↓reduceIte]
    · exact winCut_eq_zero (by rw [abs_of_neg (by linarith [le_abs_self L, neg_abs_le L])]; linarith [le_abs_self L, neg_abs_le L])
    · exact winCut_eq_zero (by rw [abs_of_nonneg (by linarith [le_abs_self L])]; linarith [le_abs_self L])
  have hφ_neg : ∀ s : ℝ, s ≤ -(|L| + 3) → φ s = 0 := fun s hs => by
    cases b <;> simp only [φ, Bool.false_eq_true, ↓reduceIte]
    · exact winCut_eq_zero (by rw [abs_of_nonneg (by linarith [le_abs_self L])]; linarith [le_abs_self L])
    · exact winCut_eq_zero (by rw [abs_of_neg (by linarith [le_abs_self L, neg_abs_le L])]; linarith [le_abs_self L, neg_abs_le L])
  obtain ⟨mulW, _, hmulW_rep⟩ := exists_axis_mul_src m.src hM₀ hφ_cd hφ_pos hφ_neg hφ_bd
  refine ⟨mulW, hmulW_rep, ?_⟩
  have hrel := hmulW_rep w ξ hξ
  have hnorm_eq : ‖mulW w‖ = c₀.sourceNorm (fun z => φ (z 1) • ξ z) :=
    m.src.isRealization.norm_rep _ _ hrel
  rw [hnorm_eq]
  -- Every patch norm and the opposite tail norm vanish identically; the `b`-tail equals `floerTailNorm ... < ε`!
  have hpatch0 : ∀ j : Fin c₀.m,
      chartSobolevNormVec (c₀.patch j).region k 2 ((c₀.patch j).expr (fun z => φ (z 1) • ξ z)) = 0 := fun j => by
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : ∀ y ∈ (c₀.patch j).region, (c₀.patch j).expr (fun z => φ (z 1) • ξ z) y i = 0 := fun y hy => by
      have hyR : |y 1| ≤ R_p j := hRp_bd j y hy
      have hφ0 : φ (y 1) = 0 := by
        cases b <;> simp only [φ, Bool.false_eq_true, ↓reduceIte]
        · exact winCut_eq_zero (by rw [abs_of_neg (by linarith [(abs_le.1 hyR).1, hRc_p j])]; linarith [(abs_le.1 hyR).1, hRc_p j])
        · exact winCut_eq_zero (by rw [abs_of_neg (by linarith [(abs_le.1 hyR).2, hRc_p j])]; linarith [(abs_le.1 hyR).2, hRc_p j])
      simp [FloerPatch.expr, hφ0]
    have hjw : HasChartWeakJet (c₀.patch j).region k 2
        (fun y => (c₀.patch j).expr (fun z => φ (z 1) • ξ z) y i) (fun _ _ => 0) := fun ab _ => ⟨by
      have hae : (fun y => (c₀.patch j).expr (fun z => φ (z 1) • ξ z) y i) =ᵐ[volume.restrict (c₀.patch j).region]
          (fun _ => (0 : ℝ)) := by
        filter_upwards [ae_restrict_mem (c₀.patch j).isOpen_region.measurableSet] with y hy; exact h0 y hy
      refine (chartWeakDerivWord_congr _ _ hae _).2 ?_
      change chartWeakDerivWord _ (chartDirectionWord ab) (fun _ => 0) (fun _ => 0)
      induction (chartDirectionWord ab) with
      | nil => exact EventuallyEq.rfl
      | cons _ _ ih =>
        exact ⟨fun _ => 0, ih,
          fun _ _ => ⟨_, self_mem_nhdsWithin, integrableOn_zero⟩,
          fun _ _ => ⟨_, self_mem_nhdsWithin, integrableOn_zero⟩,
          fun _ _ => by simp⟩, Memℒp.zero⟩
    have hen0 : chartSobolevENorm (c₀.patch j).region k 2
        (fun y => (c₀.patch j).expr (fun z => φ (z 1) • ξ z) y i) = 0 := by
      refine le_antisymm ((Tube.enorm_le_jet hjw).trans_eq ?_) (zero_le _)
      rw [Tube.jetPow_eq]
      simp only [zero_pow (by norm_num : 2 ≠ 0), ENNReal.ofReal_zero, lintegral_zero,
        Finset.sum_const_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    simp [chartSobolevNorm, hen0]
  have hopp0 : floerTailNorm k δ c₀.cut
      (m.stage.includeData.1.raw.tubeExpr (!b) (c₀.tube (!b)) (fun z => φ (z 1) • ξ z)) = 0 := by
    refine le_antisymm ?_ floerTailNorm_nonneg
    refine floerTailNorm_le_of_jetPow_le (C := 0) le_rfl (G := fun _ _ _ => 0) (fun i ab _ => ⟨?_, fun _ => rfl, aestronglyMeasurable_const⟩) ?_
    · have hae : (fun y => m.stage.includeData.1.raw.tubeExpr (!b) (c₀.tube (!b)) (fun z => φ (z 1) • ξ z) y i) =ᵐ[volume.restrict (endStrip c₀.cut)]
          (fun _ => (0 : ℝ)) := by
        filter_upwards [ae_restrict_mem (isOpen_endStrip' c₀.cut).measurableSet] with y hy
        have hy_gt : c₀.cut < y 1 := hy
        have hφ0 : φ ((reflectAt (!b) y) 1) = 0 := by
          cases b <;> simp only [φ, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          · have hr : (reflectAt true y) 1 = y 1 := by simp [reflectAt, planeDir]
            rw [hr]
            exact winCut_eq_zero (by rw [abs_of_neg (by linarith [c₀.zero_le_cut])]; linarith [c₀.zero_le_cut])
          · have hr : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
            rw [hr]
            exact winCut_eq_zero (by rw [abs_of_neg (by linarith [c₀.zero_le_cut])]; linarith [c₀.zero_le_cut])
        simp only [FloerCylinderInput.tubeExpr, hφ0, zero_smul, map_zero]; rfl
      refine (chartWeakDerivWord_congr _ _ hae _).2 ?_
      change chartWeakDerivWord _ (chartDirectionWord ab) (fun _ => 0) (fun _ => 0)
      induction (chartDirectionWord ab) with
      | nil => exact EventuallyEq.rfl
      | cons _ _ ih =>
        exact ⟨fun _ => 0, ih,
          fun _ _ => ⟨_, self_mem_nhdsWithin, integrableOn_zero⟩,
          fun _ _ => ⟨_, self_mem_nhdsWithin, integrableOn_zero⟩,
          fun _ _ => by simp⟩
    · unfold floerTailJetPow
      simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, ENNReal.ofReal_zero, lintegral_zero,
        Finset.sum_const_zero, le_refl]
  have hbtail : floerTailNorm k δ c₀.cut
      (m.stage.includeData.1.raw.tubeExpr b (c₀.tube b) (fun z => φ (z 1) • ξ z)) < ε := by
    have heq_f : m.stage.includeData.1.raw.tubeExpr b (c₀.tube b) (fun z => φ (z 1) • ξ z) =
        fun y => winCut (y 1 - L) • m.stage.includeData.1.raw.tubeExpr b (c₀.tube b) ξ y := by
      ext y i
      have harg : (if b then (reflectAt b y) 1 else -(reflectAt b y) 1) = y 1 := by
        cases b
        · simp [reflectAt, planeDir]; ring
        · simp [reflectAt, planeDir]
      simp only [FloerCylinderInput.tubeExpr, _root_.map_smul, Pi.smul_apply]
      dsimp only [φ]
      rw [harg]; rfl
    rw [heq_f]
    have h1 := hLt L hL_t
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg floerTailNorm_nonneg] at h1
  unfold FloerNormChoice.sourceNorm FloerNormChoice.alongNorm
  change (∑ j : Fin c₀.m, chartSobolevNormVec (c₀.patch j).region k 2 ((c₀.patch j).expr (fun z => φ (z 1) • ξ z))) +
      (∑ b' : Bool, floerTailNorm k δ c₀.cut (m.stage.includeData.1.raw.tubeExpr b' (c₀.tube b') (fun z => φ (z 1) • ξ z))) < ε
  simp only [hpatch0, Finset.sum_const_zero, zero_add, Fintype.sum_bool]
  cases b with
  | true =>
    change floerTailNorm k δ c₀.cut
      (m.stage.includeData.1.raw.tubeExpr false (c₀.tube false) (fun z => φ (z 1) • ξ z)) = 0 at hopp0
    rw [hopp0, add_zero]; exact hbtail
  | false =>
    change floerTailNorm k δ c₀.cut
      (m.stage.includeData.1.raw.tubeExpr true (c₀.tube true) (fun z => φ (z 1) • ξ z)) = 0 at hopp0
    rw [hopp0, zero_add]; exact hbtail

private theorem preglue_match_congr
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {A₁ A₂ : FloerTube q} {L : ℝ}
    {F₁ F₂ : FloerTubeDeformFamily m₁ m₂ A₁ A₂ L} (hF : F₁ = F₂)
    {w₁ : m₁.W} {w₂ : m₂.W}
    (h : F₂.transport.entry (F₂.d₁.preglue (w₁, w₂)) = F₂.transport.entry' (F₂.d₂.preglue (w₁, w₂))) :
    F₁.transport.entry (F₁.d₁.preglue (w₁, w₂)) = F₁.transport.entry' (F₁.d₂.preglue (w₁, w₂)) := by
  subst hF; exact h

private theorem preglue_match_base
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {A₁ A₂ : FloerTube q} {L : ℝ}
    (F₀ : FloerTubeDeformFamily m₁ m₂ A₁ A₂ L) (w₁ : m₁.W) (w₂ : m₂.W) :
    F₀.transport.entry (F₀.d₁.preglue (w₁, w₂)) =
      F₀.transport.entry' (F₀.d₂.preglue (w₁, w₂)) := by
  letI := F₀.dataFam.normedWs
  letI := F₀.dataFam.spaceWs
  refine Exists.elim (m₁.src.isRealization.exists_rep w₁) fun ξ₁ hξ₁ => ?_
  refine Exists.elim (m₂.src.isRealization.exists_rep w₂) fun ξ₂ hξ₂ => ?_
  refine Exists.elim (F₀.d₁.preglue_rep w₁ w₂ ξ₁ ξ₂ hξ₁ hξ₂) fun ζ₁ hζ₁_pair => ?_
  refine Exists.elim (F₀.d₂.preglue_rep w₁ w₂ ξ₁ ξ₂ hξ₁ hξ₂) fun ζ₂ hζ₂_pair => ?_
  have h1 := F₀.dataFam.entry_rep (F₀.d₁.preglue (w₁, w₂)) ζ₁ hζ₁_pair.1
  have h1' := F₀.dataFam.src_rep 1 (F₀.transport.entry (F₀.d₁.preglue (w₁, w₂))) ζ₁ h1
  have h2 := F₀.dataFam.entry_rep' (F₀.d₂.preglue (w₁, w₂)) ζ₂ hζ₂_pair.1
  have hsh1 : F₀.d₁.shift = !₂[0, -L] := F₀.preglue₁.1
  have hsh2 : F₀.d₂.shift = !₂[0, -L] := F₀.preglue₂.1
  have hae : ∀ᵐ y : PlaneCoord, F₀.dataFam.srcTransport 1 y (ζ₁ y) = ζ₂ y := by
    filter_upwards [hζ₁_pair.2, hζ₂_pair.2] with y hy₁ hy₂
    rw [hy₁, hy₂, hsh1, hsh2]
    by_cases h1 : 1 ≤ |y 1|
    · rw [F₀.srcTransport_outside 1 y h1]; rfl
    · push_neg at h1
      have ha := abs_lt.1 h1
      rw [floerCut_eq_zero_of_le_one (by linarith), floerCut_eq_zero_of_le_one (by linarith),
        zero_smul, zero_smul, add_zero, map_zero]
  have hΦ := src_eq_of_ae' (F₀.dataFam.src 1) h1' h2 hae
  exact (F₀.dataFam.Φ 1).injective hΦ

/-- Preglued sections at `d₁` and `d₂` coincide identically under `D.F.transport`. -/
theorem preglue_match
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {hm : m₁.stage.path.matches m₂.stage.path}
    {A₁ A₂ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁}
    {G : FixedGluingConstants m₁ m₂ A₁ S_q}
    {P : TubeDeformThreshold m₁ m₂ A₁ A₂}
    {Q₁ : EndTailThreshold m₁ A₁} {Q₂ : PosEndTailThreshold m₂ A₁}
    {L : ℝ} {hL_nd : neckDeformMinL P ≤ L}
    {hL_R : (max m₁.R m₂.R : ℝ) ≤ L / 2 - 4}
    {hL_tail : max (max Q₁.N Q₂.N) (G.M_all + 8) ≤ L / 2 - 4}
    {hUq_def : ∀ τ : unitInterval, neckDeformStage P L hL_nd τ ∈ G.V_iso}
    {hUq_t1 : tail1Stage Q₁ (L / 2 - 4)
      (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])) ∈ G.V_iso}
    {hUq_t2 : tail2Stage m₁ Q₂ (L / 2 - 4)
      (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])) ∈ G.V_iso}
    {qf : QFactoredDeformFamily m₁ m₂ hm A₁ A₂ S_q P L hL_nd
      (fun τ => (G.hV_iso _ (hUq_def τ)).choose)}
    (D : GluedSplitData m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf)
    (w₁ : m₁.W) (w₂ : m₂.W) :
    D.F.transport.entry (D.F.d₁.preglue (w₁, w₂)) =
      D.F.transport.entry' (D.F.d₂.preglue (w₁, w₂)) := by
  refine preglue_match_congr D.F_eq ?_
  dsimp only [renormTubeDeformFamily]
  exact congrArg D.eW (preglue_match_base qf.F₀ w₁ w₂)

private theorem deriv_floerCut_add_eq_zero {L t : ℝ} (ht : t + L < 1) :
    deriv (fun x : ℝ => floerCut (x + L)) t = 0 := by
  have hloc : (fun x : ℝ => floerCut (x + L)) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
    filter_upwards [Iio_mem_nhds (show t < 1 - L by linarith)] with x hx
    have hx' : x < 1 - L := hx
    exact floerCut_eq_zero_of_le_one (by linarith)
  rw [hloc.deriv_eq, deriv_const]

private theorem deriv_floerCut_add_eq (L y : ℝ) :
    deriv (fun x : ℝ => floerCut (x + L)) (y - L) = deriv floerCut y := by
  have hf0 : HasDerivAt floerCut (deriv floerCut y) (y - L + L) := by
    rw [sub_add_cancel]; exact (floerCut_contDiff'.differentiable (by norm_num) y).hasDerivAt
  have h1 := HasDerivAt.comp (y - L) hf0 ((hasDerivAt_id (y - L)).add_const L)
  simpa only [Function.comp_def, id_eq, mul_one] using h1.deriv

private theorem deriv_floerCut_eq_zero_of_two_lt {y : ℝ} (hy : 2 < y) :
    deriv floerCut y = 0 := by
  have hloc : floerCut =ᶠ[𝓝 y] (fun _ => (1 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds hy] with x hx
    exact floerCut_eq_one_of_two_le (le_of_lt hx)
  rw [hloc.deriv_eq, deriv_const]

private theorem deriv_floerCut_neg_sub_eq_zero {L t : ℝ} (ht : L - 1 < t) :
    deriv (fun x : ℝ => floerCut (-(x - L))) t = 0 := by
  have hloc : (fun x : ℝ => floerCut (-(x - L))) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    have hx' : L - 1 < x := hx
    exact floerCut_eq_zero_of_le_one (by linarith)
  rw [hloc.deriv_eq, deriv_const]

private theorem deriv_floerCut_neg_sub_eq (L y : ℝ) :
    deriv (fun x : ℝ => floerCut (-(x - L))) (y + L) = deriv (fun s : ℝ => floerCut (-s)) y := by
  have hf0 : HasDerivAt (fun s => floerCut (-s)) (deriv (fun s => floerCut (-s)) y) (y + L - L) := by
    rw [add_sub_cancel_right]
    exact ((floerCut_contDiff'.comp contDiff_id.neg).differentiable (by norm_num) y).hasDerivAt
  have h1 := HasDerivAt.comp (y + L) hf0 ((hasDerivAt_id (y + L)).sub_const L)
  simpa only [Function.comp_def, id_eq, mul_one] using h1.deriv

private theorem deriv_floerCut_neg_eq_zero_of_lt_neg_two {y : ℝ} (hy : y < -2) :
    deriv (fun s : ℝ => floerCut (-s)) y = 0 := by
  have hloc : (fun s : ℝ => floerCut (-s)) =ᶠ[𝓝 y] (fun _ => (1 : ℝ)) := by
    filter_upwards [Iio_mem_nhds hy] with x hx
    have hx' : x < -2 := hx
    exact floerCut_eq_one_of_two_le (by linarith)
  rw [hloc.deriv_eq, deriv_const]

private theorem smul_ite_comp_zero {P : Prop} [Decidable P] {c : ℝ}
    {A : T.E →L[ℝ] T.E} {u : PlaneCoord →L[ℝ] T.E} (hu : u = 0) :
    c • (if P then A.comp u else u) = 0 := by
  subst hu; split_ifs
  · rw [ContinuousLinearMap.comp_zero, smul_zero]
  · rw [smul_zero]

private theorem ite_comp_eq_of_id {P : Prop} [Decidable P]
    {A : T.E →L[ℝ] T.E} {u v : PlaneCoord →L[ℝ] T.E}
    (hA : P → ∀ x : T.E, A x = x) (huv : u = v) :
    (if P then A.comp u else u) = v := by
  subst huv
  split_ifs with h
  · ext z; exact hA h (u z)
  · rfl

private theorem volume_axis_eq_zero (c : ℝ) : volume {y : PlaneCoord | y 1 = c} = 0 := by
  let S : Submodule ℝ PlaneCoord := LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap
  have hSne : S ≠ ⊤ := by
    intro htop
    have hmem : (planeDir 1 : PlaneCoord) ∈ S := by rw [htop]; trivial
    have h1 : (planeDir 1 : PlaneCoord) 1 = 0 := hmem
    simp [planeDir] at h1
  have heq : {y : PlaneCoord | y 1 = c} = (fun y => y + -(c • planeDir 1)) ⁻¹' (S : Set PlaneCoord) := by
    ext y; change y 1 = c ↔ (y + -(c • planeDir 1)) 1 = 0
    have : (y + -(c • planeDir 1) : PlaneCoord) 1 = y 1 - c := by simp [planeDir, sub_eq_add_neg]
    rw [this, sub_eq_zero]
  rw [heq, measure_preimage_add_right]; exact Measure.addHaar_submodule volume S hSne

private theorem ae_of_axis_cut3 {α : Type*} {f g : PlaneCoord → α}
    (h1 : ∀ᵐ y ∂volume.restrict {y : PlaneCoord | y 1 ∈ Set.Iio (-1 : ℝ)}, f y = g y)
    (h2 : ∀ᵐ y ∂volume.restrict {y : PlaneCoord | y 1 ∈ Set.Ioo (-1 : ℝ) 1}, f y = g y)
    (h3 : ∀ᵐ y ∂volume.restrict {y : PlaneCoord | y 1 ∈ Set.Ioi (1 : ℝ)}, f y = g y) :
    ∀ᵐ y : PlaneCoord, f y = g y := by
  have hm1 : MeasurableSet {y : PlaneCoord | y 1 ∈ Set.Iio (-1 : ℝ)} :=
    (isOpen_Iio.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet
  have hm2 : MeasurableSet {y : PlaneCoord | y 1 ∈ Set.Ioo (-1 : ℝ) 1} :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet
  have hm3 : MeasurableSet {y : PlaneCoord | y 1 ∈ Set.Ioi (1 : ℝ)} :=
    (isOpen_Ioi.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet
  rw [ae_restrict_iff' hm1] at h1
  rw [ae_restrict_iff' hm2] at h2
  rw [ae_restrict_iff' hm3] at h3
  have hne1 : ∀ᵐ y : PlaneCoord, y 1 ≠ -1 := by
    rw [ae_iff]; simpa only [not_not] using volume_axis_eq_zero (-1)
  have hne2 : ∀ᵐ y : PlaneCoord, y 1 ≠ 1 := by
    rw [ae_iff]; simpa only [not_not] using volume_axis_eq_zero 1
  filter_upwards [h1, h2, h3, hne1, hne2] with y hy1 hy2 hy3 hne_m1 hne_p1
  rcases lt_or_gt_of_ne hne_m1 with hm | hm
  · exact hy1 hm
  · rcases lt_or_gt_of_ne hne_p1 with hp | hp
    · exact hy2 ⟨hm, hp⟩
    · exact hy3 hp

private def preglueDefectMap {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {A₁ A₂ : FloerTube q} {C₁ : FloerCompactStabilization m₁} {C₂ : FloerCompactStabilization m₂}
    {I : AuxInnerProduct (C₁.n + C₂.n)} {L : ℝ}
    (F : FloerTubeDeformFamily m₁ m₂ A₁ A₂ L)
    (S₁ : FloerStabilization F.d₁) (hM₁ : S₁.Matches C₁ C₂ I) :
    (stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L) →ₗ[ℝ] F.transport.Y :=
  { toFun := fun z => F.transport.exit
      (F.d₁.glued.op (F.d₁.preglue (z.1.1.2, z.2.1.2)) +
        S₁.L₃ (matchAuxJoin S₁ hM₁ (z.1.1.1, z.2.1.1)))
    map_add' := fun u v => by
      show F.transport.exit (F.d₁.glued.op (F.d₁.preglue ((u.1.1.2, u.2.1.2) + (v.1.1.2, v.2.1.2))) +
          S₁.L₃ (matchAuxJoin S₁ hM₁ ((u.1.1.1, u.2.1.1) + (v.1.1.1, v.2.1.1)))) =
        F.transport.exit (F.d₁.glued.op (F.d₁.preglue (u.1.1.2, u.2.1.2)) +
          S₁.L₃ (matchAuxJoin S₁ hM₁ (u.1.1.1, u.2.1.1))) +
        F.transport.exit (F.d₁.glued.op (F.d₁.preglue (v.1.1.2, v.2.1.2)) +
          S₁.L₃ (matchAuxJoin S₁ hM₁ (v.1.1.1, v.2.1.1)))
      rw [map_add F.d₁.preglue, map_add F.d₁.glued.op, map_add (matchAuxJoin S₁ hM₁),
        map_add S₁.L₃, ← map_add F.transport.exit]
      congr 1; abel
    map_smul' := fun c u => by
      show F.transport.exit (F.d₁.glued.op (F.d₁.preglue (c • (u.1.1.2, u.2.1.2))) +
          S₁.L₃ (matchAuxJoin S₁ hM₁ (c • (u.1.1.1, u.2.1.1)))) = _
      rw [_root_.map_smul F.d₁.preglue, _root_.map_smul F.d₁.glued.op,
        _root_.map_smul (matchAuxJoin S₁ hM₁), _root_.map_smul S₁.L₃,
        ← smul_add, _root_.map_smul F.transport.exit]; rfl }

private theorem preglue_norm_congr
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {A₁ A₂ : FloerTube q} {C₁ : FloerCompactStabilization m₁} {C₂ : FloerCompactStabilization m₂}
    {L C_g : ℝ} {F₁ F₂ : FloerTubeDeformFamily m₁ m₂ A₁ A₂ L} (hF : F₁ = F₂)
    (e : (Aux C₁.n × Aux C₂.n) ≃ₗ[ℝ] Aux (C₁.n + C₂.n))
    (x : stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L)
    (h : ‖(e.toLinearMap (x.1.1.1, x.2.1.1), F₂.transport.entry (F₂.d₁.preglue (x.1.1.2, x.2.1.2)))‖ ≤ C_g * ‖x‖) :
    ‖(e.toLinearMap (x.1.1.1, x.2.1.1), F₁.transport.entry (F₁.d₁.preglue (x.1.1.2, x.2.1.2)))‖ ≤ C_g * ‖x‖ := by
  subst hF; exact h

/-- Uniform `L`-independent norm bound `‖g₁_L x‖ ≤ C_g * ‖x‖` on the preglued kernel map. -/
theorem exists_preglue_norm_bound
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (hm : m₁.stage.path.matches m₂.stage.path)
    (A₁ A₂ : FloerTube q) (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (S_q : ConstOrbitSetup m₁ A₁) (G : FixedGluingConstants m₁ m₂ A₁ S_q)
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂)
    (Q₁ : EndTailThreshold m₁ A₁) (Q₂ : PosEndTailThreshold m₂ A₁) :
    ∃ C_g : ℝ, 0 < C_g ∧
      ∀ (L : ℝ) (hL_nd : neckDeformMinL P ≤ L)
        (hL_R : (max m₁.R m₂.R : ℝ) ≤ L / 2 - 4)
        (hL_tail : max (max Q₁.N Q₂.N) (G.M_all + 8) ≤ L / 2 - 4)
        (hUq_def : ∀ τ : unitInterval, neckDeformStage P L hL_nd τ ∈ G.V_iso)
        (hUq_t1 : tail1Stage Q₁ (L / 2 - 4)
          (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
            (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])) ∈ G.V_iso)
        (hUq_t2 : tail2Stage m₁ Q₂ (L / 2 - 4)
          (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
            (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])) ∈ G.V_iso)
        (qf : QFactoredDeformFamily m₁ m₂ hm A₁ A₂ S_q P L hL_nd
          (fun τ => (G.hV_iso _ (hUq_def τ)).choose))
        (D : GluedSplitData m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf)
        (e : (Aux C₁.n × Aux C₂.n) ≃ₗ[ℝ] Aux (C₁.n + C₂.n)),
        (∀ a₁ a₂ i, e.toLinearMap (a₁, a₂) i = Fin.addCases a₁ a₂ i) →
        ∀ x : stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L,
          ‖(e.toLinearMap (x.1.1.1, x.2.1.1),
            D.F.transport.entry (D.F.d₁.preglue (x.1.1.2, x.2.1.2)))‖ ≤ C_g * ‖x‖ := by
  obtain ⟨M_fc, hMfc, hbd1, hbd2⟩ := exists_floerCut_deriv_bound' k
  let C_g : ℝ := max 1 (axisMultConst k M_fc)
  have hCg_pos : 0 < C_g := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C_g, hCg_pos, ?_⟩
  intro L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf D e he x
  refine preglue_norm_congr D.F_eq e x ?_
  have hcol := mk_gluedCollarProps m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf
  -- Auxiliary component bound: `‖e (a₁, a₂)‖ ≤ ‖x‖`
  have haux : ‖e.toLinearMap (x.1.1.1, x.2.1.1)‖ ≤ C_g * ‖x‖ := by
    have hle : ‖e.toLinearMap (x.1.1.1, x.2.1.1)‖ ≤ ‖x‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => ?_
      rw [he]
      refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
      · simp only [Fin.addCases_left]
        exact (norm_le_pi_norm x.1.1.1 i₁).trans ((le_max_left _ _).trans (le_max_left _ _))
      · simp only [Fin.addCases_right]
        exact (norm_le_pi_norm x.2.1.1 i₂).trans ((le_max_left _ _).trans (le_max_right _ _))
    exact hle.trans (le_mul_of_one_le_left (norm_nonneg x) (le_max_left _ _))
  -- Section component bound: `‖entry (preglue (w₁, w₂))‖ = ‖splitW (preglue (w₁, w₂))‖ ≤ axisMultConst k M_fc * ‖x‖`
  have hsec : ‖(renormTubeDeformFamily qf.F₀ D.eW D.eY).transport.entry
      ((renormTubeDeformFamily qf.F₀ D.eW D.eY).d₁.preglue (x.1.1.2, x.2.1.2))‖ ≤ C_g * ‖x‖ := by
    change ‖D.eW (qf.F₀.transport.entry (qf.F₀.d₁.preglue (x.1.1.2, x.2.1.2)))‖ ≤ C_g * ‖x‖
    rw [D.norm_eW]
    refine Exists.elim (m₁.src.isRealization.exists_rep x.1.1.2) fun (ξ₁ : PlaneCoord → T.E) hξ₁ => ?_
    refine Exists.elim (m₂.src.isRealization.exists_rep x.2.1.2) fun (ξ₂ : PlaneCoord → T.E) hξ₂ => ?_
    refine Exists.elim (qf.F₀.d₁.preglue_rep x.1.1.2 x.2.1.2 ξ₁ ξ₂ hξ₁ hξ₂) fun ζ hζ_pair => ?_
    have hsp := D.splitW_rep (qf.F₀.d₁.preglue (x.1.1.2, x.2.1.2)) ζ hζ_pair.1
    have hsh : qf.F₀.d₁.shift = !₂[0, -L] := qf.F₀.preglue₁.1
    refine Exists.elim (exists_axis_mul_src m₁.src (by linarith : 0 ≤ M_fc)
      (show ContDiff ℝ ∞ (fun s => floerCut (s + L)) from floerCut_contDiff'.comp (contDiff_id.add contDiff_const))
      (R := |L| + 3) (cPos := 1) (cNeg := 0)
      (fun s hs => floerCut_eq_one_of_two_le (by linarith [neg_abs_le L]))
      (fun s hs => floerCut_eq_zero_of_le_one (by linarith [le_abs_self L])) (hbd1 L)) fun mul1 hmul1_p => ?_
    refine Exists.elim (exists_axis_mul_src m₂.src (by linarith : 0 ≤ M_fc)
      (show ContDiff ℝ ∞ (fun s => floerCut (-(s - L))) from floerCut_contDiff'.comp (contDiff_id.sub contDiff_const).neg)
      (R := |L| + 3) (cPos := 0) (cNeg := 1)
      (fun s hs => floerCut_eq_zero_of_le_one (by linarith [le_abs_self L]))
      (fun s hs => floerCut_eq_one_of_two_le (by linarith [neg_abs_le L])) (hbd2 L)) fun mul2 hmul2_p => ?_
    have h1_eq : (D.splitW (qf.F₀.d₁.preglue (x.1.1.2, x.2.1.2))).1 = mul1 x.1.1.2 := by
      refine src_eq_of_ae' m₁.src hsp.1 (hmul1_p.2 x.1.1.2 ξ₁ hξ₁) ?_
      have hmp := (measurePreserving_add_right volume (L • planeDir 1)).quasiMeasurePreserving.ae hζ_pair.2
      filter_upwards [hmp] with z hz
      have hz1 : (z + L • planeDir 1) 1 = z 1 + L := by simp [planeDir]
      have hvec1 : z + L • planeDir 1 + !₂[0, -L] = z := by ext i; fin_cases i <;> simp [planeDir]
      by_cases hle : z 1 + L ≤ 1
      · rw [floerCut_eq_zero_of_le_one (s := z 1 + L) hle, zero_smul]
        by_cases hneg : z 1 + L ≤ -1
        · rw [floerStep_zero_of_le_neg_one hneg, zero_smul]
        · have hζ0 : ζ (z + L • planeDir 1) = 0 := by
            rw [hz, hsh, hvec1, hz1, floerCut_eq_zero_of_le_one (s := z 1 + L) hle,
              floerCut_eq_zero_of_le_one (s := -(z 1 + L)) (by linarith), zero_smul, zero_smul, add_zero]
          rw [hζ0]; split_ifs <;> simp
      · push_neg at hle
        have hζ1 : ζ (z + L • planeDir 1) = floerCut (z 1 + L) • ξ₁ z := by
          rw [hz, hsh, hvec1, hz1, floerCut_eq_zero_of_le_one (s := -(z 1 + L)) (by linarith),
            zero_smul, add_zero]
        rw [floerStep_one_of_one_le hle.le, one_smul, hζ1]
        split_ifs with hlt
        · exact hcol.hT1_src_id (z + L • planeDir 1) (by rw [hz1]; exact hle.le) hlt _
        · rfl
    have h2_eq : (D.splitW (qf.F₀.d₁.preglue (x.1.1.2, x.2.1.2))).2 = mul2 x.2.1.2 := by
      refine src_eq_of_ae' m₂.src hsp.2 (hmul2_p.2 x.2.1.2 ξ₂ hξ₂) ?_
      have hmp := (measurePreserving_add_right volume ((-L) • planeDir 1)).quasiMeasurePreserving.ae hζ_pair.2
      filter_upwards [hmp] with z hz
      have hz1 : (z + (-L) • planeDir 1) 1 = z 1 - L := by simp [planeDir]; ring
      have hvec2 : z + (-L) • planeDir 1 - !₂[0, -L] = z := by ext i; fin_cases i <;> simp [planeDir]
      by_cases hge : -1 ≤ z 1 - L
      · rw [floerCut_eq_zero_of_le_one (s := -(z 1 - L)) (by linarith), zero_smul]
        by_cases hpos : 1 ≤ z 1 - L
        · rw [floerStep_one_of_one_le hpos, sub_self, zero_smul]
        · have hζ0 : ζ (z + (-L) • planeDir 1) = 0 := by
            rw [hz, hsh, hvec2, hz1, floerCut_eq_zero_of_le_one (s := z 1 - L) (by linarith),
              floerCut_eq_zero_of_le_one (s := -(z 1 - L)) (by linarith), zero_smul, zero_smul, add_zero]
          rw [hζ0]; split_ifs <;> simp
      · push_neg at hge
        have hζ2 : ζ (z + (-L) • planeDir 1) = floerCut (-(z 1 - L)) • ξ₂ z := by
          rw [hz, hsh, hvec2, hz1, floerCut_eq_zero_of_le_one (s := z 1 - L) (by linarith),
            zero_smul, zero_add]
        rw [floerStep_zero_of_le_neg_one hge.le, sub_zero, one_smul, hζ2]
        split_ifs with hlt
        · exact hcol.hT2_src_id (z + (-L) • planeDir 1) (by rw [hz1]; exact hge.le) hlt _
        · rfl
    refine max_le ?_ ?_
    · rw [h1_eq]
      calc ‖mul1 x.1.1.2‖ ≤ axisMultConst k M_fc * ‖x.1.1.2‖ :=
            (mul1.le_opNorm _).trans (mul_le_mul_of_nonneg_right hmul1_p.1 (norm_nonneg _))
        _ ≤ C_g * ‖x‖ := mul_le_mul (le_max_right _ _) ((le_max_right _ _).trans (le_max_left _ _))
            (norm_nonneg _) hCg_pos.le
    · rw [h2_eq]
      calc ‖mul2 x.2.1.2‖ ≤ axisMultConst k M_fc * ‖x.2.1.2‖ :=
            (mul2.le_opNorm _).trans (mul_le_mul_of_nonneg_right hmul2_p.1 (norm_nonneg _))
        _ ≤ C_g * ‖x‖ := mul_le_mul (le_max_right _ _) ((le_max_right _ _).trans (le_max_right _ _))
            (norm_nonneg _) hCg_pos.le
  exact max_le haux hsec

private theorem preglue_defect_congr
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {A₁ A₂ : FloerTube q} {C₁ : FloerCompactStabilization m₁} {C₂ : FloerCompactStabilization m₂}
    {I : AuxInnerProduct (C₁.n + C₂.n)} {L η : ℝ}
    {F₁ F₂ : FloerTubeDeformFamily m₁ m₂ A₁ A₂ L} (hF : F₁ = F₂)
    (h : ∀ (S₁ : FloerStabilization F₂.d₁) (hM₁ : S₁.Matches C₁ C₂ I)
      (x : stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L),
      ‖F₂.transport.exit (F₂.d₁.glued.op (F₂.d₁.preglue (x.1.1.2, x.2.1.2)) +
        S₁.L₃ (matchAuxJoin S₁ hM₁ (x.1.1.1, x.2.1.1)))‖ ≤ η * ‖x‖) :
    ∀ (S₁ : FloerStabilization F₁.d₁) (hM₁ : S₁.Matches C₁ C₂ I)
      (x : stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L),
      ‖F₁.transport.exit (F₁.d₁.glued.op (F₁.d₁.preglue (x.1.1.2, x.2.1.2)) +
        S₁.L₃ (matchAuxJoin S₁ hM₁ (x.1.1.1, x.2.1.1)))‖ ≤ η * ‖x‖ := by
  subst hF; exact h

set_option maxHeartbeats 4000000 in
/-- Arbitrarily small stabilized operator defect `‖A₀ (g₁_L x)‖_{Y_L} ≤ η * ‖x‖` at long necks. -/
theorem exists_preglue_defect_small
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (hm : m₁.stage.path.matches m₂.stage.path)
    (A₁ A₂ : FloerTube q) (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (I : AuxInnerProduct (C₁.n + C₂.n))
    (S_q : ConstOrbitSetup m₁ A₁) (G : FixedGluingConstants m₁ m₂ A₁ S_q)
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂)
    (Q₁ : EndTailThreshold m₁ A₁) (Q₂ : PosEndTailThreshold m₂ A₁)
    {η : ℝ} (hη : 0 < η) :
    ∃ L_def : ℝ, neckDeformMinL P ≤ L_def ∧
      ∀ (L : ℝ) (hL_def : L_def ≤ L) (hL_nd : neckDeformMinL P ≤ L)
        (hL_R : (max m₁.R m₂.R : ℝ) ≤ L / 2 - 4)
        (hL_tail : max (max Q₁.N Q₂.N) (G.M_all + 8) ≤ L / 2 - 4)
        (hUq_def : ∀ τ : unitInterval, neckDeformStage P L hL_nd τ ∈ G.V_iso)
        (hUq_t1 : tail1Stage Q₁ (L / 2 - 4)
          (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
            (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])) ∈ G.V_iso)
        (hUq_t2 : tail2Stage m₁ Q₂ (L / 2 - 4)
          (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
            (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])) ∈ G.V_iso)
        (qf : QFactoredDeformFamily m₁ m₂ hm A₁ A₂ S_q P L hL_nd
          (fun τ => (G.hV_iso _ (hUq_def τ)).choose))
        (D : GluedSplitData m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf)
        (S₁ : FloerStabilization D.F.d₁) (hM₁ : S₁.Matches C₁ C₂ I)
        (x : stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L),
        ‖D.F.transport.exit (D.F.d₁.glued.op (D.F.d₁.preglue (x.1.1.2, x.2.1.2)) +
          S₁.L₃ (matchAuxJoin S₁ hM₁ (x.1.1.1, x.2.1.1)))‖ ≤ η * ‖x‖ := by
  let K := stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L
  haveI : FiniteDimensional ℝ (stabilizedKernel m₁.op C₁.L) := finiteDimensional_stabilizedKernel C₁
  haveI : FiniteDimensional ℝ (stabilizedKernel m₂.op C₂.L) := finiteDimensional_stabilizedKernel C₂
  haveI : FiniteDimensional ℝ K := inferInstance
  haveI : Module.Free ℝ K := Module.Free.of_divisionRing ℝ K
  haveI : T2Space K := ⟨fun x y hxy => by
    have hpos : 0 < dist x y / 2 := half_pos (dist_pos.2 hxy)
    exact ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
      Metric.isOpen_ball, Metric.isOpen_ball, Metric.mem_ball_self hpos,
      Metric.mem_ball_self hpos, Metric.ball_disjoint_ball (by linarith)⟩⟩
  let dK : ℕ := Module.finrank ℝ K
  let b : Basis (Fin dK) ℝ K := Module.finBasis ℝ K
  have hcoord_bd : ∃ C_b : ℝ, 0 < C_b ∧ ∀ (x : K) (i : Fin dK), |b.repr x i| ≤ C_b * ‖x‖ := by
    let φ : Fin dK → (K →L[ℝ] ℝ) := fun i =>
      let f : K →ₗ[ℝ] ℝ := (Finsupp.lapply i).comp b.repr.toLinearMap
      ⟨f, f.continuous_of_finiteDimensional⟩
    let C_b : ℝ := (∑ i : Fin dK, ‖φ i‖) + 1
    refine ⟨C_b, by dsimp [C_b]; linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (φ i)], fun x i => ?_⟩
    have h1 := (φ i).le_opNorm x
    have h2 : ‖φ i‖ ≤ C_b := by
      have := Finset.single_le_sum (fun j _ => norm_nonneg (φ j)) (Finset.mem_univ i)
      dsimp [C_b]; linarith
    simpa only [φ, Real.norm_eq_abs, ContinuousLinearMap.coe_mk', LinearMap.comp_apply, Finsupp.lapply_apply]
      using h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg x))
  obtain ⟨C_b, hCb_pos, hCb⟩ := hcoord_bd
  obtain ⟨M_fc, hMfc, hbd1, hbd2⟩ := exists_floerCut_deriv_bound' k
  let C_comm : ℝ := max (‖m₁.op‖ * (axisMultConst k M_fc + axisMultConst (k - 1) M_fc))
    (‖m₂.op‖ * (axisMultConst k M_fc + axisMultConst (k - 1) M_fc)) + 1
  have hCcomm_pos : 0 < C_comm := by
    have h1 := axisMultConst_nonneg k (by linarith : 0 ≤ M_fc)
    have h2 := axisMultConst_nonneg (k - 1) (by linarith : 0 ≤ M_fc)
    dsimp [C_comm]; linarith [le_max_left (‖m₁.op‖ * (axisMultConst k M_fc + axisMultConst (k - 1) M_fc))
      (‖m₂.op‖ * (axisMultConst k M_fc + axisMultConst (k - 1) M_fc)), mul_nonneg (norm_nonneg m₁.op) (add_nonneg h1 h2)]
  let ε_win : ℝ := η / (((dK : ℝ) + 1) * C_b * C_comm)
  have hε_win : 0 < ε_win := div_pos hη (by positivity)
  have hwin1 : ∀ i : Fin dK, ∃ L₁ : ℝ, ∀ L : ℝ, L₁ ≤ L →
      ∃ mulW : m₁.W →L[ℝ] m₁.W,
        (∀ (u : m₁.W) (ξ : PlaneCoord → T.E), m₁.src.rel u ξ →
          m₁.src.rel (mulW u) (fun z => winCut (-z 1 - (L - 3 / 2)) • ξ z)) ∧
        ‖mulW (b i).1.1.2‖ < ε_win := fun i => by
    obtain ⟨_, _, h⟩ := sliding_window_tendsto_zero m₁ false (b i).1.1.2
    obtain ⟨L₁, hL₁⟩ := h ε_win hε_win
    refine ⟨L₁ + 3 / 2, fun L hL => ?_⟩
    obtain ⟨mulW, hrep, hlt⟩ := hL₁ (L - 3 / 2) (by linarith)
    exact ⟨mulW, fun u ξ hξ => by simpa only [Bool.false_eq_true, ↓reduceIte] using hrep u ξ hξ, hlt⟩
  have hwin2 : ∀ i : Fin dK, ∃ L₂ : ℝ, ∀ L : ℝ, L₂ ≤ L →
      ∃ mulW : m₂.W →L[ℝ] m₂.W,
        (∀ (u : m₂.W) (ξ : PlaneCoord → T.E), m₂.src.rel u ξ →
          m₂.src.rel (mulW u) (fun z => winCut (z 1 - (L - 3 / 2)) • ξ z)) ∧
        ‖mulW (b i).2.1.2‖ < ε_win := fun i => by
    obtain ⟨_, _, h⟩ := sliding_window_tendsto_zero m₂ true (b i).2.1.2
    obtain ⟨L₂, hL₂⟩ := h ε_win hε_win
    refine ⟨L₂ + 3 / 2, fun L hL => ?_⟩
    obtain ⟨mulW, hrep, hlt⟩ := hL₂ (L - 3 / 2) (by linarith)
    exact ⟨mulW, fun u ξ hξ => by simpa only [↓reduceIte] using hrep u ξ hξ, hlt⟩
  choose L₁_i hL₁_i using hwin1
  choose L₂_i hL₂_i using hwin2
  let L_def' : ℝ := max (neckDeformMinL P) ((∑ i : Fin dK, max 0 (max (L₁_i i) (L₂_i i))) + 4)
  refine ⟨L_def', le_max_left _ _, ?_⟩
  intro L hL_def hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf D
  refine preglue_defect_congr D.F_eq fun S₁ hM₁ x => ?_
  -- Defect linear map `Def : K →ₗ[ℝ] (renormTubeDeformFamily qf.F₀ D.eW D.eY).transport.Y`
  let F₂ := renormTubeDeformFamily qf.F₀ D.eW D.eY
  let Def : K →ₗ[ℝ] F₂.transport.Y := preglueDefectMap F₂ S₁ hM₁
  -- Bound `‖Def (b i)‖ ≤ C_comm * ε_win` for each basis vector `b i`!
  have hbasis_bd : ∀ i : Fin dK, ‖Def (b i)‖ ≤ C_comm * ε_win := by
    intro i
    have hLi : max (L₁_i i) (L₂_i i) ≤ L := by
      have h1 : max 0 (max (L₁_i i) (L₂_i i)) ≤ ∑ j : Fin dK, max 0 (max (L₁_i j) (L₂_i j)) :=
        Finset.single_le_sum (f := fun j => max (0 : ℝ) (max (L₁_i j) (L₂_i j)))
          (fun j _ => le_max_left _ _) (Finset.mem_univ i)
      have h2 := (le_max_right _ _).trans hL_def
      linarith [le_max_right (0 : ℝ) (max (L₁_i i) (L₂_i i))]
    refine Exists.elim (hL₁_i i L ((le_max_left _ _).trans hLi)) fun mulW1 hmulW1_p => ?_
    refine Exists.elim (hL₂_i i L ((le_max_right _ _).trans hLi)) fun mulW2 hmulW2_p => ?_
    let u₁ : m₁.W := (b i).1.1.2
    let u₂ : m₂.W := (b i).2.1.2
    let a₁ : Aux C₁.n := (b i).1.1.1
    let a₂ : Aux C₂.n := (b i).2.1.1
    refine Exists.elim (m₁.src.isRealization.exists_rep u₁) fun (ξ₁ : PlaneCoord → T.E) hξ₁ => ?_
    refine Exists.elim (m₂.src.isRealization.exists_rep u₂) fun (ξ₂ : PlaneCoord → T.E) hξ₂ => ?_
    refine Exists.elim (m₁.tgt.isRealization.exists_rep (m₁.op u₁)) fun (η_m1 : PlaneCoord → (PlaneCoord →L[ℝ] T.E)) hη_m1 => ?_
    refine Exists.elim (m₂.tgt.isRealization.exists_rep (m₂.op u₂)) fun (η_m2 : PlaneCoord → (PlaneCoord →L[ℝ] T.E)) hη_m2 => ?_
    refine Exists.elim (C₁.away a₁) fun η_L1 hη_L1_p => ?_
    refine Exists.elim (C₂.away a₂) fun η_L2 hη_L2_p => ?_
    have hη_L1 := hη_L1_p.1
    have hη_L2 := hη_L2_p.1
    have hker1 : ∀ᵐ z : PlaneCoord, η_m1 z + η_L1 z = 0 := by
      have hsum := m₁.tgt.isRealization.rel_add _ _ _ _ hη_m1 hη_L1
      have h0eq : m₁.op u₁ + C₁.L a₁ = 0 := by rw [add_comm]; exact (b i).1.2
      rw [h0eq] at hsum
      have hn := m₁.tgt.isRealization.norm_rep _ _ hsum
      rw [norm_zero] at hn
      exact targetSpace_ae_zero_of_nrm_zero m₁.tgt.choice (m₁.tgt.isRealization.rep_mem _ _ hsum) hn.symm
    have hker2 : ∀ᵐ z : PlaneCoord, η_m2 z + η_L2 z = 0 := by
      have hsum := m₂.tgt.isRealization.rel_add _ _ _ _ hη_m2 hη_L2
      have h0eq : m₂.op u₂ + C₂.L a₂ = 0 := by rw [add_comm]; exact (b i).2.2
      rw [h0eq] at hsum
      have hn := m₂.tgt.isRealization.norm_rep _ _ hsum
      rw [norm_zero] at hn
      exact targetSpace_ae_zero_of_nrm_zero m₂.tgt.choice (m₂.tgt.isRealization.rep_mem _ _ hsum) hn.symm
    -- Commutator elements `e₁ : m₁.Y` and `e₂ : m₂.Y`!
    refine Exists.elim (floer_cutoff_commutator_norm (m := m₁) (by linarith : 0 ≤ M_fc)
      (show ContDiff ℝ ∞ (fun s => floerCut (s + L)) from floerCut_contDiff'.comp (contDiff_id.add contDiff_const))
      (R := |L| + 3) (cPos := 1) (cNeg := 0)
      (fun s hs => floerCut_eq_one_of_two_le (by linarith [neg_abs_le L]))
      (fun s hs => floerCut_eq_zero_of_le_one (by linarith [le_abs_self L])) (hbd1 L)
      (mulW1 u₁) _ (hmulW1_p.1 u₁ ξ₁ hξ₁)) fun e₁ he₁_p => ?_
    refine Exists.elim (floer_cutoff_commutator_norm (m := m₂) (by linarith : 0 ≤ M_fc)
      (show ContDiff ℝ ∞ (fun s => floerCut (-(s - L))) from floerCut_contDiff'.comp (contDiff_id.sub contDiff_const).neg)
      (R := |L| + 3) (cPos := 0) (cNeg := 1)
      (fun s hs => floerCut_eq_zero_of_le_one (by linarith [le_abs_self L]))
      (fun s hs => floerCut_eq_one_of_two_le (by linarith [neg_abs_le L])) (hbd2 L)
      (mulW2 u₂) _ (hmulW2_p.1 u₂ ξ₂ hξ₂)) fun e₂ he₂_p => ?_
    -- Show `D.splitY (d₁.glued.op (preglue (u₁, u₂)) + S₁.L₃ ...) = (e₁, e₂)`!
    let y_L3 : qf.F₀.d₁.glued.Y := S₁.L₃ (matchAuxJoin S₁ hM₁ (a₁, a₂))
    change ‖D.eY (qf.F₀.transport.exit (qf.F₀.d₁.glued.op (qf.F₀.d₁.preglue (u₁, u₂)) + y_L3))‖ ≤ C_comm * ε_win
    rw [D.norm_eY]
    refine Exists.elim (qf.F₀.d₁.preglue_rep u₁ u₂ ξ₁ ξ₂ hξ₁ hξ₂) fun (ζ : PlaneCoord → T.E) hζ_p => ?_
    have hζ := hζ_p.1; have hζ_ae := hζ_p.2
    refine Exists.elim (qf.F₀.d₁.glued.tgt.isRealization.exists_rep
      (qf.F₀.d₁.glued.op (qf.F₀.d₁.preglue (u₁, u₂)))) fun (η_op : PlaneCoord → (PlaneCoord →L[ℝ] T.E)) hη_op => ?_
    have hL1_eq : S₁.L₁ (castAuxCLM hM₁.1 a₁) = C₁.L a₁ := castAuxCLM_apply_L hM₁.1 hM₁.2.2.1 a₁
    have hL2_eq : S₁.L₂ (castAuxCLM hM₁.2.1 a₂) = C₂.L a₂ := castAuxCLM_apply_L hM₁.2.1 hM₁.2.2.2.1 a₂
    refine Exists.elim (S₁.Λ_glued (castAuxCLM hM₁.1 a₁) (castAuxCLM hM₁.2.1 a₂) η_L1 η_L2
      (hL1_eq.symm ▸ hη_L1) (hL2_eq.symm ▸ hη_L2)) fun (η_L3 : PlaneCoord → (PlaneCoord →L[ℝ] T.E)) hη_L3_p => ?_
    have hη_L3 : qf.F₀.d₁.glued.tgt.rel y_L3 η_L3 := hη_L3_p.1
    have hη_L3_ae := hη_L3_p.2
    have hsh : qf.F₀.d₁.shift = !₂[0, -L] := qf.F₀.preglue₁.1
    have hsh2 : F₂.d₁.shift = !₂[0, -L] := qf.F₀.preglue₁.1
    have hsum_rel := qf.F₀.d₁.glued.tgt.isRealization.rel_add _ _ _ _ hη_op hη_L3
    have hsy := D.splitY_rep _ _ hsum_rel
    have hsy1 := hsy.1; have hsy2 := hsy.2
    have he₁_n := he₁_p.1; have he₁_rep := he₁_p.2
    have he₂_n := he₂_p.1; have he₂_rep := he₂_p.2
    have hmulW1_lt := hmulW1_p.2; have hmulW2_lt := hmulW2_p.2
    -- On `1 < y 1`, `η_op + η_L3 = deriv floerCut (y 1) • projDsAt ... (ξ₁ (y - L))` a.e.
    have hpos_ae : ∀ᵐ y ∂volume.restrict {y : PlaneCoord | y 1 ∈ Set.Ioi (1 : ℝ)},
        η_op y + η_L3 y = deriv floerCut (y 1) •
          projDsAt (m₁.stage.path.J (y 1 - L)) (m₁.stage.map.outward true (y + (-L) • planeDir 1))
            (ξ₁ (y + (-L) • planeDir 1)) := by
      have hleib := floerStageDeriv_shift_leibniz m₁.models qf.F₀.d₁.glued.models
        (Set.Ioi (1 : ℝ)) isOpen_Ioi (-L)
        (fun s hs => by
          have hs' : (1 : ℝ) < s := hs
          have := (qf.F₀.preglue₁.2.2.2.1 s (by linarith)).1; rw [← sub_eq_add_neg]; exact this)
        (fun s hs => by
          have hs' : (1 : ℝ) < s := hs
          have := (qf.F₀.preglue₁.2.2.2.1 s (by linarith)).2; rw [← sub_eq_add_neg]; exact this)
        (fun y hy => by
          change qf.F₀.d₁.glued.stage.map.u ((y 0 : FloerTime), y 1) =
            m₁.stage.map.u (((y + (-L) • planeDir 1) 0 : FloerTime), (y + (-L) • planeDir 1) 1)
          have h0 : (y + (-L) • planeDir 1) 0 = y 0 := by simp [planeDir]
          have h1 : (y + (-L) • planeDir 1) 1 = y 1 - L := by simp [planeDir]; ring
          rw [h0, h1]; exact qf.F₀.preglue₁.2.2.2.2.2.1 _ _ (le_of_lt hy))
        floerCut_contDiff' hξ₁ hη_m1 hζ hη_op (by
          filter_upwards [ae_restrict_of_ae hζ_ae, ae_restrict_mem
            (isOpen_Ioi.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet] with y hy hgt
          have hgt' : (1 : ℝ) < y 1 := hgt
          rw [hy, hsh, floerCut_eq_zero_of_le_one (s := -y 1) (by linarith), zero_smul, add_zero]
          have hvec : y + !₂[0, -L] = y + (-L) • planeDir 1 := by ext j; fin_cases j <;> simp [planeDir]
          rw [hvec])
      have hker1_sh := ae_restrict_of_ae (s := {y : PlaneCoord | y 1 ∈ Set.Ioi (1 : ℝ)})
        ((measurePreserving_add_right volume ((-L) • planeDir 1)).quasiMeasurePreserving.ae hker1)
      filter_upwards [hleib, ae_restrict_of_ae hη_L3_ae, hker1_sh, ae_restrict_mem
        (isOpen_Ioi.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet] with y hlb hL3 hk1 hgt
      have hgt' : (1 : ℝ) < y 1 := hgt
      have hvec : y + !₂[0, -L] = y + (-L) • planeDir 1 := by ext j; fin_cases j <;> simp [planeDir]
      have hJ : qf.F₀.d₁.glued.stage.path.J (y 1) = m₁.stage.path.J (y 1 - L) :=
        (qf.F₀.preglue₁.2.2.2.1 (y 1) (by linarith)).2
      have hu : qf.F₀.d₁.glued.stage.map.outward true y = m₁.stage.map.outward true (y + (-L) • planeDir 1) := by
        change qf.F₀.d₁.glued.stage.map.u ((y 0 : FloerTime), y 1) =
          m₁.stage.map.u (((y + (-L) • planeDir 1) 0 : FloerTime), (y + (-L) • planeDir 1) 1)
        have h0 : (y + (-L) • planeDir 1) 0 = y 0 := by simp [planeDir]
        have h1 : (y + (-L) • planeDir 1) 1 = y 1 - L := by simp [planeDir]; ring
        rw [h0, h1]; exact qf.F₀.preglue₁.2.2.2.2.2.1 _ _ (le_of_lt hgt')
      rw [hlb, hL3, hsh2, hvec, floerCut_eq_zero_of_le_one (s := -y 1) (by linarith), zero_smul, add_zero, hJ, hu]
      calc floerCut (y 1) • η_m1 (y + (-L) • planeDir 1) +
            deriv floerCut (y 1) • projDsAt (m₁.stage.path.J (y 1 - L))
              (m₁.stage.map.outward true (y + (-L) • planeDir 1)) (ξ₁ (y + (-L) • planeDir 1)) +
            floerCut (y 1) • η_L1 (y + (-L) • planeDir 1)
          = floerCut (y 1) • (η_m1 (y + (-L) • planeDir 1) + η_L1 (y + (-L) • planeDir 1)) +
            deriv floerCut (y 1) • projDsAt (m₁.stage.path.J (y 1 - L))
              (m₁.stage.map.outward true (y + (-L) • planeDir 1)) (ξ₁ (y + (-L) • planeDir 1)) := by
            rw [smul_add]; abel
        _ = deriv floerCut (y 1) • projDsAt (m₁.stage.path.J (y 1 - L))
              (m₁.stage.map.outward true (y + (-L) • planeDir 1)) (ξ₁ (y + (-L) • planeDir 1)) := by
            rw [hk1, smul_zero, zero_add]
    -- On `y 1 < -1`, `η_op + η_L3 = deriv (fun s => floerCut (-s)) (y 1) • projDsAt ... (ξ₂ (y + L))` a.e.
    have hneg_ae : ∀ᵐ y ∂volume.restrict {y : PlaneCoord | y 1 ∈ Set.Iio (-1 : ℝ)},
        η_op y + η_L3 y = deriv (fun s => floerCut (-s)) (y 1) •
          projDsAt (m₂.stage.path.J (y 1 + L)) (m₂.stage.map.outward true (y + L • planeDir 1))
            (ξ₂ (y + L • planeDir 1)) := by
      have hleib := floerStageDeriv_shift_leibniz m₂.models qf.F₀.d₁.glued.models
        (Set.Iio (-1 : ℝ)) isOpen_Iio L
        (fun s hs => by have hs' : s < -1 := hs; exact (qf.F₀.preglue₁.2.2.2.2.1 s (by linarith)).1)
        (fun s hs => by have hs' : s < -1 := hs; exact (qf.F₀.preglue₁.2.2.2.2.1 s (by linarith)).2)
        (fun y hy => by
          change qf.F₀.d₁.glued.stage.map.u ((y 0 : FloerTime), y 1) =
            m₂.stage.map.u (((y + L • planeDir 1) 0 : FloerTime), (y + L • planeDir 1) 1)
          have h0 : (y + L • planeDir 1) 0 = y 0 := by simp [planeDir]
          have h1 : (y + L • planeDir 1) 1 = y 1 + L := by simp [planeDir]
          rw [h0, h1]; exact qf.F₀.preglue₁.2.2.2.2.2.2.1 _ _ (le_of_lt hy))
        (show ContDiff ℝ ∞ (fun s => floerCut (-s)) from floerCut_contDiff'.comp contDiff_id.neg)
        hξ₂ hη_m2 hζ hη_op (by
          filter_upwards [ae_restrict_of_ae hζ_ae, ae_restrict_mem
            (isOpen_Iio.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet] with y hy hlt
          have hlt' : y 1 < -1 := hlt
          rw [hy, hsh, floerCut_eq_zero_of_le_one (s := y 1) (by linarith), zero_smul, zero_add]
          have hvec : y - !₂[0, -L] = y + L • planeDir 1 := by ext j; fin_cases j <;> simp [planeDir]
          rw [hvec])
      have hker2_sh := ae_restrict_of_ae (s := {y : PlaneCoord | y 1 ∈ Set.Iio (-1 : ℝ)})
        ((measurePreserving_add_right volume (L • planeDir 1)).quasiMeasurePreserving.ae hker2)
      filter_upwards [hleib, ae_restrict_of_ae hη_L3_ae, hker2_sh, ae_restrict_mem
        (isOpen_Iio.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet] with y hlb hL3 hk2 hlt
      have hlt' : y 1 < -1 := hlt
      have hvec : y - !₂[0, -L] = y + L • planeDir 1 := by ext j; fin_cases j <;> simp [planeDir]
      have hJ : qf.F₀.d₁.glued.stage.path.J (y 1) = m₂.stage.path.J (y 1 + L) :=
        (qf.F₀.preglue₁.2.2.2.2.1 (y 1) (by linarith)).2
      have hu : qf.F₀.d₁.glued.stage.map.outward true y = m₂.stage.map.outward true (y + L • planeDir 1) := by
        change qf.F₀.d₁.glued.stage.map.u ((y 0 : FloerTime), y 1) =
          m₂.stage.map.u (((y + L • planeDir 1) 0 : FloerTime), (y + L • planeDir 1) 1)
        have h0 : (y + L • planeDir 1) 0 = y 0 := by simp [planeDir]
        have h1 : (y + L • planeDir 1) 1 = y 1 + L := by simp [planeDir]
        rw [h0, h1]; exact qf.F₀.preglue₁.2.2.2.2.2.2.1 _ _ (le_of_lt hlt')
      rw [hlb, hL3, hsh2, hvec, floerCut_eq_zero_of_le_one (s := y 1) (by linarith), zero_smul, zero_add, hJ, hu]
      calc floerCut (-y 1) • η_m2 (y + L • planeDir 1) +
            deriv (fun s => floerCut (-s)) (y 1) • projDsAt (m₂.stage.path.J (y 1 + L))
              (m₂.stage.map.outward true (y + L • planeDir 1)) (ξ₂ (y + L • planeDir 1)) +
            floerCut (-y 1) • η_L2 (y + L • planeDir 1)
          = floerCut (-y 1) • (η_m2 (y + L • planeDir 1) + η_L2 (y + L • planeDir 1)) +
            deriv (fun s => floerCut (-s)) (y 1) • projDsAt (m₂.stage.path.J (y 1 + L))
              (m₂.stage.map.outward true (y + L • planeDir 1)) (ξ₂ (y + L • planeDir 1)) := by
            rw [smul_add]; abel
        _ = deriv (fun s => floerCut (-s)) (y 1) • projDsAt (m₂.stage.path.J (y 1 + L))
              (m₂.stage.map.outward true (y + L • planeDir 1)) (ξ₂ (y + L • planeDir 1)) := by
            rw [hk2, smul_zero, zero_add]
    -- On `-1 < y 1 < 1`, `η_op + η_L3 = 0` a.e.
    have hmid_ae : ∀ᵐ y ∂volume.restrict {y : PlaneCoord | y 1 ∈ Set.Ioo (-1 : ℝ) 1}, η_op y + η_L3 y = 0 := by
      have hrel0_w : qf.F₀.d₁.glued.src.rel 0 0 :=
        Exists.elim (qf.F₀.d₁.glued.src.isRealization.exists_rep 0) fun z0 hz0 => by
          simpa using qf.F₀.d₁.glued.src.isRealization.rel_smul (0 : ℝ) _ _ hz0
      have hrel0_y : qf.F₀.d₁.glued.tgt.rel (qf.F₀.d₁.glued.op 0) 0 := by
        rw [map_zero]
        exact Exists.elim (qf.F₀.d₁.glued.tgt.isRealization.exists_rep 0) fun y0 hy0 => by
          simpa using qf.F₀.d₁.glued.tgt.isRealization.rel_smul (0 : ℝ) _ _ hy0
      have hloc := floerStageDeriv_local_eq qf.F₀.d₁.glued.models qf.F₀.d₁.glued.models
        (Set.Ioo (-1 : ℝ) 1) isOpen_Ioo
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hζ hη_op hrel0_w hrel0_y (by
          filter_upwards [ae_restrict_of_ae hζ_ae, ae_restrict_mem
            (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet] with y hy h1
          have ha1 : -1 < y 1 := h1.1
          have ha2 : y 1 < 1 := h1.2
          rw [hy, floerCut_eq_zero_of_le_one (s := y 1) (by linarith),
            floerCut_eq_zero_of_le_one (s := -y 1) (by linarith),
            zero_smul, zero_smul, add_zero]; rfl)
      filter_upwards [hloc, ae_restrict_of_ae hη_L3_ae, ae_restrict_mem
        (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet] with y h0 hL3 h1
      have ha1 : -1 < y 1 := h1.1
      have ha2 : y 1 < 1 := h1.2
      rw [← h0, hL3, floerCut_eq_zero_of_le_one (s := y 1) (by linarith),
        floerCut_eq_zero_of_le_one (s := -y 1) (by linarith),
        zero_smul, zero_smul, add_zero, Pi.zero_apply, zero_add]
    -- Identify `(splitY _).1 = e₁` and `(splitY _).2 = e₂`!
    have hcol := mk_gluedCollarProps m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf
    have hsplit1_eq : (D.splitY (qf.F₀.d₁.glued.op (qf.F₀.d₁.preglue (u₁, u₂)) + y_L3)).1 = e₁ := by
      refine tgt_eq_of_ae' m₁.tgt hsy1 he₁_rep ?_
      have hall := ae_of_axis_cut3
        (f := fun y => floerStep (y 1) • (if |y 1| < 3 / 2 then
          ((S_q.g.toTrivialization.tgtTransport ⟨(tail1Stage Q₁ (L / 2 - 4)
            (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
              (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
            (G.hV_iso _ hUq_t1).choose⟩ (y + (-L) • planeDir 1)).toContinuousLinearMap.comp
            ((S_q.g.toTrivialization.tgtTransport ⟨(neckDeformStage P L hL_nd 0).includeData,
              (G.hV_iso _ (hUq_def 0)).choose⟩ y).symm).toContinuousLinearMap).comp (η_op y + η_L3 y)
          else η_op y + η_L3 y))
        (g := fun y => deriv (fun x => floerCut (x + L)) (y 1 - L) •
          projDsAt (m₁.stage.path.J (y 1 - L)) (m₁.stage.map.outward true (y + (-L) • planeDir 1))
            (winCut (-(y 1 - L) - (L - 3 / 2)) • ξ₁ (y + (-L) • planeDir 1)))
        (by
          filter_upwards [ae_restrict_mem
            (isOpen_Iio.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet] with y hlt
          have hlt' : y 1 < -1 := hlt
          rw [floerStep_zero_of_le_neg_one (le_of_lt hlt'), zero_smul,
            deriv_floerCut_add_eq_zero (by linarith), zero_smul])
        (by
          filter_upwards [hmid_ae, ae_restrict_mem
            (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet] with y h0 hy
          exact (smul_ite_comp_zero h0).trans (by rw [deriv_floerCut_add_eq_zero (by linarith [hy.2]), zero_smul]))
        (by
          filter_upwards [hpos_ae, ae_restrict_mem
            (isOpen_Ioi.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet] with y hp hgt
          have hgt' : (1 : ℝ) < y 1 := hgt
          rw [floerStep_one_of_one_le (le_of_lt hgt'), one_smul]
          refine ite_comp_eq_of_id (fun hlt x => hcol.hT1_tgt_id y (le_of_lt hgt') hlt x) ?_
          rw [hp, deriv_floerCut_add_eq L (y 1)]
          by_cases h2 : y 1 ≤ 2
          · rw [winCut_eq_one (abs_le.2 ⟨by linarith, by linarith⟩), one_smul]
          · push_neg at h2
            rw [deriv_floerCut_eq_zero_of_two_lt h2, zero_smul, zero_smul])
      have hmp := (measurePreserving_add_right volume (L • planeDir 1)).quasiMeasurePreserving.ae hall
      filter_upwards [hmp] with z hz
      have hz1 : (z + L • planeDir 1) 1 = z 1 + L := by simp [planeDir]
      have hc : z + L • planeDir 1 + (-L) • planeDir 1 = z := by
        rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
      refine Eq.trans ?_ (hz.trans ?_)
      · exact congrFun (congrArg HSMul.hSMul (congrArg floerStep hz1.symm)) _
      · rw [hz1, hc, add_sub_cancel_right]
    have hsplit2_eq : (D.splitY (qf.F₀.d₁.glued.op (qf.F₀.d₁.preglue (u₁, u₂)) + y_L3)).2 = e₂ := by
      refine tgt_eq_of_ae' m₂.tgt hsy2 he₂_rep ?_
      have hall := ae_of_axis_cut3
        (f := fun y => (1 - floerStep (y 1)) • (if |y 1| < 3 / 2 then
          ((S_q.g.toTrivialization.tgtTransport ⟨(tail2Stage m₁ Q₂ (L / 2 - 4)
            (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
              (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
            (G.hV_iso _ hUq_t2).choose⟩ (y + L • planeDir 1)).toContinuousLinearMap.comp
            ((S_q.g.toTrivialization.tgtTransport ⟨(neckDeformStage P L hL_nd 0).includeData,
              (G.hV_iso _ (hUq_def 0)).choose⟩ y).symm).toContinuousLinearMap).comp (η_op y + η_L3 y)
          else η_op y + η_L3 y))
        (g := fun y => deriv (fun x => floerCut (-(x - L))) (y 1 + L) •
          projDsAt (m₂.stage.path.J (y 1 + L)) (m₂.stage.map.outward true (y + L • planeDir 1))
            (winCut ((y 1 + L) - (L - 3 / 2)) • ξ₂ (y + L • planeDir 1)))
        (by
          filter_upwards [hneg_ae, ae_restrict_mem
            (isOpen_Iio.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet] with y hn hlt
          have hlt' : y 1 < -1 := hlt
          rw [floerStep_zero_of_le_neg_one (le_of_lt hlt'), sub_zero, one_smul]
          refine ite_comp_eq_of_id (fun hlt3 x => hcol.hT2_tgt_id y (le_of_lt hlt') hlt3 x) ?_
          rw [hn, deriv_floerCut_neg_sub_eq L (y 1)]
          by_cases h2 : -2 ≤ y 1
          · rw [winCut_eq_one (abs_le.2 ⟨by linarith, by linarith⟩), one_smul]
          · push_neg at h2
            rw [deriv_floerCut_neg_eq_zero_of_lt_neg_two h2, zero_smul, zero_smul])
        (by
          filter_upwards [hmid_ae, ae_restrict_mem
            (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet] with y h0 hy
          exact (smul_ite_comp_zero h0).trans (by rw [deriv_floerCut_neg_sub_eq_zero (by linarith [hy.1]), zero_smul]))
        (by
          filter_upwards [ae_restrict_mem
            (isOpen_Ioi.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet] with y hgt
          have hgt' : (1 : ℝ) < y 1 := hgt
          rw [floerStep_one_of_one_le (le_of_lt hgt'), sub_self, zero_smul,
            deriv_floerCut_neg_sub_eq_zero (by linarith), zero_smul])
      have hmp := (measurePreserving_add_right volume ((-L) • planeDir 1)).quasiMeasurePreserving.ae hall
      filter_upwards [hmp] with z hz
      have hz1 : (z + (-L) • planeDir 1) 1 = z 1 - L := by simp [planeDir]; ring
      have hc : z + (-L) • planeDir 1 + L • planeDir 1 = z := by
        rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
      refine Eq.trans ?_ (hz.trans ?_)
      · exact congrFun (congrArg HSMul.hSMul (congrArg (fun t => 1 - floerStep t) hz1.symm)) _
      · rw [hz1, hc, sub_add_cancel]
    refine max_le ?_ ?_
    · rw [hsplit1_eq]
      have hc1 : ‖m₁.op‖ * (axisMultConst k M_fc + axisMultConst (k - 1) M_fc) ≤ C_comm := by
        have h := le_max_left (‖m₁.op‖ * (axisMultConst k M_fc + axisMultConst (k - 1) M_fc))
          (‖m₂.op‖ * (axisMultConst k M_fc + axisMultConst (k - 1) M_fc))
        dsimp [C_comm]; linarith
      exact he₁_n.trans (mul_le_mul hc1 hmulW1_lt.le (norm_nonneg _) hCcomm_pos.le)
    · rw [hsplit2_eq]
      have hc2 : ‖m₂.op‖ * (axisMultConst k M_fc + axisMultConst (k - 1) M_fc) ≤ C_comm := by
        have h := le_max_right (‖m₁.op‖ * (axisMultConst k M_fc + axisMultConst (k - 1) M_fc))
          (‖m₂.op‖ * (axisMultConst k M_fc + axisMultConst (k - 1) M_fc))
        dsimp [C_comm]; linarith
      exact he₂_n.trans (mul_le_mul hc2 hmulW2_lt.le (norm_nonneg _) hCcomm_pos.le)
  -- Sum over finite basis `b`!
  change ‖Def x‖ ≤ η * ‖x‖
  have hx_sum : Def x = ∑ i : Fin dK, (b.repr x i) • Def (b i) := by
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ => by rw [_root_.map_smul]
  rw [hx_sum]
  calc ‖∑ i : Fin dK, (b.repr x i) • Def (b i)‖
      ≤ ∑ i : Fin dK, ‖(b.repr x i) • Def (b i)‖ := norm_sum_le _ _
    _ = ∑ i : Fin dK, |b.repr x i| * ‖Def (b i)‖ := by
        refine Finset.sum_congr rfl fun i _ => by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ _i : Fin dK, (C_b * ‖x‖) * (C_comm * ε_win) :=
        Finset.sum_le_sum fun i _ => mul_le_mul (hCb x i) (hbasis_bd i) (norm_nonneg _) (mul_nonneg hCb_pos.le (norm_nonneg x))
    _ = (dK : ℝ) * ((C_b * ‖x‖) * (C_comm * ε_win)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ((dK : ℝ) + 1) * ((C_b * ‖x‖) * (C_comm * ε_win)) := by
        refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = η * ‖x‖ := by
        dsimp [ε_win]; field_simp [show ((dK : ℝ) + 1) * C_b * C_comm ≠ 0 by positivity]; ring

/-- Pure assembly of `FloerTubeAnalyticBound` from `R₀`, `L3_match`, `L2Lower`, `uniform_l2_bounds`,
`preglue_match`, `preglue_norm_bound`, `preglue_defect_small`, and `‖P 1 - P 0‖ ≤ δ_op`. -/
theorem assemble_analytic_bound
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {C₁ : FloerCompactStabilization m₁} {C₂ : FloerCompactStabilization m₂}
    {I : AuxInnerProduct (C₁.n + C₂.n)} {A₁ A₂ : FloerTube q} {L : ℝ}
    (F : FloerTubeDeformFamily m₁ m₂ A₁ A₂ L)
    (S₁ : FloerStabilization F.d₁) (S₂ : FloerStabilization F.d₂)
    (κ₁ : (stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂) ≃ₗ[ℝ]
      stabilizedKernel F.d₁.glued.op S₁.L₃)
    (κ₂ : (stabilizedKernel m₁.op S₂.L₁ × stabilizedKernel m₂.op S₂.L₂) ≃ₗ[ℝ]
      stabilizedKernel F.d₂.glued.op S₂.L₃)
    (hM₁ : S₁.Matches C₁ C₂ I) (hG₁ : S₁.Glued κ₁)
    (hM₂ : S₂.Matches C₁ C₂ I) (hG₂ : S₂.Glued κ₂)
    (hL3 : HEq (F.transport.exit.toLinearMap.comp S₁.L₃) (F.transport.exit'.toLinearMap.comp S₂.L₃))
    (R₀ : F.transport.Y →L[ℝ] Aux (S₁.n₁ + S₁.n₂) × F.transport.W)
    (hR₀_inv : ∀ y, stabilizedValue (F.transport.path 0).1 (F.transport.exit.toLinearMap.comp S₁.L₃) (R₀ y) = y)
    (hpert : ∀ t : unitInterval,
      ‖((F.transport.path t).1 - (F.transport.path 0).1).comp
        ((ContinuousLinearMap.snd ℝ (Aux (S₁.n₁ + S₁.n₂)) F.transport.W).comp R₀)‖ ≤ (1 / 4 : ℝ))
    {C₀ C_L2 C_g c₀ η₀ δ_op : ℝ}
    (hC₀ : 0 < C₀) (hCL2 : 0 < C_L2) (hCg : 0 < C_g) (hc₀ : 0 < c₀) (hη₀ : 0 ≤ η₀) (hδop : 0 ≤ δ_op)
    (hR₀_norm : ‖R₀‖ ≤ C₀)
    (hδop_bd : ‖(F.transport.path 1).1 - (F.transport.path 0).1‖ ≤ δ_op)
    (hpreglue_eq : ∀ w₁ w₂, F.transport.entry (F.d₁.preglue (w₁, w₂)) = F.transport.entry' (F.d₂.preglue (w₁, w₂)))
    (hB1_le : ∀ (a : Aux (C₁.n + C₂.n)) (w : F.transport.W),
      gluedL2NormSq F.d₁ F.l2Full₁ I (a, F.transport.entry.symm w) ≤ (C_L2 * ‖(a, w)‖) ^ 2)
    (hB2_le_3B1 : ∀ (a : Aux (C₁.n + C₂.n)) (w : F.transport.W),
      gluedL2NormSq F.d₂ F.l2Full₂ I (a, F.transport.entry'.symm w) ≤
        3 * gluedL2NormSq F.d₁ F.l2Full₁ I (a, F.transport.entry.symm w))
    (hB2_le : ∀ (a : Aux (C₁.n + C₂.n)) (w : F.transport.W),
      gluedL2NormSq F.d₂ F.l2Full₂ I (a, F.transport.entry'.symm w) ≤ (2 * C_L2 * ‖(a, w)‖) ^ 2)
    (hlow1 : ∀ (e : (Aux C₁.n × Aux C₂.n) ≃ₗ[ℝ] Aux (C₁.n + C₂.n)),
      (∀ a₁ a₂ i, e.toLinearMap (a₁, a₂) i = Fin.addCases a₁ a₂ i) →
      ∀ x : stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L,
        (c₀ * ‖x‖) ^ 2 ≤ gluedL2NormSq F.d₁ F.l2Full₁ I (F.d₁.preglueKernel e C₁.L C₂.L x))
    (hlow2 : ∀ (e : (Aux C₁.n × Aux C₂.n) ≃ₗ[ℝ] Aux (C₁.n + C₂.n)),
      (∀ a₁ a₂ i, e.toLinearMap (a₁, a₂) i = Fin.addCases a₁ a₂ i) →
      ∀ x : stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L,
        (c₀ * ‖x‖) ^ 2 ≤ gluedL2NormSq F.d₂ F.l2Full₂ I (F.d₂.preglueKernel e C₁.L C₂.L x))
    (hg_norm : ∀ (e : (Aux C₁.n × Aux C₂.n) ≃ₗ[ℝ] Aux (C₁.n + C₂.n)),
      (∀ a₁ a₂ i, e.toLinearMap (a₁, a₂) i = Fin.addCases a₁ a₂ i) →
      ∀ x : stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L,
        ‖(e.toLinearMap (x.1.1.1, x.2.1.1), F.transport.entry (F.d₁.preglue (x.1.1.2, x.2.1.2)))‖ ≤ C_g * ‖x‖)
    (hdef : ∀ x : stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L,
      ‖F.transport.exit (F.d₁.glued.op (F.d₁.preglue (x.1.1.2, x.2.1.2)) +
        S₁.L₃ (matchAuxJoin S₁ hM₁ (x.1.1.1, x.2.1.1)))‖ ≤ η₀ * ‖x‖)
    (hsmall1 : 2 * C_L2 * ((4 / 3 : ℝ) * C₀) * (η₀ + δ_op * C_g) ≤ c₀ / 4)
    (hsmall2 : (Real.sqrt 3 * C_L2 * C₀ * η₀) +
      (2 * C_L2 * ((4 / 3 : ℝ) * C₀) * (η₀ + δ_op * C_g)) +
      (2 * C_L2 * C₀ * ((4 / 3 : ℝ) * δ_op * (2 * (C_g + C₀ * η₀)))) < (3 / 4 : ℝ) * c₀) :
    Nonempty (FloerTubeAnalyticBound F S₁ S₂ κ₁ κ₂) := by
  -- Decouple `hdef` from `hM₁` before destructuring `S₁` and `hM₁`!
  have hdef' : ∀ (x : stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L)
      (h1 : S₁.n₁ = C₁.n) (h2 : S₁.n₂ = C₂.n),
      ‖F.transport.exit (F.d₁.glued.op (F.d₁.preglue (x.1.1.2, x.2.1.2)) +
        S₁.L₃ (S₁.e.toLinearMap (castAuxCLM h1 x.1.1.1, castAuxCLM h2 x.2.1.1)))‖ ≤ η₀ * ‖x‖ :=
    fun x _ _ => hdef x
  clear hdef
  -- Destructure `S₁.Matches` and `S₂.Matches` so all dimensions and stabilization maps coincide cleanly!
  rcases S₁ with ⟨n₁₁, n₁₂, L₁₁, L₁₂, L₁₃, s₁₁, s₁₂, s₁₃, aw₁₁, aw₁₂, aw₁₃, e₁, he₁, Λ₁, I₁, I₁s, I₁n, I₁p, k₁, p₁, pm₁, po₁⟩
  rcases S₂ with ⟨n₂₁, n₂₂, L₂₁, L₂₂, L₂₃, s₂₁, s₂₂, s₂₃, aw₂₁, aw₂₂, aw₂₃, e₂, he₂, Λ₂, I₂, I₂s, I₂n, I₂p, k₂, p₂, pm₂, po₂⟩
  rcases hM₁ with ⟨rfl, rfl, hL₁₁, hL₁₂, hI₁⟩
  rcases hM₂ with ⟨rfl, rfl, hL₂₁, hL₂₂, hI₂⟩
  cases eq_of_heq hL₁₁; cases eq_of_heq hL₁₂; cases eq_of_heq hI₁
  cases eq_of_heq hL₂₁; cases eq_of_heq hL₂₂; cases eq_of_heq hI₂
  have hL3_eq : F.transport.exit.toLinearMap.comp L₁₃ = F.transport.exit'.toLinearMap.comp L₂₃ := eq_of_heq hL3
  have he_eq : e₁.toLinearMap = e₂.toLinearMap :=
    LinearMap.ext fun p => funext fun i => (he₁ p.1 p.2 i).trans (he₂ p.1 p.2 i).symm
  let K := stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L
  haveI : FiniteDimensional ℝ (stabilizedKernel m₁.op C₁.L) := finiteDimensional_stabilizedKernel C₁
  haveI : FiniteDimensional ℝ (stabilizedKernel m₂.op C₂.L) := finiteDimensional_stabilizedKernel C₂
  haveI : FiniteDimensional ℝ K := inferInstance
  let E := Aux (C₁.n + C₂.n) × F.transport.W
  let Λ : Aux (C₁.n + C₂.n) →ₗ[ℝ] F.transport.Y := F.transport.exit.toLinearMap.comp L₁₃
  let A₀ : E →L[ℝ] F.transport.Y := augmented (F.transport.path 0).1 Λ
  let A₁ : E →L[ℝ] F.transport.Y := augmented (F.transport.path 1).1 Λ
  -- Pushforward bilinear forms `B₁, B₂ : E →ₗ E →ₗ ℝ`
  let push₁ : E ≃L[ℝ] Aux (C₁.n + C₂.n) × F.d₁.glued.W :=
    { toFun := fun u => (u.1, F.transport.entry.symm u.2)
      invFun := fun u => (u.1, F.transport.entry u.2)
      map_add' := fun u v => Prod.ext rfl (map_add _ _ _)
      map_smul' := fun c u => Prod.ext rfl (_root_.map_smul _ _ _)
      left_inv := fun u => Prod.ext rfl (F.transport.entry.apply_symm_apply u.2)
      right_inv := fun u => Prod.ext rfl (F.transport.entry.symm_apply_apply u.2)
      continuous_toFun := continuous_fst.prod_mk (F.transport.entry.symm.continuous.comp continuous_snd)
      continuous_invFun := continuous_fst.prod_mk (F.transport.entry.continuous.comp continuous_snd) }
  let push₂ : E ≃L[ℝ] Aux (C₁.n + C₂.n) × F.d₂.glued.W :=
    { toFun := fun u => (u.1, F.transport.entry'.symm u.2)
      invFun := fun u => (u.1, F.transport.entry' u.2)
      map_add' := fun u v => Prod.ext rfl (map_add _ _ _)
      map_smul' := fun c u => Prod.ext rfl (_root_.map_smul _ _ _)
      left_inv := fun u => Prod.ext rfl (F.transport.entry'.apply_symm_apply u.2)
      right_inv := fun u => Prod.ext rfl (F.transport.entry'.symm_apply_apply u.2)
      continuous_toFun := continuous_fst.prod_mk (F.transport.entry'.symm.continuous.comp continuous_snd)
      continuous_invFun := continuous_fst.prod_mk (F.transport.entry'.continuous.comp continuous_snd) }
  let B₁ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    { toFun := fun u =>
        { toFun := fun v => gluedL2Inner F.d₁ F.l2Full₁ I (push₁ u) (push₁ v)
          map_add' := fun v w => by
            change I.inner u.1 (v.1 + w.1) +
                F.d₁.inner ⟨F.transport.entry.symm u.2, mem_l2Sub_of_eq_top' F.l2Full₁ _⟩
                  ⟨F.transport.entry.symm (v.2 + w.2), mem_l2Sub_of_eq_top' F.l2Full₁ _⟩ =
              (I.inner u.1 v.1 + F.d₁.inner ⟨F.transport.entry.symm u.2, mem_l2Sub_of_eq_top' F.l2Full₁ _⟩
                ⟨F.transport.entry.symm v.2, mem_l2Sub_of_eq_top' F.l2Full₁ _⟩) +
              (I.inner u.1 w.1 + F.d₁.inner ⟨F.transport.entry.symm u.2, mem_l2Sub_of_eq_top' F.l2Full₁ _⟩
                ⟨F.transport.entry.symm w.2, mem_l2Sub_of_eq_top' F.l2Full₁ _⟩)
            have h1 : (⟨F.transport.entry.symm (v.2 + w.2), mem_l2Sub_of_eq_top' F.l2Full₁ _⟩ : F.d₁.L2Sub) =
                ⟨F.transport.entry.symm v.2, mem_l2Sub_of_eq_top' F.l2Full₁ _⟩ +
                ⟨F.transport.entry.symm w.2, mem_l2Sub_of_eq_top' F.l2Full₁ _⟩ :=
              Subtype.ext (map_add F.transport.entry.symm v.2 w.2)
            rw [h1, map_add, map_add]; ring
          map_smul' := fun c v => by
            change I.inner u.1 (c • v.1) +
                F.d₁.inner ⟨F.transport.entry.symm u.2, mem_l2Sub_of_eq_top' F.l2Full₁ _⟩
                  ⟨F.transport.entry.symm (c • v.2), mem_l2Sub_of_eq_top' F.l2Full₁ _⟩ =
              c * (I.inner u.1 v.1 + F.d₁.inner ⟨F.transport.entry.symm u.2, mem_l2Sub_of_eq_top' F.l2Full₁ _⟩
                ⟨F.transport.entry.symm v.2, mem_l2Sub_of_eq_top' F.l2Full₁ _⟩)
            have h1 : (⟨F.transport.entry.symm (c • v.2), mem_l2Sub_of_eq_top' F.l2Full₁ _⟩ : F.d₁.L2Sub) =
                c • (⟨F.transport.entry.symm v.2, mem_l2Sub_of_eq_top' F.l2Full₁ _⟩ : F.d₁.L2Sub) :=
              Subtype.ext (_root_.map_smul F.transport.entry.symm c v.2)
            rw [h1, _root_.map_smul, _root_.map_smul, smul_eq_mul, smul_eq_mul]; ring }
      map_add' := fun u w => LinearMap.ext fun v => by
        change I.inner (u.1 + w.1) v.1 +
            F.d₁.inner ⟨F.transport.entry.symm (u.2 + w.2), mem_l2Sub_of_eq_top' F.l2Full₁ _⟩
              ⟨F.transport.entry.symm v.2, mem_l2Sub_of_eq_top' F.l2Full₁ _⟩ =
          (I.inner u.1 v.1 + F.d₁.inner ⟨F.transport.entry.symm u.2, mem_l2Sub_of_eq_top' F.l2Full₁ _⟩
            ⟨F.transport.entry.symm v.2, mem_l2Sub_of_eq_top' F.l2Full₁ _⟩) +
          (I.inner w.1 v.1 + F.d₁.inner ⟨F.transport.entry.symm w.2, mem_l2Sub_of_eq_top' F.l2Full₁ _⟩
            ⟨F.transport.entry.symm v.2, mem_l2Sub_of_eq_top' F.l2Full₁ _⟩)
        have h1 : (⟨F.transport.entry.symm (u.2 + w.2), mem_l2Sub_of_eq_top' F.l2Full₁ _⟩ : F.d₁.L2Sub) =
            ⟨F.transport.entry.symm u.2, mem_l2Sub_of_eq_top' F.l2Full₁ _⟩ +
            ⟨F.transport.entry.symm w.2, mem_l2Sub_of_eq_top' F.l2Full₁ _⟩ :=
          Subtype.ext (map_add F.transport.entry.symm u.2 w.2)
        rw [h1, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]; ring
      map_smul' := fun c u => LinearMap.ext fun v => by
        change I.inner (c • u.1) v.1 +
            F.d₁.inner ⟨F.transport.entry.symm (c • u.2), mem_l2Sub_of_eq_top' F.l2Full₁ _⟩
              ⟨F.transport.entry.symm v.2, mem_l2Sub_of_eq_top' F.l2Full₁ _⟩ =
          c * (I.inner u.1 v.1 + F.d₁.inner ⟨F.transport.entry.symm u.2, mem_l2Sub_of_eq_top' F.l2Full₁ _⟩
            ⟨F.transport.entry.symm v.2, mem_l2Sub_of_eq_top' F.l2Full₁ _⟩)
        have h1 : (⟨F.transport.entry.symm (c • u.2), mem_l2Sub_of_eq_top' F.l2Full₁ _⟩ : F.d₁.L2Sub) =
            c • (⟨F.transport.entry.symm u.2, mem_l2Sub_of_eq_top' F.l2Full₁ _⟩ : F.d₁.L2Sub) :=
          Subtype.ext (_root_.map_smul F.transport.entry.symm c u.2)
        rw [h1, _root_.map_smul, _root_.map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
          smul_eq_mul, smul_eq_mul]; ring }
  let B₂ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    { toFun := fun u =>
        { toFun := fun v => gluedL2Inner F.d₂ F.l2Full₂ I (push₂ u) (push₂ v)
          map_add' := fun v w => by
            change I.inner u.1 (v.1 + w.1) +
                F.d₂.inner ⟨F.transport.entry'.symm u.2, mem_l2Sub_of_eq_top' F.l2Full₂ _⟩
                  ⟨F.transport.entry'.symm (v.2 + w.2), mem_l2Sub_of_eq_top' F.l2Full₂ _⟩ =
              (I.inner u.1 v.1 + F.d₂.inner ⟨F.transport.entry'.symm u.2, mem_l2Sub_of_eq_top' F.l2Full₂ _⟩
                ⟨F.transport.entry'.symm v.2, mem_l2Sub_of_eq_top' F.l2Full₂ _⟩) +
              (I.inner u.1 w.1 + F.d₂.inner ⟨F.transport.entry'.symm u.2, mem_l2Sub_of_eq_top' F.l2Full₂ _⟩
                ⟨F.transport.entry'.symm w.2, mem_l2Sub_of_eq_top' F.l2Full₂ _⟩)
            have h1 : (⟨F.transport.entry'.symm (v.2 + w.2), mem_l2Sub_of_eq_top' F.l2Full₂ _⟩ : F.d₂.L2Sub) =
                ⟨F.transport.entry'.symm v.2, mem_l2Sub_of_eq_top' F.l2Full₂ _⟩ +
                ⟨F.transport.entry'.symm w.2, mem_l2Sub_of_eq_top' F.l2Full₂ _⟩ :=
              Subtype.ext (map_add F.transport.entry'.symm v.2 w.2)
            rw [h1, map_add, map_add]; ring
          map_smul' := fun c v => by
            change I.inner u.1 (c • v.1) +
                F.d₂.inner ⟨F.transport.entry'.symm u.2, mem_l2Sub_of_eq_top' F.l2Full₂ _⟩
                  ⟨F.transport.entry'.symm (c • v.2), mem_l2Sub_of_eq_top' F.l2Full₂ _⟩ =
              c * (I.inner u.1 v.1 + F.d₂.inner ⟨F.transport.entry'.symm u.2, mem_l2Sub_of_eq_top' F.l2Full₂ _⟩
                ⟨F.transport.entry'.symm v.2, mem_l2Sub_of_eq_top' F.l2Full₂ _⟩)
            have h1 : (⟨F.transport.entry'.symm (c • v.2), mem_l2Sub_of_eq_top' F.l2Full₂ _⟩ : F.d₂.L2Sub) =
                c • (⟨F.transport.entry'.symm v.2, mem_l2Sub_of_eq_top' F.l2Full₂ _⟩ : F.d₂.L2Sub) :=
              Subtype.ext (_root_.map_smul F.transport.entry'.symm c v.2)
            rw [h1, _root_.map_smul, _root_.map_smul, smul_eq_mul, smul_eq_mul]; ring }
      map_add' := fun u w => LinearMap.ext fun v => by
        change I.inner (u.1 + w.1) v.1 +
            F.d₂.inner ⟨F.transport.entry'.symm (u.2 + w.2), mem_l2Sub_of_eq_top' F.l2Full₂ _⟩
              ⟨F.transport.entry'.symm v.2, mem_l2Sub_of_eq_top' F.l2Full₂ _⟩ =
          (I.inner u.1 v.1 + F.d₂.inner ⟨F.transport.entry'.symm u.2, mem_l2Sub_of_eq_top' F.l2Full₂ _⟩
            ⟨F.transport.entry'.symm v.2, mem_l2Sub_of_eq_top' F.l2Full₂ _⟩) +
          (I.inner w.1 v.1 + F.d₂.inner ⟨F.transport.entry'.symm w.2, mem_l2Sub_of_eq_top' F.l2Full₂ _⟩
            ⟨F.transport.entry'.symm v.2, mem_l2Sub_of_eq_top' F.l2Full₂ _⟩)
        have h1 : (⟨F.transport.entry'.symm (u.2 + w.2), mem_l2Sub_of_eq_top' F.l2Full₂ _⟩ : F.d₂.L2Sub) =
            ⟨F.transport.entry'.symm u.2, mem_l2Sub_of_eq_top' F.l2Full₂ _⟩ +
            ⟨F.transport.entry'.symm w.2, mem_l2Sub_of_eq_top' F.l2Full₂ _⟩ :=
          Subtype.ext (map_add F.transport.entry'.symm u.2 w.2)
        rw [h1, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]; ring
      map_smul' := fun c u => LinearMap.ext fun v => by
        change I.inner (c • u.1) v.1 +
            F.d₂.inner ⟨F.transport.entry'.symm (c • u.2), mem_l2Sub_of_eq_top' F.l2Full₂ _⟩
              ⟨F.transport.entry'.symm v.2, mem_l2Sub_of_eq_top' F.l2Full₂ _⟩ =
          c * (I.inner u.1 v.1 + F.d₂.inner ⟨F.transport.entry'.symm u.2, mem_l2Sub_of_eq_top' F.l2Full₂ _⟩
            ⟨F.transport.entry'.symm v.2, mem_l2Sub_of_eq_top' F.l2Full₂ _⟩)
        have h1 : (⟨F.transport.entry'.symm (c • u.2), mem_l2Sub_of_eq_top' F.l2Full₂ _⟩ : F.d₂.L2Sub) =
            c • (⟨F.transport.entry'.symm u.2, mem_l2Sub_of_eq_top' F.l2Full₂ _⟩ : F.d₂.L2Sub) :=
          Subtype.ext (_root_.map_smul F.transport.entry'.symm c u.2)
        rw [h1, _root_.map_smul, _root_.map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
          smul_eq_mul, smul_eq_mul]; ring }
  have hB1_symm : ∀ u v, B₁ u v = B₁ v u := fun u v => by
    dsimp only [B₁, gluedL2Inner, LinearMap.coe_mk, AddHom.coe_mk]
    rw [I.symm, F.d₁.inner_symm]
  have hB1_nn : ∀ u, 0 ≤ B₁ u u := fun u =>
    add_nonneg (I.nonneg _) (F.d₁.inner_nonneg _)
  have hB2_symm : ∀ u v, B₂ u v = B₂ v u := fun u v => by
    dsimp only [B₂, gluedL2Inner, LinearMap.coe_mk, AddHom.coe_mk]
    rw [I.symm, F.d₂.inner_symm]
  have hB2_nn : ∀ u, 0 ≤ B₂ u u := fun u =>
    add_nonneg (I.nonneg _) (F.d₂.inner_nonneg _)
  -- Common preglued kernel map `g : K →ₗ[ℝ] E` (identical for `d₁` and `d₂` by `hpreglue_eq`!)
  let g : K →ₗ[ℝ] E :=
    { toFun := fun x => (e₁.toLinearMap (x.1.1.1, x.2.1.1), F.transport.entry (F.d₁.preglue (x.1.1.2, x.2.1.2)))
      map_add' := fun u v =>
        Prod.ext (map_add e₁.toLinearMap (u.1.1.1, u.2.1.1) (v.1.1.1, v.2.1.1))
          (by show F.transport.entry (F.d₁.preglue ((u.1.1.2, u.2.1.2) + (v.1.1.2, v.2.1.2))) = _; rw [map_add, map_add]; rfl)
      map_smul' := fun c u =>
        Prod.ext (_root_.map_smul e₁.toLinearMap c (u.1.1.1, u.2.1.1))
          (by show F.transport.entry (F.d₁.preglue (c • (u.1.1.2, u.2.1.2))) = _; rw [_root_.map_smul, _root_.map_smul]; rfl) }
  have hg_push1 : ∀ x : K, push₁ (g x) = F.d₁.preglueKernel e₁ C₁.L C₂.L x := fun x =>
    Prod.ext rfl (F.transport.entry.symm_apply_apply _)
  have hg_push2 : ∀ x : K, push₂ (g x) = F.d₂.preglueKernel e₂ C₁.L C₂.L x := fun x => by
    apply Prod.ext
    · change e₁.toLinearMap (x.1.1.1, x.2.1.1) = e₂.toLinearMap (x.1.1.1, x.2.1.1)
      rw [he_eq]
    · change F.transport.entry'.symm (F.transport.entry (F.d₁.preglue (x.1.1.2, x.2.1.2))) = F.d₂.preglue (x.1.1.2, x.2.1.2)
      rw [hpreglue_eq, ContinuousLinearEquiv.symm_apply_apply]
  -- Conjugated kernel equivalences `κ₁', κ₂'` into `ker A₀` and `ker A₁`!
  have hA0_conj : ∀ u : E, A₀ u = F.transport.exit (augmented F.d₁.glued.op L₁₃ (push₁ u)) := fun u => by
    change Λ u.1 + (F.transport.path 0).1 u.2 = F.transport.exit (L₁₃ u.1 + F.d₁.glued.op (F.transport.entry.symm u.2))
    rw [map_add]; congr 1
    have h0 := congrArg (fun p : Locus _ _ => p.1 u.2) F.transport.path.source
    simpa only [conjugated, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using h0
  have hA1_conj : ∀ u : E, A₁ u = F.transport.exit' (augmented F.d₂.glued.op L₂₃ (push₂ u)) := fun u => by
    change Λ u.1 + (F.transport.path 1).1 u.2 = F.transport.exit' (L₂₃ u.1 + F.d₂.glued.op (F.transport.entry'.symm u.2))
    rw [map_add, show Λ u.1 = F.transport.exit' (L₂₃ u.1) from congrArg (fun f => f u.1) hL3_eq]
    congr 1
    have h1 := congrArg (fun p : Locus _ _ => p.1 u.2) F.transport.path.target
    simpa only [conjugated, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using h1
  let κ₁' : K ≃ₗ[ℝ] LinearMap.ker A₀.toLinearMap :=
    κ₁.trans
      { toFun := fun k => ⟨push₁.symm k.1, by
          change A₀ (push₁.symm k.1) = 0
          rw [hA0_conj, ContinuousLinearEquiv.apply_symm_apply, show augmented F.d₁.glued.op L₁₃ k.1 = 0 from k.2, map_zero]⟩
        invFun := fun k => ⟨push₁ k.1, by
          change augmented F.d₁.glued.op L₁₃ (push₁ k.1) = 0
          have h0 : A₀ k.1 = 0 := k.2
          rw [hA0_conj] at h0
          exact F.transport.exit.injective (by rwa [map_zero])⟩
        left_inv := fun k => Subtype.ext (push₁.apply_symm_apply k.1)
        right_inv := fun k => Subtype.ext (push₁.symm_apply_apply k.1)
        map_add' := fun u v => Subtype.ext (map_add push₁.symm u.1 v.1)
        map_smul' := fun c u => Subtype.ext (_root_.map_smul push₁.symm c u.1) }
  let κ₂' : K ≃ₗ[ℝ] LinearMap.ker A₁.toLinearMap :=
    κ₂.trans
      { toFun := fun k => ⟨push₂.symm k.1, by
          change A₁ (push₂.symm k.1) = 0
          rw [hA1_conj, ContinuousLinearEquiv.apply_symm_apply, show augmented F.d₂.glued.op L₂₃ k.1 = 0 from k.2, map_zero]⟩
        invFun := fun k => ⟨push₂ k.1, by
          change augmented F.d₂.glued.op L₂₃ (push₂ k.1) = 0
          have h0 : A₁ k.1 = 0 := k.2
          rw [hA1_conj] at h0
          exact F.transport.exit'.injective (by rwa [map_zero])⟩
        left_inv := fun k => Subtype.ext (push₂.apply_symm_apply k.1)
        right_inv := fun k => Subtype.ext (push₂.symm_apply_apply k.1)
        map_add' := fun u v => Subtype.ext (map_add push₂.symm u.1 v.1)
        map_smul' := fun c u => Subtype.ext (_root_.map_smul push₂.symm c u.1) }
  -- Apply `neumann_quarter_pert_inv` to get `R₁` and the bound on `‖y‖`!
  obtain ⟨⟨R₁, hR₁_inv, hR₁_norm⟩, hy_bd⟩ := neumann_quarter_pert_inv (F.transport.path 0).1 (F.transport.path 1).1 Λ
    R₀ hR₀_inv (hpert 1)
  have hR₁_le : ‖R₁‖ ≤ (4 / 3 : ℝ) * C₀ := hR₁_norm.trans (mul_le_mul_of_nonneg_left hR₀_norm (by norm_num))
  -- Defect bounds for `A₀ (g x)` and `A₁ (g x)`:
  have hdef0 : ∀ x : K, ‖A₀ (g x)‖ ≤ η₀ * ‖x‖ := fun x => by
    have heq : A₀ (g x) = F.transport.exit (F.d₁.glued.op (F.d₁.preglue (x.1.1.2, x.2.1.2)) +
        L₁₃ (e₁.toLinearMap (x.1.1.1, x.2.1.1))) := by
      rw [hA0_conj, hg_push1]; dsimp [augmented, FloerGluingDiagram.preglueKernel]; rw [add_comm]
    rw [heq]; exact hdef' x rfl rfl
  have hdef1 : ∀ x : K, ‖A₁ (g x)‖ ≤ (η₀ + δ_op * C_g) * ‖x‖ := fun x => by
    have hdiff : A₁ (g x) - A₀ (g x) = ((F.transport.path 1).1 - (F.transport.path 0).1) (g x).2 := by
      change (Λ (g x).1 + (F.transport.path 1).1 (g x).2) - (Λ (g x).1 + (F.transport.path 0).1 (g x).2) = _
      simp [sub_eq_add_neg]; abel
    have h1 : ‖A₁ (g x)‖ ≤ ‖A₀ (g x)‖ + ‖A₁ (g x) - A₀ (g x)‖ := by
      have := norm_add_le (A₀ (g x)) (A₁ (g x) - A₀ (g x))
      rwa [add_sub_cancel] at this
    have h2 : ‖A₁ (g x) - A₀ (g x)‖ ≤ δ_op * (C_g * ‖x‖) := by
      rw [hdiff]
      exact (((F.transport.path 1).1 - (F.transport.path 0).1).le_opNorm (g x).2).trans
        (mul_le_mul hδop_bd ((le_max_right _ _).trans (hg_norm e₁ he₁ x)) (norm_nonneg _) hδop)
    calc ‖A₁ (g x)‖ ≤ ‖A₀ (g x)‖ + ‖A₁ (g x) - A₀ (g x)‖ := h1
      _ ≤ η₀ * ‖x‖ + δ_op * (C_g * ‖x‖) := add_le_add (hdef0 x) h2
      _ = (η₀ + δ_op * C_g) * ‖x‖ := by ring
  -- Apply `ker_proj_norm_bound` on `A₀` and `A₁`!
  have hsmall0 : C_L2 * C₀ * η₀ ≤ c₀ / 4 := by
    have h1 : C_L2 * C₀ * η₀ ≤ 2 * C_L2 * ((4 / 3 : ℝ) * C₀) * (η₀ + δ_op * C_g) := by
      nlinarith [mul_nonneg hδop hCg.le, mul_pos hCL2 hC₀]
    linarith
  have hkp1 := ker_proj_norm_bound A₀ R₀ (fun y => hR₀_inv y) g κ₁' B₁ hB1_symm hB1_nn
    (fun x k => by
      have hk_mem : push₁ k.1 ∈ LinearMap.ker (augmented F.d₁.glued.op L₁₃).toLinearMap := by
        change augmented F.d₁.glued.op L₁₃ (push₁ k.1) = 0
        have h0 : A₀ k.1 = 0 := k.2; rw [hA0_conj] at h0; exact F.transport.exit.injective (by rwa [map_zero])
      have hsub : push₁ (g x - (κ₁' x).1) = F.d₁.preglueKernel e₁ C₁.L C₂.L x - p₁ (F.d₁.preglueKernel e₁ C₁.L C₂.L x) := by
        rw [map_sub, hg_push1, show push₁ (κ₁' x).1 = (κ₁ x).1 from push₁.apply_symm_apply _, hG₁ x]
      have hres := po₁ x ⟨push₁ k.1, hk_mem⟩
      change I.inner (push₁ (g x - (κ₁' x).1)).1 (push₁ k.1).1 +
          F.d₁.inner ⟨(push₁ (g x - (κ₁' x).1)).2, mem_l2Sub_of_eq_top' F.l2Full₁ _⟩
            ⟨(push₁ k.1).2, mem_l2Sub_of_eq_top' F.l2Full₁ _⟩ = 0
      rw [congrArg Prod.fst hsub,
        show (⟨(push₁ (g x - (κ₁' x).1)).2, mem_l2Sub_of_eq_top' F.l2Full₁ _⟩ : F.d₁.L2Sub) =
          ⟨(F.d₁.preglueKernel e₁ C₁.L C₂.L x - p₁ (F.d₁.preglueKernel e₁ C₁.L C₂.L x)).2,
            F.d₁.L2Sub.sub_mem (mem_l2Sub_of_eq_top' F.l2Full₁ _) (k₁ _ (pm₁ x))⟩ from
          Subtype.ext (congrArg Prod.snd hsub),
        show (⟨(push₁ k.1).2, mem_l2Sub_of_eq_top' F.l2Full₁ _⟩ : F.d₁.L2Sub) =
          ⟨(push₁ k.1).2, k₁ _ hk_mem⟩ from Subtype.ext rfl]
      exact hres)
    hc₀ hCg.le hC₀.le hCL2.le hη₀ hR₀_norm (hg_norm e₁ he₁)
    (fun e => hB1_le e.1 e.2)
    (fun x => by change (c₀ * ‖x‖) ^ 2 ≤ gluedL2NormSq F.d₁ F.l2Full₁ I (push₁ (g x)); rw [hg_push1]; exact hlow1 e₁ he₁ x)
    hdef0 hsmall0
  have hkp2 := ker_proj_norm_bound A₁ R₁ (fun y => hR₁_inv y) g κ₂' B₂ hB2_symm hB2_nn
    (fun x k => by
      have hk_mem : push₂ k.1 ∈ LinearMap.ker (augmented F.d₂.glued.op L₂₃).toLinearMap := by
        change augmented F.d₂.glued.op L₂₃ (push₂ k.1) = 0
        have h0 : A₁ k.1 = 0 := k.2; rw [hA1_conj] at h0; exact F.transport.exit'.injective (by rwa [map_zero])
      have hsub : push₂ (g x - (κ₂' x).1) = F.d₂.preglueKernel e₂ C₁.L C₂.L x - p₂ (F.d₂.preglueKernel e₂ C₁.L C₂.L x) := by
        rw [map_sub, hg_push2, show push₂ (κ₂' x).1 = (κ₂ x).1 from push₂.apply_symm_apply _, hG₂ x]
      have hres := po₂ x ⟨push₂ k.1, hk_mem⟩
      change I.inner (push₂ (g x - (κ₂' x).1)).1 (push₂ k.1).1 +
          F.d₂.inner ⟨(push₂ (g x - (κ₂' x).1)).2, mem_l2Sub_of_eq_top' F.l2Full₂ _⟩
            ⟨(push₂ k.1).2, mem_l2Sub_of_eq_top' F.l2Full₂ _⟩ = 0
      rw [congrArg Prod.fst hsub,
        show (⟨(push₂ (g x - (κ₂' x).1)).2, mem_l2Sub_of_eq_top' F.l2Full₂ _⟩ : F.d₂.L2Sub) =
          ⟨(F.d₂.preglueKernel e₂ C₁.L C₂.L x - p₂ (F.d₂.preglueKernel e₂ C₁.L C₂.L x)).2,
            F.d₂.L2Sub.sub_mem (mem_l2Sub_of_eq_top' F.l2Full₂ _) (k₂ _ (pm₂ x))⟩ from
          Subtype.ext (congrArg Prod.snd hsub),
        show (⟨(push₂ k.1).2, mem_l2Sub_of_eq_top' F.l2Full₂ _⟩ : F.d₂.L2Sub) =
          ⟨(push₂ k.1).2, k₂ _ hk_mem⟩ from Subtype.ext rfl]
      exact hres)
    hc₀ hCg.le (by positivity) (by positivity) (by positivity) hR₁_le (hg_norm e₁ he₁)
    (fun e => hB2_le e.1 e.2)
    (fun x => by change (c₀ * ‖x‖) ^ 2 ≤ gluedL2NormSq F.d₂ F.l2Full₂ I (push₂ (g x)); rw [hg_push2]; exact hlow2 e₂ he₂ x)
    hdef1 hsmall1
  refine ⟨{
    R₀ := R₀
    R₀_right_inv := hR₀_inv
    pert_small := hpert
    endpoint_l2_close := fun x₁ x₂ hx12 hx1_ne y a₂ hker_y ha2 => ?_ }⟩
  have hx_eq : x₁ = x₂ := eq_of_heq hx12
  subst hx_eq
  have ha2_eq : a₂ = ((κ₁' x₁).1 - R₀ y).1 := (eq_of_heq ha2).symm
  have hv1_eq : (((κ₁ x₁ : Aux (C₁.n + C₂.n) × F.d₁.glued.W).1,
      F.transport.entry (κ₁ x₁ : Aux (C₁.n + C₂.n) × F.d₁.glued.W).2) : E) = (κ₁' x₁).1 := rfl
  -- Goal is `B₂ ((κ₁' x₁).1 - R₀ y - (κ₂' x₁).1) (...) < B₂ (κ₂' x₁).1 (κ₂' x₁).1`!
  suffices h : B₂ ((κ₁' x₁).1 - R₀ y - (κ₂' x₁).1) ((κ₁' x₁).1 - R₀ y - (κ₂' x₁).1) <
      B₂ (κ₂' x₁).1 (κ₂' x₁).1 by
    have hl : B₂ ((κ₁' x₁).1 - R₀ y - (κ₂' x₁).1) ((κ₁' x₁).1 - R₀ y - (κ₂' x₁).1) =
        I.inner (a₂ - (κ₂ x₁).1.1) (a₂ - (κ₂ x₁).1.1) +
          F.d₂.inner ⟨F.transport.entry'.symm ((κ₁' x₁).1 - R₀ y).2 - (κ₂ x₁).1.2, mem_l2Sub_of_eq_top' F.l2Full₂ _⟩
            ⟨F.transport.entry'.symm ((κ₁' x₁).1 - R₀ y).2 - (κ₂ x₁).1.2, mem_l2Sub_of_eq_top' F.l2Full₂ _⟩ := by
      rw [ha2_eq]
      have hw : F.transport.entry'.symm (((κ₁' x₁).1 - R₀ y - (κ₂' x₁).1).2) =
          F.transport.entry'.symm ((κ₁' x₁).1 - R₀ y).2 - (κ₂ x₁).1.2 := by
        change F.transport.entry'.symm (((κ₁' x₁).1 - R₀ y).2 - F.transport.entry' (κ₂ x₁).1.2) = _
        rw [map_sub, F.transport.entry'.symm_apply_apply]
      change I.inner (((κ₁' x₁).1 - R₀ y).1 - (κ₂ x₁).1.1) (((κ₁' x₁).1 - R₀ y).1 - (κ₂ x₁).1.1) +
          F.d₂.inner ⟨F.transport.entry'.symm (((κ₁' x₁).1 - R₀ y - (κ₂' x₁).1).2), mem_l2Sub_of_eq_top' F.l2Full₂ _⟩
            ⟨F.transport.entry'.symm (((κ₁' x₁).1 - R₀ y - (κ₂' x₁).1).2), mem_l2Sub_of_eq_top' F.l2Full₂ _⟩ = _
      congr 1
      exact congrArg₂ (fun u v => F.d₂.inner u v) (Subtype.ext hw) (Subtype.ext hw)
    have hr : B₂ (κ₂' x₁).1 (κ₂' x₁).1 =
        I.inner (κ₂ x₁).1.1 (κ₂ x₁).1.1 +
          F.d₂.inner ⟨(κ₂ x₁).1.2, mem_l2Sub_of_eq_top' F.l2Full₂ _⟩
            ⟨(κ₂ x₁).1.2, mem_l2Sub_of_eq_top' F.l2Full₂ _⟩ := by
      have hw : F.transport.entry'.symm (F.transport.entry' (κ₂ x₁).1.2) = (κ₂ x₁).1.2 :=
        F.transport.entry'.symm_apply_apply _
      change I.inner (κ₂ x₁).1.1 (κ₂ x₁).1.1 +
          F.d₂.inner ⟨F.transport.entry'.symm (F.transport.entry' (κ₂ x₁).1.2), mem_l2Sub_of_eq_top' F.l2Full₂ _⟩
            ⟨F.transport.entry'.symm (F.transport.entry' (κ₂ x₁).1.2), mem_l2Sub_of_eq_top' F.l2Full₂ _⟩ = _
      congr 1
      exact congrArg₂ (fun u v => F.d₂.inner u v) (Subtype.ext hw) (Subtype.ext hw)
    rwa [hl, hr] at h
  -- Prove the strict inequality in `√B₂`!
  have hnx : 0 < ‖x₁‖ := norm_pos_iff.2 hx1_ne
  -- Lower bound on `√(B₂ (κ₂' x₁).1)`
  have hu2_low : (3 / 4 : ℝ) * c₀ * ‖x₁‖ ≤ Real.sqrt (B₂ (κ₂' x₁).1 (κ₂' x₁).1) := by
    have htri := bilin_sqrt_add_le B₂ hB2_symm hB2_nn (κ₂' x₁).1 (g x₁ - (κ₂' x₁).1)
    rw [add_sub_cancel] at htri
    have hgl : c₀ * ‖x₁‖ ≤ Real.sqrt (B₂ (g x₁) (g x₁)) := by
      have h1 : (c₀ * ‖x₁‖) ^ 2 ≤ B₂ (g x₁) (g x₁) := by
        change (c₀ * ‖x₁‖) ^ 2 ≤ gluedL2NormSq F.d₂ F.l2Full₂ I (push₂ (g x₁))
        rw [hg_push2]; exact hlow2 e₂ he₂ x₁
      exact (Real.sqrt_sq (mul_nonneg hc₀.le (norm_nonneg _))).symm.trans_le (Real.sqrt_le_sqrt h1)
    have hneg : B₂ (g x₁ - (κ₂' x₁).1) (g x₁ - (κ₂' x₁).1) = B₂ ((κ₂' x₁).1 - g x₁) ((κ₂' x₁).1 - g x₁) := by
      have : g x₁ - (κ₂' x₁).1 = -((κ₂' x₁).1 - g x₁) := by abel
      rw [this, map_neg B₂, LinearMap.neg_apply, map_neg, neg_neg]
    rw [hneg] at htri
    have hd := hkp2.1 x₁
    have hsm : 2 * C_L2 * ((4 / 3 : ℝ) * C₀) * (η₀ + δ_op * C_g) * ‖x₁‖ ≤ (c₀ / 4) * ‖x₁‖ :=
      mul_le_mul_of_nonneg_right hsmall1 (norm_nonneg x₁)
    linarith
  -- Upper bound on `√(B₂ ((κ₁' x₁).1 - R₀ y - (κ₂' x₁).1))` via 3-way triangle inequality!
  have h1_b2 : Real.sqrt (B₂ ((κ₁' x₁).1 - g x₁) ((κ₁' x₁).1 - g x₁)) ≤
      Real.sqrt 3 * C_L2 * C₀ * η₀ * ‖x₁‖ := by
    have hle : B₂ ((κ₁' x₁).1 - g x₁) ((κ₁' x₁).1 - g x₁) ≤ 3 * B₁ ((κ₁' x₁).1 - g x₁) ((κ₁' x₁).1 - g x₁) :=
      hB2_le_3B1 _ _
    calc Real.sqrt (B₂ ((κ₁' x₁).1 - g x₁) ((κ₁' x₁).1 - g x₁))
        ≤ Real.sqrt (3 * B₁ ((κ₁' x₁).1 - g x₁) ((κ₁' x₁).1 - g x₁)) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt 3 * Real.sqrt (B₁ ((κ₁' x₁).1 - g x₁) ((κ₁' x₁).1 - g x₁)) := Real.sqrt_mul (by norm_num) _
      _ ≤ Real.sqrt 3 * (C_L2 * C₀ * η₀ * ‖x₁‖) := mul_le_mul_of_nonneg_left (hkp1.1 x₁) (Real.sqrt_nonneg 3)
      _ = Real.sqrt 3 * C_L2 * C₀ * η₀ * ‖x₁‖ := by ring
  have h2_b2 : Real.sqrt (B₂ (g x₁ - (κ₂' x₁).1) (g x₁ - (κ₂' x₁).1)) ≤
      2 * C_L2 * ((4 / 3 : ℝ) * C₀) * (η₀ + δ_op * C_g) * ‖x₁‖ := by
    have hneg : B₂ (g x₁ - (κ₂' x₁).1) (g x₁ - (κ₂' x₁).1) = B₂ ((κ₂' x₁).1 - g x₁) ((κ₂' x₁).1 - g x₁) := by
      have : g x₁ - (κ₂' x₁).1 = -((κ₂' x₁).1 - g x₁) := by abel
      rw [this, map_neg B₂, LinearMap.neg_apply, map_neg, neg_neg]
    rw [hneg]; exact hkp2.1 x₁
  have h3_b2 : Real.sqrt (B₂ (-(R₀ y)) (-(R₀ y))) ≤
      2 * C_L2 * C₀ * ((4 / 3 : ℝ) * δ_op * (2 * (C_g + C₀ * η₀))) * ‖x₁‖ := by
    have hy_le : ‖y‖ ≤ (4 / 3 : ℝ) * δ_op * (2 * (C_g + C₀ * η₀)) * ‖x₁‖ := by
      have hker0 : stabilizedValue (F.transport.path 0).1 Λ (κ₁' x₁).1 = 0 := (κ₁' x₁).2
      have h1 := hy_bd (κ₁' x₁).1 y hker0 hker_y
      have h2 : ‖((F.transport.path 1).1 - (F.transport.path 0).1) (κ₁' x₁).1.2‖ ≤
          δ_op * (2 * (C_g + C₀ * η₀) * ‖x₁‖) :=
        (((F.transport.path 1).1 - (F.transport.path 0).1).le_opNorm _).trans
          (mul_le_mul hδop_bd ((le_max_right _ _).trans (hkp1.2 x₁)) (norm_nonneg _) hδop)
      calc ‖y‖ ≤ (4 / 3 : ℝ) * (δ_op * (2 * (C_g + C₀ * η₀) * ‖x₁‖)) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
        _ = (4 / 3 : ℝ) * δ_op * (2 * (C_g + C₀ * η₀)) * ‖x₁‖ := by ring
    have hR0y : ‖-(R₀ y)‖ ≤ C₀ * ((4 / 3 : ℝ) * δ_op * (2 * (C_g + C₀ * η₀)) * ‖x₁‖) := by
      rw [norm_neg]
      exact (R₀.le_opNorm y).trans (mul_le_mul hR₀_norm hy_le (norm_nonneg y) hC₀.le)
    have hb := hB2_le (-(R₀ y)).1 (-(R₀ y)).2
    have hrt : Real.sqrt (B₂ (-(R₀ y)) (-(R₀ y))) ≤ 2 * C_L2 * ‖-(R₀ y)‖ :=
      (Real.sqrt_le_sqrt hb).trans_eq (Real.sqrt_sq (mul_nonneg (by positivity) (norm_nonneg _)))
    calc Real.sqrt (B₂ (-(R₀ y)) (-(R₀ y)))
        ≤ 2 * C_L2 * (C₀ * ((4 / 3 : ℝ) * δ_op * (2 * (C_g + C₀ * η₀)) * ‖x₁‖)) :=
          hrt.trans (mul_le_mul_of_nonneg_left hR0y (by positivity))
      _ = 2 * C_L2 * C₀ * ((4 / 3 : ℝ) * δ_op * (2 * (C_g + C₀ * η₀))) * ‖x₁‖ := by ring
  have hdiff_split : (κ₁' x₁).1 - R₀ y - (κ₂' x₁).1 =
      (((κ₁' x₁).1 - g x₁) + (g x₁ - (κ₂' x₁).1)) + -(R₀ y) := by abel
  have hdiff_lt : Real.sqrt (B₂ ((κ₁' x₁).1 - R₀ y - (κ₂' x₁).1) ((κ₁' x₁).1 - R₀ y - (κ₂' x₁).1)) <
      Real.sqrt (B₂ (κ₂' x₁).1 (κ₂' x₁).1) := by
    rw [hdiff_split]
    have ht1 := bilin_sqrt_add_le B₂ hB2_symm hB2_nn (((κ₁' x₁).1 - g x₁) + (g x₁ - (κ₂' x₁).1)) (-(R₀ y))
    have ht2 := bilin_sqrt_add_le B₂ hB2_symm hB2_nn ((κ₁' x₁).1 - g x₁) (g x₁ - (κ₂' x₁).1)
    have hsum_le : Real.sqrt (B₂ ((((κ₁' x₁).1 - g x₁) + (g x₁ - (κ₂' x₁).1)) + -(R₀ y))
        ((((κ₁' x₁).1 - g x₁) + (g x₁ - (κ₂' x₁).1)) + -(R₀ y))) ≤
        ((Real.sqrt 3 * C_L2 * C₀ * η₀) +
          (2 * C_L2 * ((4 / 3 : ℝ) * C₀) * (η₀ + δ_op * C_g)) +
          (2 * C_L2 * C₀ * ((4 / 3 : ℝ) * δ_op * (2 * (C_g + C₀ * η₀))))) * ‖x₁‖ := by
      linarith
    have hstrict := mul_lt_mul_of_pos_right hsmall2 hnx
    linarith
  have hsq_lt : (Real.sqrt (B₂ ((κ₁' x₁).1 - R₀ y - (κ₂' x₁).1) ((κ₁' x₁).1 - R₀ y - (κ₂' x₁).1))) ^ 2 <
      (Real.sqrt (B₂ (κ₂' x₁).1 (κ₂' x₁).1)) ^ 2 :=
    sq_lt_sq' (by linarith [Real.sqrt_nonneg (B₂ ((κ₁' x₁).1 - R₀ y - (κ₂' x₁).1) ((κ₁' x₁).1 - R₀ y - (κ₂' x₁).1)),
      Real.sqrt_nonneg (B₂ (κ₂' x₁).1 (κ₂' x₁).1)]) hdiff_lt
  rwa [Real.sq_sqrt (hB2_nn _), Real.sq_sqrt (hB2_nn _)] at hsq_lt

end EndpointL2Section

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

end
