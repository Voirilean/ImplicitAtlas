import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameExistence.HermitianSplit.Perturbation
import VirtualFundamentalClass.Impl.Transversality.EuclideanSard

/-!
# Nowhere-vanishing smooth sections in a rank ≥ 3 subbundle via Sard's theorem

Given a smooth `g`-symmetric projection `P` of real rank `r ≥ 3`, covers the compact surface by
finitely many local-frame balls and inductively perturbs a smooth section in `range P` by small
bump-localized combinations of the local frame, using `VFC.volume_critical_values_eq_zero` to avoid
the zero set on each ball while preserving non-vanishing on previously covered balls.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameExistence.HermitianSplit

open MeasureTheory
open scoped ContDiff BigOperators
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.NodalIndex.FrameParts

lemma sard_measure_zero_of_two_lt {r : ℕ} (hr : 2 < r) {V : Set PlaneCoord} (hV : IsOpen V)
    {f : PlaneCoord → VFC.Rn r} (hf : ContDiffOn ℝ ∞ f V) :
    volume (f '' V) = 0 := by
  have hcrit : {y : VFC.Rn 2 | y ∈ V ∧ ¬ Function.Surjective (fderiv ℝ f y)} = V := by
    ext y
    simp only [Set.mem_setOf_eq, and_iff_left_iff_imp]
    intro _ hsurj
    have h1 := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ f y).toLinearMap
    have hrange : LinearMap.range (fderiv ℝ f y).toLinearMap = ⊤ :=
      LinearMap.range_eq_top.2 hsurj
    rw [hrange, finrank_top] at h1
    have hdom : Module.finrank ℝ PlaneCoord = 2 := by
      simp [PlaneCoord, finrank_euclideanSpace_fin]
    have hcod : Module.finrank ℝ (VFC.Rn r) = r := by
      simp [VFC.Rn, finrank_euclideanSpace_fin]
    omega
  have hsard := VFC.volume_critical_values_eq_zero V f hV hf
  rwa [hcrit] at hsard

lemma exists_small_avoiding {r : ℕ} (hr : 2 < r) {V : Set PlaneCoord} (hV : IsOpen V)
    {f : PlaneCoord → Fin r → ℝ} (hf : ContDiffOn ℝ ∞ f V) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : Fin r → ℝ, (∀ j, |c j| < ε) ∧ ∀ y ∈ V, c ≠ -f y := by
  let e := (EuclideanSpace.equiv (Fin r) ℝ).symm
  let g : PlaneCoord → VFC.Rn r := fun y => e (-f y)
  have hg : ContDiffOn ℝ ∞ g V := e.toContinuousLinearMap.contDiff.comp_contDiffOn hf.neg
  have hnull : volume (g '' V) = 0 := sard_measure_zero_of_two_lt hr hV hg
  have hball_pos : 0 < volume (Metric.ball (0 : VFC.Rn r) ε) :=
    Metric.measure_ball_pos volume 0 hε
  have hnot_sub : ¬ Metric.ball (0 : VFC.Rn r) ε ⊆ g '' V := by
    intro hsub
    have hle : volume (Metric.ball (0 : VFC.Rn r) ε) ≤ volume (g '' V) := measure_mono hsub
    rw [hnull] at hle
    exact (hball_pos.not_le hle)
  obtain ⟨v, hv_ball, hv_not⟩ := Set.not_subset.1 hnot_sub
  refine ⟨EuclideanSpace.equiv (Fin r) ℝ v, ?_, ?_⟩
  · intro j
    have hnorm : ‖v‖ < ε := by simpa [Metric.mem_ball, dist_zero_right] using hv_ball
    have hsq : |v j| ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simpa [Real.norm_eq_abs] using
        Finset.single_le_sum (fun i _ => sq_nonneg ‖v i‖) (Finset.mem_univ j)
    have hle : |v j| ≤ ‖v‖ := by nlinarith [abs_nonneg (v j), norm_nonneg v]
    exact lt_of_le_of_lt hle hnorm
  · intro y hy heq
    apply hv_not
    refine ⟨y, hy, ?_⟩
    simp only [g]
    have : v = e (EuclideanSpace.equiv (Fin r) ℝ v) := (e.symm_apply_apply v).symm
    rw [heq] at this
    exact this.symm

/-- Perturb `s` on one frame ball `F` so that it becomes nowhere-vanishing on `S ∪ symm '' closedBall`. -/
lemma perturb_on_ball {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    {B : CompactNormalizedBundle Γ.N A ι} {g : HermitianMetric B} {r : ℕ}
    {P : SmoothHermitianProj Γ B g r} (hr : 2 < r) {a : A} (F : LocalFrame P a)
    (S : Set Γ.N)
    (hS_closed : IsClosed {y ∈ Metric.closedBall F.center (2 * F.radius) | (B.S.chart a).symm y ∈ S})
    (s : SmoothSection Γ B)
    (hsP : ∀ b z, z ∈ (B.S.chart b).source → (P.proj b z).mulVec (s.val b z) = s.val b z)
    (hs_nz : ∀ b z, z ∈ (B.S.chart b).source → z ∈ S → s.val b z ≠ 0) :
    ∃ s' : SmoothSection Γ B,
      (∀ b z, z ∈ (B.S.chart b).source → (P.proj b z).mulVec (s'.val b z) = s'.val b z) ∧
      (∀ b z, z ∈ (B.S.chart b).source →
        z ∈ S ∪ (B.S.chart a).symm '' Metric.closedBall F.center F.radius → s'.val b z ≠ 0) := by
  let K : Set PlaneCoord := Metric.closedBall F.center (2 * F.radius)
  have hK_cmp : IsCompact K := isCompact_closedBall F.center (2 * F.radius)
  let KF : Set PlaneCoord := {y ∈ K | (B.S.chart a).symm y ∈ S}
  have hKF_cmp : IsCompact KF := hK_cmp.of_isClosed_subset hS_closed (fun _ h => h.1)
  have hframe_cont : ContinuousOn (fun y => ∑ j : Fin r, ‖F.frame j y‖) K :=
    continuousOn_finset_sum _ fun j _ =>
      ((F.frame_smooth j).continuousOn.mono F.ball_subset).norm
  obtain ⟨M, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ K, ∑ j : Fin r, ‖F.frame j y‖ ≤ M := by
    rcases hK_cmp.exists_bound_of_continuousOn hframe_cont with ⟨M, hM⟩
    refine ⟨max M 0, le_max_right _ _, fun y hy => ?_⟩
    have hnn : 0 ≤ ∑ j : Fin r, ‖F.frame j y‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
    have := hM y hy
    rw [Real.norm_of_nonneg hnn] at this
    exact le_trans this (le_max_left _ _)
  obtain ⟨m₀, hm₀_pos, hm₀⟩ : ∃ m₀ : ℝ, 0 < m₀ ∧
      ∀ y ∈ KF, m₀ ≤ ‖s.val a ((B.S.chart a).symm y)‖ := by
    rcases KF.eq_empty_or_nonempty with hemp | hne
    · exact ⟨1, one_pos, fun y hy => by simp [hemp] at hy⟩
    · have hs_cont : ContinuousOn (fun y => ‖s.val a ((B.S.chart a).symm y)‖) KF :=
        ((s.smooth a).continuousOn.mono (fun y hy => F.ball_subset hy.1)).norm
      obtain ⟨y_min, hy_min, hmin⟩ := hKF_cmp.exists_isMinOn hne hs_cont
      have hne0 : s.val a ((B.S.chart a).symm y_min) ≠ 0 :=
        hs_nz a _ ((B.S.chart a).map_target (F.ball_subset hy_min.1)) hy_min.2
      exact ⟨‖s.val a ((B.S.chart a).symm y_min)‖, norm_pos_iff.2 hne0, fun y hy => hmin hy⟩
  let ε : ℝ := m₀ / (M + 1)
  have hε : 0 < ε := div_pos hm₀_pos (by linarith [hM.1])
  obtain ⟨c, hc_small, hc_avoid⟩ := exists_small_avoiding hr Metric.isOpen_ball (F.coordsOf_smooth s) hε
  let s' := addSection s (bumpPerturb F c)
  refine ⟨s', ?_, ?_⟩
  · intro b z hb
    simp only [s', addSection, Matrix.mulVec_add, hsP b z hb, bumpPerturb_in_range F c b z hb]
  · intro b z hb hz_mem
    rcases hz_mem with hzS | ⟨y, hy_in, rfl⟩
    · by_cases hin : z ∈ (B.S.chart a).symm '' K
      · obtain ⟨y, hyK, rfl⟩ := hin
        have hza : (B.S.chart a).symm y ∈ (B.S.chart a).source :=
          (B.S.chart a).map_target (F.ball_subset hyK)
        have hnorm_δ : ‖(bumpPerturb F c).val a ((B.S.chart a).symm y)‖ < m₀ := by
          classical
          dsimp only [bumpPerturb]
          rw [if_pos hza, (B.S.chart a).right_inv (F.ball_subset hyK), B.T.trans_self a _ hza,
            Matrix.one_mulVec]
          let ψ : ContDiffBump F.center :=
            ⟨F.radius, 2 * F.radius, F.radius_pos, by linarith [F.radius_pos]⟩
          have hψ_le : |ψ y| ≤ 1 := by
            rw [abs_of_nonneg ψ.nonneg]
            exact ψ.le_one
          calc ‖ψ y • ∑ j : Fin r, c j • F.frame j y‖
              = |ψ y| * ‖∑ j : Fin r, c j • F.frame j y‖ := by rw [norm_smul, Real.norm_eq_abs]
            _ ≤ 1 * ‖∑ j : Fin r, c j • F.frame j y‖ :=
                mul_le_mul_of_nonneg_right hψ_le (norm_nonneg _)
            _ = ‖∑ j : Fin r, c j • F.frame j y‖ := one_mul _
            _ ≤ ∑ j : Fin r, ‖c j • F.frame j y‖ := norm_sum_le _ _
            _ = ∑ j : Fin r, |c j| * ‖F.frame j y‖ := by
                refine Finset.sum_congr rfl fun j _ => by rw [norm_smul, Real.norm_eq_abs]
            _ ≤ ∑ j : Fin r, ε * ‖F.frame j y‖ :=
                Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc_small j).le (norm_nonneg _)
            _ = ε * ∑ j : Fin r, ‖F.frame j y‖ := (Finset.mul_sum _ _ _).symm
            _ ≤ ε * M := mul_le_mul_of_nonneg_left (hM.2 y hyK) hε.le
            _ < m₀ := by
                dsimp only [ε]
                rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith [hM.1])]
                nlinarith
        have hsa_ne : s'.val a ((B.S.chart a).symm y) ≠ 0 := by
          intro h0
          have hneg : s.val a ((B.S.chart a).symm y) = -(bumpPerturb F c).val a ((B.S.chart a).symm y) :=
            eq_neg_of_add_eq_zero_left h0
          have hge : m₀ ≤ ‖s.val a ((B.S.chart a).symm y)‖ := hm₀ y ⟨hyK, hzS⟩
          rw [hneg, norm_neg] at hge
          linarith
        intro h0
        have hcomp := s'.compat b a _ hb hza
        rw [h0, Matrix.mulVec_zero] at hcomp
        exact hsa_ne hcomp
      · have h0 : (bumpPerturb F c).val b z = 0 := bumpPerturb_eq_zero_outside F c b z hin
        simp only [s', addSection, h0, add_zero]
        exact hs_nz b z hb hzS
    · have hy_ball : y ∈ Metric.ball F.center (2 * F.radius) := by
        simp only [Metric.mem_closedBall, Metric.mem_ball] at hy_in ⊢
        linarith [F.radius_pos]
      have hy_K : y ∈ K := Metric.ball_subset_closedBall hy_ball
      have hza : (B.S.chart a).symm y ∈ (B.S.chart a).source :=
        (B.S.chart a).map_target (F.ball_subset hy_K)
      have hsa_ne : s'.val a ((B.S.chart a).symm y) ≠ 0 := by
        intro h0
        have hsum : ∑ j : Fin r, (F.coordsOf s y j + c j) • F.frame j y = 0 := by
          have hs_eq := F.section_eq_sum_coords s (hsP a) hy_K
          have hδ_eq := bumpPerturb_val_on_inner F c hy_in
          have : s'.val a ((B.S.chart a).symm y) =
              ∑ j : Fin r, (F.coordsOf s y j + c j) • F.frame j y := by
            simp only [s', addSection, hs_eq, hδ_eq, ← Finset.sum_add_distrib, add_smul]
          rwa [this] at h0
        have hcoeff := Fintype.linearIndependent_iff.1 (F.linearIndependent_frame hy_K) _ hsum
        have hc_eq : c = -F.coordsOf s y := by
          ext j
          have := hcoeff j
          simp only [Pi.neg_apply]
          linarith
        exact hc_avoid y hy_ball hc_eq
      intro h0
      have hcomp := s'.compat b a _ hb hza
      rw [h0, Matrix.mulVec_zero] at hcomp
      exact hsa_ne hcomp

/-- Every smooth `g`-symmetric projection of real rank `r ≥ 3` admits a globally nowhere-vanishing
smooth section in its range. -/
theorem exists_nowhere_vanishing_section {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι]
    [DecidableEq ι] {B : CompactNormalizedBundle Γ.N A ι} {g : HermitianMetric B} {r : ℕ}
    (P : SmoothHermitianProj Γ B g r) (hr : 2 < r) :
    ∃ s : SmoothSection Γ B,
      (∀ a z, z ∈ (B.S.chart a).source → (P.proj a z).mulVec (s.val a z) = s.val a z) ∧
      (∀ a z, z ∈ (B.S.chart a).source → s.val a z ≠ 0) := by
  have hcov_chart : ∀ a : A, ∃ l : List (LocalFrame P a),
      closure (B.S.core a) ⊆ ⋃ F ∈ l, Metric.closedBall F.center F.radius := by
    intro a
    have hex : ∀ y : closure (B.S.core a), ∃ F : LocalFrame P a, F.center = y.1 := fun y =>
      exists_localFrame P a ((B.S.relCompact_core a).2 y.2)
    choose F hF using hex
    have hcov : closure (B.S.core a) ⊆ ⋃ y : closure (B.S.core a),
        Metric.ball (F y).center (F y).radius := by
      intro y hy
      exact Set.mem_iUnion.2 ⟨⟨y, hy⟩, by rw [hF]; exact Metric.mem_ball_self (F ⟨y, hy⟩).radius_pos⟩
    obtain ⟨t, ht⟩ := (B.S.relCompact_core a).1.elim_finite_subcover
      (fun y : closure (B.S.core a) => Metric.ball (F y).center (F y).radius)
      (fun _ => Metric.isOpen_ball) hcov
    refine ⟨t.toList.map F, fun y hy => ?_⟩
    obtain ⟨x, hx⟩ := Set.mem_iUnion.1 (ht hy)
    obtain ⟨hxt, hyx⟩ := Set.mem_iUnion.1 hx
    exact Set.mem_iUnion.2 ⟨F x, Set.mem_iUnion.2 ⟨List.mem_map.2 ⟨x, Finset.mem_toList.2 hxt, rfl⟩,
      Metric.ball_subset_closedBall hyx⟩⟩
  choose lA hlA using hcov_chart
  let allBalls : List (Σ a : A, LocalFrame P a) :=
    (Finset.univ : Finset A).toList.flatMap fun a => (lA a).map fun F => ⟨a, F⟩
  have hclosed_ball : ∀ (a b : A) (F : LocalFrame P a) (G : LocalFrame P b),
      IsClosed {y ∈ Metric.closedBall F.center (2 * F.radius) |
        (B.S.chart a).symm y ∈ (B.S.chart b).symm '' Metric.closedBall G.center G.radius} := by
    intro a b F G
    let K' := Metric.closedBall G.center G.radius
    have hK' : IsCompact K' := isCompact_closedBall G.center G.radius
    have hK'U : K' ⊆ (B.S.chart b).target :=
      (Metric.closedBall_subset_closedBall (by linarith [G.radius_pos])).trans G.ball_subset
    have hopen := isOpen_target_diff_pullback_compact B a b hK' hK'U
    have hset : {y ∈ Metric.closedBall F.center (2 * F.radius) |
        (B.S.chart a).symm y ∈ (B.S.chart b).symm '' K'} =
        Metric.closedBall F.center (2 * F.radius) ∩
          ((B.S.chart a).target \ {y | y ∈ B.S.overlap a b ∧ B.S.change a b y ∈ K'})ᶜ := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_diff]
      rw [not_and, Classical.not_not]
      constructor
      · rintro ⟨hyF, ⟨y', hy'K', hsymm⟩⟩
        refine ⟨hyF, fun hy_tgt => ?_⟩
        have hsrc : (B.S.chart a).symm y ∈ (B.S.chart b).source := by
          rw [← hsymm]; exact (B.S.chart b).map_target (hK'U hy'K')
        exact ⟨(overlap_mem_iff B.S a b y).2 ⟨hy_tgt, hsrc⟩,
          by simpa [ChartSystem.change, ← hsymm, (B.S.chart b).right_inv (hK'U hy'K')] using hy'K'⟩
      · rintro ⟨hyF, h⟩
        obtain ⟨hov, hchg⟩ := h (F.ball_subset hyF)
        exact ⟨hyF, ⟨B.S.change a b y, hchg,
          (B.S.chart b).left_inv ((overlap_mem_iff B.S a b y).1 hov).2⟩⟩
    rw [hset]
    exact IsClosed.inter (isCompact_closedBall F.center (2 * F.radius)).isClosed hopen.isClosed_compl
  have hind : ∀ L : List (Σ a : A, LocalFrame P a),
      ∃ s : SmoothSection Γ B,
        (∀ b z, z ∈ (B.S.chart b).source → (P.proj b z).mulVec (s.val b z) = s.val b z) ∧
        (∀ b z, z ∈ (B.S.chart b).source →
          z ∈ ⋃ p ∈ L, (B.S.chart p.1).symm '' Metric.closedBall p.2.center p.2.radius →
          s.val b z ≠ 0) := by
    intro L
    induction L with
    | nil =>
      refine ⟨zeroSection B, fun _ _ _ => by simp [zeroSection], fun _ _ _ hz => by simp at hz⟩
    | cons p rest ih =>
      obtain ⟨s, hsP, hs_nz⟩ := ih
      let S := ⋃ q ∈ rest, (B.S.chart q.1).symm '' Metric.closedBall q.2.center q.2.radius
      have hS_cl : IsClosed {y ∈ Metric.closedBall p.2.center (2 * p.2.radius) |
          (B.S.chart p.1).symm y ∈ S} := by
        have hrew : {y ∈ Metric.closedBall p.2.center (2 * p.2.radius) | (B.S.chart p.1).symm y ∈ S} =
            ⋃ q ∈ rest, {y ∈ Metric.closedBall p.2.center (2 * p.2.radius) |
              (B.S.chart p.1).symm y ∈ (B.S.chart q.1).symm '' Metric.closedBall q.2.center q.2.radius} := by
          ext y; simp [S]
        rw [hrew]
        exact rest.finite_toSet.isClosed_biUnion fun q _ => hclosed_ball p.1 q.1 p.2 q.2
      obtain ⟨s', hs'P, hs'_nz⟩ := perturb_on_ball hr p.2 S hS_cl s hsP hs_nz
      refine ⟨s', hs'P, fun b z hb hz => ?_⟩
      apply hs'_nz b z hb
      simp only [List.mem_cons, Set.iUnion_iUnion_eq_or_left, Set.mem_union] at hz ⊢
      exact hz.symm
  obtain ⟨s, hsP, hs_nz⟩ := hind allBalls
  refine ⟨s, hsP, fun b z hb => hs_nz b z hb ?_⟩
  obtain ⟨a, ha_src, ha_core⟩ := B.S.core_cover z
  have hy_mem := hlA a (subset_closure ha_core)
  obtain ⟨F, hF⟩ := Set.mem_iUnion.1 hy_mem
  obtain ⟨hFl, hyF⟩ := Set.mem_iUnion.1 hF
  refine Set.mem_iUnion.2 ⟨⟨a, F⟩, Set.mem_iUnion.2 ⟨?_, ⟨B.S.chart a z, hyF, (B.S.chart a).left_inv ha_src⟩⟩⟩
  exact List.mem_flatMap.2 ⟨a, Finset.mem_toList.2 (Finset.mem_univ a), List.mem_map.2 ⟨F, hFl, rfl⟩⟩

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameExistence.HermitianSplit
