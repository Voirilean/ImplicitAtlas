import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity.Glue
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Basic
import ImplicitAtlas.Specs.Full.EL.NormalizedElliptic

/-!
# Global elliptic regularity and estimate for `∇^{0,1}` on the compact normalization

Pardon, arXiv:1309.2370v6, Appendix B.4-B.5 (Lemma B.5.2, elliptic regularity on `C̃`).  The
closure of every core is covered by finitely many small balls, each mapped by a chart change into an
inner ball of another core, where the interior estimate applies; the result is carried back by the
chart change and the transition matrix.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.LocalTargets
open MeasureTheory Set Metric
open scoped ENNReal

variable {Surf A ι : Type} [Fintype ι]

/-- The adjoint of a test section vanishes off the support of the test function. -/
theorem adjointTest_eq_zero (D : ChartFirstOrder ι) (b : ι) (φ : PlaneCoord → ℝ) {x : PlaneCoord}
    (hx : x ∉ tsupport φ) : D.adjointTest b φ x = 0 := by
  classical
  have h0 : φ =ᶠ[nhds x] 0 := not_mem_tsupport_iff_eventuallyEq.1 hx
  have hx0 : φ x = 0 := h0.self_of_nhds
  funext a
  unfold ChartFirstOrder.adjointTest ChartFirstOrder.formalAdjoint
  refine sub_eq_zero.2 ((Finset.sum_eq_zero fun b' _ => ?_).trans
    (Finset.sum_eq_zero fun d _ => ?_).symm)
  · dsimp only
    split_ifs <;> simp [hx0]
  · refine (congrArg (fun L : PlaneCoord →L[ℝ] ℝ => L (planeDir d))
      (Filter.EventuallyEq.fderiv_eq (f := fun _ : PlaneCoord => (0 : ℝ)) ?_)).trans ?_
    · refine h0.mono fun y hy => Finset.sum_eq_zero fun b' _ => ?_
      have hy' : φ y = 0 := hy
      dsimp only
      split_ifs <;> simp [hy']
    · simp

/-- A weak equation restricts to a smaller domain. -/
theorem weakEquation_restrict (D : ChartFirstOrder ι) {U W : Set PlaneCoord} (hU : IsOpen U)
    (h : W ⊆ U) {u η : PlaneCoord → ι → ℝ} (he : D.WeakEquation U u η) :
    D.WeakEquation W u η := by
  obtain ⟨hu, hη, hid⟩ := he
  refine ⟨hu.mono_set h, hη.mono_set h, fun b φ hφ => ?_⟩
  have hφU : IsChartTestFunction U φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans h⟩
  have e := hid b φ hφU
  unfold ChartFirstOrder.defect nodeDefectPairing at e ⊢
  have e1 : (∫ x in U, ∑ a, u x a * D.adjointTest b φ x a) =
      ∫ x in W, ∑ a, u x a * D.adjointTest b φ x a := by
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero hU.measurableSet h fun x hx => ?_
    have hx' : x ∉ tsupport φ := fun hh => hx.2 (hφ.2.2 hh)
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [adjointTest_eq_zero D b φ hx', Pi.zero_apply, mul_zero]
  have e2 : (∫ x in U, η x b * φ x) = ∫ x in W, η x b * φ x := by
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero hU.measurableSet h fun x hx => ?_
    have : φ x = 0 := image_eq_zero_of_nmem_tsupport fun hh => hx.2 (hφ.2.2 hh)
    rw [this, mul_zero]
  rw [← e1, ← e2]
  exact e

section Atlas

variable (S : ChartSystem Surf A)

theorem change_mem (a b : A) {y : PlaneCoord} (hy : y ∈ S.overlap a b) :
    S.change a b y ∈ S.overlap b a ∧ S.change b a (S.change a b y) = y := by
  unfold ChartSystem.overlap at hy ⊢
  unfold ChartSystem.change
  rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at hy ⊢
  obtain ⟨h1, h2⟩ := hy
  have h3 : (S.chart b).symm (S.chart b ((S.chart a).symm y)) = (S.chart a).symm y :=
    (S.chart b).left_inv h2
  refine ⟨⟨(S.chart b).map_source h2, ?_⟩, ?_⟩
  · show (S.chart b).symm (S.chart b ((S.chart a).symm y)) ∈ (S.chart a).source
    rw [h3]
    exact (S.chart a).map_target h1
  · rw [h3]
    exact (S.chart a).right_inv h1

theorem chart_inverse (ho : S.HasOpenOverlaps) (hs : S.IsSmoothAtlas) (a b : A)
    {W : Set PlaneCoord} (hW : IsOpen W) (h : W ⊆ S.overlap a b) :
    HasSmoothChartInverse W (S.change a b) := by
  have himage : S.change a b '' W = S.overlap b a ∩ S.change b a ⁻¹' W := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have m := change_mem S a b (h hx)
      refine ⟨m.1, ?_⟩
      show S.change b a (S.change a b x) ∈ W
      rw [m.2]
      exact hx
    · rintro ⟨hy, hyW⟩
      exact ⟨S.change b a y, hyW, (change_mem S b a hy).2⟩
  refine ⟨?_, S.change b a, fun r => ?_, fun y hy => (change_mem S a b (h hy)).2⟩
  · rw [himage]
    exact (hs 0 b a).continuousOn.isOpen_inter_preimage (ho b a) hW
  · rw [himage]
    exact (hs r b a).mono inter_subset_left

end Atlas

set_option maxHeartbeats 400000 in
theorem core_bound [Fintype A] [DecidableEq ι] (B : CompactNormalizedBundle Surf A ι) (k : ℕ)
    (hk : 1 ≤ k) (a : A) :
    ∃ C : ℝ, 0 < C ∧ ∀ s η : SectionFamily A ι,
      s ∈ sobolevSections B.S B.T 0 2 → η ∈ sobolevSections B.S B.F (k - 1) 2 →
      (∀ a, (B.localOperator a).WeakEquation (B.S.core a) (s a) (η a)) →
        IsChartSobolevVec (B.S.core a) k 2 (s a) ∧
          chartSobolevNormVec (B.S.core a) k 2 (s a) ≤
            C * (sobolevNorm B.S 0 2 s + sobolevNorm B.S (k - 1) 2 η) := by
  have hp : IsSobolevExponent 2 := by
    constructor <;> norm_num
  have hcore := B.S.relCompact_core a
  have hopen : ∀ (b : A) (x : PlaneCoord) (r : ℝ),
      IsOpen (B.S.overlap a b ∩ B.S.change a b ⁻¹' ball x r) := fun b x r =>
    (B.smoothAtlas 0 a b).continuousOn.isOpen_inter_preimage (B.hasOpenOverlaps a b) isOpen_ball
  have data : ∀ y : closure (B.S.core a), ∃ (b : A) (x : PlaneCoord) (r ρ : ℝ), 0 < r ∧ 0 < ρ ∧
      closedBall x (2 * r) ⊆ B.S.core b ∧
      closedBall (y : PlaneCoord) ρ ⊆ B.S.overlap a b ∩ B.S.change a b ⁻¹' ball x r := by
    intro y
    have hy : (y : PlaneCoord) ∈ (B.S.chart a).target := hcore.2 y.2
    obtain ⟨b, hb, hbc⟩ := B.S.core_cover ((B.S.chart a).symm y)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (B.S.isOpen_core b) _ hbc
    have hmem : (y : PlaneCoord) ∈ B.S.overlap a b ∩ B.S.change a b ⁻¹'
        ball (B.S.chart b ((B.S.chart a).symm y)) (ε / 3) := by
      refine ⟨?_, ?_⟩
      · unfold ChartSystem.overlap
        rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
        exact ⟨hy, hb⟩
      · show B.S.chart b ((B.S.chart a).symm y) ∈
          ball (B.S.chart b ((B.S.chart a).symm y)) (ε / 3)
        exact mem_ball_self (by linarith)
    obtain ⟨ρ, hρ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((hopen b (B.S.chart b ((B.S.chart a).symm y)) (ε / 3)).mem_nhds hmem)
    exact ⟨b, B.S.chart b ((B.S.chart a).symm y), ε / 3, ρ, by linarith, hρ,
      (closedBall_subset_ball (by linarith)).trans hball, hsub⟩
  choose b x r ρ hr hρ hcoreb hsub using data
  obtain ⟨t, ht⟩ := hcore.1.elim_finite_subcover
    (fun y : closure (B.S.core a) => ball (y : PlaneCoord) (ρ y)) (fun _ => isOpen_ball)
    (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hρ _)⟩)
  have hcompact : ∀ (z : PlaneCoord) (s : ℝ), IsCompact (closure (ball z s)) := fun z s =>
    (isCompact_closedBall z s).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hest : ∀ j : t, ∃ C : ℝ, 0 < C ∧ ∀ u η : PlaneCoord → ι → ℝ,
      (B.localOperator (b j.1)).WeakEquation (ball (x j.1) (3 * r j.1 / 2)) u η →
      IsChartSobolevVec (ball (x j.1) (3 * r j.1 / 2)) 0 2 u →
      IsChartSobolevVec (ball (x j.1) (3 * r j.1 / 2)) (k - 1) 2 η →
      IsChartSobolevVec (ball (x j.1) (r j.1)) k 2 u ∧
        chartSobolevNormVec (ball (x j.1) (r j.1)) k 2 u ≤
          C * (chartSobolevNormVec (ball (x j.1) (3 * r j.1 / 2)) 0 2 u +
            chartSobolevNormVec (ball (x j.1) (3 * r j.1 / 2)) (k - 1) 2 η) := by
    intro j
    have h1 := hr j.1
    refine ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.localEllipticAnalysis.2.1
      (B.localOperator (b j.1)) (B.S.core (b j.1)) (B.S.isOpen_core _)
      (B.localOperator_smoothElliptic _) k hk _ _ isOpen_ball isOpen_ball
      ⟨hcompact _ _, closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))⟩
      ⟨hcompact _ _, closure_ball_subset_closedBall.trans
        ((closedBall_subset_closedBall (by linarith)).trans (hcoreb j.1))⟩
  choose E hE hEst using hest
  have hOm : ∀ j : t, IsOpen (B.S.overlap a (b j.1) ∩ B.S.change a (b j.1) ⁻¹'
      ball (x j.1) (r j.1)) := fun j => hopen _ _ _
  have hΦ : ∀ (j : t) (m : ℕ), ContDiffOn ℝ m (B.S.change a (b j.1))
      (B.S.overlap a (b j.1) ∩ B.S.change a (b j.1) ⁻¹' ball (x j.1) (r j.1)) := fun j m =>
    (B.smoothAtlas m a (b j.1)).mono inter_subset_left
  have hinv : ∀ j : t, HasSmoothChartInverse
      (B.S.overlap a (b j.1) ∩ B.S.change a (b j.1) ⁻¹' ball (x j.1) (r j.1))
      (B.S.change a (b j.1)) := fun j =>
    chart_inverse B.S B.hasOpenOverlaps B.smoothAtlas a (b j.1) (hOm j) inter_subset_left
  have hBv : ∀ j : t, IsOpen (ball (j.1 : PlaneCoord) (ρ j.1)) ∧
      IsChartRelCompact (ball (j.1 : PlaneCoord) (ρ j.1))
        (B.S.overlap a (b j.1) ∩ B.S.change a (b j.1) ⁻¹' ball (x j.1) (r j.1)) := fun j =>
    ⟨isOpen_ball, hcompact _ _, closure_ball_subset_closedBall.trans (hsub j.1)⟩
  have hM : ∀ (j : t) (m : ℕ), ContDiffOn ℝ m
      (fun z i i' => B.T.trans (b j.1) a ((B.S.chart a).symm z) i i')
      (B.S.overlap a (b j.1) ∩ B.S.change a (b j.1) ⁻¹' ball (x j.1) (r j.1)) := by
    intro j m
    have hmaps : MapsTo (B.S.change a (b j.1))
        (B.S.overlap a (b j.1) ∩ B.S.change a (b j.1) ⁻¹' ball (x j.1) (r j.1))
        (B.S.overlap (b j.1) a) := fun z hz => (change_mem B.S a (b j.1) hz.1).1
    refine ((B.smoothT m (b j.1) a).comp (hΦ j m) hmaps).congr fun z hz => ?_
    have h2 : z ∈ (B.S.chart a).target ∧ (B.S.chart a).symm z ∈ (B.S.chart (b j.1)).source := by
      have h3 := hz.1
      unfold ChartSystem.overlap at h3
      rwa [PartialEquiv.trans_source, PartialEquiv.symm_source] at h3
    have h4 : (B.S.chart (b j.1)).symm (B.S.change a (b j.1) z) = (B.S.chart a).symm z :=
      (B.S.chart (b j.1)).left_inv h2.2
    funext i i'
    show B.T.trans (b j.1) a ((B.S.chart a).symm z) i i' =
      B.T.trans (b j.1) a ((B.S.chart (b j.1)).symm (B.S.change a (b j.1) z)) i i'
    rw [h4]
  have hcov : B.S.core a ⊆ ⋃ j : t, ball (j.1 : PlaneCoord) (ρ j.1) := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (ht (subset_closure hz))
    exact mem_iUnion.2 ⟨⟨y, hy⟩, hzy⟩
  have hag : ∀ s : SectionFamily A ι, s ∈ sobolevSections B.S B.T 0 2 → ∀ (j : t) (i : ι),
      (fun z => s a z i) =ᵐ[volume.restrict (ball (j.1 : PlaneCoord) (ρ j.1))]
        (fun z => (B.T.trans (b j.1) a ((B.S.chart a).symm z)).mulVec
          (s (b j.1) (B.S.change a (b j.1) z)) i) := by
    intro s hs j i
    have hsubov : ball (j.1 : PlaneCoord) (ρ j.1) ⊆
        ((B.S.chart a).symm.trans (B.S.chart (b j.1))).source :=
      ball_subset_closedBall.trans ((hsub j.1).trans inter_subset_left)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubov (hs.1 a (b j.1)),
      ae_restrict_mem measurableSet_ball] with z hz hzB
    have h3 := hsubov hzB
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at h3
    have hza : (B.S.chart a).symm z ∈ (B.S.chart a).source := (B.S.chart a).map_target h3.1
    have key : (B.T.trans (b j.1) a ((B.S.chart a).symm z)).mulVec
        (s (b j.1) (B.S.change a (b j.1) z)) = s a z := by
      unfold ChartSystem.change
      rw [hz, Matrix.mulVec_mulVec, B.T.trans_comp a (b j.1) a _ hza h3.2 hza,
        B.T.trans_self a _ hza, Matrix.one_mulVec]
    exact (congrFun key i).symm
  obtain ⟨C₀, hC₀, hglue⟩ := localPieces_uniform (ι := ι) (κ := t) k 2 hp (B.S.core a)
    (B.S.isOpen_core a) _ hOm (fun j => B.S.change a (b j.1)) hΦ hinv
    (fun j => ball (x j.1) (r j.1)) (fun _ => isOpen_ball) (fun j z hz => hz.2)
    (fun j => ball (j.1 : PlaneCoord) (ρ j.1)) hBv
    (fun j z => B.T.trans (b j.1) a ((B.S.chart a).symm z)) hM hcov
  have hEsum : 0 ≤ ∑ j, E j := Finset.sum_nonneg fun j _ => (hE j).le
  refine ⟨C₀ * ∑ j, E j + 1, add_pos_of_nonneg_of_pos (mul_nonneg hC₀.le hEsum) one_pos,
    fun s η hs hη heq => ?_⟩
  set N : ℝ := sobolevNorm B.S 0 2 s + sobolevNorm B.S (k - 1) 2 η with hN
  have hnn : ∀ (m : ℕ) (v : SectionFamily A ι) (a' : A),
      0 ≤ chartSobolevNormVec (B.S.core a') m 2 (v a') := fun m v a' =>
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have htot : ∀ (m : ℕ) (v : SectionFamily A ι) (a' : A),
      chartSobolevNormVec (B.S.core a') m 2 (v a') ≤ sobolevNorm B.S m 2 v := fun m v a' =>
    Finset.single_le_sum (f := fun c => chartSobolevNormVec (B.S.core c) m 2 (v c))
      (fun c _ => hnn m v c) (Finset.mem_univ a')
  have hN0 : 0 ≤ N := add_nonneg (Finset.sum_nonneg fun c _ => hnn 0 s c)
    (Finset.sum_nonneg fun c _ => hnn (k - 1) η c)
  have hloc : ∀ j : t, IsChartSobolevVec (ball (x j.1) (r j.1)) k 2 (s (b j.1)) ∧
      chartSobolevNormVec (ball (x j.1) (r j.1)) k 2 (s (b j.1)) ≤ E j * N := by
    intro j
    have h1 := hr j.1
    have hW : ball (x j.1) (3 * r j.1 / 2) ⊆ B.S.core (b j.1) :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans
        (hcoreb j.1)
    obtain ⟨hmem, hbd⟩ := hEst j (s (b j.1)) (η (b j.1))
      (weakEquation_restrict _ (B.S.isOpen_core _) hW (heq (b j.1)))
      (isChartSobolevVec_restrict (B.S.core (b j.1)) _ isOpen_ball hW 0 2 (hs.2 (b j.1)))
      (isChartSobolevVec_restrict (B.S.core (b j.1)) _ isOpen_ball hW (k - 1) 2 (hη.2 (b j.1)))
    refine ⟨hmem, hbd.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (hE j).le)⟩
    · exact (chartSobolevNormVec_restrict (B.S.core (b j.1)) _ isOpen_ball hW 0 2
        (hs.2 (b j.1))).trans (htot 0 s (b j.1))
    · exact (chartSobolevNormVec_restrict (B.S.core (b j.1)) _ isOpen_ball hW (k - 1) 2
        (hη.2 (b j.1))).trans (htot (k - 1) η (b j.1))
  refine ⟨?_, ?_⟩
  · exact (localPieces (ι := ι) (κ := t) k 2 hp (B.S.core a)
      (B.S.isOpen_core a) _ hOm (fun j => B.S.change a (b j.1)) hΦ hinv
      (fun j => ball (x j.1) (r j.1)) (fun _ => isOpen_ball) (fun j z hz => hz.2)
      (fun j => ball (j.1 : PlaneCoord) (ρ j.1)) hBv
      (fun j z => B.T.trans (b j.1) a ((B.S.chart a).symm z)) hM
      (fun j => s (b j.1)) (fun j => (hloc j).1) (s a) (hag s hs) hcov).1
  · have h1 := hglue (fun j => s (b j.1)) (fun j => (hloc j).1) (s a) (hag s hs)
    have h2 : ∑ j : t, chartSobolevNormVec (ball (x j.1) (r j.1)) k 2 (s (b j.1)) ≤
        (∑ j, E j) * N := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => (hloc j).2
    calc chartSobolevNormVec (B.S.core a) k 2 (s a)
        ≤ C₀ * ((∑ j, E j) * N) := h1.trans (mul_le_mul_of_nonneg_left h2 hC₀.le)
      _ = C₀ * (∑ j, E j) * N := by ring
      _ ≤ (C₀ * (∑ j, E j) + 1) * N := mul_le_mul_of_nonneg_right (by linarith) hN0

theorem proved : ∀ (Surf A ι : Type) [Fintype A] [Fintype ι] [DecidableEq ι]
    (B : CompactNormalizedBundle Surf A ι) (k : ℕ), CompactEllipticRegularity B k := by
  intro Surf A ι _ _ _ B k hk
  have hk1 : 1 ≤ k := by
    unfold IsStandingOrder at hk
    omega
  choose C hC h using fun a => core_bound B k hk1 a
  have hCsum : 0 ≤ ∑ a, C a := Finset.sum_nonneg fun a _ => (hC a).le
  refine ⟨1 + ∑ a, C a, add_pos_of_pos_of_nonneg one_pos hCsum, fun s η hs hη heq => ?_⟩
  refine ⟨⟨hs.1, fun a => (h a s η hs hη heq).1⟩, ?_⟩
  have hnn : ∀ (m : ℕ) (v : SectionFamily A ι), 0 ≤ sobolevNorm B.S m 2 v := fun m v =>
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hN := add_nonneg (hnn 0 s) (hnn (k - 1) η)
  calc sobolevNorm B.S k 2 s
      ≤ ∑ a, C a * (sobolevNorm B.S 0 2 s + sobolevNorm B.S (k - 1) 2 η) :=
        Finset.sum_le_sum fun a _ => (h a s η hs hη heq).2
    _ = (∑ a, C a) * (sobolevNorm B.S 0 2 s + sobolevNorm B.S (k - 1) 2 η) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (1 + ∑ a, C a) * (sobolevNorm B.S 0 2 s + sobolevNorm B.S (k - 1) 2 η) :=
        mul_le_mul_of_nonneg_right (by linarith) hN

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity
end
