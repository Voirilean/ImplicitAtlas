import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.CompactLp
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.Order

/-!
# Semi-Fredholmness of `∇^{0,1}` on the compact normalization

Pardon, arXiv:1309.2370v6, Appendix B.4-B.5.  The global elliptic estimate
`‖ξ‖_{k,2} ≤ C (‖ξ‖_{0,2} + ‖∇^{0,1}ξ‖_{k-1,2})` (card `..._REG`) and the compactness of the
embedding `W^{k,2} → L²` (Rellich, on finitely many balls of the charts) give, by Peetre's lemma,
a finite dimensional kernel and a closed range.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.SemiFredholm

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.LocalTargets
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

/-- Peetre's lemma: an a priori estimate modulo a compact quantity `q` gives a finite dimensional
kernel and a closed range. -/
theorem peetre {W Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (D : W →L[ℝ] Y) (q : W → ℝ)
    (C : ℝ) (hC : 0 < C) (hE : ∀ ξ, ‖ξ‖ ≤ C * (q ξ + ‖D ξ‖))
    (hK : ∀ ξ : ℕ → W, (∃ R, ∀ n, ‖ξ n‖ ≤ R) → ∃ v : ℕ → ℕ, StrictMono v ∧
      ∀ δ > 0, ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j → q (ξ (v i) - ξ (v j)) < δ) :
    IsClosed (Set.range D) ∧ FiniteDimensional ℝ ↥(LinearMap.ker D.toLinearMap) := by
  have key : ∀ ξ : ℕ → W, (∃ R, ∀ n, ‖ξ n‖ ≤ R) → Tendsto (fun n => D (ξ n)) atTop (𝓝 0) →
      ∃ v : ℕ → ℕ, StrictMono v ∧ ∃ x, Tendsto (fun n => ξ (v n)) atTop (𝓝 x) := by
    intro ξ hb hD
    obtain ⟨v, hv, hq⟩ := hK ξ hb
    refine ⟨v, hv, cauchySeq_tendsto_of_complete ?_⟩
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hq (ε / (2 * C)) (by positivity)
    have hDv : Tendsto (fun n => D (ξ (v n))) atTop (𝓝 0) := hD.comp hv.tendsto_atTop
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hDv (ε / (4 * C)) (by positivity)
    refine ⟨max N₁ N₂, fun i hi j hj => ?_⟩
    have h1 := hN₁ i j (le_of_max_le_left hi) (le_of_max_le_left hj)
    have h2 := hN₂ i (le_of_max_le_right hi)
    have h3 := hN₂ j (le_of_max_le_right hj)
    rw [dist_zero_right] at h2 h3
    have h4 : ‖D (ξ (v i) - ξ (v j))‖ < ε / (2 * C) := by
      rw [map_sub]
      refine (norm_sub_le _ _).trans_lt ?_
      have : ε / (4 * C) + ε / (4 * C) = ε / (2 * C) := by ring
      linarith
    rw [dist_eq_norm]
    refine (hE _).trans_lt ?_
    have h5 : C * (ε / (2 * C) + ε / (2 * C)) = ε := by
      field_simp
      ring
    calc _ < C * (ε / (2 * C) + ε / (2 * C)) := mul_lt_mul_of_pos_left (add_lt_add h1 h4) hC
      _ = ε := h5
  have hker : FiniteDimensional ℝ ↥(LinearMap.ker D.toLinearMap) := by
    have hcl : IsClosed (LinearMap.ker D.toLinearMap : Set W) := ContinuousLinearMap.isClosed_ker D
    have hcpt : IsCompact (closedBall (0 : LinearMap.ker D.toLinearMap) 1) := by
      refine IsSeqCompact.isCompact ?_
      intro u hu
      have hb : ∃ R, ∀ n, ‖(u n : W)‖ ≤ R := ⟨1, fun n => by
        have := hu n
        rw [mem_closedBall_zero_iff] at this
        exact this⟩
      have h0 : Tendsto (fun n => D (u n : W)) atTop (𝓝 0) := by
        have h00 : ∀ n, D (u n : W) = 0 := fun n => (u n).2
        simp only [h00]
        exact tendsto_const_nhds
      obtain ⟨v, hv, x, hx⟩ := key (fun n => (u n : W)) hb h0
      have hxk : x ∈ LinearMap.ker D.toLinearMap :=
        hcl.mem_of_tendsto hx (Eventually.of_forall fun n => (u (v n)).2)
      have hconv : Tendsto (fun n => u (v n)) atTop (𝓝 (⟨x, hxk⟩ : LinearMap.ker D.toLinearMap)) :=
        tendsto_subtype_rng.2 hx
      exact ⟨⟨x, hxk⟩, isClosed_ball.mem_of_tendsto hconv
        (Eventually.of_forall fun n => hu (v n)), v, hv, hconv⟩
    exact FiniteDimensional.of_isCompact_closedBall₀ ℝ one_pos hcpt
  refine ⟨?_, hker⟩
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional
    (LinearMap.ker D.toLinearMap)
  set M : Submodule ℝ W := LinearMap.ker P.toLinearMap with hMdef
  have hMc : IsClosed (M : Set W) := ContinuousLinearMap.isClosed_ker P
  have hbelow : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ M, ‖x‖ ≤ c * ‖D x‖ := by
    by_contra hcon
    push_neg at hcon
    have hy : ∀ n : ℕ, ∃ y ∈ M, ‖y‖ = 1 ∧ ‖D y‖ < 1 / (n + 1) := by
      intro n
      have hn : (0 : ℝ) < n + 1 := by positivity
      obtain ⟨x, hxM, hx⟩ := hcon (n + 1) hn
      have hx0 : 0 < ‖x‖ := lt_of_le_of_lt (mul_nonneg hn.le (norm_nonneg _)) hx
      refine ⟨‖x‖⁻¹ • x, M.smul_mem _ hxM, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']
      · rw [_root_.map_smul, norm_smul, norm_inv, norm_norm, inv_mul_lt_iff₀ hx0, mul_one_div,
          lt_div_iff₀ hn, mul_comm]
        exact hx
    choose y hyM hy1 hyD using hy
    have h0 : Tendsto (fun n => D (y n)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => (hyD n).le) tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨v, hv, z, hz⟩ := key y ⟨1, fun n => (hy1 n).le⟩ h0
    have hzM : z ∈ M := hMc.mem_of_tendsto hz (Eventually.of_forall fun n => hyM (v n))
    have hz1 : ‖z‖ = 1 := by
      refine tendsto_nhds_unique hz.norm ?_
      simp only [hy1]
      exact tendsto_const_nhds
    have hzk : z ∈ LinearMap.ker D.toLinearMap := by
      show D z = 0
      exact tendsto_nhds_unique ((D.continuous.tendsto z).comp hz) (h0.comp hv.tendsto_atTop)
    have hz0 : z = 0 := by
      have h1 := hP ⟨z, hzk⟩
      have h2 : P z = 0 := hzM
      have h3 : (⟨z, hzk⟩ : LinearMap.ker D.toLinearMap) = 0 := h1.symm.trans h2
      exact congrArg Subtype.val h3
    rw [hz0, norm_zero] at hz1
    exact zero_ne_one hz1
  obtain ⟨c, hc, hbd⟩ := hbelow
  have : CompleteSpace M := hMc.completeSpace_coe
  have hanti : AntilipschitzWith ⟨c, hc.le⟩ (D.comp M.subtypeL) :=
    (D.comp M.subtypeL).antilipschitz_of_bound fun x => hbd x.1 x.2
  have hrange : Set.range D = Set.range (D.comp M.subtypeL) := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      have hm : x - (P x : W) ∈ M := by
        show P (x - (P x : W)) = 0
        rw [map_sub, hP (P x), sub_self]
      refine ⟨⟨x - (P x : W), hm⟩, ?_⟩
      show D (x - (P x : W)) = D x
      have h0 : D (P x : W) = 0 := (P x).2
      rw [map_sub, h0, sub_zero]
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, rfl⟩
  rw [hrange]
  exact hanti.isClosed_range (D.comp M.subtypeL).uniformContinuous

/-- Finitely many properties, each stable under subsequences and attainable on a subsequence of
every sequence, hold simultaneously along one subsequence. -/
theorem exists_common_subseq {K : Type*} (P : K → (ℕ → ℕ) → Prop)
    (hP : ∀ κ φ, StrictMono φ → ∃ v : ℕ → ℕ, StrictMono v ∧ P κ (φ ∘ v))
    (hmono : ∀ κ φ v, P κ φ → StrictMono v → P κ (φ ∘ v)) (s : Finset K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ κ ∈ s, P κ φ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨φ, hφ, h⟩ := ih
    obtain ⟨v, hv, ha⟩ := hP a φ hφ
    refine ⟨φ ∘ v, hφ.comp hv, fun κ hκ => ?_⟩
    rcases Finset.mem_insert.1 hκ with rfl | hκ
    · exact ha
    · exact hmono κ φ v (h κ hκ) hv

variable {Surf A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]

/-- The `L²` norm on a core is controlled by the `L²` norms on finitely many balls, each well
inside another core. -/
theorem l2_cover (B : CompactNormalizedBundle Surf A ι) (a : A) :
    ∃ (t : Type) (_ : Fintype t) (b : t → A) (x : t → PlaneCoord) (r : t → ℝ),
      (∀ j, 0 < r j) ∧ (∀ j, closedBall (x j) (2 * r j) ⊆ B.S.core (b j)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ s ∈ sobolevSections B.S B.T 0 2,
        chartSobolevNormVec (B.S.core a) 0 2 (s a) ≤
          C * ∑ j, chartSobolevNormVec (ball (x j) (r j)) 0 2 (s (b j)) := by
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
    obtain ⟨ρ, hρ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((hopen b (B.S.chart b ((B.S.chart a).symm y)) (ε / 3)).mem_nhds hmem)
    exact ⟨b, B.S.chart b ((B.S.chart a).symm y), ε / 3, ρ, by linarith, hρ,
      (closedBall_subset_ball (by linarith)).trans hball, hsub⟩
  choose b x r ρ hr hρ hcoreb hsub using data
  obtain ⟨t, ht⟩ := hcore.1.elim_finite_subcover
    (fun y : closure (B.S.core a) => ball (y : PlaneCoord) (ρ y)) (fun _ => isOpen_ball)
    (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hρ _)⟩)
  refine ⟨t, inferInstance, fun j => b j.1, fun j => x j.1, fun j => r j.1, fun j => hr _,
    fun j => hcoreb _, ?_⟩
  have hcompact : ∀ (z : PlaneCoord) (s : ℝ), IsCompact (closure (ball z s)) := fun z s =>
    (isCompact_closedBall z s).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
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
  obtain ⟨C₀, hC₀, hglue⟩ := localPieces_uniform (ι := ι) (κ := t) 0 2 hp (B.S.core a)
    (B.S.isOpen_core a) _ hOm (fun j => B.S.change a (b j.1)) hΦ hinv
    (fun j => ball (x j.1) (r j.1)) (fun _ => isOpen_ball) (fun j z hz => hz.2)
    (fun j => ball (j.1 : PlaneCoord) (ρ j.1)) hBv
    (fun j z => B.T.trans (b j.1) a ((B.S.chart a).symm z)) hM hcov
  refine ⟨C₀, hC₀, fun s hs => ?_⟩
  have hW : ∀ j : t, ball (x j.1) (r j.1) ⊆ B.S.core (b j.1) := fun j =>
    (ball_subset_closedBall.trans (closedBall_subset_closedBall
      (by have := hr j.1; linarith))).trans (hcoreb j.1)
  exact hglue (fun j => s (b j.1))
    (fun j => isChartSobolevVec_restrict (B.S.core (b j.1)) _ isOpen_ball (hW j) 0 2
      (hs.2 (b j.1))) (s a) (hag s hs)

/-- At order zero the chart norm is at most the `L²` norm. -/
theorem norm_zero_le {U : Set PlaneCoord} (hU : IsOpen U) {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U 0 2 f) :
    chartSobolevNorm U 0 2 f ≤ (eLpNorm f 2 (volume.restrict U)).toReal := by
  have hp : IsSobolevExponent 2 := by
    constructor <;> norm_num
  obtain ⟨G, hG⟩ := hf
  have h0 : chartMultiIndices 0 = {(0, 0)} := by decide
  have hae : f =ᵐ[volume.restrict U] G (0, 0) := (hG (0, 0) (by rw [h0]; simp)).1
  rw [norm_eq_jet hU hG]
  refine ((jetNormBounds U hU 0 2 hp G (fun ab hab => (hG ab hab).2)).2).trans (le_of_eq ?_)
  rw [h0, Finset.sum_singleton, eLpNorm_congr_ae hae]

theorem proved : ∀ (Surf A ι : Type) [Fintype A] [Fintype ι] [DecidableEq ι]
    (B : CompactNormalizedBundle Surf A ι) (k : ℕ), IsStandingOrder k →
    ∀ (W Y : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      (RW : SobolevRealization B.S B.T k 2 W) (RY : SobolevRealization B.S B.F (k - 1) 2 Y)
      (D : W →L[ℝ] Y), ActsAsOperator B k RW RY D →
      IsClosed (Set.range D) ∧ FiniteDimensional ℝ ↥(LinearMap.ker D.toLinearMap) := by
  intro Surf A ι _ _ _ B k hk W Y _ _ _ _ _ _ RW RY D hD
  have hk1 : 1 ≤ k := by
    unfold IsStandingOrder at hk
    omega
  have hp : IsSobolevExponent 2 := by
    constructor <;> norm_num
  obtain ⟨C, hC, hest⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity.proved
      Surf A ι B k hk
  obtain ⟨c₁, c₂, hc₁, hc₂, hW⟩ := RW.norm_equiv
  obtain ⟨d₁, d₂, hd₁, hd₂, hY⟩ := RY.norm_equiv
  have h0mem : ∀ ξ, RW.sec ξ ∈ sobolevSections B.S B.T 0 2 := fun ξ =>
    ⟨(RW.mem ξ).1, fun a i => isChartSobolev_mono_order (Nat.zero_le _) ((RW.mem ξ).2 a i)⟩
  obtain ⟨q, hqdef⟩ : ∃ q : W → ℝ, ∀ ξ, q ξ = sobolevNorm B.S 0 2 (RW.sec ξ) :=
    ⟨_, fun _ => rfl⟩
  have hq0 : ∀ ξ, 0 ≤ q ξ := fun ξ => by
    rw [hqdef]
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  refine peetre D q (C * (1 + d₂) / c₁) (by positivity) (fun ξ => ?_) (fun ξ hb => ?_)
  · have h := (hest (RW.sec ξ) (RY.sec (D ξ)) (h0mem ξ) (RY.mem _) (hD ξ)).2
    rw [← hqdef] at h
    have h2 : c₁ * ‖ξ‖ ≤ C * (q ξ + d₂ * ‖D ξ‖) :=
      (hW ξ).1.trans (h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hY (D ξ)).2) hC.le))
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₁]
    nlinarith [mul_nonneg hC.le (mul_nonneg hd₂.le (hq0 ξ)),
      mul_nonneg hC.le (norm_nonneg (D ξ))]
  · obtain ⟨R, hR⟩ := hb
    choose t ht b x r hr hcore Cc hCc hcov using fun a => l2_cover B a
    letI : ∀ a, Fintype (t a) := ht
    have hsubc : ∀ a (j : t a), ball (x a j) (r a j) ⊆ B.S.core (b a j) := fun a j =>
      (ball_subset_closedBall.trans (closedBall_subset_closedBall
        (by have := hr a j; linarith))).trans (hcore a j)
    have hbump : ∀ a (j : t a), ∃ ψ : PlaneCoord → ℝ, IsChartTestFunction (B.S.core (b a j)) ψ ∧
        ∀ y ∈ ball (x a j) (r a j), ψ y = 1 := by
      intro a j
      have h1 := hr a j
      let f : ContDiffBump (x a j) := ⟨r a j, 3 / 2 * r a j, h1, by linarith⟩
      refine ⟨f, ⟨fun m => f.contDiff, f.hasCompactSupport, ?_⟩,
        fun y hy => f.one_of_mem_closedBall (ball_subset_closedBall hy)⟩
      rw [f.tsupport_eq]
      exact (closedBall_subset_closedBall (show 3 / 2 * r a j ≤ 2 * r a j by linarith)).trans
        (hcore a j)
    choose ψ hψ hψ1 using hbump
    obtain ⟨w, hw⟩ : ∃ w : (a : A) → t a → ι → ℕ → PlaneCoord → ℝ,
        ∀ a j i n y, w a j i n y = RW.sec (ξ n) (b a j) y i :=
      ⟨fun a j i n y => RW.sec (ξ n) (b a j) y i, fun _ _ _ _ _ => rfl⟩
    have hwfun : ∀ a j i n, w a j i n = fun y => RW.sec (ξ n) (b a j) y i := fun a j i n =>
      funext fun y => hw a j i n y
    have hwk : ∀ a j i n, IsChartSobolev (B.S.core (b a j)) k 2 (w a j i n) := fun a j i n => by
      rw [hwfun]
      exact (RW.mem (ξ n)).2 (b a j) i
    have hwN : ∀ a j i n, chartSobolevNorm (B.S.core (b a j)) k 2 (w a j i n) ≤ c₂ * R := by
      intro a j i n
      have h1 : chartSobolevNorm (B.S.core (b a j)) k 2 (w a j i n) ≤
          chartSobolevNormVec (B.S.core (b a j)) k 2 (RW.sec (ξ n) (b a j)) := by
        rw [hwfun]
        unfold chartSobolevNormVec
        exact Finset.single_le_sum (f := fun i =>
          chartSobolevNorm (B.S.core (b a j)) k 2 fun y => RW.sec (ξ n) (b a j) y i)
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
      have h2 : chartSobolevNormVec (B.S.core (b a j)) k 2 (RW.sec (ξ n) (b a j)) ≤
          sobolevNorm B.S k 2 (RW.sec (ξ n)) :=
        Finset.single_le_sum (f := fun c => chartSobolevNormVec (B.S.core c) k 2 (RW.sec (ξ n) c))
          (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
          (Finset.mem_univ (b a j))
      exact h1.trans (h2.trans ((hW (ξ n)).2.trans (mul_le_mul_of_nonneg_left (hR n) hc₂.le)))
    obtain ⟨P, hPdef⟩ : ∃ P : (Σ a : A, t a × ι) → (ℕ → ℕ) → Prop, ∀ κ φ, P κ φ =
        ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
          eLpNorm (fun y => ψ κ.1 κ.2.1 y *
              (w κ.1 κ.2.1 κ.2.2 (φ m) y - w κ.1 κ.2.1 κ.2.2 (φ n) y)) 2
            (volume.restrict (B.S.core (b κ.1 κ.2.1))) < ENNReal.ofReal δ :=
      ⟨_, fun _ _ => rfl⟩
    have hPex : ∀ κ φ, StrictMono φ → ∃ v : ℕ → ℕ, StrictMono v ∧ P κ (φ ∘ v) := by
      rintro ⟨a, j, i⟩ φ _
      obtain ⟨Cψ, hCψ⟩ := chartSobolevNorm_cutoff_le_core (B.S.core (b a j)) (B.S.isOpen_core _)
        (ψ a j) (hψ a j).1 (hψ a j).2.1 (hψ a j).2.2 (k := k) (k' := 1) hk1 hp
      obtain ⟨v, hv, h⟩ := lp_compact_cutoff (B.S.isOpen_core (b a j)) (ψ a j) (hψ a j) hp
        (fun n => w a j i (φ n))
        (fun n => isChartSobolev_mono_order hk1 (hwk a j i (φ n)))
        ⟨max Cψ 0 * (c₂ * R), fun n => by
          refine (hCψ _ (hwk a j i (φ n))).2.trans ?_
          refine (mul_le_mul_of_nonneg_right (le_max_left Cψ 0) ?_).trans
            (mul_le_mul_of_nonneg_left (hwN a j i (φ n)) (le_max_right _ _))
          exact ENNReal.toReal_nonneg⟩
      refine ⟨v, hv, ?_⟩
      rw [hPdef]
      exact h
    have hPmono : ∀ κ φ v, P κ φ → StrictMono v → P κ (φ ∘ v) := by
      intro κ φ v h hv
      rw [hPdef] at h ⊢
      intro δ hδ
      obtain ⟨N, hN⟩ := h δ hδ
      exact ⟨N, fun m n hm hn => hN (v m) (v n) (hm.trans (hv.id_le m)) (hn.trans (hv.id_le n))⟩
    obtain ⟨φ, hφ, hφP⟩ := exists_common_subseq P hPex hPmono Finset.univ
    refine ⟨φ, hφ, fun δ hδ => ?_⟩
    obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ a, Cc a * ∑ _j : t a, ∑ _i : ι, (1 : ℝ) := ⟨_, rfl⟩
    have hS0 : 0 ≤ S := by
      rw [hS]
      exact Finset.sum_nonneg fun a _ => mul_nonneg (hCc a).le
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => zero_le_one)
    obtain ⟨δ', hδ'def⟩ : ∃ δ' : ℝ, δ' = δ / (S + 1) := ⟨_, rfl⟩
    have hδ' : 0 < δ' := by
      rw [hδ'def]
      positivity
    have hN : ∀ κ : Σ a : A, t a × ι, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
        eLpNorm (fun y => ψ κ.1 κ.2.1 y *
            (w κ.1 κ.2.1 κ.2.2 (φ m) y - w κ.1 κ.2.1 κ.2.2 (φ n) y)) 2
          (volume.restrict (B.S.core (b κ.1 κ.2.1))) < ENNReal.ofReal δ' := by
      intro κ
      have h := hφP κ (Finset.mem_univ κ)
      rw [hPdef] at h
      exact h δ' hδ'
    choose N hN using hN
    refine ⟨Finset.univ.sup N, fun m n hm hn => ?_⟩
    obtain ⟨η, hη⟩ : ∃ η : W, η = ξ (φ m) - ξ (φ n) := ⟨_, rfl⟩
    rw [← hη, hqdef]
    have hcomp : ∀ a (j : t a) (i : ι),
        chartSobolevNorm (ball (x a j) (r a j)) 0 2 (fun y => RW.sec η (b a j) y i) ≤ δ' := by
      intro a j i
      have hfun : (fun y => RW.sec η (b a j) y i) =
          fun y => w a j i (φ m) y - w a j i (φ n) y := by
        funext y
        rw [hη, map_sub, hw, hw]
        rfl
      have hmem : IsChartSobolev (ball (x a j) (r a j)) 0 2 (fun y => RW.sec η (b a j) y i) :=
        isChartSobolevVec_restrict (B.S.core (b a j)) _ isOpen_ball (hsubc a j) 0 2
          ((h0mem η).2 (b a j)) i
      refine (norm_zero_le isOpen_ball hmem).trans (ENNReal.toReal_le_of_le_ofReal hδ'.le ?_)
      have hae : (fun y => RW.sec η (b a j) y i) =ᵐ[volume.restrict (ball (x a j) (r a j))]
          fun y => ψ a j y * (w a j i (φ m) y - w a j i (φ n) y) := by
        refine (ae_restrict_mem measurableSet_ball).mono fun y hy => ?_
        simp only
        rw [hψ1 a j y hy, one_mul]
        exact congrFun hfun y
      rw [eLpNorm_congr_ae hae]
      refine (eLpNorm_mono_measure _ (Measure.restrict_mono (hsubc a j) le_rfl)).trans ?_
      exact (hN ⟨a, j, i⟩ m n ((Finset.le_sup (f := N) (Finset.mem_univ _)).trans hm)
        ((Finset.le_sup (f := N) (Finset.mem_univ _)).trans hn)).le
    have hcore1 : ∀ a, chartSobolevNormVec (B.S.core a) 0 2 (RW.sec η a) ≤
        Cc a * (∑ _j : t a, ∑ _i : ι, (1 : ℝ)) * δ' := by
      intro a
      have h2 : ∑ j : t a, chartSobolevNormVec (ball (x a j) (r a j)) 0 2 (RW.sec η (b a j)) ≤
          ∑ _j : t a, ∑ _i : ι, δ' :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => hcomp a j i
      refine (hcov a _ (h0mem η)).trans ((mul_le_mul_of_nonneg_left h2 (hCc a).le).trans_eq ?_)
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      ring
    have hbound : sobolevNorm B.S 0 2 (RW.sec η) ≤ S * δ' := by
      rw [hS, Finset.sum_mul]
      exact Finset.sum_le_sum fun a _ => hcore1 a
    refine hbound.trans_lt ?_
    rw [hδ'def, ← mul_div_assoc, div_lt_iff₀ (by linarith)]
    nlinarith

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.SemiFredholm

end
