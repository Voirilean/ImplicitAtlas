import ImplicitAtlas.Specs.Full.EL.NormalizedElliptic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Ordinary.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Glue.Abstract
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Weighted.Estimates
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity.Proof
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.Basic

/-!
# Compactness of smooth zero-order multipliers on a compact normalized bundle

Given a `CompactNormalizedBundle` and a smooth `(T, F)`-compatible matrix family `Z`, constructs
the bounded linear multiplication operator `M_Z : Wsp →L[ℝ] Ysp` and proves `IsCompactOperator M_Z`
via Rellich compactness (`exists_cauchy_subseq`) and `chartVec_mul_le`.
-/

noncomputable section

open scoped ENNReal Topology ContDiff
open MeasureTheory Set Filter Matrix Metric
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus (chartCalculus)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Ordinary (compact_of_seq)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Glue
  (LocalSource exists_cauchy_subseq)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Bound (chart_mul)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Weighted
  (chart_sum_le chartVec_mul_le)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel (cnorm_le_sum le_cnorm)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity (chart_inverse)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op (SmoothOnAll)

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare

set_option maxHeartbeats 1200000

section ZeroOrder

variable {Surf A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
variable (B : CompactNormalizedBundle Surf A ι)

/-- A smooth zero-order bundle homomorphism `V → Ω^{0,1} ⊗ V` in local frames. -/
structure ZeroOneMatrix where
  Z : A → PlaneCoord → Matrix ι ι ℝ
  smooth : ∀ (m : ℕ) (a : A),
    ContDiffOn ℝ m (fun y => fun i j => Z a y i j) (B.S.chart a).target
  compat : ∀ a b, ∀ y ∈ B.S.overlap a b,
    Z b (B.S.change a b y) * B.T.trans a b ((B.S.chart a).symm y) =
      B.F.trans a b ((B.S.chart a).symm y) * Z a y

lemma isChartSobolev_of_le {U : Set PlaneCoord} {m n : ℕ} {p : ℝ≥0∞}
    {f : PlaneCoord → ℝ} (hmn : m ≤ n) (hf : IsChartSobolev U n p f) :
    IsChartSobolev U m p f := by
  obtain ⟨J, hJ⟩ := hf
  refine ⟨J, fun ab hab => hJ ab ?_⟩
  simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
  omega

omit [Fintype ι] [DecidableEq ι] in
lemma isChartSobolevVec_of_le {U : Set PlaneCoord} {m n : ℕ} {p : ℝ≥0∞}
    {f : PlaneCoord → ι → ℝ} (hmn : m ≤ n) (hf : IsChartSobolevVec U n p f) :
    IsChartSobolevVec U m p f :=
  fun i => isChartSobolev_of_le hmn (hf i)

lemma chartNorm_le_of_le {U : Set PlaneCoord} (hU : IsOpen U) {m n : ℕ}
    (hmn : m ≤ n) {f : PlaneCoord → ℝ} (hf : IsChartSobolev U n 2 f) :
    chartSobolevNorm U m 2 f ≤ ((chartMultiIndices m).card : ℝ) * chartSobolevNorm U n 2 f := by
  obtain ⟨G, hG⟩ := hf
  have hmem : ∀ ab ∈ chartMultiIndices m, ab ∈ chartMultiIndices n := by
    intro ab hab
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
    omega
  refine (cnorm_le_sum hU (fun ab hab => hG ab (hmem ab hab))).trans ?_
  calc ∑ ab ∈ chartMultiIndices m, (eLpNorm (G ab) 2 (volume.restrict U)).toReal
      ≤ ∑ _ab ∈ chartMultiIndices m, chartSobolevNorm U n 2 f :=
        Finset.sum_le_sum fun ab hab => (le_cnorm hU ⟨G, hG⟩ (fun cd hcd => (hG cd hcd).1) (hmem ab hab)).2
    _ = ((chartMultiIndices m).card : ℝ) * chartSobolevNorm U n 2 f := by
        rw [Finset.sum_const, nsmul_eq_mul]

lemma smooth_deriv_bounds (Z : ZeroOneMatrix B) (a : A) (n : ℕ) (i j : ι) :
    SmoothOnAll (B.S.core a) (fun x => Z.Z a x i j) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ m ≤ n, ∀ x ∈ B.S.core a,
        ‖iteratedFDeriv ℝ m (fun y => Z.Z a y i j) x‖ ≤ C := by
  have hsub : closure (B.S.core a) ⊆ (B.S.chart a).target := (B.S.relCompact_core a).2
  have hZ : ∀ m : ℕ, ContDiffOn ℝ m (fun y => Z.Z a y i j) (B.S.chart a).target := fun m =>
    contDiffOn_pi.mp (contDiffOn_pi.mp (Z.smooth m a) i) j
  refine ⟨fun m => (hZ m).mono (subset_closure.trans hsub), ?_⟩
  have hbdd_m : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ B.S.core a,
      ‖iteratedFDeriv ℝ m (fun y => Z.Z a y i j) x‖ ≤ C := by
    intro m
    have hcont : ContinuousOn (iteratedFDeriv ℝ m (fun y => Z.Z a y i j)) (B.S.chart a).target :=
      fun x hx => (((hZ m).contDiffAt ((B.S.isOpen_target a).mem_nhds hx)).iteratedFDeriv_right
        (m := 0) (i := m) (by simp)).continuousAt.continuousWithinAt
    obtain ⟨C, hC⟩ := ((B.S.relCompact_core a).1.image_of_continuousOn
      (hcont.norm.mono hsub)).isBounded.subset_closedBall 0
    refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
    have hmem := hC ⟨x, subset_closure hx, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (norm_nonneg _)] at hmem
    exact hmem.trans (le_max_left _ _)
  choose Cm hCm0 hCm using hbdd_m
  refine ⟨∑ m ∈ Finset.range (n + 1), Cm m, Finset.sum_nonneg fun m _ => hCm0 m,
    fun m hm x hx => (hCm m x hx).trans (Finset.single_le_sum (fun m' _ => hCm0 m')
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))⟩

lemma mul_mem_sobolevSections (Z : ZeroOneMatrix B) {k : ℕ} (hk : 2 ≤ k)
    {s : SectionFamily A ι} (hs : s ∈ sobolevSections B.S B.T k 2) :
    (fun a y => (Z.Z a y).mulVec (s a y)) ∈ sobolevSections B.S B.F (k - 1) 2 := by
  have hkm1 : 1 ≤ k - 1 := by omega
  refine ⟨fun a b => ?_, fun a i => ?_⟩
  · filter_upwards [hs.1 a b, ae_restrict_mem (B.hasOpenOverlaps a b).measurableSet] with y hy hyo
    change (Z.Z b (B.S.change a b y)).mulVec (s b (B.S.change a b y)) =
      (B.F.trans a b ((B.S.chart a).symm y)).mulVec ((Z.Z a y).mulVec (s a y))
    have hy' : s b (B.S.change a b y) = (B.T.trans a b ((B.S.chart a).symm y)).mulVec (s a y) := hy
    rw [hy', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Z.compat a b y hyo]
  · have hsub : IsChartSobolevVec (B.S.core a) (k - 1) 2 (s a) :=
      isChartSobolevVec_of_le (Nat.sub_le k 1) (hs.2 a)
    have heq : (fun x => ((Z.Z a x).mulVec (s a x)) i) = fun x => ∑ j, Z.Z a x i j * s a x j := rfl
    rw [heq]
    refine (chart_sum_le (B.S.isOpen_core a) Finset.univ (fun j x => Z.Z a x i j * s a x j)
      fun j _ => ?_).1
    obtain ⟨hsm, C, hC0, hCb⟩ := smooth_deriv_bounds B Z a (k - 1) i j
    exact chart_mul (B.S.isOpen_core a) hkm1 hsm hC0 hCb (hsub j)

theorem localSource_core_gen {k : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (RW : SobolevRealization B.S B.T k 2 W) (ξ : ℕ → W) (hξ : ∀ n, ‖ξ n‖ ≤ 1)
    (a : A) (z : PlaneCoord) (hz : z ∈ closure (B.S.core a)) :
    LocalSource k (B.S.core a) (fun n => RW.sec (ξ n) a) z := by
  have hz_t : z ∈ (B.S.chart a).target := (B.S.relCompact_core a).2 hz
  set x : Surf := (B.S.chart a).symm z
  obtain ⟨b, hxb_s, hxb_c⟩ := B.S.core_cover x
  obtain ⟨_, c₂, _, hc₂pos, hnorm⟩ := RW.norm_equiv
  let Ω : Set PlaneCoord := B.S.overlap a b ∩ (B.S.change a b) ⁻¹' (B.S.core b)
  have hΩ_ov : Ω ⊆ B.S.overlap a b := inter_subset_left
  have hch_cont : ContinuousOn (B.S.change a b) (B.S.overlap a b) :=
    (B.smoothAtlas 0 a b).continuousOn
  have hΩ_open : IsOpen Ω := hch_cont.isOpen_inter_preimage (B.hasOpenOverlaps a b) (B.S.isOpen_core b)
  refine ⟨B.S.core b, fun n => RW.sec (ξ n) b, c₂, Ω, B.S.change a b,
    fun y => B.T.trans b a ((B.S.chart a).symm y),
    B.S.isOpen_core b, fun n => (RW.mem (ξ n)).2 b, fun n => ?_,
    hΩ_open, ⟨⟨hz_t, hxb_s⟩, hxb_c⟩, fun r => (B.smoothAtlas r a b).mono hΩ_ov,
    chart_inverse B.S B.hasOpenOverlaps B.smoothAtlas a b hΩ_open hΩ_ov,
    fun y hy => hy.2, fun r => ?_, fun n => ?_⟩
  · have hle : chartSobolevNormVec (B.S.core b) k 2 (RW.sec (ξ n) b) ≤
        sobolevNorm B.S k 2 (RW.sec (ξ n)) :=
      Finset.single_le_sum (f := fun c => chartSobolevNormVec (B.S.core c) k 2 (RW.sec (ξ n) c))
        (fun c _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ b)
    have h1 := (hnorm (ξ n)).2
    have h2 : c₂ * ‖ξ n‖ ≤ c₂ := by nlinarith [hξ n]
    linarith
  · have hTba : ContDiffOn ℝ r (fun w i j => B.T.trans b a ((B.S.chart b).symm w) i j) (B.S.overlap b a) :=
      B.smoothT r b a
    have hby : ∀ {y}, y ∈ Ω → (B.S.chart a).symm y ∈ (B.S.chart b).source := fun hy => hy.1.2
    have hmap : MapsTo (B.S.change a b) Ω (B.S.overlap b a) := fun y hy =>
      ⟨(B.S.chart b).map_source (hby hy), by
        show (B.S.chart b).symm ((B.S.chart b) ((B.S.chart a).symm y)) ∈ (B.S.chart a).source
        rw [(B.S.chart b).left_inv (hby hy)]; exact (B.S.chart a).map_target hy.1.1⟩
    refine (hTba.comp ((B.smoothAtlas r a b).mono hΩ_ov) hmap).congr fun y hy => ?_
    ext i j
    simp only [Function.comp_apply, ChartSystem.change, (B.S.chart b).left_inv (hby hy)]
  · have hsub : Ω ∩ B.S.core a ⊆ B.S.overlap a b := inter_subset_left.trans hΩ_ov
    have hcompat := ae_restrict_of_ae_restrict_of_subset hsub ((RW.mem (ξ n)).1 a b)
    filter_upwards [hcompat, ae_restrict_mem (hΩ_open.inter (B.S.isOpen_core a)).measurableSet] with y hy hyΩ
    have hxa : (B.S.chart a).symm y ∈ (B.S.chart a).source := (B.S.chart a).map_target hyΩ.1.1.1
    have hxb : (B.S.chart a).symm y ∈ (B.S.chart b).source := hyΩ.1.1.2
    have hinv : B.T.trans b a ((B.S.chart a).symm y) * B.T.trans a b ((B.S.chart a).symm y) = 1 := by
      rw [B.T.trans_comp a b a _ hxa hxb hxa, B.T.trans_self a _ hxa]
    have := congrArg (B.T.trans b a ((B.S.chart a).symm y)).mulVec hy
    simpa [Matrix.mulVec_mulVec, hinv] using this.symm

end ZeroOrder

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare
end
