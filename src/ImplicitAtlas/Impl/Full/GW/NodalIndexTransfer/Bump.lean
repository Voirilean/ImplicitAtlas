import ImplicitAtlas.Impl.Full.GW.NodalIndexTransfer.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.Banach.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Evaluations.Basic

/-! Smooth sections with prescribed value in a given frame, extended by zero
outside a compact subset of the chart. See Pardon B.4, B.5.2. -/

noncomputable section
namespace ImplicitAtlas.Full.GW.NodalIndex

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open Elliptic.Normalization
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Evaluations
open MeasureTheory Set Filter
open scoped Topology

variable {Surf A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
  (B : CompactNormalizedBundle Surf A ι)

open Classical in
def bumpValue (a : A) (f : PlaneCoord → ℝ) (v : ι → ℝ) (b : A) (z : Surf) : ι → ℝ :=
  if z ∈ (B.S.chart a).source then
    (B.T.trans a b z).mulVec (f (B.S.chart a z) • v)
  else 0

variable (a : A) (f : PlaneCoord → ℝ) (v : ι → ℝ)

theorem bumpValue_change (b c : A) (z : Surf)
    (hb : z ∈ (B.S.chart b).source) (hc : z ∈ (B.S.chart c).source) :
    bumpValue B a f v c z = (B.T.trans b c z).mulVec (bumpValue B a f v b z) := by
  by_cases h : z ∈ (B.S.chart a).source
  · simp only [bumpValue, if_pos h, Matrix.mulVec_mulVec, B.T.trans_comp a b c z h hb hc]
  · simp only [bumpValue, if_neg h, Matrix.mulVec_zero]

def bumpSection : SectionFamily A ι :=
  fun b y => bumpValue B a f v b ((B.S.chart b).symm y)

theorem bumpSection_compatible : IsCompatibleFamily B.S B.T (bumpSection B a f v) := by
  intro b c
  apply ae_restrict_of_forall_mem (B.hasOpenOverlaps b c).measurableSet
  intro y hy
  have hb : y ∈ (B.S.chart b).target := hy.1
  have hc : (B.S.chart b).symm y ∈ (B.S.chart c).source := hy.2
  unfold bumpSection
  rw [(B.S.chart c).left_inv hc]
  exact bumpValue_change B a f v b c _ ((B.S.chart b).map_target hb) hc

theorem bumpSection_smooth_overlap (hf : ∀ m : ℕ, ContDiff ℝ m f) (b : A) (i : ι) (m : ℕ) :
    ContDiffOn ℝ m (fun y => bumpSection B a f v b y i) (B.S.overlap b a) := by
  have hm : MapsTo (B.S.change b a) (B.S.overlap b a) (B.S.overlap a b) :=
    fun _ hy => (change_back B b a hy).2
  have hT : ∀ j : ι, ContDiffOn ℝ m
      (fun y => B.T.trans a b ((B.S.chart b).symm y) i j) (B.S.overlap b a) := by
    intro j
    have h := contDiffOn_pi.mp (contDiffOn_pi.mp (B.smoothT m a b) i) j
    refine (h.comp (B.smoothAtlas m b a) hm).congr ?_
    intro y hy
    change _ = B.T.trans a b ((B.S.chart a).symm (B.S.chart a ((B.S.chart b).symm y))) i j
    have ha : (B.S.chart b).symm y ∈ (B.S.chart a).source := hy.2
    rw [(B.S.chart a).left_inv ha]
  have hsum : ContDiffOn ℝ m (fun y => ∑ j, B.T.trans a b ((B.S.chart b).symm y) i j *
      (f (B.S.change b a y) * v j)) (B.S.overlap b a) :=
    ContDiffOn.sum fun j _ =>
      (hT j).mul (((hf m).comp_contDiffOn (B.smoothAtlas m b a)).mul contDiffOn_const)
  refine hsum.congr fun y hy => ?_
  have ha : (B.S.chart b).symm y ∈ (B.S.chart a).source := hy.2
  simp only [bumpSection, bumpValue, if_pos ha]
  rfl

theorem bumpSection_smooth (hf : IsChartTestFunction (B.S.chart a).target f)
    (b : A) (i : ι) (m : ℕ) :
    ContDiffOn ℝ m (fun y => bumpSection B a f v b y i) (B.S.chart b).target := by
  letI := gluedTopology B.S
  haveI := t2Space_glued B.S B.hasOpenOverlaps B.smoothAtlas B.separatedAtlas
  intro y hy
  by_cases ha : (B.S.chart b).symm y ∈ (B.S.chart a).source
  · exact ((bumpSection_smooth_overlap B a f v hf.1 b i m).contDiffAt
      ((B.hasOpenOverlaps b a).mem_nhds ⟨hy, ha⟩)).contDiffWithinAt
  let K := (B.S.chart a).symm '' tsupport f
  have hK : IsClosed K :=
    (hf.2.1.image_of_continuousOn ((continuousOn_chart_symm B.S a).mono hf.2.2)).isClosed
  have hyK : (B.S.chart b).symm y ∈ Kᶜ := by
    rintro ⟨t, ht, he⟩
    exact ha (he ▸ (B.S.chart a).map_target (hf.2.2 ht))
  have hopen := (continuousOn_chart_symm B.S b).isOpen_inter_preimage
    (B.S.isOpen_target b) hK.isOpen_compl
  apply ContDiffAt.contDiffWithinAt
  refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds ⟨hy, hyK⟩] with w hw
  by_cases h : (B.S.chart b).symm w ∈ (B.S.chart a).source
  · have h0 : f (B.S.chart a ((B.S.chart b).symm w)) = 0 := by
      by_contra hn
      exact hw.2 ⟨_, subset_closure (show B.S.chart a ((B.S.chart b).symm w) ∈
        Function.support f from hn), (B.S.chart a).left_inv h⟩
    simp only [bumpSection, bumpValue, if_pos h, h0, zero_smul, Matrix.mulVec_zero, Pi.zero_apply]
  · simp only [bumpSection, bumpValue, if_neg h, Pi.zero_apply]

theorem bumpSection_mem (hf : IsChartTestFunction (B.S.chart a).target f) (k : ℕ) :
    bumpSection B a f v ∈ sobolevSections B.S B.T k 2 := by
  refine ⟨bumpSection_compatible B a f v, fun b i => ?_⟩
  exact isChartSobolev_of_smoothOn (B.S.isOpen_core b) (B.S.isOpen_target b)
    (B.S.relCompact_core b).1 subset_closure (B.S.relCompact_core b).2
    (bumpSection_smooth B a f v hf b i) k

end ImplicitAtlas.Full.GW.NodalIndex
end
