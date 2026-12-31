import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.KernelComparison.Divisor
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.Extension.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity.Proof

noncomputable section
open scoped Topology Matrix
open MeasureTheory Filter Set ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.KernelComparison

variable {X A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
  {B : CompactNormalizedBundle X A ι} {k : ℕ}
  {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {RW : SobolevRealization B.S B.T k 2 W} {RY : SobolevRealization B.S B.F (k-1) 2 Y}
  {D : W →L[ℝ] Y}

/-- Classical solutions on the full chart targets. -/
def Solution (B : CompactNormalizedBundle X A ι) (r : SectionFamily A ι) : Prop :=
  (∀ a, ContDiffOn ℝ 1 (r a) (B.S.chart a).target) ∧
  IsCompatibleFamily B.S B.T r ∧
  ∀ a, ∀ y ∈ (B.S.chart a).target, (B.localOperator a).applySmooth (r a) y = 0

def Represents (B : CompactNormalizedBundle X A ι)
    (R : SobolevRealization B.S B.T k 2 W) (w : W) (r : SectionFamily A ι) : Prop :=
  ∀ a, R.sec w a =ᵐ[volume.restrict (B.S.core a)] r a

theorem solution_trans {r : SectionFamily A ι} (hr : Solution B r)
    {a b : A} {x : X} (ha : x ∈ (B.S.chart a).source) (hb : x ∈ (B.S.chart b).source) :
    r b (B.S.chart b x) = B.T.trans a b x *ᵥ r a (B.S.chart a x) := by
  have hy : B.S.chart a x ∈ B.S.overlap a b := ⟨(B.S.chart a).map_source ha, by
    change (B.S.chart a).symm (B.S.chart a x) ∈ (B.S.chart b).source
    rw [(B.S.chart a).left_inv ha]; exact hb⟩
  have h := eqOn_of_compatible B B.T r hr.2.1 a b (B.smoothT 0 a b).continuousOn
    (hr.1 a).continuousOn (hr.1 b).continuousOn hy
  simpa only [ChartSystem.change, (B.S.chart a).left_inv ha] using h

theorem continuous_image {r : PlaneCoord → ι → ℝ} (a : A)
    (hr : ContDiffOn ℝ 1 r (B.S.chart a).target) :
    ContinuousOn ((B.localOperator a).applySmooth r) (B.S.chart a).target := by
  refine continuousOn_pi.mpr fun i => ?_
  have he : (fun x => (B.localOperator a).applySmooth r x i) = fun x =>
      (∑ d : Fin 2, ∑ j, (B.localOperator a).A x d i j * fderiv ℝ r x (planeDir d) j) +
        ∑ j, (B.localOperator a).B x i j * r x j := funext fun x => extApply B a r x i
  rw [he]
  exact (continuousOn_finset_sum _ fun d _ => continuousOn_finset_sum _ fun j _ =>
    (extSmooth_A B a d i j 0).continuousOn.mul
      (continuousOn_pi.mp ((hr.continuousOn_fderiv_of_isOpen (B.S.isOpen_target a)
        le_rfl).clm_apply continuousOn_const) j)).add
    (continuousOn_finset_sum _ fun j _ =>
      (extSmooth_B B a i j 0).continuousOn.mul (continuousOn_pi.mp hr.continuousOn j))

theorem kernel_solution (hk : IsStandingOrder k) (hD : ActsAsOperator B k RW RY D)
    (w : LinearMap.ker D.toLinearMap) :
    ∃ r, Solution B r ∧ Represents B RW w.val r := by
  obtain ⟨r, hr, hae⟩ := extRepresentative B k hk (RW.sec w.val) (RW.mem w.val)
  have hrep : Represents B RW w.val r :=
    fun a => ae_restrict_of_ae_restrict_of_subset (extCore_sub B a) (hae a)
  have hc : IsCompatibleFamily B.S B.T r := by
    intro a b
    have he := extAe_change B a b (V := B.S.overlap a b) subset_rfl
      (B.S.isOpen_target b).measurableSet (B.hasOpenOverlaps a b).measurableSet
      (fun y hy => (B.S.chart b).map_source hy.2) (hae b)
    have hsub : B.S.overlap a b ⊆ (B.S.chart a).target := fun _ hy => hy.1
    filter_upwards [(RW.mem w.val).1 a b, he, ae_restrict_of_ae_restrict_of_subset hsub (hae a)]
      with y h1 h2 h3
    exact h2.symm.trans (h1.trans (congrArg _ h3))
  have hz (a : A) : EqOn ((B.localOperator a).applySmooth (r a)) 0 (B.S.core a) := by
    have h0 := hD w.val a
    rw [show D w.val = 0 from w.property, map_zero] at h0
    apply Measure.eqOn_open_of_ae_eq (μ := volume) _ (B.S.isOpen_core a)
      ((continuous_image (B := B) a (hr a)).mono (extCore_sub B a)) continuousOn_const
    exact extWeak_unique B a (extWeak B a (hr a) (hrep a) EventuallyEq.rfl) h0
  refine ⟨r, ⟨hr, hc, ?_⟩, hrep⟩
  intro b y hy
  let x := (B.S.chart b).symm y
  obtain ⟨a,ha,ha'⟩ := B.S.core_cover x
  have ho : B.S.chart a x ∈ B.S.overlap a b := ⟨(B.S.chart a).map_source ha, by
    change (B.S.chart a).symm (B.S.chart a x) ∈ (B.S.chart b).source
    rw [(B.S.chart a).left_inv ha]; exact (B.S.chart b).map_target hy⟩
  have he := localOperator_transform_of_compatible B r hc hr a b ho
  rw [hz a ha', Pi.zero_apply, Matrix.mulVec_zero, ChartSystem.change,
      (B.S.chart a).left_inv ha, show B.S.chart b x = y from (B.S.chart b).right_inv hy] at he
  exact he

theorem solution_kernel (hk : IsStandingOrder k) (hD : ActsAsOperator B k RW RY D)
    {r : SectionFamily A ι} (hr : Solution B r) :
    ∃ w : LinearMap.ker D.toLinearMap, Represents B RW w.val r := by
  have hmem : r ∈ sobolevSections B.S B.T 0 2 := by
    refine ⟨hr.2.1, fun a i => ⟨fun _ x => r a x i, ?_⟩⟩
    intro ab hab
    have hab0 : ab = (0,0) := by
      simp [chartMultiIndices] at hab
      exact hab.1
    subst ab
    refine ⟨EventuallyEq.rfl, ?_⟩
    have hrc := B.S.relCompact_core a
    have hc := (contDiffOn_pi.mp (hr.1 a) i).continuousOn.mono hrc.2
    apply (memℒp_two_iff_integrable_sq ((hc.mono subset_closure).aestronglyMeasurable
      (B.S.isOpen_core a).measurableSet)).mpr
    exact ((hc.pow 2).integrableOn_compact hrc.1).mono_set subset_closure
  have weak (a : A) : (B.localOperator a).WeakEquation (B.S.core a) (r a) 0 := by
    apply extWeak B a (hr.1 a) EventuallyEq.rfl
    filter_upwards [ae_restrict_mem (B.S.isOpen_core a).measurableSet] with x hx
    exact (hr.2.2 a x (extCore_sub B a hx)).symm
  obtain ⟨_,_,hreg⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity.proved
      X A ι B k hk
  have hzero := RY.mem 0
  rw [map_zero] at hzero
  obtain ⟨w,hw⟩ := RW.surj r (hreg r 0 hmem hzero weak).1
  refine ⟨⟨w, show D w = 0 from RY.inj _ (fun a => ?_)⟩, hw⟩
  apply extWeak_unique B a (hD w a)
  apply extWeak B a (hr.1 a) (hw a)
  filter_upwards [ae_restrict_mem (B.S.isOpen_core a).measurableSet] with x hx
  exact (hr.2.2 a x (extCore_sub B a hx)).symm

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.KernelComparison
