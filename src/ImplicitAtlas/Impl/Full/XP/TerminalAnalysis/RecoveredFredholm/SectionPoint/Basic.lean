import ImplicitAtlas.Specs.Full.EL.SectionPointValues
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.InteriorEstimate
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionBanach.Basic

/-!
# Point values of Sobolev sections on the compact normalization

Pardon, arXiv:1309.2370v6, (B.1.6), B.4 pp. 142–143 and C.1.6.

* **Frame compatibility.** A point value taken in the frame of one chart transforms by the
  cocycle into a point value in the frame of any other chart containing the point. Only the
  almost-everywhere compatibility of the local expressions and the fact that smooth chart
  changes preserve null sets are used.
* **Bounded evaluation.** At a point of a core chart, the embedding `W^{k,p} ↪ C^0` (`k p > 2`)
  gives a continuous representative, and the interior estimate bounds its value by the Sobolev
  norm. Transporting by the frame change gives the evaluation in any chart, which descends to a
  continuous linear map on the a.e. classes for every Banach structure realizing the section norm.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionPoint

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus (chartCalculus)
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.InteriorEstimate (interiorChartEstimate)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart
  (localChartAnalysis)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionBanach
  (sectionBanachAnalysis)
open MeasureTheory Filter
open scoped ENNReal Topology

section Sections

variable {Surf A ι : Type} [TopologicalSpace Surf] [Fintype ι] [DecidableEq ι]
  (S : ChartSystem Surf A) (T : BundleCocycle S ι) (hS : SmoothNormalizedAtlas S T)
  (k : ℕ) (p : ℝ≥0∞) (hp : IsSobolevExponent p) (hk : ChartSobolevPointwiseCondition k 0 p)

/-! ### Frame compatibility -/

include hS in
/-- **Frame compatibility of point values** (Pardon B.4). -/
theorem pointValue_change {s : SectionFamily A ι} (hs : IsCompatibleFamily S T s) (a b : A)
    (z : Surf) (v : ι → ℝ) (hv : IsPointValue S s a z v) (hzb : z ∈ (S.chart b).source) :
    IsPointValue S s b z ((T.trans a b z).mulVec v) := by
  obtain ⟨hza, F, V, hV, hxV, hVa, hFc, hae, hFx⟩ := hv
  set φ : PlaneCoord → PlaneCoord := fun w => S.chart a ((S.chart b).symm w) with hφ
  set D : Set PlaneCoord := ((S.chart b).symm.trans (S.chart a)).source with hDdef
  have hDmem : ∀ w, w ∈ D ↔ w ∈ (S.chart b).target ∧ (S.chart b).symm w ∈ (S.chart a).source :=
    fun w => Iff.rfl
  have hsymm : ContinuousOn (S.chart b).symm (S.chart b).target := (hS.1 b).2.2
  have hD : IsOpen D := hsymm.isOpen_inter_preimage (S.isOpen_target b) (hS.1 a).1
  have hφc : ContinuousOn φ D := by
    have h : ContDiffOn ℝ ((0 : ℕ) : ℕ) φ D := (hS.2 b a).1 0
    exact h.continuousOn
  set W : Set PlaneCoord := D ∩ φ ⁻¹' V with hWdef
  have hW : IsOpen W := hφc.isOpen_inter_preimage hD hV
  have hWm : ∀ w ∈ W, w ∈ (S.chart b).target ∧ (S.chart b).symm w ∈ (S.chart a).source :=
    fun w hw => ⟨hw.1.1, hw.1.2⟩
  have hxa : φ (S.chart b z) = S.chart a z := by
    simp only [hφ]
    rw [(S.chart b).left_inv hzb]
  have hbz : S.chart b z ∈ W := by
    refine ⟨⟨(S.chart b).map_source hzb, ?_⟩, ?_⟩
    · show (S.chart b).symm (S.chart b z) ∈ (S.chart a).source
      rw [(S.chart b).left_inv hzb]
      exact hza
    · show φ (S.chart b z) ∈ V
      rw [hxa]
      exact hxV
  set G : PlaneCoord → ι → ℝ := fun w =>
    (T.trans a b ((S.chart b).symm w)).mulVec (F (φ w)) with hGdef
  -- the transition matrix, read in the coordinates of the chart `a`
  set E : Set PlaneCoord := ((S.chart a).symm.trans (S.chart b)).source with hEdef
  have hmapE : Set.MapsTo φ W E := by
    intro w hw
    have hwa : (S.chart b).symm w ∈ (S.chart a).source := hw.1.2
    refine ⟨(S.chart a).map_source hwa, ?_⟩
    show (S.chart a).symm (S.chart a ((S.chart b).symm w)) ∈ (S.chart b).source
    rw [(S.chart a).left_inv hwa]
    exact (S.chart b).map_target hw.1.1
  have hGc : ContinuousOn G W := by
    rw [continuousOn_pi]
    intro i
    have hentry : ∀ j, ContinuousOn (fun w => T.trans a b ((S.chart b).symm w) i j) W := by
      intro j
      have h0 : ContDiffOn ℝ ((0 : ℕ) : ℕ)
          (fun y => fun i j => T.trans a b ((S.chart a).symm y) i j) E := (hS.2 a b).2 0
      have h1 : ContinuousOn (fun y => T.trans a b ((S.chart a).symm y) i j) E :=
        continuousOn_pi.1 (continuousOn_pi.1 h0.continuousOn i) j
      refine (h1.comp (hφc.mono Set.inter_subset_left) hmapE).congr fun w hw => ?_
      show T.trans a b ((S.chart b).symm w) i j =
        T.trans a b ((S.chart a).symm (S.chart a ((S.chart b).symm w))) i j
      rw [(S.chart a).left_inv (hWm w hw).2]
    have hF' : ∀ j, ContinuousOn (fun w => F (φ w) j) W := fun j =>
      continuousOn_pi.1 (hFc.comp (hφc.mono Set.inter_subset_left) fun w hw => hw.2) j
    show ContinuousOn (fun w => ∑ j, T.trans a b ((S.chart b).symm w) i j * F (φ w) j) W
    exact continuousOn_finset_sum _ fun j _ => (hentry j).mul (hF' j)
  -- the a.e. equality
  have hcompat : ∀ᵐ w ∂(volume.restrict W),
      s b w = (T.trans a b ((S.chart b).symm w)).mulVec (s a (φ w)) := by
    have hsub : W ⊆ ((S.chart b).symm.trans (S.chart a)).source := Set.inter_subset_left
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hs b a),
      ae_restrict_mem hW.measurableSet] with w h hw
    have hb : (S.chart b).symm w ∈ (S.chart b).source := (S.chart b).map_target hw.1.1
    have ha : (S.chart b).symm w ∈ (S.chart a).source := hw.1.2
    simp only [hφ]
    rw [h, Matrix.mulVec_mulVec, T.trans_comp b a b _ hb ha hb, T.trans_self b _ hb,
      Matrix.one_mulVec]
  have hnull : ∀ᵐ w ∂(volume.restrict W), s a (φ w) = F (φ w) := by
    set N : Set PlaneCoord := {y | ¬ (y ∈ V → s a y = F y)} with hN
    have hN0 : volume N = 0 := ae_iff.1 ((ae_restrict_iff' hV.measurableSet).1 hae)
    set ψ : PlaneCoord → PlaneCoord := fun y => S.chart b ((S.chart a).symm y) with hψ
    have hψd : DifferentiableOn ℝ ψ (N ∩ E) := by
      have h1 : ContDiffOn ℝ ((1 : ℕ) : ℕ) ψ E := (hS.2 a b).1 1
      exact (h1.differentiableOn (by norm_num)).mono Set.inter_subset_right
    have himg : volume (ψ '' (N ∩ E)) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hψd
        (measure_mono_null Set.inter_subset_left hN0)
    rw [ae_restrict_iff' hW.measurableSet, ae_iff]
    refine measure_mono_null ?_ himg
    intro w hw
    have hw' : w ∈ W ∧ s a (φ w) ≠ F (φ w) := Classical.not_imp.1 hw
    obtain ⟨hwW, hne⟩ := hw'
    refine ⟨φ w, ⟨?_, hmapE hwW⟩, ?_⟩
    · exact fun h => hne (h hwW.2)
    · show S.chart b ((S.chart a).symm (S.chart a ((S.chart b).symm w))) = w
      rw [(S.chart a).left_inv (hWm w hwW).2, (S.chart b).right_inv (hWm w hwW).1]
  refine ⟨hzb, G, W, hW, hbz, fun w hw => hw.1.1, hGc, ?_, ?_⟩
  · filter_upwards [hcompat, hnull] with w h1 h2
    rw [h1, h2]
  · show (T.trans a b ((S.chart b).symm (S.chart b z))).mulVec (F (φ (S.chart b z))) =
      (T.trans a b z).mulVec v
    rw [(S.chart b).left_inv hzb, hxa, hFx]

/-! ### Linearity of point values -/

omit [TopologicalSpace Surf] [Fintype ι] [DecidableEq ι] in
theorem pointValue_add {s t : SectionFamily A ι} {a : A} {z : Surf} {v w : ι → ℝ}
    (hv : IsPointValue S s a z v) (hw : IsPointValue S t a z w) :
    IsPointValue S (s + t) a z (v + w) := by
  obtain ⟨hz, F, U, hU, hx, hUa, hFc, hF, hFx⟩ := hv
  obtain ⟨_, G, V, hV, hy, _, hGc, hG, hGx⟩ := hw
  refine ⟨hz, F + G, U ∩ V, hU.inter hV, ⟨hx, hy⟩, Set.inter_subset_left.trans hUa,
    (hFc.mono Set.inter_subset_left).add (hGc.mono Set.inter_subset_right), ?_, ?_⟩
  · have h1 := ae_restrict_of_ae_restrict_of_subset (Set.inter_subset_left (t := V)) hF
    have h2 := ae_restrict_of_ae_restrict_of_subset (Set.inter_subset_right (s := U)) hG
    filter_upwards [h1, h2] with y e1 e2
    show s a y + t a y = F y + G y
    rw [e1, e2]
  · show F (S.chart a z) + G (S.chart a z) = v + w
    rw [hFx, hGx]

omit [TopologicalSpace Surf] [Fintype ι] [DecidableEq ι] in
theorem pointValue_smul {s : SectionFamily A ι} {a : A} {z : Surf} {v : ι → ℝ} (c : ℝ)
    (hv : IsPointValue S s a z v) : IsPointValue S (c • s) a z (c • v) := by
  obtain ⟨hz, F, U, hU, hx, hUa, hFc, hF, hFx⟩ := hv
  refine ⟨hz, c • F, U, hU, hx, hUa, hFc.const_smul c, ?_, ?_⟩
  · filter_upwards [hF] with y e
    show c • s a y = c • F y
    rw [e]
  · show c • F (S.chart a z) = c • v
    rw [hFx]

/-! ### Bounded evaluation -/

include hS hp hk in
/-- At every point there is a point value in every chart, bounded by the section norm. -/
theorem exists_bounded_value [Fintype A] (a : A) (z : Surf) (hz : z ∈ (S.chart a).source) :
    ∃ K : ℝ, ∀ s : ↥(sobolevSections S T k p), ∃ v : ι → ℝ,
      IsPointValue S s.val a z v ∧ ‖v‖ ≤ K * sobolevNorm S k p s.val := by
  obtain ⟨c, hzc, hxc⟩ := S.core_cover z
  set x := S.chart c z with hx
  set U := S.core c with hUdef
  have hU : IsOpen U := S.isOpen_core c
  have hUc : U ⊆ (S.chart c).target :=
    subset_closure.trans (S.relCompact_core c).2
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hxc)
  set V := Metric.ball x r with hVdef
  have hcl : closure V ⊆ Metric.closedBall x r := Metric.closure_ball_subset_closedBall
  have hVc : IsChartRelCompact V U :=
    ⟨(isCompact_closedBall x r).of_isClosed_subset isClosed_closure hcl, hcl.trans hball⟩
  obtain ⟨C, hC, hest⟩ := interiorChartEstimate U hU k 0 p hp hk V Metric.isOpen_ball hVc
  set M : Matrix ι ι ℝ := T.trans c a z with hM
  set L : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin M) with hL
  refine ⟨‖L‖ * C, fun s => ?_⟩
  obtain ⟨hcomp, hsob⟩ := s.2
  have hrep : ∀ i : ι, ∃ G : PlaneCoord → ℝ, ContDiffOn ℝ ((0 : ℕ) : ℕ) G U ∧
      (fun y => s.val c y i) =ᵐ[volume.restrict U] G := fun i =>
    localChartAnalysis.2.2.2.2 U hU k 0 p hp hk _ (hsob c i)
  choose G hGc hGae using hrep
  set F : PlaneCoord → ι → ℝ := fun y i => G i y with hF
  have hFc : ContinuousOn F U := continuousOn_pi.2 fun i => (hGc i).continuousOn
  have hFae : s.val c =ᵐ[volume.restrict U] F := by
    filter_upwards [eventually_all.2 hGae] with y hy
    exact funext hy
  have hvc : IsPointValue S s.val c z (F x) :=
    ⟨hzc, F, U, hU, hxc, hUc, hFc, hFae, rfl⟩
  refine ⟨M.mulVec (F x), pointValue_change S T hS hcomp c a z _ hvc hz, ?_⟩
  have hnorm0 : 0 ≤ sobolevNorm S k p s.val :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hFx : ‖F x‖ ≤ C * sobolevNorm S k p s.val := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC.le hnorm0)]
    intro i
    obtain ⟨hGs, -, hGn⟩ := (localChartAnalysis.2.2.2.1 U hU k p hp).2.1 _ _ (hGae i) (hsob c i)
    have hxV : x ∈ closure V := subset_closure (Metric.mem_ball_self hr)
    refine ((hest (G i) hGs (hGc i) x hxV).1).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    rw [← hGn]
    refine le_trans (Finset.single_le_sum (f := fun i => chartSobolevNorm U k p fun y => s.val c y i)
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)) ?_
    exact Finset.single_le_sum (f := fun a => chartSobolevNormVec (S.core a) k p (s.val a))
      (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ c)
  calc ‖M.mulVec (F x)‖ = ‖L (F x)‖ := rfl
    _ ≤ ‖L‖ * ‖F x‖ := L.le_opNorm _
    _ ≤ ‖L‖ * (C * sobolevNorm S k p s.val) := mul_le_mul_of_nonneg_left hFx (norm_nonneg _)
    _ = ‖L‖ * C * sobolevNorm S k p s.val := (mul_assoc _ _ _).symm

end Sections

section Compact

variable {Surf A ι : Type} [TopologicalSpace Surf] [CompactSpace Surf] [T2Space Surf]
  [Fintype A] [Fintype ι] [DecidableEq ι] (S : ChartSystem Surf A) (T : BundleCocycle S ι)
  (hS : SmoothNormalizedAtlas S T) (k : ℕ) (p : ℝ≥0∞) (hp : IsSobolevExponent p)
  (hk : ChartSobolevPointwiseCondition k 0 p)

include hS hp hk in
/-- Bounded evaluation on the a.e. classes, for every Banach structure realizing the norm. -/
theorem allSectionEvaluations [NormedAddCommGroup (NormalizedClasses S T k p)]
    [NormedSpace ℝ (NormalizedClasses S T k p)] (hr : RealizesSectionNorm S T k p) :
    AllSectionEvaluations S T k p := by
  intro a z hz
  obtain ⟨K, hK⟩ := exists_bounded_value S T hS k p hp hk a z hz
  choose val hval hbound using hK
  have hL := (sectionBanachAnalysis S T hS k p hp).1
  -- representatives
  set rep : NormalizedClasses S T k p → ↥(sobolevSections S T k p) :=
    fun x => Quotient.out (s := sectionAERel S T k p) x with hrep
  have hclass : ∀ x, sectionClass S T k p (rep x) = x := fun x =>
    Quotient.out_eq (s := sectionAERel S T k p) x
  have hf : ∀ s : ↥(sobolevSections S T k p), val (rep (sectionClass S T k p s)) = val s := by
    intro s
    have hae : SameSectionAE S (rep (sectionClass S T k p s)).val s.val :=
      (sectionClass_eq_iff S T k p _ _).1 (hclass _)
    exact pointValue_unique (pointValue_of_sameSectionAE hae (hval _)) (hval s)
  have hadd : ∀ x y, val (rep (x + y)) = val (rep x) + val (rep y) := by
    intro x y
    set u : ↥(sobolevSections S T k p) :=
      ⟨(rep x).val + (rep y).val, hL.2.1 _ (rep x).2 _ (rep y).2⟩ with hu
    have hxy : x + y = sectionClass S T k p u := by
      have h := hr.2.2.1 (rep x) (rep y) u rfl
      rwa [hclass, hclass] at h
    rw [hxy, hf]
    exact pointValue_unique (hval u) (pointValue_add S (hval (rep x)) (hval (rep y)))
  have hsmul : ∀ (c : ℝ) x, val (rep (c • x)) = c • val (rep x) := by
    intro c x
    set u : ↥(sobolevSections S T k p) :=
      ⟨c • (rep x).val, hL.2.2 c _ (rep x).2⟩ with hu
    have hcx : c • x = sectionClass S T k p u := by
      have h := hr.2.2.2 c (rep x) u rfl
      rwa [hclass] at h
    rw [hcx, hf]
    exact pointValue_unique (hval u) (pointValue_smul S c (hval (rep x)))
  let f : NormalizedClasses S T k p →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun x => val (rep x)
      map_add' := hadd
      map_smul' := hsmul }
  have hfb : ∀ x, ‖f x‖ ≤ K * ‖x‖ := by
    intro x
    have h := hbound (rep x)
    rwa [← hr.2.1 (rep x), hclass] at h
  refine ⟨f.mkContinuous K hfb, fun s => ?_, fun ev hev => ?_⟩
  · show IsPointValue S s.val a z (val (rep (sectionClass S T k p s)))
    rw [hf]
    exact hval s
  · refine ContinuousLinearMap.ext fun x => ?_
    show ev x = val (rep x)
    have h := hev (rep x)
    rw [hclass] at h
    exact pointValue_unique h (hval (rep x))

end Compact

/-- **Point analysis of Sobolev sections on the compact normalization**
(Pardon (B.1.6), B.4, C.1.6). -/
theorem sectionPointAnalysis : ImplicitAtlas.Full.EL.SectionPointAnalysis := by
  refine sectionPointAnalysis_of_evaluations ?_
  intro Surf A ι _ _ _ _ _ _ S T hS k p hp hk
  refine ⟨sectionBanachAnalysis_spec sectionBanachAnalysis S T hS k p hp,
    fun s hs a b z v hv hzb => pointValue_change S T hS hs.1 a b z v hv hzb, ?_⟩
  intro _ _ hr
  exact allSectionEvaluations S T hS k p hp hk hr

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionPoint

end
