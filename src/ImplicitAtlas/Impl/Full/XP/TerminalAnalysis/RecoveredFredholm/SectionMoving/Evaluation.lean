import Mathlib
import ImplicitAtlas.Specs.Full.EL.SectionMovingIntersection
import ImplicitAtlas.Specs.Full.EL.SectionBanach
import ImplicitAtlas.Impl.Full.EL.SobolevSectionsBanach.Algebra
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Basic

/-!
# Core point evaluations and `C^l` representative bounds

Pardon, arXiv:1309.2370v6, (B.1.6)–(B.1.7) and B.4 (Definitions B.4.1–B.4.3): at the points of a
core chart the a.e. classes of `W^{k,p}` sections have continuous point values, which depend
linearly and boundedly on the class; in fact the representatives are `C^{max 1 l}` with interior
bounds. Everything is local in one chart, so no topology on the surface is used.
-/

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionMoving.Evaluation

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart
  (localChartAnalysis)
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra (sectionAlgebraFacts)
open MeasureTheory Metric
open scoped ENNReal Topology

variable {Surf A ι : Type} [Fintype ι] [DecidableEq ι] [Fintype A] (S : ChartSystem Surf A)
  (T : BundleCocycle S ι) (k : ℕ) (q : ℝ) (l : ℕ)
  [NormedAddCommGroup (NormalizedClasses S T k (ENNReal.ofReal q))]
  [NormedSpace ℝ (NormalizedClasses S T k (ENNReal.ofReal q))]

/-- A family of `C^{max 1 l}` representatives on the core of the chart `a`, computing the values
of the classes and bounded with all derivatives near every point. -/
def CkValueData (a : A) : Prop :=
  ∃ rep : NormalizedClasses S T k (ENNReal.ofReal q) → PlaneCoord → (ι → ℝ),
    (∀ ξ, ContDiffOn ℝ (max 1 l : ℕ) (rep ξ) (S.core a)) ∧
    (∀ ξ, ∀ y ∈ S.core a, sectionValueAt S T k (ENNReal.ofReal q) a y ξ = rep ξ y) ∧
    (∀ y₀ ∈ S.core a, ∃ ε > 0, ∃ C > 0, closedBall y₀ ε ⊆ S.core a ∧
      ∀ ξ, ∀ j ≤ max 1 l, ∀ y ∈ closedBall y₀ ε, ‖iteratedFDeriv ℝ j (rep ξ) y‖ ≤ C * ‖ξ‖)

omit [NormedSpace ℝ (NormalizedClasses S T k (ENNReal.ofReal q))]
  [NormedAddCommGroup (NormalizedClasses S T k (ENNReal.ofReal q))] in
theorem pointValue_of_rep {a : A} {y : PlaneCoord} (hy : y ∈ S.core a)
    {s : SectionFamily A ι} {F : PlaneCoord → ι → ℝ} (hF : ContinuousOn F (S.core a))
    (hae : s a =ᵐ[volume.restrict (S.core a)] F) :
    IsPointValue S s a ((S.chart a).symm y) (F y) := by
  have hsub : S.core a ⊆ (S.chart a).target := subset_closure.trans (S.relCompact_core a).2
  have hr : S.chart a ((S.chart a).symm y) = y := (S.chart a).right_inv (hsub hy)
  refine ⟨(S.chart a).map_target (hsub hy), F, S.core a, S.isOpen_core a, ?_, hsub, hF, hae, ?_⟩
  · rwa [hr]
  · rw [hr]

theorem exponent_data (heo : evaluationOrder k (max 1 l) q) :
    IsSobolevExponent (ENNReal.ofReal q) ∧
      ChartSobolevPointwiseCondition k (max 1 l) (ENNReal.ofReal q) := by
  obtain ⟨h1, h2⟩ := (evaluationOrder_iff_pointwise k (max 1 l) q).1 heo
  exact ⟨⟨ENNReal.one_lt_ofReal.2 h1, ENNReal.ofReal_lt_top⟩, h2⟩

/-- The representatives of the classes on a core, with their values and bounds. -/
theorem ckValueData (hr : RealizesSectionNorm S T k (ENNReal.ofReal q))
    (heo : evaluationOrder k (max 1 l) q) (a : A) : CkValueData S T k q l a := by
  obtain ⟨hp, hkl⟩ := exponent_data k q l heo
  set U := S.core a with hUdef
  have hU : IsOpen U := S.isOpen_core a
  have hsec : ∀ ξ : NormalizedClasses S T k (ENNReal.ofReal q),
      ∃ s : ↥(sobolevSections S T k (ENNReal.ofReal q)),
      sectionClass S T k (ENNReal.ofReal q) s = ξ := exists_sectionClass
  choose s hs using hsec
  have hF : ∀ ξ, ∃ F : PlaneCoord → ι → ℝ, (∀ i, ContDiffOn ℝ (max 1 l : ℕ) (fun y => F y i) U) ∧
      (s ξ).val a =ᵐ[volume.restrict U] F := by
    intro ξ
    have h : ∀ i : ι, ∃ G : PlaneCoord → ℝ, ContDiffOn ℝ (max 1 l : ℕ) G U ∧
        (fun y => (s ξ).val a y i) =ᵐ[volume.restrict U] G := fun i =>
      localChartAnalysis.2.2.2.2 U hU k (max 1 l) (ENNReal.ofReal q) hp hkl _ ((s ξ).2.2 a i)
    choose G hGc hGae using h
    refine ⟨fun y i => G i y, hGc, ?_⟩
    have h2 : ∀ᵐ y ∂volume.restrict U, ∀ i, (s ξ).val a y i = G i y := ae_all_iff.2 hGae
    filter_upwards [h2] with y hy
    exact funext hy
  choose F hFc hFae using hF
  have hFcd : ∀ ξ, ContDiffOn ℝ (max 1 l : ℕ) (F ξ) U := fun ξ => contDiffOn_pi.2 (hFc ξ)
  refine ⟨F, hFcd, fun ξ y hy => ?_, fun y₀ hy₀ => ?_⟩
  · have hv := pointValue_of_rep S hy (hFcd ξ).continuousOn (hFae ξ)
    have h := sectionValueAt_eq S T k (ENNReal.ofReal q) (s ξ) a y _ hv
    rwa [hs ξ] at h
  · obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hy₀)
    have hcl : closure (ball y₀ ε) = closedBall y₀ ε := closure_ball y₀ hε.ne'
    have hVc : IsChartRelCompact (ball y₀ ε) U := by
      unfold IsChartRelCompact
      rw [hcl]
      exact ⟨isCompact_closedBall y₀ ε, hball⟩
    obtain ⟨C, hC, hest⟩ :=
      (localChartAnalysis.2.2.2.1 U hU k (ENNReal.ofReal q) hp).2.2 (max 1 l) hkl
        (ball y₀ ε) isOpen_ball hVc
    refine ⟨ε, hε, C, hC, hball, fun ξ j hj y hy => ?_⟩
    have hyU : y ∈ U := hball hy
    have hbound : ∀ i, ‖iteratedFDeriv ℝ j (fun y => F ξ y i) y‖ ≤ C * ‖ξ‖ := by
      intro i
      have hae : (fun y => (s ξ).val a y i) =ᵐ[volume.restrict U] fun y => F ξ y i := by
        filter_upwards [hFae ξ] with x hx
        rw [hx]
      obtain ⟨hGs, -, hGn⟩ :=
        (localChartAnalysis.2.2.2.1 U hU k (ENNReal.ofReal q) hp).2.1 _ _ hae ((s ξ).2.2 a i)
      have hyV : y ∈ closure (ball y₀ ε) := by rwa [hcl]
      refine ((hest _ hGs (hFc ξ i) y hyV).2 j hj).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
      rw [← hGn]
      have h1 : chartSobolevNorm U k (ENNReal.ofReal q) (fun y => (s ξ).val a y i) ≤
          chartSobolevNormVec U k (ENNReal.ofReal q) ((s ξ).val a) :=
        Finset.single_le_sum
          (f := fun i => chartSobolevNorm U k (ENNReal.ofReal q) fun y => (s ξ).val a y i)
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
      have h2 : chartSobolevNormVec U k (ENNReal.ofReal q) ((s ξ).val a) ≤
          sobolevNorm S k (ENNReal.ofReal q) (s ξ).val :=
        Finset.single_le_sum
          (f := fun a => chartSobolevNormVec (S.core a) k (ENNReal.ofReal q) ((s ξ).val a))
          (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ a)
      refine h1.trans (h2.trans (le_of_eq ?_))
      rw [← hr.2.1 (s ξ), hs ξ]
    have hat : ContDiffAt ℝ j (F ξ) y :=
      ((hFcd ξ).contDiffAt (hU.mem_nhds hyU)).of_le (by exact_mod_cast hj)
    refine ContinuousMultilinearMap.opNorm_le_bound
      (mul_nonneg hC.le (norm_nonneg ξ)) fun m => ?_
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hC.le (norm_nonneg ξ))
      (Finset.prod_nonneg fun _ _ => norm_nonneg _))]
    intro i
    have hcomp : iteratedFDeriv ℝ j (fun y => F ξ y i) y =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).compContinuousMultilinearMap
          (iteratedFDeriv ℝ j (F ξ) y) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).iteratedFDeriv_comp_left
        hat le_rfl
    have e : iteratedFDeriv ℝ j (F ξ) y m i = iteratedFDeriv ℝ j (fun y => F ξ y i) y m := by
      rw [hcomp]
      rfl
    rw [e]
    refine (ContinuousMultilinearMap.le_opNorm _ m).trans ?_
    exact mul_le_mul_of_nonneg_right (hbound i)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)

omit [Fintype A] [NormedSpace ℝ (NormalizedClasses S T k (ENNReal.ofReal q))]
  [NormedAddCommGroup (NormalizedClasses S T k (ENNReal.ofReal q))] in
theorem pointValue_add' {s t : SectionFamily A ι} {a : A} {z : Surf} {v w : ι → ℝ}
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

omit [Fintype A] [NormedSpace ℝ (NormalizedClasses S T k (ENNReal.ofReal q))]
  [NormedAddCommGroup (NormalizedClasses S T k (ENNReal.ofReal q))] in
theorem pointValue_smul' {s : SectionFamily A ι} {a : A} {z : Surf} {v : ι → ℝ} (c : ℝ)
    (hv : IsPointValue S s a z v) : IsPointValue S (c • s) a z (c • v) := by
  obtain ⟨hz, F, U, hU, hx, hUa, hFc, hF, hFx⟩ := hv
  refine ⟨hz, c • F, U, hU, hx, hUa, hFc.const_smul c, ?_, ?_⟩
  · filter_upwards [hF] with y e
    show c • s a y = c • F y
    rw [e]
  · show c • F (S.chart a z) = c • v
    rw [hFx]

/-- The value of every representative of a class at a core point. -/
theorem pointValue_sectionValueAt (hr : RealizesSectionNorm S T k (ENNReal.ofReal q))
    (heo : evaluationOrder k (max 1 l) q) (a : A) (y : PlaneCoord) (hy : y ∈ S.core a)
    (s : ↥(sobolevSections S T k (ENNReal.ofReal q))) :
    IsPointValue S s.val a ((S.chart a).symm y)
      (sectionValueAt S T k (ENNReal.ofReal q) a y
        (sectionClass S T k (ENNReal.ofReal q) s)) := by
  obtain ⟨hp, hkl⟩ := exponent_data k q l heo
  have h : ∀ i : ι, ∃ G : PlaneCoord → ℝ, ContDiffOn ℝ (max 1 l : ℕ) G (S.core a) ∧
      (fun y => s.val a y i) =ᵐ[volume.restrict (S.core a)] G := fun i =>
    localChartAnalysis.2.2.2.2 (S.core a) (S.isOpen_core a) k (max 1 l) _ hp hkl _ (s.2.2 a i)
  choose G hGc hGae using h
  have hFc : ContinuousOn (fun y i => G i y) (S.core a) :=
    continuousOn_pi.2 fun i => (hGc i).continuousOn
  have hFae : s.val a =ᵐ[volume.restrict (S.core a)] fun y i => G i y := by
    have h2 : ∀ᵐ y ∂volume.restrict (S.core a), ∀ i, s.val a y i = G i y := ae_all_iff.2 hGae
    filter_upwards [h2] with y hy
    exact funext hy
  have hv := pointValue_of_rep S (s := s.val) hy hFc hFae
  rw [sectionValueAt_eq S T k _ s a y _ hv]
  exact hv

theorem sectionValueAt_add (hr : RealizesSectionNorm S T k (ENNReal.ofReal q))
    (heo : evaluationOrder k (max 1 l) q) (a : A) (y : PlaneCoord) (hy : y ∈ S.core a)
    (ξ η : NormalizedClasses S T k (ENNReal.ofReal q)) :
    sectionValueAt S T k (ENNReal.ofReal q) a y (ξ + η) =
      sectionValueAt S T k (ENNReal.ofReal q) a y ξ +
        sectionValueAt S T k (ENNReal.ofReal q) a y η := by
  obtain ⟨hp, -⟩ := exponent_data k q l heo
  have hL := (sectionAlgebraFacts (S := S) (T := T) (k := k) (p := ENNReal.ofReal q) hp).1
  obtain ⟨s, rfl⟩ := exists_sectionClass ξ
  obtain ⟨t, rfl⟩ := exists_sectionClass η
  rw [realizes_add_eq hL hr, classAdd_sectionClass]
  exact sectionValueAt_eq S T k _ (sectionAdd hL s t) a y _ (pointValue_add' S
    (pointValue_sectionValueAt S T k q l hr heo a y hy s)
    (pointValue_sectionValueAt S T k q l hr heo a y hy t))

theorem sectionValueAt_smul (hr : RealizesSectionNorm S T k (ENNReal.ofReal q))
    (heo : evaluationOrder k (max 1 l) q) (a : A) (y : PlaneCoord) (hy : y ∈ S.core a)
    (c : ℝ) (ξ : NormalizedClasses S T k (ENNReal.ofReal q)) :
    sectionValueAt S T k (ENNReal.ofReal q) a y (c • ξ) =
      c • sectionValueAt S T k (ENNReal.ofReal q) a y ξ := by
  obtain ⟨hp, -⟩ := exponent_data k q l heo
  have hL := (sectionAlgebraFacts (S := S) (T := T) (k := k) (p := ENNReal.ofReal q) hp).1
  obtain ⟨s, rfl⟩ := exists_sectionClass ξ
  rw [realizes_smul_eq hL hr, classSMul_sectionClass]
  exact sectionValueAt_eq S T k _ (sectionSMul hL c s) a y _ (pointValue_smul' S c
    (pointValue_sectionValueAt S T k q l hr heo a y hy s))

/-- Bounded point evaluation at every point of a core chart. -/
theorem coreEvaluationExists (hr : RealizesSectionNorm S T k (ENNReal.ofReal q))
    (heo : evaluationOrder k (max 1 l) q) (a : A) (y : PlaneCoord) (hy : y ∈ S.core a) :
    SectionEvaluationExists S T k (ENNReal.ofReal q) a ((S.chart a).symm y) := by
  obtain ⟨rep, -, hval, hbnd⟩ := ckValueData S T k q l hr heo a
  obtain ⟨ε, hε, C, hC, -, hb⟩ := hbnd y hy
  let f : NormalizedClasses S T k (ENNReal.ofReal q) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun ξ => sectionValueAt S T k (ENNReal.ofReal q) a y ξ
      map_add' := sectionValueAt_add S T k q l hr heo a y hy
      map_smul' := sectionValueAt_smul S T k q l hr heo a y hy }
  have hf : ∀ ξ, ‖f ξ‖ ≤ C * ‖ξ‖ := by
    intro ξ
    have h := hb ξ 0 (Nat.zero_le _) y (mem_closedBall_self hε.le)
    rw [norm_iteratedFDeriv_zero] at h
    show ‖sectionValueAt S T k (ENNReal.ofReal q) a y ξ‖ ≤ C * ‖ξ‖
    rw [hval ξ y hy]
    exact h
  refine ⟨f.mkContinuous C hf, fun s => ?_, fun ev hev => ?_⟩
  · exact pointValue_sectionValueAt S T k q l hr heo a y hy s
  · refine ContinuousLinearMap.ext fun ξ => ?_
    obtain ⟨s, rfl⟩ := exists_sectionClass ξ
    exact isPointValue_unique S (hev s) (pointValue_sectionValueAt S T k q l hr heo a y hy s)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionMoving.Evaluation
