import ImplicitAtlas.Specs.Full.EL.EllipticFredholm
import ImplicitAtlas.Impl.Full.EL.PuncturedTargetRegression.Vanishing
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.InteriorEstimate
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionPoint.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.Mollify
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.Basic

/-!
# Point evaluations and finite dimensional terms of the two rows

Pardon, arXiv:1309.2370v6, Lemma B.5.2 pp. 145–146 and (C.5.6), (C.5.8).

* A point of the surface core is evaluated through the continuous representative on a punctured
  core chart (`W^{k,2} ↪ C⁰`), transported between charts over the punctured overlaps.
* A bubble end node is the constant `s.2.1 e` of the weighted row and the centre value `u.2 e 0`
  of the ordinary row.
* The finite dimensional terms are core forms; they depend linearly on finitely many values, so
  the operator into either target is bounded.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Evaluations

open ImplicitAtlas.Full.EL MeasureTheory Filter Metric Set
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.InteriorEstimate (interiorChartEstimate)
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel (chartWordDeriv)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart
  (localChartAnalysis)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionPoint
  (pointValue_add pointValue_smul)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
  (smoothWordWeak)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap
  (exists_cutoff)
open ImplicitAtlas.Impl.Full.EL.PuncturedTargetRegression
  (tgtSections_ae_zero_of_tgtNorm_eq_zero incTgtRep_ae_zero_of_ordinaryTgtNorm_eq_zero)
open scoped ENNReal Topology ContDiff

/-! ### 1. A linear map from values on representatives -/

theorem exists_clm_of_values {T X V : Type} [AddCommGroup T] [Module ℝ T]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {rel : X → T → Prop} {carrier : Set T} {nrm : T → ℝ}
    (h : IsClassRealization X rel carrier nrm) (P : T → V → Prop)
    (hadd : ∀ s t v w, P s v → P t w → P (s + t) (v + w))
    (hsmul : ∀ (c : ℝ) s v, P s v → P (c • s) (c • v))
    (huniq : ∀ t v w, P t v → P t w → v = w) (K : ℝ)
    (hex : ∀ t ∈ carrier, ∃ v, P t v ∧ ‖v‖ ≤ K * nrm t) :
    ∃ f : X →L[ℝ] V, ∀ x t, rel x t → P t (f x) := by
  choose t ht using h.exists_rep
  have hval : ∀ x, ∃ v, P (t x) v ∧ ‖v‖ ≤ K * nrm (t x) := fun x =>
    hex _ (h.rep_mem _ _ (ht x))
  choose f hf hb using hval
  have key : ∀ x s, rel x s → P s (f x) := by
    intro x s hs
    have hd : rel 0 (t x + (-1 : ℝ) • s) := by
      have h1 := h.rel_add x ((-1 : ℝ) • x) (t x) ((-1 : ℝ) • s) (ht x) (h.rel_smul (-1) x s hs)
      rwa [neg_one_smul ℝ x, add_neg_cancel] at h1
    obtain ⟨w, hw, hwb⟩ := hex _ (h.rep_mem _ _ hd)
    have hw0 : w = 0 := by
      have h0 : nrm (t x + (-1 : ℝ) • s) = 0 := by rw [← h.norm_rep _ _ hd, norm_zero]
      rw [h0, mul_zero] at hwb
      exact norm_le_zero_iff.1 hwb
    obtain ⟨v, hv, -⟩ := hex s (h.rep_mem _ _ hs)
    have h1 : P (s + (t x + (-1 : ℝ) • s)) (v + w) := hadd _ _ _ _ hv hw
    have e : s + (t x + (-1 : ℝ) • s) = t x := by
      rw [neg_one_smul]
      abel
    rw [e, hw0, add_zero] at h1
    rwa [huniq _ _ _ h1 (hf x)] at hv
  have hfa : ∀ x y, f (x + y) = f x + f y := fun x y =>
    huniq _ _ _ (key _ _ (h.rel_add _ _ _ _ (ht x) (ht y)))
      (hadd _ _ _ _ (key _ _ (ht x)) (key _ _ (ht y)))
  have hfs : ∀ (c : ℝ) x, f (c • x) = c • f x := fun c x =>
    huniq _ _ _ (key _ _ (h.rel_smul c _ _ (ht x))) (hsmul c _ _ (key _ _ (ht x)))
  refine ⟨LinearMap.mkContinuous ⟨⟨f, hfa⟩, hfs⟩ K fun x => ?_, key⟩
  rw [h.norm_rep x (t x) (ht x)]
  exact hb x

/-! ### 2. Point values on the surface core -/

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : CylindricalEllipticData ι} {k : ℕ}
  {δb δm : ℝ}

/-- Frame compatibility of point values at a point of the surface core, for sections which are
compatible on the punctured overlaps only. -/
theorem punctured_change (hD : D.Admissible k δb δm) (T : BundleCocycle D.S ι) (hT : T.IsSmooth)
    {s : SectionFamily D.A ι} (hs : D.IsPuncturedCompatible T s) (a b : D.A) (z : D.Surf)
    (hzc : z ∈ D.coreSurf) (v : ι → ℝ) (hv : IsPointValue D.S s a z v)
    (hzb : z ∈ (D.S.chart b).source) :
    IsPointValue D.S s b z ((T.trans a b z).mulVec v) := by
  obtain ⟨hza, F, V₀, hV₀, hxV₀, _, hFc₀, hae₀, hFx⟩ := hv
  set V := V₀ ∩ D.puncturedTarget a with hVdef
  have hV : IsOpen V := hV₀.inter (hD.isOpen_puncturedTarget a)
  have hxV : D.S.chart a z ∈ V := by
    refine ⟨hxV₀, (D.S.chart a).map_source hza, ?_⟩
    rw [(D.S.chart a).left_inv hza]
    exact hzc
  have hFc : ContinuousOn F V := hFc₀.mono inter_subset_left
  have hae : s a =ᵐ[volume.restrict V] F :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left hae₀
  set φ : PlaneCoord → PlaneCoord := fun w => D.S.chart a ((D.S.chart b).symm w) with hφ
  set O : Set PlaneCoord := ((D.S.chart b).symm.trans (D.S.chart a)).source with hOdef
  have hO : IsOpen O := hD.openOverlaps b a
  have hφc : ContinuousOn φ O := by
    have h : ContDiffOn ℝ ((0 : ℕ) : ℕ) φ O := hD.smoothAtlas 0 b a
    exact h.continuousOn
  set W : Set PlaneCoord := O ∩ φ ⁻¹' V with hWdef
  have hW : IsOpen W := hφc.isOpen_inter_preimage hO hV
  have hWm : ∀ w ∈ W, w ∈ (D.S.chart b).target ∧ (D.S.chart b).symm w ∈ (D.S.chart a).source :=
    fun w hw => ⟨hw.1.1, hw.1.2⟩
  have hxa : φ (D.S.chart b z) = D.S.chart a z := by
    simp only [hφ]
    rw [(D.S.chart b).left_inv hzb]
  have hbz : D.S.chart b z ∈ W := by
    refine ⟨⟨(D.S.chart b).map_source hzb, ?_⟩, ?_⟩
    · show (D.S.chart b).symm (D.S.chart b z) ∈ (D.S.chart a).source
      rw [(D.S.chart b).left_inv hzb]
      exact hza
    · show φ (D.S.chart b z) ∈ V
      rw [hxa]
      exact hxV
  set G : PlaneCoord → ι → ℝ := fun w =>
    (T.trans a b ((D.S.chart b).symm w)).mulVec (F (φ w)) with hGdef
  set E : Set PlaneCoord := ((D.S.chart a).symm.trans (D.S.chart b)).source with hEdef
  have hmapE : MapsTo φ W E := by
    intro w hw
    have hwa : (D.S.chart b).symm w ∈ (D.S.chart a).source := hw.1.2
    refine ⟨(D.S.chart a).map_source hwa, ?_⟩
    show (D.S.chart a).symm (D.S.chart a ((D.S.chart b).symm w)) ∈ (D.S.chart b).source
    rw [(D.S.chart a).left_inv hwa]
    exact (D.S.chart b).map_target hw.1.1
  have hGc : ContinuousOn G W := by
    rw [continuousOn_pi]
    intro i
    have hentry : ∀ j, ContinuousOn (fun w => T.trans a b ((D.S.chart b).symm w) i j) W := by
      intro j
      have h0 : ContDiffOn ℝ ((0 : ℕ) : ℕ)
          (fun y => fun i j => T.trans a b ((D.S.chart a).symm y) i j) E := hT 0 a b
      have h1 : ContinuousOn (fun y => T.trans a b ((D.S.chart a).symm y) i j) E :=
        continuousOn_pi.1 (continuousOn_pi.1 h0.continuousOn i) j
      refine (h1.comp (hφc.mono inter_subset_left) hmapE).congr fun w hw => ?_
      show T.trans a b ((D.S.chart b).symm w) i j =
        T.trans a b ((D.S.chart a).symm (D.S.chart a ((D.S.chart b).symm w))) i j
      rw [(D.S.chart a).left_inv (hWm w hw).2]
    have hF' : ∀ j, ContinuousOn (fun w => F (φ w) j) W := fun j =>
      continuousOn_pi.1 (hFc.comp (hφc.mono inter_subset_left) fun w hw => hw.2) j
    show ContinuousOn (fun w => ∑ j, T.trans a b ((D.S.chart b).symm w) i j * F (φ w) j) W
    exact continuousOn_finset_sum _ fun j _ => (hentry j).mul (hF' j)
  have hsub : W ⊆ D.puncturedOverlap b a := by
    intro w hw
    refine ⟨hw.1, ?_⟩
    have h2 : (D.S.chart a).symm (φ w) ∉ D.excisedSurf := hw.2.2.2
    simp only [hφ] at h2
    rwa [(D.S.chart a).left_inv (hWm w hw).2] at h2
  have hcompat : ∀ᵐ w ∂(volume.restrict W),
      s b w = (T.trans a b ((D.S.chart b).symm w)).mulVec (s a (φ w)) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hs b a),
      ae_restrict_mem hW.measurableSet] with w h hw
    have hb : (D.S.chart b).symm w ∈ (D.S.chart b).source := (D.S.chart b).map_target hw.1.1
    have ha : (D.S.chart b).symm w ∈ (D.S.chart a).source := hw.1.2
    simp only [hφ]
    rw [h, Matrix.mulVec_mulVec, T.trans_comp b a b _ hb ha hb, T.trans_self b _ hb,
      Matrix.one_mulVec]
  have hnull : ∀ᵐ w ∂(volume.restrict W), s a (φ w) = F (φ w) := by
    set N : Set PlaneCoord := {y | ¬ (y ∈ V → s a y = F y)} with hN
    have hN0 : volume N = 0 := ae_iff.1 ((ae_restrict_iff' hV.measurableSet).1 hae)
    set ψ : PlaneCoord → PlaneCoord := fun y => D.S.chart b ((D.S.chart a).symm y) with hψ
    have hψd : DifferentiableOn ℝ ψ (N ∩ E) := by
      have h1 : ContDiffOn ℝ ((1 : ℕ) : ℕ) ψ E := hD.smoothAtlas 1 a b
      exact (h1.differentiableOn (by norm_num)).mono inter_subset_right
    have himg : volume (ψ '' (N ∩ E)) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hψd
        (measure_mono_null inter_subset_left hN0)
    rw [ae_restrict_iff' hW.measurableSet, ae_iff]
    refine measure_mono_null ?_ himg
    intro w hw
    have hw' : w ∈ W ∧ s a (φ w) ≠ F (φ w) := Classical.not_imp.1 hw
    obtain ⟨hwW, hne⟩ := hw'
    refine ⟨φ w, ⟨?_, hmapE hwW⟩, ?_⟩
    · exact fun h => hne (h hwW.2)
    · show D.S.chart b ((D.S.chart a).symm (D.S.chart a ((D.S.chart b).symm w))) = w
      rw [(D.S.chart a).left_inv (hWm w hwW).2, (D.S.chart b).right_inv (hWm w hwW).1]
  refine ⟨hzb, G, W, hW, hbz, fun w hw => hw.1.1, hGc, ?_, ?_⟩
  · filter_upwards [hcompat, hnull] with w h1 h2
    rw [h1, h2]
  · show (T.trans a b ((D.S.chart b).symm (D.S.chart b z))).mulVec (F (φ (D.S.chart b z))) =
      (T.trans a b z).mulVec v
    rw [(D.S.chart b).left_inv hzb, hxa, hFx]

theorem puncturedNorm_nonneg (m : ℕ) (s : SectionFamily D.A ι) :
    0 ≤ D.puncturedSobolevNorm m 2 s :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem exponent_two : IsSobolevExponent 2 := ⟨by norm_num, by simp⟩

theorem pointwise_two (hk : 6 ≤ k) : ChartSobolevPointwiseCondition k 0 2 := by
  have h : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  unfold ChartSobolevPointwiseCondition
  rw [h2, Nat.cast_zero, sub_zero]
  linarith

/-- Bounded point values at a point of the surface core. -/
theorem exists_core_value (hD : D.Admissible k δb δm) (a : D.A) (z : D.Surf)
    (hz : z ∈ (D.S.chart a).source) (hzc : z ∈ D.coreSurf) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : SectionFamily D.A ι, D.IsPuncturedSobolevSection D.src k 2 s →
      ∃ v : ι → ℝ, IsPointValue D.S s a z v ∧ ‖v‖ ≤ K * D.puncturedSobolevNorm k 2 s := by
  have hk6 : 6 ≤ k := hD.order
  obtain ⟨c, hzc', hxc⟩ := D.puncturedCore_cover hzc
  set x := D.S.chart c z with hx
  set U := D.puncturedCore c with hUdef
  have hU : IsOpen U := hD.isOpen_puncturedCore c
  have hUt : U ⊆ (D.S.chart c).target := fun y hy =>
    (subset_closure.trans (D.S.relCompact_core c).2) hy.1
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hxc)
  set V := Metric.ball x r with hVdef
  have hcl : closure V ⊆ Metric.closedBall x r := Metric.closure_ball_subset_closedBall
  have hVc : IsChartRelCompact V U :=
    ⟨(isCompact_closedBall x r).of_isClosed_subset isClosed_closure hcl, hcl.trans hball⟩
  obtain ⟨C, hC, hest⟩ :=
    interiorChartEstimate U hU k 0 2 exponent_two (pointwise_two hk6) V Metric.isOpen_ball hVc
  set M : Matrix ι ι ℝ := D.src.trans c a z with hM
  set L : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin M) with hL
  refine ⟨‖L‖ * C, mul_nonneg (norm_nonneg _) hC.le, fun s hs => ?_⟩
  obtain ⟨hcomp, hsob⟩ := hs
  have hrep : ∀ i : ι, ∃ G : PlaneCoord → ℝ, ContDiffOn ℝ ((0 : ℕ) : ℕ) G U ∧
      (fun y => s c y i) =ᵐ[volume.restrict U] G := fun i =>
    localChartAnalysis.2.2.2.2 U hU k 0 2 exponent_two (pointwise_two hk6) _ (hsob c i)
  choose G hGc hGae using hrep
  set F : PlaneCoord → ι → ℝ := fun y i => G i y with hF
  have hFc : ContinuousOn F U := continuousOn_pi.2 fun i => (hGc i).continuousOn
  have hFae : s c =ᵐ[volume.restrict U] F := by
    filter_upwards [eventually_all.2 hGae] with y hy
    exact funext hy
  have hvc : IsPointValue D.S s c z (F x) := ⟨hzc', F, U, hU, hxc, hUt, hFc, hFae, rfl⟩
  refine ⟨M.mulVec (F x),
    punctured_change hD D.src hD.smoothSrc hcomp c a z hzc _ hvc hz, ?_⟩
  have hnorm0 : 0 ≤ D.puncturedSobolevNorm k 2 s := puncturedNorm_nonneg k s
  have hFx : ‖F x‖ ≤ C * D.puncturedSobolevNorm k 2 s := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC.le hnorm0)]
    intro i
    obtain ⟨hGs, -, hGn⟩ := (localChartAnalysis.2.2.2.1 U hU k 2 exponent_two).2.1 _ _
      (hGae i) (hsob c i)
    have hxV : x ∈ closure V := subset_closure (Metric.mem_ball_self hr)
    refine ((hest (G i) hGs (hGc i) x hxV).1).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    rw [← hGn]
    refine le_trans (Finset.single_le_sum (f := fun i => chartSobolevNorm U k 2 fun y => s c y i)
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)) ?_
    exact Finset.single_le_sum
      (f := fun a => chartSobolevNormVec (D.puncturedCore a) k 2 (s a))
      (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ c)
  calc ‖M.mulVec (F x)‖ = ‖L (F x)‖ := rfl
    _ ≤ ‖L‖ * ‖F x‖ := L.le_opNorm _
    _ ≤ ‖L‖ * (C * D.puncturedSobolevNorm k 2 s) := mul_le_mul_of_nonneg_left hFx (norm_nonneg _)
    _ = ‖L‖ * C * D.puncturedSobolevNorm k 2 s := (mul_assoc _ _ _).symm

/-! ### 3. The centre of a bubble disc -/

/-- `W^{k,2} ↪ C⁰` at the centre of the disc filling a bubble end. -/
theorem exists_disc_bound (hk : 6 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : PlaneCoord → ι → ℝ, ContinuousOn f bubbleDisc →
      IsChartSobolevVec bubbleDisc k 2 f → ‖f 0‖ ≤ C * chartSobolevNormVec bubbleDisc k 2 f := by
  have hcl : closure (Metric.ball (0 : PlaneCoord) (1 / 2)) ⊆ Metric.closedBall 0 (1 / 2) :=
    Metric.closure_ball_subset_closedBall
  have hVc : IsChartRelCompact (Metric.ball (0 : PlaneCoord) (1 / 2)) bubbleDisc :=
    ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hcl,
      hcl.trans (Metric.closedBall_subset_ball (by norm_num))⟩
  obtain ⟨C, hC, hest⟩ := interiorChartEstimate bubbleDisc Metric.isOpen_ball k 0 2 exponent_two
    (pointwise_two hk) _ Metric.isOpen_ball hVc
  refine ⟨C, hC.le, fun f hf hs => ?_⟩
  have h0 : 0 ≤ chartSobolevNormVec bubbleDisc k 2 f :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC.le h0)]
  intro i
  have hc : ContDiffOn ℝ ((0 : ℕ) : ℕ) (fun y => f y i) bubbleDisc :=
    contDiffOn_zero.2 (continuousOn_pi.1 hf i)
  have h0V : (0 : PlaneCoord) ∈ closure (Metric.ball (0 : PlaneCoord) (1 / 2)) :=
    subset_closure (Metric.mem_ball_self (by norm_num))
  refine ((hest _ (hs i) hc 0 h0V).1).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  exact Finset.single_le_sum (f := fun i => chartSobolevNorm bubbleDisc k 2 fun y => f y i)
    (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)

/-! ### 4. Evaluations of the two rows -/

theorem ordinaryEndModel_bubble (e : D.E) (h : ¬ (D.endData e).spectral.isMain) :
    ordinaryEndModel D δb δm e = none := by
  unfold ordinaryEndModel
  revert h
  cases (D.endData e).spectral with
  | bubble J A => intro _; rfl
  | main m => intro h; exact absurd trivial h

theorem end_term_nonneg (u : OrdinaryTuple D) (e : D.E) :
    0 ≤ (match ordinaryEndModel D δb δm e with
      | none => chartSobolevNormVec bubbleDisc k 2 (u.2 e)
      | some _ => endSobolevNormVec (D.endData e).region k (u.2 e)) := by
  cases ordinaryEndModel D δb δm e with
  | none => exact Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  | some δ => exact Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem ordinary_core_le (u : OrdinaryTuple D) :
    D.puncturedSobolevNorm k 2 u.1 ≤ ordinarySrcNorm D k δb δm u :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => end_term_nonneg u e)

theorem weighted_end_nonneg (s : SrcTuple D) (e : D.E) :
    0 ≤ (∑ i, |s.2.1 e i|) + endSobolevNormVec (D.endData e).region k (s.2.2 e) :=
  add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)

theorem weighted_core_le (s : SrcTuple D) : D.puncturedSobolevNorm k 2 s.1 ≤ srcNorm D k s :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => weighted_end_nonneg s e)

theorem weighted_const_le (s : SrcTuple D) (e : D.E) : ‖s.2.1 e‖ ≤ srcNorm D k s := by
  have h1 : ‖s.2.1 e‖ ≤ ∑ i, |s.2.1 e i| := by
    rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    intro i
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun i => |s.2.1 e i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
  have h2 : (∑ i, |s.2.1 e i|) ≤
      (∑ i, |s.2.1 e i|) + endSobolevNormVec (D.endData e).region k (s.2.2 e) :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  have h3 := Finset.single_le_sum
    (f := fun e => (∑ i, |s.2.1 e i|) + endSobolevNormVec (D.endData e).region k (s.2.2 e))
    (fun e _ => weighted_end_nonneg s e) (Finset.mem_univ e)
  exact (h1.trans (h2.trans h3)).trans (le_add_of_nonneg_left (puncturedNorm_nonneg k s.1))

variable (R : ComparisonRealization D k δb δm)

theorem ordinary_point (hD : D.Admissible k δb δm) (a : D.A) (z : D.Surf)
    (hz : z ∈ (D.S.chart a).source) (hzc : z ∈ D.coreSurf) :
    ∃ f : R.XsOrd →L[ℝ] (ι → ℝ), ∀ x u, R.relSOrd x u → IsPointValue D.S u.1 a z (f x) := by
  obtain ⟨K, hK0, hK⟩ := exists_core_value hD a z hz hzc
  refine exists_clm_of_values R.classSOrd (fun u v => IsPointValue D.S u.1 a z v)
    (fun _ _ _ _ hv hw => pointValue_add D.S hv hw)
    (fun c _ _ hv => pointValue_smul D.S c hv)
    (fun _ _ _ hv hw => pointValue_unique hv hw) K fun u hu => ?_
  obtain ⟨v, hv, hb⟩ := hK u.1 hu.1
  exact ⟨v, hv, hb.trans (mul_le_mul_of_nonneg_left (ordinary_core_le u) hK0)⟩

theorem weighted_point (hD : D.Admissible k δb δm) (a : D.A) (z : D.Surf)
    (hz : z ∈ (D.S.chart a).source) (hzc : z ∈ D.coreSurf) :
    ∃ f : R.XsW →L[ℝ] (ι → ℝ), ∀ x s, R.relSW x s → IsPointValue D.S s.1 a z (f x) := by
  obtain ⟨K, hK0, hK⟩ := exists_core_value hD a z hz hzc
  refine exists_clm_of_values R.classSW (fun s v => IsPointValue D.S s.1 a z v)
    (fun _ _ _ _ hv hw => pointValue_add D.S hv hw)
    (fun c _ _ hv => pointValue_smul D.S c hv)
    (fun _ _ _ hv hw => pointValue_unique hv hw) K fun s hs => ?_
  obtain ⟨v, hv, hb⟩ := hK s.1 hs.1
  exact ⟨v, hv, hb.trans (mul_le_mul_of_nonneg_left (weighted_core_le s) hK0)⟩

theorem ordinary_disc (hD : D.Admissible k δb δm) (e : D.E)
    (he : ¬ (D.endData e).spectral.isMain) :
    ∃ f : R.XsOrd →L[ℝ] (ι → ℝ), ∀ x u, R.relSOrd x u → f x = u.2 e 0 := by
  have hk6 : 6 ≤ k := hD.order
  obtain ⟨C, hC, hest⟩ := exists_disc_bound (ι := ι) hk6
  have hm : ordinaryEndModel D δb δm e = none := ordinaryEndModel_bubble e he
  obtain ⟨f, hf⟩ := exists_clm_of_values R.classSOrd
    (fun (u : OrdinaryTuple D) (v : ι → ℝ) => v = u.2 e 0)
    (fun _ _ _ _ hv hw => by rw [hv, hw]; rfl)
    (fun c _ _ hv => by rw [hv]; rfl)
    (fun _ _ _ hv hw => hv.trans hw.symm) C (fun u hu => by
      refine ⟨u.2 e 0, rfl, ?_⟩
      have h1 := hu.2.1 e
      rw [hm] at h1
      refine (hest _ h1.2 h1.1).trans (mul_le_mul_of_nonneg_left ?_ hC)
      have h3 := Finset.single_le_sum
        (f := fun e => match ordinaryEndModel D δb δm e with
          | none => chartSobolevNormVec bubbleDisc k 2 (u.2 e)
          | some _ => endSobolevNormVec (D.endData e).region k (u.2 e))
        (fun e _ => end_term_nonneg u e) (Finset.mem_univ e)
      simp only [hm] at h3
      exact h3.trans (le_add_of_nonneg_left (puncturedNorm_nonneg k u.1)))
  exact ⟨f, hf⟩

theorem weighted_disc (e : D.E) :
    ∃ f : R.XsW →L[ℝ] (ι → ℝ), ∀ x s, R.relSW x s → f x = s.2.1 e := by
  obtain ⟨f, hf⟩ := exists_clm_of_values R.classSW
    (fun (s : SrcTuple D) (v : ι → ℝ) => v = s.2.1 e)
    (fun _ _ _ _ hv hw => by rw [hv, hw]; rfl)
    (fun c _ _ hv => by rw [hv]; rfl)
    (fun _ _ _ hv hw => hv.trans hw.symm) 1 (fun s _ => by
      refine ⟨s.2.1 e, rfl, ?_⟩
      rw [one_mul]
      exact weighted_const_le s e)
  exact ⟨f, hf⟩

theorem ordinary_node (hD : D.Admissible k δb δm) (b : RowNodeBranch D) :
    ∃ f : R.XsOrd →L[ℝ] (ι → ℝ), ∀ x u, R.relSOrd x u →
      b.IsValue (ordinaryTrace D u).1 (ordinaryTrace D u).2 (f x) := by
  cases b with
  | core pt chart mem inCore => exact ordinary_point R hD chart pt mem inCore
  | bubbleEnd e notMain => exact ordinary_disc R hD e notMain

theorem weighted_node (hD : D.Admissible k δb δm) (b : RowNodeBranch D) :
    ∃ f : R.XsW →L[ℝ] (ι → ℝ), ∀ x s, R.relSW x s →
      b.IsValue (weightedTrace D s).1 (weightedTrace D s).2 (f x) := by
  cases b with
  | core pt chart mem inCore => exact weighted_point R hD chart pt mem inCore
  | bubbleEnd e notMain => exact weighted_disc R e

/-! ### 5. Core forms -/

theorem hasCompactSupport_word {F : PlaneCoord → ℝ} (h : HasCompactSupport F) :
    ∀ w : List PlaneCoord, HasCompactSupport (chartWordDeriv w F)
  | [] => h
  | v :: w => (hasCompactSupport_word h w).fderiv_apply ℝ v

theorem word_congr {U : Set PlaneCoord} {f f' : PlaneCoord → ℝ}
    (h : f =ᵐ[volume.restrict U] f') : ∀ (w : List PlaneCoord) (g : PlaneCoord → ℝ),
    chartWeakDerivWord U w f' g → chartWeakDerivWord U w f g
  | [], _, hg => h.trans hg
  | _ :: w, _, ⟨j, hj, hd⟩ => ⟨j, word_congr h w j hj, hd⟩

/-- A function smooth on an open set is of every Sobolev order on a relatively compact part. -/
theorem isChartSobolev_of_smoothOn {U O K : Set PlaneCoord} (hU : IsOpen U) (hO : IsOpen O)
    (hK : IsCompact K) (hUK : U ⊆ K) (hKO : K ⊆ O) {f : PlaneCoord → ℝ}
    (hf : ∀ m : ℕ, ContDiffOn ℝ m f O) (k : ℕ) : IsChartSobolev U k 2 f := by
  obtain ⟨χ, hχ, W, -, hKW, h1⟩ := exists_cutoff hK hO hKO
  set F : PlaneCoord → ℝ := fun y => χ y * f y with hFdef
  have hf' : ContDiffOn ℝ ∞ f O := contDiffOn_infty.2 hf
  have hχs : ContDiff ℝ ∞ χ := contDiff_infty.2 hχ.1
  have hF : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ O
    · exact hχs.contDiffAt.mul (hf'.contDiffAt (hO.mem_nhds hy))
    · have h0 : χ =ᶠ[𝓝 y] 0 := not_mem_tsupport_iff_eventuallyEq.1 (fun h => hy (hχ.2.2 h))
      refine ContDiffAt.congr_of_eventuallyEq (f := fun _ => (0 : ℝ)) contDiffAt_const ?_
      filter_upwards [h0] with z hz
      simp [hFdef, hz]
  have hFc : HasCompactSupport F := hχ.2.1.mul_right
  have hae : f =ᵐ[volume.restrict U] F := by
    refine ae_restrict_of_forall_mem hU.measurableSet fun y hy => ?_
    have h2 : χ y = 1 := h1 (hKW (hUK hy))
    simp [hFdef, h2]
  refine ⟨fun ab => chartWordDeriv (chartDirectionWord ab) F, fun ab _ => ?_⟩
  obtain ⟨hs, hw⟩ := smoothWordWeak hU hF (chartDirectionWord ab)
  exact ⟨word_congr hae _ _ hw,
    (hs.continuous.memℒp_of_hasCompactSupport (hasCompactSupport_word hFc _)).restrict U⟩

theorem coreForm_section (hD : D.Admissible k δb δm) {η : SectionFamily D.A ι}
    (hη : IsCoreForm D η) (m : ℕ) : D.IsPuncturedSobolevSection D.tgt m 2 η := by
  refine ⟨fun a b => ae_restrict_of_ae_restrict_of_subset (fun y hy => hy.1) (hη.1 a b),
    fun a i => ?_⟩
  exact isChartSobolev_of_smoothOn (hD.isOpen_puncturedCore a) (D.S.isOpen_target a)
    (D.S.relCompact_core a).1 (fun y hy => subset_closure hy.1) (D.S.relCompact_core a).2
    (hη.2.1 a i) m

theorem coreForm_zero : IsCoreForm D (0 : SectionFamily D.A ι) := by
  refine ⟨fun a b => Eventually.of_forall fun y => ?_, fun a i m => contDiffOn_const,
    fun e y _ => rfl⟩
  show (0 : ι → ℝ) = Matrix.mulVec _ 0
  rw [Matrix.mulVec_zero]

theorem coreForm_add {η η' : SectionFamily D.A ι} (h : IsCoreForm D η) (h' : IsCoreForm D η') :
    IsCoreForm D (η + η') := by
  refine ⟨fun a b => ?_, fun a i m => (h.2.1 a i m).add (h'.2.1 a i m), fun e y hy => ?_⟩
  · filter_upwards [h.1 a b, h'.1 a b] with y e1 e2
    show η b _ + η' b _ = Matrix.mulVec _ (η a y + η' a y)
    rw [e1, e2, Matrix.mulVec_add]
  · show η _ _ + η' _ _ = 0
    rw [h.2.2 e y hy, h'.2.2 e y hy, add_zero]

theorem coreForm_finiteTerms (L : LinearizedDatum ι) (v : Fin L.r → ι → ℝ) (b : L.E) :
    IsCoreForm L.data (L.finiteTerms v b) :=
  coreForm_add (L.lam_support b)
    (Finset.sum_induction _ (IsCoreForm L.data) (fun _ _ h h' => coreForm_add h h')
      coreForm_zero fun i _ => L.dLam_support i _)

/-! ### 6. The finite dimensional terms -/

/-- The finite dimensional terms as a linear map of the values and the element of `E`. -/
def termLin (L : LinearizedDatum ι) :
    ((Fin L.r → ι → ℝ) × L.E) →ₗ[ℝ] SectionFamily L.data.A ι :=
  L.lam ∘ₗ LinearMap.snd ℝ (Fin L.r → ι → ℝ) L.E +
    ∑ i, L.dLam i ∘ₗ (-(L.proj i)) ∘ₗ LinearMap.proj i ∘ₗ LinearMap.fst ℝ (Fin L.r → ι → ℝ) L.E

theorem termLin_apply (L : LinearizedDatum ι) (p : (Fin L.r → ι → ℝ) × L.E) :
    termLin L p = L.finiteTerms p.1 p.2 := by
  simp [termLin, LinearizedDatum.finiteTerms, LinearMap.sum_apply]

theorem exists_finiteTermMap (L : LinearizedDatum ι) {X Y T : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [AddCommGroup T] [Module ℝ T]
    {rel : Y → T → Prop} {carrier : Set T} {nrm : T → ℝ}
    (h : IsClassRealization Y rel carrier nrm) (view : T → TgtTuple L.data)
    (F : ((Fin L.r → ι → ℝ) × L.E) →ₗ[ℝ] T) (hmem : ∀ p, F p ∈ carrier)
    (hspec : ∀ p η, η + (-1 : ℝ) • F p ∈ carrier → nrm (η + (-1 : ℝ) • F p) = 0 →
      IsFiniteTermImage L p.1 p.2 (view η))
    (cross : Fin L.r → X →L[ℝ] (ι → ℝ)) : Nonempty (FiniteTermMap L rel view cross) := by
  choose y hy using fun p => h.surj (F p) (hmem p)
  have hadd : ∀ p q, y (p + q) = y p + y q := fun p q => by
    have h1 := h.rel_add _ _ _ _ (hy p) (hy q)
    rw [← map_add] at h1
    exact h.unique _ _ _ (hy (p + q)) h1
  have hsmul : ∀ (c : ℝ) p, y (c • p) = c • y p := fun c p => by
    have h1 := h.rel_smul c _ _ (hy p)
    rw [← _root_.map_smul] at h1
    exact h.unique _ _ _ (hy (c • p)) h1
  let g : ((Fin L.r → ι → ℝ) × L.E) →ₗ[ℝ] Y := ⟨⟨y, hadd⟩, hsmul⟩
  let G := LinearMap.toContinuousLinearMap g
  refine ⟨⟨G.comp ((ContinuousLinearMap.pi cross).prodMap (ContinuousLinearMap.id ℝ L.E)),
    fun x b η hη => ?_⟩⟩
  have hη' : rel (y (fun i => cross i x, b)) η := hη
  have hd : rel 0 (η + (-1 : ℝ) • F (fun i => cross i x, b)) := by
    have h1 := h.rel_add _ _ _ _ hη' (h.rel_smul (-1) _ _ (hy (fun i => cross i x, b)))
    rwa [neg_one_smul ℝ (y (fun i => cross i x, b)), add_neg_cancel] at h1
  refine hspec (fun i => cross i x, b) η (h.rep_mem _ _ hd) ?_
  rw [← h.norm_rep _ _ hd, norm_zero]

theorem zero_mem_of_class {T Y : Type} [AddCommGroup T] [Module ℝ T] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {rel : Y → T → Prop} {carrier : Set T} {nrm : T → ℝ}
    (h : IsClassRealization Y rel carrier nrm) : (0 : T) ∈ carrier := by
  obtain ⟨t, ht⟩ := h.exists_rep 0
  have h1 := h.rel_smul 0 0 t ht
  rw [zero_smul, zero_smul] at h1
  exact h.rep_mem _ _ h1

theorem ordinary_terms (L : LinearizedDatum ι) {k : ℕ} {δb δm : ℝ}
    (hD : L.data.Admissible k δb δm) (R : ComparisonRealization L.data k δb δm)
    (cross : Fin L.r → R.XsOrd →L[ℝ] (ι → ℝ)) :
    Nonempty (FiniteTermMap L R.relTOrd (incTgtRep L.data) cross) := by
  have h0 := zero_mem_of_class R.classTOrd
  refine exists_finiteTermMap L R.classTOrd (incTgtRep L.data)
    (LinearMap.prod (termLin L) 0) (fun p => ?_) (fun p η hmem hn => ?_) cross
  · have hc : IsCoreForm L.data (termLin L p) := by
      rw [termLin_apply]
      exact coreForm_finiteTerms L p.1 p.2
    refine ⟨coreForm_section hD hc (k - 1), h0.2.1, fun e => ?_⟩
    filter_upwards [h0.2.2 e, ae_restrict_mem (L.data.endData e).isOpen_collar.measurableSet]
      with y hy hyc
    exact (hc.2.2 e y hyc).trans hy
  · obtain ⟨h1, h2⟩ := incTgtRep_ae_zero_of_ordinaryTgtNorm_eq_zero hD R hmem hn
    have hsnd : (η + (-1 : ℝ) • (LinearMap.prod (termLin L) 0) p).2 = η.2 := by
      funext e y
      simp
    have hinc : (incTgtRep L.data (η + (-1 : ℝ) • (LinearMap.prod (termLin L) 0) p)).2 =
        (incTgtRep L.data η).2 := by
      unfold incTgtRep
      simp only [hsnd]
    refine ⟨fun a => ?_, fun e => ?_⟩
    · filter_upwards [h1 a] with y hy
      have h3 : η.1 a y + (-1 : ℝ) • termLin L p a y = 0 := hy
      rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero, termLin_apply] at h3
      exact h3
    · have h3 := h2 e
      rw [hinc] at h3
      exact h3

theorem weighted_terms (L : LinearizedDatum ι) {k : ℕ} {δb δm : ℝ}
    (hD : L.data.Admissible k δb δm) (R : ComparisonRealization L.data k δb δm)
    (cross : Fin L.r → R.XsW →L[ℝ] (ι → ℝ)) :
    Nonempty (FiniteTermMap L R.relTW (fun η => η) cross) := by
  have h0 := zero_mem_of_class R.classTW
  refine exists_finiteTermMap L R.classTW (fun η => η)
    (LinearMap.prod (termLin L) 0) (fun p => ?_) (fun p η hmem hn => ?_) cross
  · have hc : IsCoreForm L.data (termLin L p) := by
      rw [termLin_apply]
      exact coreForm_finiteTerms L p.1 p.2
    refine ⟨coreForm_section hD hc (k - 1), h0.2.1, fun e => ?_⟩
    filter_upwards [h0.2.2 e, ae_restrict_mem (L.data.endData e).isOpen_collar.measurableSet]
      with y hy hyc
    exact (hc.2.2 e y hyc).trans hy
  · obtain ⟨h1, h2⟩ := tgtSections_ae_zero_of_tgtNorm_eq_zero hD hmem hn
    refine ⟨fun a => ?_, fun e => ?_⟩
    · filter_upwards [h1 a] with y hy
      have h3 : η.1 a y + (-1 : ℝ) • termLin L p a y = 0 := hy
      rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero, termLin_apply] at h3
      exact h3
    · filter_upwards [h2 e] with y hy
      have h3 : η.2 e y + (-1 : ℝ) • (0 : ι → ℝ) = 0 := hy
      rwa [smul_zero, add_zero] at h3

/-! ### 7. The statement -/

/-- Both rows carry bounded point evaluations and the finite dimensional terms (Pardon B.5.2). -/
theorem proved : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : LinearizedDatum ι) (k : ℕ)
    (δb δm : ℝ), L.data.Admissible k δb δm → L.endDecay →
    ∀ R : ComparisonRealization L.data k δb δm, ConstrainedRowsExist L k δb δm R := by
  intro ι _ _ L k δb δm hD _ R I _ n
  refine ⟨?_, ?_, fun cross => ordinary_terms L hD R cross,
    fun cross => weighted_terms L hD R cross⟩
  · have hmark := fun p (hp : p.pt ∈ L.data.coreSurf) =>
      ordinary_point R hD (MarkedPoint.chart p) (MarkedPoint.pt p) (MarkedPoint.mem p) hp
    choose ev hev using fun j => hmark (L.mark j) (L.mark_mem_core j)
    choose evc hevc using fun i => hmark (L.crossing i) (L.crossing_mem_core i)
    choose plus hplus using fun i => ordinary_node R hD (n i).plus
    choose minus hminus using fun i => ordinary_node R hD (n i).minus
    refine ⟨{ marks := { ev := ev, eval := ?_, evCross := evc, evalCross := ?_ },
              plus := plus, minus := minus, plus_spec := hplus, minus_spec := hminus }⟩
    · rintro j x s ⟨u, hu, rfl⟩
      exact hev j x u hu
    · rintro i x s ⟨u, hu, rfl⟩
      exact hevc i x u hu
  · have hmark := fun p (hp : p.pt ∈ L.data.coreSurf) =>
      weighted_point R hD (MarkedPoint.chart p) (MarkedPoint.pt p) (MarkedPoint.mem p) hp
    choose ev hev using fun j => hmark (L.mark j) (L.mark_mem_core j)
    choose evc hevc using fun i => hmark (L.crossing i) (L.crossing_mem_core i)
    choose plus hplus using fun i => weighted_node R hD (n i).plus
    choose minus hminus using fun i => weighted_node R hD (n i).minus
    refine ⟨{ marks := { ev := ev, eval := ?_, evCross := evc, evalCross := ?_ },
              plus := plus, minus := minus, plus_spec := hplus, minus_spec := hminus }⟩
    · rintro j x s ⟨u, hu, rfl⟩
      exact hev j x u hu
    · rintro i x s ⟨u, hu, rfl⟩
      exact hevc i x u hu

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Evaluations

end
