import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.InteriorEstimate
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionPoint.Basic
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.Sections
import ImplicitAtlas.Impl.Full.EL.PuncturedTargetRegression.Vanishing

/-!
# Core Point Evaluation and Finite-Dimensional Constraint for Weighted Model

Constructs the finite-dimensional constraint space `CodimSpace`, the bounded linear map
`codimConstraint : SrcTuple A.dummyData →ₗ[ℝ] CodimSpace` cutting out `FrozenSubspace w p`
inside `srcSections A.dummyData g.D.k g.D.δ (1 / 2)`, proves `codim_bound`, and establishes
the reverse kernel implication (`srcNorm (s - A.srcMap w ξ) = 0 → codimConstraint s = 0`).
-/

noncomputable section

open scoped Manifold ContDiff Topology ENNReal BigOperators
open MeasureTheory Set Metric Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.InteriorEstimate (interiorChartEstimate)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart (localChartAnalysis)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionPoint
  (pointValue_add pointValue_smul)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
  (endVec_zero endVec_add endVec_smul srcEndExpr_zero srcEndExpr_add srcEndExpr_smul)
open ImplicitAtlas.Impl.Full.EL.PuncturedTargetRegression
  (ae_zero_of_chartSobolevNormVec_eq_zero)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

section Geometry

variable {I : Context} {g : G I} {p : g.D.P}

lemma isOpen_excisedSurf_compl (hg : g.Good) (hp : p ∈ g.D.Ω) :
    @IsOpen (g.D.Riem p) _ (modelWeightedAtlasData hg hp).dummyData.coreSurf := by
  let A := modelWeightedAtlasData hg hp
  let D := A.dummyData
  letI : TopologicalSpace D.Surf := inferInstanceAs (TopologicalSpace (g.D.Riem p))
  have hclosed : IsClosed D.excisedSurf := by
    refine isClosed_iUnion_of_finite fun e => ?_
    have hcomp : IsCompact ((D.S.chart (D.endData e).chartIdx).symm '' (D.endData e).excised) := by
      have hc : IsCompact (D.endData e).excised := (D.endData e).isCompact_excised
      have hcont : ContinuousOn (D.S.chart (D.endData e).chartIdx).symm (D.endData e).excised := by
        have hsub : (D.endData e).excised ⊆ (D.S.chart (D.endData e).chartIdx).target :=
          (D.endData e).excised_sub
        exact (A.contMDiffOn_symm _).continuousOn.mono hsub
      exact hc.image_of_continuousOn hcont
    haveI : T2Space D.Surf := (g.D.norm p).surface.hausdorff
    exact hcomp.isClosed
  exact hclosed.isOpen_compl

lemma isOpen_puncturedTarget_model (hg : g.Good) (hp : p ∈ g.D.Ω) (a : ModelChart g p) :
    IsOpen ((modelWeightedAtlasData hg hp).dummyData.puncturedTarget a) := by
  let A := modelWeightedAtlasData hg hp
  have hcont : ContinuousOn (A.S.chart a).symm (A.S.chart a).target :=
    (A.contMDiffOn_symm a).continuousOn
  exact hcont.isOpen_inter_preimage (A.S.isOpen_target a) (isOpen_excisedSurf_compl hg hp)

lemma isOpen_puncturedCore_model (hg : g.Good) (hp : p ∈ g.D.Ω) (a : ModelChart g p) :
    IsOpen ((modelWeightedAtlasData hg hp).dummyData.puncturedCore a) := by
  let A := modelWeightedAtlasData hg hp
  have hsub : A.S.core a ⊆ (A.S.chart a).target := subset_closure.trans (A.S.relCompact_core a).2
  have hcont : ContinuousOn (A.S.chart a).symm (A.S.core a) :=
    (A.contMDiffOn_symm a).continuousOn.mono hsub
  exact hcont.isOpen_inter_preimage (A.S.isOpen_core a) (isOpen_excisedSurf_compl hg hp)

lemma isOpen_puncturedOverlap_model (hg : g.Good) (hp : p ∈ g.D.Ω) (a b : ModelChart g p) :
    IsOpen ((modelWeightedAtlasData hg hp).dummyData.puncturedOverlap a b) := by
  let A := modelWeightedAtlasData hg hp
  have hsub : A.S.overlap a b ⊆ (A.S.chart a).target := fun _ hy => hy.1
  have hcont : ContinuousOn (A.S.chart a).symm (A.S.overlap a b) :=
    (A.contMDiffOn_symm a).continuousOn.mono hsub
  exact hcont.isOpen_inter_preimage (A.openOverlaps a b) (isOpen_excisedSurf_compl hg hp)

lemma exponent_two : IsSobolevExponent 2 := ⟨by norm_num, by simp⟩

lemma pointwise_two {k : ℕ} (hk : 6 ≤ k) : ChartSobolevPointwiseCondition k 0 2 := by
  have h : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  unfold ChartSobolevPointwiseCondition
  rw [h2, Nat.cast_zero, sub_zero]
  linarith

lemma punctured_change_model (hg : g.Good) (hp : p ∈ g.D.Ω)
    {s : SectionFamily (ModelChart g p) (G.UnitFrame (I := I))}
    (hs : (modelWeightedAtlasData hg hp).dummyData.IsPuncturedCompatible
      (modelWeightedAtlasData hg hp).src s)
    (a b : ModelChart g p) (z : g.D.Riem p)
    (hzc : z ∈ (modelWeightedAtlasData hg hp).dummyData.coreSurf)
    (v : I.R) (hv : IsPointValue (modelWeightedAtlasData hg hp).S s a z v)
    (hzb : z ∈ ((modelWeightedAtlasData hg hp).S.chart b).source) :
    IsPointValue (modelWeightedAtlasData hg hp).S s b z
      (((modelWeightedAtlasData hg hp).src.trans a b z).mulVec v) := by
  let A := modelWeightedAtlasData hg hp
  let D := A.dummyData
  obtain ⟨hza, F, V₀, hV₀, hxV₀, _, hFc₀, hae₀, hFx⟩ := hv
  set V := V₀ ∩ D.puncturedTarget a
  have hV : IsOpen V := hV₀.inter (isOpen_puncturedTarget_model hg hp a)
  have hxV : D.S.chart a z ∈ V := by
    refine ⟨hxV₀, (D.S.chart a).map_source hza, ?_⟩
    rw [(D.S.chart a).left_inv hza]
    exact hzc
  have hFc : ContinuousOn F V := hFc₀.mono inter_subset_left
  have hae : s a =ᵐ[volume.restrict V] F :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left hae₀
  set φ : PlaneCoord → PlaneCoord := fun w => D.S.chart a ((D.S.chart b).symm w)
  set O : Set PlaneCoord := ((D.S.chart b).symm.trans (D.S.chart a)).source
  have hO : IsOpen O := A.openOverlaps b a
  have hφc : ContinuousOn φ O := (A.smoothAtlas 0 b a).continuousOn
  set W : Set PlaneCoord := O ∩ φ ⁻¹' V
  have hW : IsOpen W := hφc.isOpen_inter_preimage hO hV
  have hWm : ∀ w ∈ W, w ∈ (D.S.chart b).target ∧ (D.S.chart b).symm w ∈ (D.S.chart a).source :=
    fun w hw => ⟨hw.1.1, hw.1.2⟩
  have hxa : φ (D.S.chart b z) = D.S.chart a z := by
    change D.S.chart a ((D.S.chart b).symm (D.S.chart b z)) = D.S.chart a z
    rw [(D.S.chart b).left_inv hzb]
  have hbz : D.S.chart b z ∈ W := by
    refine ⟨⟨(D.S.chart b).map_source hzb, ?_⟩, ?_⟩
    · show (D.S.chart b).symm (D.S.chart b z) ∈ (D.S.chart a).source
      rw [(D.S.chart b).left_inv hzb]; exact hza
    · show φ (D.S.chart b z) ∈ V
      rw [hxa]; exact hxV
  set G : PlaneCoord → I.R := fun w => (A.src.trans a b ((D.S.chart b).symm w)).mulVec (F (φ w))
  set E : Set PlaneCoord := ((D.S.chart a).symm.trans (D.S.chart b)).source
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
    have hentry : ∀ j, ContinuousOn (fun w => A.src.trans a b ((D.S.chart b).symm w) i j) W := by
      intro j
      have h0 : ContDiffOn ℝ ((0 : ℕ) : ℕ)
          (fun y => fun i j => A.src.trans a b ((D.S.chart a).symm y) i j) E := A.smoothSrc 0 a b
      have h1 : ContinuousOn (fun y => A.src.trans a b ((D.S.chart a).symm y) i j) E :=
        continuousOn_pi.1 (continuousOn_pi.1 h0.continuousOn i) j
      refine (h1.comp (hφc.mono inter_subset_left) hmapE).congr fun w hw => ?_
      show A.src.trans a b ((D.S.chart b).symm w) i j =
        A.src.trans a b ((D.S.chart a).symm (D.S.chart a ((D.S.chart b).symm w))) i j
      rw [(D.S.chart a).left_inv (hWm w hw).2]
    have hF' : ∀ j, ContinuousOn (fun w => F (φ w) j) W := fun j =>
      continuousOn_pi.1 (hFc.comp (hφc.mono inter_subset_left) fun w hw => hw.2) j
    show ContinuousOn (fun w => ∑ j, A.src.trans a b ((D.S.chart b).symm w) i j * F (φ w) j) W
    exact continuousOn_finset_sum _ fun j _ => (hentry j).mul (hF' j)
  have hsub : W ⊆ D.puncturedOverlap b a := by
    intro w hw
    refine ⟨hw.1, ?_⟩
    have h2 : (D.S.chart a).symm (φ w) ∉ D.excisedSurf := hw.2.2.2
    change (D.S.chart a).symm (D.S.chart a ((D.S.chart b).symm w)) ∉ D.excisedSurf at h2
    rwa [(D.S.chart a).left_inv (hWm w hw).2] at h2
  have hcompat : ∀ᵐ w ∂(volume.restrict W),
      s b w = (A.src.trans a b ((D.S.chart b).symm w)).mulVec (s a (φ w)) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hs b a),
      ae_restrict_mem hW.measurableSet] with w h hw
    have hb : (D.S.chart b).symm w ∈ (D.S.chart b).source := (D.S.chart b).map_target hw.1.1
    have ha : (D.S.chart b).symm w ∈ (D.S.chart a).source := hw.1.2
    change s b w = (A.src.trans a b ((D.S.chart b).symm w)).mulVec (s a (D.S.chart a ((D.S.chart b).symm w)))
    rw [h, Matrix.mulVec_mulVec, A.src.trans_comp b a b _ hb ha hb, A.src.trans_self b _ hb,
      Matrix.one_mulVec]
  have hnull : ∀ᵐ w ∂(volume.restrict W), s a (φ w) = F (φ w) := by
    set N : Set PlaneCoord := {y | ¬(y ∈ V → s a y = F y)}
    have hN0 : volume N = 0 := ae_iff.1 ((ae_restrict_iff' hV.measurableSet).1 hae)
    set ψ : PlaneCoord → PlaneCoord := fun y => D.S.chart b ((D.S.chart a).symm y)
    have hψd : DifferentiableOn ℝ ψ (N ∩ E) :=
      ((A.smoothAtlas 1 a b).differentiableOn (by norm_num)).mono inter_subset_right
    have himg : volume (ψ '' (N ∩ E)) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hψd
        (measure_mono_null inter_subset_left hN0)
    rw [ae_restrict_iff' hW.measurableSet, ae_iff]
    refine measure_mono_null ?_ himg
    intro w hw
    obtain ⟨hwW, hne⟩ := Classical.not_imp.1 hw
    refine ⟨φ w, ⟨fun h => hne (h hwW.2), hmapE hwW⟩, ?_⟩
    show D.S.chart b ((D.S.chart a).symm (D.S.chart a ((D.S.chart b).symm w))) = w
    rw [(D.S.chart a).left_inv (hWm w hwW).2, (D.S.chart b).right_inv (hWm w hwW).1]
  refine ⟨hzb, G, W, hW, hbz, fun w hw => hw.1.1, hGc, ?_, ?_⟩
  · filter_upwards [hcompat, hnull] with w h1 h2
    rw [h1, h2]
  · show (A.src.trans a b ((D.S.chart b).symm (D.S.chart b z))).mulVec (F (φ (D.S.chart b z))) =
      (A.src.trans a b z).mulVec v
    rw [(D.S.chart b).left_inv hzb, hxa]
    exact congrArg _ hFx

lemma exists_core_value_model (hg : g.Good) (hp : p ∈ g.D.Ω)
    (a : ModelChart g p) (z : g.D.Riem p)
    (hz : z ∈ ((modelWeightedAtlasData hg hp).S.chart a).source)
    (hzc : z ∈ (modelWeightedAtlasData hg hp).dummyData.coreSurf) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : SectionFamily (ModelChart g p) (G.UnitFrame (I := I)),
      (modelWeightedAtlasData hg hp).dummyData.IsPuncturedSobolevSection
        (modelWeightedAtlasData hg hp).src g.D.k 2 s →
      ∃ v : I.R, IsPointValue (modelWeightedAtlasData hg hp).S s a z v ∧
        ‖v‖ ≤ K * (modelWeightedAtlasData hg hp).dummyData.puncturedSobolevNorm g.D.k 2 s := by
  let A := modelWeightedAtlasData hg hp
  let D := A.dummyData
  have hk6 : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  obtain ⟨c, hzc', hxc⟩ := D.puncturedCore_cover hzc
  set x := D.S.chart c z
  set U := D.puncturedCore c
  have hU : IsOpen U := isOpen_puncturedCore_model hg hp c
  have hUt : U ⊆ (D.S.chart c).target := fun y hy =>
    (subset_closure.trans (D.S.relCompact_core c).2) hy.1
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hxc)
  set V := Metric.ball x r
  have hcl : closure V ⊆ Metric.closedBall x r := Metric.closure_ball_subset_closedBall
  have hVc : IsChartRelCompact V U :=
    ⟨(isCompact_closedBall x r).of_isClosed_subset isClosed_closure hcl, hcl.trans hball⟩
  obtain ⟨C, hC, hest⟩ :=
    interiorChartEstimate U hU g.D.k 0 2 exponent_two (pointwise_two hk6) V Metric.isOpen_ball hVc
  set M : Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ := A.src.trans c a z
  set L : I.R →L[ℝ] I.R := LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)
  refine ⟨‖L‖ * C, mul_nonneg (norm_nonneg _) hC.le, fun s hs => ?_⟩
  obtain ⟨hcomp, hsob⟩ := hs
  have hrep : ∀ i : G.UnitFrame (I := I), ∃ G : PlaneCoord → ℝ,
      ContDiffOn ℝ ((0 : ℕ) : ℕ) G U ∧ (fun y => s c y i) =ᵐ[volume.restrict U] G := fun i =>
    localChartAnalysis.2.2.2.2 U hU g.D.k 0 2 exponent_two (pointwise_two hk6) _ (hsob c i)
  choose G hGc hGae using hrep
  set F : PlaneCoord → I.R := fun y i => G i y
  have hFc : ContinuousOn F U := continuousOn_pi.2 fun i => (hGc i).continuousOn
  have hFae : s c =ᵐ[volume.restrict U] F := by
    filter_upwards [eventually_all.2 hGae] with y hy
    exact funext hy
  have hvc : IsPointValue D.S s c z (F x) := ⟨hzc', F, U, hU, hxc, hUt, hFc, hFae, rfl⟩
  refine ⟨M.mulVec (F x), punctured_change_model hg hp hcomp c a z hzc _ hvc hz, ?_⟩
  have hnorm0 : 0 ≤ D.puncturedSobolevNorm g.D.k 2 s :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hFx : ‖F x‖ ≤ C * D.puncturedSobolevNorm g.D.k 2 s := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC.le hnorm0)]
    intro i
    obtain ⟨hGs, -, hGn⟩ := (localChartAnalysis.2.2.2.1 U hU g.D.k 2 exponent_two).2.1 _ _
      (hGae i) (hsob c i)
    have hxV : x ∈ closure V := subset_closure (Metric.mem_ball_self hr)
    refine ((hest (G i) hGs (hGc i) x hxV).1).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    rw [← hGn]
    refine le_trans (Finset.single_le_sum (f := fun i => chartSobolevNorm U g.D.k 2 fun y => s c y i)
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)) ?_
    exact Finset.single_le_sum
      (f := fun a => chartSobolevNormVec (D.puncturedCore a) g.D.k 2 (s a))
      (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ c)
  calc ‖M.mulVec (F x)‖ = ‖L (F x)‖ := rfl
    _ ≤ ‖L‖ * ‖F x‖ := L.le_opNorm _
    _ ≤ ‖L‖ * (C * D.puncturedSobolevNorm g.D.k 2 s) := mul_le_mul_of_nonneg_left hFx (norm_nonneg _)
    _ = ‖L‖ * C * D.puncturedSobolevNorm g.D.k 2 s := (mul_assoc _ _ _).symm

lemma mem_coreSurf_of_mem_core (hg : g.Good) (hp : p ∈ g.D.Ω)
    {x : g.D.Riem p} (hx : (g.D.norm p).ν x ∈ g.c.core p) :
    x ∈ (modelWeightedAtlasData hg hp).dummyData.coreSurf := by
  intro hexc
  obtain ⟨e, z, hz, hzx⟩ := mem_iUnion.mp hexc
  have hz_norm : ‖z‖ ≤ Real.exp (-2) := by
    simpa [modelWeightedAtlasData, WeightedAtlasData.dummyData, WeightedAtlasData.toData,
      WeightedEndGeom.toCylindricalEnd, modelEndGeom, Metric.mem_closedBall, dist_zero_right] using hz
  have hz_lt1 : ‖z‖ < 1 := lt_of_le_of_lt hz_norm (Real.exp_lt_one_iff.mpr (by norm_num))
  have hz_disk : z ∈ disk 1 := by simpa [disk, Metric.mem_ball, dist_zero_right] using hz_lt1
  have hν : (g.D.norm p).ν x = g.c.pair p e.1.1 (if e.1.2 then (planeToC z, 0) else (0, planeToC z)) := by
    rw [← hzx]
    exact nodeDiscMap_nu hg hp e hz_disk
  apply hx
  refine ⟨e.1.1, if e.1.2 then (planeToC z, 0) else (0, planeToC z), ?_, hν.symm⟩
  cases e.1.2 <;> simp [ann, e.2, ← Complex.norm_eq_abs, norm_planeToC, hz_lt1]

lemma tip_mem_core_disk (hg : g.Good) (hp : p ∈ g.D.Ω) (i : Fin g.D.S.stab.ℓ) :
    ∃ l : Fin g.c.m, ∃ z ∈ (modelWeightedAtlasData hg hp).dummyData.puncturedCore (.inl l),
      g.c.pos p l z = g.tip p i := by
  obtain ⟨l, z, hz, _, hpos⟩ :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails.tip_const hg i
  have hcore : g.tip p i ∈ g.c.core p := (hg.2.1.2 p hp).2.2.2.2.2.2.2 (Fin.natAdd I.n i)
  refine ⟨l, z, ⟨hz, ?_⟩, (hpos p hp).symm⟩
  change g.c.patch p l z ∈ (modelWeightedAtlasData hg hp).dummyData.coreSurf
  apply mem_coreSurf_of_mem_core hg hp
  change g.c.pos p l z ∈ g.c.core p
  rw [← hpos p hp]
  exact hcore

end Geometry

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim
