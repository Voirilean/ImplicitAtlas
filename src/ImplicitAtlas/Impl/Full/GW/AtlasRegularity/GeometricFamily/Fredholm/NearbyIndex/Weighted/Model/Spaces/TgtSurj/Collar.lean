import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtSurj.EndRep

/-!
# Collar Compatibility between Core and End Representatives

Proves that `endToDisc` maps each collar strip into the corresponding punctured core and admits
a local smooth inverse on small balls, yielding pointwise collar compatibility between `coreRep`
and `endRep`.
-/

noncomputable section
open scoped Manifold ContDiff Topology ENNReal BigOperators
open MeasureTheory Set Metric Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtSurj

set_option maxHeartbeats 2000000
set_option maxRecDepth 2000

lemma endToDisc_mem_puncturedCore {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (e : NodeEnd g p) {y : PlaneCoord}
    (hy : y ∈ ((modelWeightedAtlasData hg hp).dummyData.endData e).collar) :
    endToDisc y ∈ (modelWeightedAtlasData hg hp).dummyData.puncturedCore (.inr (.inl e)) := by
  let A := modelWeightedAtlasData hg hp
  have hy1 : 1 < y 1 := by
    simpa [WeightedAtlasData.dummyData, modelWeightedAtlasData, modelEndGeom,
      WeightedEndGeom.toCylindricalEnd, EndDirection.region, CylinderRegion.collarStrip,
      CylinderRegion.distance, sub_pos] using hy.1
  have hy2 : y 1 < 2 := by
    have h := hy.2
    simp only [WeightedAtlasData.dummyData, modelWeightedAtlasData, modelEndGeom,
      WeightedEndGeom.toCylindricalEnd, EndDirection.region, CylinderRegion.collarStrip,
      CylinderRegion.distance] at h
    linarith
  refine ⟨?_, ?_⟩
  · change endToDisc y ∈ disk (Real.exp (-1 / 8))
    simp only [disk, Metric.mem_ball, dist_zero_right, norm_endToDisc, Real.exp_lt_exp]
    linarith
  · rintro ⟨_, ⟨e', rfl⟩, z, hz_exc, hz_eq⟩
    by_cases he : e' = e
    · subst e'
      have hz_disk : z ∈ disk 1 := (A.endGeom e).excised_sub hz_exc
      have hy_disk : endToDisc y ∈ disk 1 := (A.endGeom e).change_mem y hy
      have hz_eq' : z = endToDisc y := by
        have h1 := congrArg (nodeDiscChart hg hp e) hz_eq
        change (nodeDiscChart hg hp e) ((nodeDiscChart hg hp e).symm z) =
          (nodeDiscChart hg hp e) ((nodeDiscChart hg hp e).symm (endToDisc y)) at h1
        rw [(nodeDiscChart hg hp e).right_inv hz_disk, (nodeDiscChart hg hp e).right_inv hy_disk] at h1
        exact h1
      rw [hz_eq'] at hz_exc
      have hnorm : ‖endToDisc y‖ ≤ Real.exp (-2) := by
        change endToDisc y ∈ Metric.closedBall (0 : PlaneCoord) (Real.exp (-2)) at hz_exc
        simpa [Metric.mem_closedBall, dist_zero_right] using hz_exc
      rw [norm_endToDisc, Real.exp_le_exp] at hnorm
      linarith
    · refine Set.disjoint_left.mp (modelEndGeom_ends_disjoint hg hp he)
        ⟨z, Or.inl hz_exc, rfl⟩ ?_
      change ((modelWeightedAtlasData hg hp).dummyData.S.chart
        ((modelWeightedAtlasData hg hp).dummyData.endData e').chartIdx).symm z ∈ _
      rw [hz_eq]
      exact ⟨endToDisc y, Or.inr ⟨y, hy, rfl⟩, rfl⟩

private lemma abs_coord_zero_le_norm (v : PlaneCoord) : |v 0| ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq]
  have h : |v 0| ^ 2 ≤ ∑ i : Fin 2, ‖v i‖ ^ 2 := by
    rw [Fin.sum_univ_two, Real.norm_eq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact (Real.sqrt_sq (abs_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt h)

lemma hasSmoothChartInverse_endToDisc_ball (y₀ : PlaneCoord) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 4) :
    HasSmoothChartInverse (Metric.ball y₀ ρ) endToDisc := by
  let c : ℂ := Complex.exp (endExpArg y₀)
  have hc_ne : c ≠ 0 := Complex.exp_ne_zero _
  let H : Set PlaneCoord := {w | 0 < (c⁻¹ * planeToC w).re}
  have hH_open : IsOpen H :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_const.mul planeToC.continuous))
  let Ψ : PlaneCoord → PlaneCoord := fun w =>
    y₀ + !₂[-(Complex.log (c⁻¹ * planeToC w)).im / (2 * Real.pi),
            -(Complex.log (c⁻¹ * planeToC w)).re]
  have hΨ_cd : ∀ r : ℕ, ContDiffOn ℝ r Ψ H := fun r => by
    have hmul : ContDiffOn ℝ r (fun w : PlaneCoord => c⁻¹ * planeToC w) H :=
      ((contDiff_const.mul planeToC.contDiff).of_le le_top).contDiffOn
    have hlog : ContDiffOn ℝ r (fun w : PlaneCoord => Complex.log (c⁻¹ * planeToC w)) H := by
      intro w hw
      have hmem : c⁻¹ * planeToC w ∈ Complex.slitPlane := Or.inl hw
      have hlog_c : ContDiffAt ℂ r Complex.log (c⁻¹ * planeToC w) := Complex.contDiffAt_log hmem
      exact (hlog_c.restrict_scalars ℝ).contDiffWithinAt.comp w (hmul w hw) (Set.mapsTo_univ _ _)
    have hre : ContDiffOn ℝ r (fun w => -(Complex.log (c⁻¹ * planeToC w)).re) H :=
      (Complex.reCLM.contDiff.comp_contDiffOn hlog).neg
    have him : ContDiffOn ℝ r (fun w => -(Complex.log (c⁻¹ * planeToC w)).im / (2 * Real.pi)) H :=
      ((Complex.imCLM.contDiff.comp_contDiffOn hlog).neg).div_const _
    have hpair : ContDiffOn ℝ r
        (fun w => !₂[-(Complex.log (c⁻¹ * planeToC w)).im / (2 * Real.pi),
                     -(Complex.log (c⁻¹ * planeToC w)).re]) H := by
      have heq : (fun w : PlaneCoord =>
          !₂[-(Complex.log (c⁻¹ * planeToC w)).im / (2 * Real.pi),
             -(Complex.log (c⁻¹ * planeToC w)).re]) =
          fun w => (-(Complex.log (c⁻¹ * planeToC w)).im / (2 * Real.pi)) • planeDir 0 +
            (-(Complex.log (c⁻¹ * planeToC w)).re) • planeDir 1 := by
        funext w; ext i; fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply]
      rw [heq]
      exact (him.smul contDiffOn_const).add (hre.smul contDiffOn_const)
    exact contDiffOn_const.add hpair
  have hleft : ∀ y ∈ Metric.ball y₀ ρ, Ψ (endToDisc y) = y := fun y hy => by
    have hdist : ‖y - y₀‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have h0 : |y 0 - y₀ 0| < 1 / 4 := lt_of_lt_of_le
      (lt_of_le_of_lt (by simpa [PiLp.sub_apply] using abs_coord_zero_le_norm (y - y₀)) hdist) hρ
    have harg : c⁻¹ * planeToC (endToDisc y) = Complex.exp (endExpArg (y - y₀)) := by
      rw [planeToC_endToDisc_eq_exp, map_sub, Complex.exp_sub, div_eq_inv_mul]
    have him_lo : -Real.pi < (endExpArg (y - y₀)).im := by
      simp only [endExpArg_im, PiLp.sub_apply]
      nlinarith [(abs_lt.mp h0).2, Real.pi_pos]
    have him_hi : (endExpArg (y - y₀)).im ≤ Real.pi := by
      simp only [endExpArg_im, PiLp.sub_apply]
      nlinarith [(abs_lt.mp h0).1, Real.pi_pos]
    have hlog_eq : Complex.log (c⁻¹ * planeToC (endToDisc y)) = endExpArg (y - y₀) := by
      rw [harg]; exact Complex.log_exp him_lo him_hi
    ext i; fin_cases i
    · change y₀ 0 + (-(Complex.log (c⁻¹ * planeToC (endToDisc y))).im / (2 * Real.pi)) = y 0
      rw [hlog_eq, endExpArg_im, PiLp.sub_apply]
      have hpi : (2 * Real.pi) ≠ 0 := by positivity
      field_simp [hpi]
    · change y₀ 1 + -(Complex.log (c⁻¹ * planeToC (endToDisc y))).re = y 1
      rw [hlog_eq, endExpArg_re, PiLp.sub_apply]
      ring
  have hright : ∀ w ∈ H, endToDisc (Ψ w) = w := fun w hw => by
    apply planeToC.injective
    rw [planeToC_endToDisc_eq_exp]
    have hw' : 0 < (c⁻¹ * planeToC w).re := hw
    have hne : c⁻¹ * planeToC w ≠ 0 := fun h0 => by
      have : (c⁻¹ * planeToC w).re = 0 := by rw [h0]; rfl
      linarith
    have harg : endExpArg (Ψ w) = endExpArg y₀ + Complex.log (c⁻¹ * planeToC w) := by
      apply Complex.ext
      · simp [Ψ, endExpArg_re]
      · simp only [Ψ, endExpArg_im, PiLp.add_apply, Matrix.cons_val_zero, Complex.add_im]
        have hpi : (2 * Real.pi) ≠ 0 := by positivity
        field_simp [hpi]
        ring
    rw [harg, Complex.exp_add, Complex.exp_log hne]
    change c * (c⁻¹ * planeToC w) = planeToC w
    rw [← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
  have hmaps_H : ∀ y ∈ Metric.ball y₀ ρ, endToDisc y ∈ H := fun y hy => by
    have hdist : ‖y - y₀‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have h0 : |y 0 - y₀ 0| < 1 / 4 := lt_of_lt_of_le
      (lt_of_le_of_lt (by simpa [PiLp.sub_apply] using abs_coord_zero_le_norm (y - y₀)) hdist) hρ
    have harg : c⁻¹ * planeToC (endToDisc y) = Complex.exp (endExpArg (y - y₀)) := by
      rw [planeToC_endToDisc_eq_exp, map_sub, Complex.exp_sub, div_eq_inv_mul]
    show 0 < (c⁻¹ * planeToC (endToDisc y)).re
    rw [harg, Complex.exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    simp only [endExpArg_im, PiLp.sub_apply, mem_Ioo]
    exact ⟨by nlinarith [(abs_lt.mp h0).2, Real.pi_pos],
           by nlinarith [(abs_lt.mp h0).1, Real.pi_pos]⟩
  have himg : endToDisc '' Metric.ball y₀ ρ = H ∩ Ψ ⁻¹' Metric.ball y₀ ρ := by
    ext w; constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hmaps_H y hy, by simpa [hleft y hy] using hy⟩
    · rintro ⟨hwH, hwB⟩
      exact ⟨Ψ w, hwB, hright w hwH⟩
  refine ⟨by rw [himg]; exact (hΨ_cd 0).continuousOn.isOpen_inter_preimage hH_open Metric.isOpen_ball,
    Ψ, fun r => (hΨ_cd r).mono (by rw [himg]; exact Set.inter_subset_left), hleft⟩

lemma collar_compat_pointwise {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {t : TgtTuple (modelWeightedAtlasData hg hp).dummyData}
    (ht : t ∈ tgtSections (modelWeightedAtlasData hg hp).dummyData g.D.k g.D.δ (1 / 2))
    {coreRep : (modelWeightedAtlasData hg hp).A → PlaneCoord → I.R}
    (hcore_cont : ∀ a, ContinuousOn (coreRep a)
      ((modelWeightedAtlasData hg hp).dummyData.puncturedCore a))
    (hcore_ae : ∀ a, t.1 a =ᵐ[volume.restrict
      ((modelWeightedAtlasData hg hp).dummyData.puncturedCore a)] coreRep a)
    {endRep : NodeEnd g p → PlaneCoord → I.R}
    (hend_cont : ∀ e, ContinuousOn (endRep e)
      ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip)
    (hend_ae : ∀ e, t.2 e =ᵐ[volume.restrict
      ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip] endRep e)
    (e : NodeEnd g p) {y : PlaneCoord}
    (hy : y ∈ ((modelWeightedAtlasData hg hp).dummyData.endData e).collar) :
    coreRep (.inr (.inl e)) (endToDisc y) = (nodeTgtFrame g e.1.1 y).mulVec (endRep e y) := by
  let A := modelWeightedAtlasData hg hp
  let D := A.dummyData
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp (D.endData e).isOpen_collar y hy
  let ρ := min (1 / 4) r₀
  have hρ0 : 0 < ρ := lt_min (by norm_num) hr₀
  have hB_sub : Metric.ball y ρ ⊆ (D.endData e).collar :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans hball
  have hB_strip : Metric.ball y ρ ⊆ (D.endData e).region.strip :=
    hB_sub.trans (D.endData e).collar_sub
  let G : PlaneCoord → I.R := fun z => (nodeTgtFrame g e.1.1 z).mulVec (endRep e z)
  have hG_cont : ContinuousOn G (Metric.ball y ρ) := by
    have hM : ContinuousOn (nodeTgtFrame g e.1.1) (Metric.ball y ρ) :=
      (nodeTgtFrame_contDiff g e.1.1).continuous.continuousOn
    refine continuousOn_pi.mpr fun i => ?_
    simp only [G, Matrix.mulVec, dotProduct]
    exact continuousOn_finset_sum _ fun j _ =>
      ((continuousOn_pi.mp (continuousOn_pi.mp hM i) j)).mul
        ((continuousOn_pi.mp (hend_cont e) j).mono hB_strip)
  have hcompat : (fun z => t.1 (.inr (.inl e)) (endToDisc z)) =ᵐ[volume.restrict (Metric.ball y ρ)] G := by
    have h1 := ae_restrict_of_ae_restrict_of_subset hB_sub (ht.2.2 e)
    have h2 := ae_restrict_of_ae_restrict_of_subset hB_strip (hend_ae e)
    filter_upwards [h1, h2] with z hz1 hz2
    change t.1 (.inr (.inl e)) (endToDisc z) = (nodeTgtFrame g e.1.1 z).mulVec (t.2 e z) at hz1
    rw [hz1, hz2]
  funext m
  exact eqAt_of_smooth_inverse Metric.isOpen_ball (isOpen_puncturedCore hg hp (.inr (.inl e)))
    (fun r => (endToDisc_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn)
    (hasSmoothChartInverse_endToDisc_ball y hρ0 (min_le_left _ _))
    (fun z hz => endToDisc_mem_puncturedCore hg hp e (hB_sub hz))
    (continuousOn_pi.mp (hcore_cont (.inr (.inl e))) m)
    (continuousOn_pi.mp hG_cont m)
    ((hcore_ae (.inr (.inl e))).mono fun z hz => congrFun hz m)
    (hcompat.mono fun z hz => congrFun hz m)
    (Metric.mem_ball_self hρ0)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtSurj
