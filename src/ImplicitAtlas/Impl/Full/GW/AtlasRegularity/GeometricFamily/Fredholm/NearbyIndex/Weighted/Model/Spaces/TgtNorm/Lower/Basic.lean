import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtNorm.Lower.ChartBounds
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.Sections
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.WeakJet

/-!
# Target space lower norm bound (`XT3_GW_WMODEL_TGT_NORM_LOWER`)

Proves `C₃ * ‖η‖ ≤ tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η)` on a neighbourhood
of `0 : g.D.P` by combining:
1. Core disk bounds (`core_chart_lower_bound`),
2. Finite neck bounds (`compact_cyl_lower_bound` on `[0, 1] × [0, 6 * length (p.1 j)]`),
3. Bubble end bounds (collar `[0, 1] × [0, 1]` via `compact_cyl_lower_bound`, and tail `[1, ∞)`
   via `exp_weighted_end_bound` together with the constant-matrix relation `endJ` between
   `planeDir 0` and `planeDir 1`).
-/

noncomputable section
open scoped Manifold ContDiff BigOperators ENNReal Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtNorm.Lower
open MeasureTheory Set Filter Metric

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtNorm.Lower.Basic

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4000

/-! ### 1. Measure null-set helpers for cylinder periods and boxes -/
lemma volume_coord_eq_zero (i : Fin 2) (c : ℝ) :
    volume ({y : PlaneCoord | y i = c} : Set PlaneCoord) = 0 := by
  let L : PlaneCoord →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj i : PlaneCoord →L[ℝ] ℝ).toLinearMap
  have hV : LinearMap.ker L ≠ ⊤ := by
    intro h
    have hmem : planeDir i ∈ LinearMap.ker L := h ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hmem
    change (planeDir i) i = 0 at hmem
    simp [planeDir, EuclideanSpace.single_apply] at hmem
  have h0 := Measure.addHaar_submodule (volume : Measure PlaneCoord) (LinearMap.ker L) hV
  have heq : ({y : PlaneCoord | y i = c} : Set PlaneCoord) =
      (fun y => y + (-c) • planeDir i) ⁻¹' (LinearMap.ker L : Set PlaneCoord) := by
    ext y
    have hi : (y + (-c) • planeDir i) i = y i - c := by
      simp [planeDir, EuclideanSpace.single_apply, sub_eq_add_neg]
    simp only [Set.mem_setOf_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker]
    change y i = c ↔ (y + (-c) • planeDir i) i = 0
    rw [hi, sub_eq_zero]
  rw [heq, measure_preimage_add_right]
  exact h0

lemma restrict_finite_period_eq_box (T : ℝ) :
    volume.restrict (CylinderRegion.finite 0 T).period =
      volume.restrict {y : PlaneCoord | 0 < y 0 ∧ y 0 < 1 ∧ 0 < y 1 ∧ y 1 < T} := by
  refine Measure.restrict_congr_set ?_
  have h0 : ∀ᵐ y ∂(volume : Measure PlaneCoord), y 0 ≠ 0 := by
    rw [ae_iff]; simpa using volume_coord_eq_zero 0 0
  have h1 : ∀ᵐ y ∂(volume : Measure PlaneCoord), y 1 ≠ 0 := by
    rw [ae_iff]; simpa using volume_coord_eq_zero 1 0
  have hT : ∀ᵐ y ∂(volume : Measure PlaneCoord), y 1 ≠ T := by
    rw [ae_iff]; simpa using volume_coord_eq_zero 1 T
  filter_upwards [h0, h1, hT] with y hy0 hy1 hyT
  simp only [eq_iff_iff, CylinderRegion.period, Set.mem_setOf_eq]
  constructor
  · rintro ⟨a0, b0, a1, b1⟩
    exact ⟨lt_of_le_of_ne a0 hy0.symm, b0, lt_of_le_of_ne a1 hy1.symm, lt_of_le_of_ne b1 hyT⟩
  · rintro ⟨a0, b0, a1, b1⟩
    exact ⟨le_of_lt a0, b0, le_of_lt a1, le_of_lt b1⟩

lemma restrict_positive_collar_eq_box :
    volume.restrict ((CylinderRegion.positive 0).period \ (CylinderRegion.positive 1).period) =
      volume.restrict {y : PlaneCoord | 0 < y 0 ∧ y 0 < 1 ∧ 0 < y 1 ∧ y 1 < 1} := by
  refine Measure.restrict_congr_set ?_
  have h0 : ∀ᵐ y ∂(volume : Measure PlaneCoord), y 0 ≠ 0 := by
    rw [ae_iff]; simpa using volume_coord_eq_zero 0 0
  have h1 : ∀ᵐ y ∂(volume : Measure PlaneCoord), y 1 ≠ 0 := by
    rw [ae_iff]; simpa using volume_coord_eq_zero 1 0
  filter_upwards [h0, h1] with y hy0 hy1
  simp only [eq_iff_iff, Set.mem_diff, CylinderRegion.period, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨a0, b0, a1⟩, hnot⟩
    have b1 : y 1 < 1 := by
      by_contra hge
      exact hnot ⟨a0, b0, not_lt.mp hge⟩
    exact ⟨lt_of_le_of_ne a0 hy0.symm, b0, lt_of_le_of_ne a1 hy1.symm, b1⟩
  · rintro ⟨a0, b0, a1, b1⟩
    exact ⟨⟨le_of_lt a0, b0, le_of_lt a1⟩, fun h => not_le_of_gt b1 h.2.2⟩

/-! ### 2. End Sobolev norm helpers -/

lemma endSobolevNorm_congr_strip {dir : EndDirection} {N : ℝ} {m : ℕ}
    {f g : PlaneCoord → ℝ} (hf : IsEndSobolev (dir.region N) m f)
    (hg : IsEndSobolev (dir.region N) m g)
    (hfg : ∀ y ∈ (dir.region N).strip, f y = g y) :
    endSobolevNorm (dir.region N) m f = endSobolevNorm (dir.region N) m g := by
  obtain ⟨_, Gf, hGf⟩ := hf
  obtain ⟨_, Gg, hGg⟩ := hg
  rw [endNorm_eq hGf, endNorm_eq hGg]
  congr 2
  refine Finset.sum_congr rfl fun ab hab => lintegral_congr_ae ?_
  have hae_fg : f =ᵐ[volume.restrict (dir.region N).strip] g :=
    ae_restrict_of_forall_mem (dir.region N).isOpen_strip.measurableSet hfg
  have hae_G : Gf ab =ᵐ[volume.restrict (dir.region N).strip] Gg ab :=
    weakWordUnique_ae _ (dir.region N).isOpen_strip _ _ _ _ _ hae_fg (hGf ab hab).1 (hGg ab hab).1
  filter_upwards [hae_G.filter_mono (ae_mono (period_le_strip dir N))] with y hy
  rw [hy]

lemma endSobolev_finset_linear {ι : Type} [DecidableEq ι] {dir : EndDirection} {N : ℝ}
    {m : ℕ} (hm : 1 ≤ m) (s : Finset ι) (a : ι → ℝ) (f : ι → PlaneCoord → ℝ)
    (hf : ∀ i ∈ s, IsEndSobolev (dir.region N) m (f i)) :
    IsEndSobolev (dir.region N) m (fun y => ∑ i ∈ s, a i * f i y) ∧
    endSobolevNorm (dir.region N) m (fun y => ∑ i ∈ s, a i * f i y) ≤
      ∑ i ∈ s, |a i| * endSobolevNorm (dir.region N) m (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨endSobolev_zero, le_of_eq (endNorm_zero hm)⟩
  | @insert i s hi ih =>
    have hfi : IsEndSobolev (dir.region N) m (f i) := hf i (Finset.mem_insert_self i s)
    have hfs := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have hsmul : IsEndSobolev (dir.region N) m (fun y => a i * f i y) :=
      endSobolev_smul hm (a i) hfi
    have hfun : (fun y => ∑ j ∈ insert i s, a j * f j y) =
        (fun y => a i * f i y) + (fun y => ∑ j ∈ s, a j * f j y) := by
      funext y
      simp only [Pi.add_apply, Finset.sum_insert hi]
    rw [hfun]
    refine ⟨endSobolev_add hm hsmul hfs.1, ?_⟩
    rw [Finset.sum_insert hi]
    have hadd := endNorm_add_le hm hsmul hfs.1
    have hsm : endSobolevNorm (dir.region N) m (fun y => a i * f i y) =
        |a i| * endSobolevNorm (dir.region N) m (f i) := endNorm_smul hm (a i) hfi
    exact hadd.trans (by rw [hsm]; exact add_le_add_left hfs.2 _)

/-! ### 3. Algebraic relation between `planeDir 0` and `planeDir 1` on cylinders -/

lemma neckForm_zero_eq_endJ {I : Context} {g : G I} (w : W g) (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (η : (w.f p).H) (hT : g.TargetSq p (w.form p η) (‖η‖ ^ 2))
    (j : Fin g.D.N) (b : Bool) {y : PlaneCoord}
    (hy_wide : y ∈ wide (p.1 j)) (hy_val : valid (p.1 j) (y 1)) (r : G.UnitFrame (I := I)) :
    g.neckForm p (w.form p η) j b y (0, r) =
      ∑ c : G.UnitFrame (I := I),
        ((-2 * Real.pi) * endJ g j r c) * g.neckForm p (w.form p η) j b y (1, c) := by
  have hnode := hg.2.2.1.2 p hp
  have hd0 : g.deriv p (g.c.cyl p j b) y (planeDir 0) =
      (2 * Real.pi : ℝ) • (Complex.I * g.deriv p (g.c.cyl p j b) y (planeDir 1)) := by
    have h := (((hnode.2.2 j).2.2.2 b).2 y hy_wide).2.2.2.1
    exact h
  obtain ⟨⟨l, hl⟩, _, hanti⟩ := hT.1 (g.c.cyl p j b y)
  have hform0 : w.form p η (g.c.cyl p j b y) (g.deriv p (g.c.cyl p j b) y (planeDir 0)) =
      (-2 * Real.pi : ℝ) • I.J.ac.endo (g.u p (g.c.endPt p j b y))
        (w.form p η (g.c.cyl p j b y) (g.deriv p (g.c.cyl p j b) y (planeDir 1))) := by
    rw [hd0, hl, _root_.map_smul, ← hl, hanti, smul_neg, ← neg_smul]
    congr 1; ring
  have hpre := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y hy_val
  have hsrc_tube : (⟨g.node j, g.flat p j b (y 1, y 0)⟩ : I.TX) ∈ g.tube.source := hpre.2.1
  have htgt_rev : (g.node j, g.u p (g.c.endPt p j b y)) ∈ g.tube.target := by
    have h1 := (hg.2.2.2.1.2.2.2.2.2.2.1 _ hsrc_tube).1
    simpa [hpre.1] using h1
  have htgt : (g.u p (g.c.endPt p j b y), g.node j) ∈ g.tube.target :=
    (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt_rev).1
  have hpt_J : ∀ v : I.V,
      g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j)
        (I.J.ac.endo (g.u p (g.c.endPt p j b y)) v) =
      I.J.ac.endo (g.node j)
        (g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j) v) :=
    fun v => ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt).2.2.2 v).2
  have hJ_frame : ∀ u : I.V,
      g.nodeFrame j (I.J.ac.endo (g.node j) u) =
      (endJ g j).mulVec (g.nodeFrame j u) := by
    intro u
    unfold endJ
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    change g.nodeFrame j (I.J.ac.endo (g.node j) u) =
      g.nodeFrame j (I.J.ac.endo (g.node j) ((g.nodeFrame j).symm (g.nodeFrame j u)))
    rw [LinearEquiv.symm_apply_apply]
  change g.nodeFrame j (g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j)
      (w.form p η (g.c.cyl p j b y) (g.deriv p (g.c.cyl p j b) y (planeDir 0)))) r = _
  rw [hform0, _root_.map_smul, _root_.map_smul, hpt_J, hJ_frame]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  change (-2 * Real.pi) * (endJ g j r c * g.neckForm p (w.form p η) j b y (1, c)) =
    (-2 * Real.pi * endJ g j r c) * g.neckForm p (w.form p η) j b y (1, c)
  ring

/-! ### 4. Core-surface membership on finite necks and bubble collars -/

lemma finite_neck_mem_coreSurf {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (j : Fin g.D.N) (ha : p.1 j ≠ 0) {y : PlaneCoord}
    (hy1_lo : 0 ≤ y 1) (hy1_hi : y 1 ≤ 6 * length (p.1 j)) :
    g.c.cyl p j true y ∈ (modelWeightedAtlasData hg hp).dummyData.coreSurf := by
  intro hexc
  obtain ⟨S, ⟨e, rfl⟩, z, hz_exc, hzeq⟩ := hexc
  have he_ne : e.1.1 ≠ j := fun heq => ha (heq ▸ e.2)
  have hz_norm : ‖z‖ ≤ Real.exp (-2) := by
    change z ∈ Metric.closedBall (0 : PlaneCoord) (Real.exp (-2)) at hz_exc
    simpa [Metric.mem_closedBall, dist_zero_right] using hz_exc
  have hz_disk : z ∈ disk 1 := by
    simp only [disk, Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hz_norm (Real.exp_lt_one_iff.mpr (by norm_num))
  have hz_ann : (if e.1.2 then (planeToC z, (0 : ℂ)) else ((0 : ℂ), planeToC z)) ∈
      ann (p.1 e.1.1) 2 := by
    have hz2 : ‖planeToC z‖ < 2 := by
      rw [norm_planeToC]; linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)]
    rw [e.2]; cases e.1.2 <;> simp [ann, ← Complex.norm_eq_abs, hz2]
  have hy_wide : y ∈ wide (p.1 j) := ⟨by linarith, Or.inr (by linarith)⟩
  have hdisc_norm : ‖disc y‖ = Real.exp (-y 1) := by
    change ‖planeToC (endToDisc y)‖ = Real.exp (-y 1)
    rw [norm_planeToC, norm_endToDisc]
  have hdisc_ne : disc y ≠ 0 := by
    rw [← norm_pos_iff, hdisc_norm]; exact Real.exp_pos _
  have hbox_ann : box (p.1 j) true y ∈ ann (p.1 j) 2 := by
    have ha_pos : 0 < ‖p.1 j‖ := norm_pos_iff.mpr ha
    have h1 : ‖disc y‖ < 2 := by
      rw [hdisc_norm]
      exact lt_of_le_of_lt (Real.exp_le_one_iff.mpr (by linarith)) (by norm_num)
    have h2 : ‖p.1 j / disc y‖ < 2 := by
      rw [norm_div, hdisc_norm, div_eq_mul_inv, ← Real.exp_neg, neg_neg]
      have hexp_le : Real.exp (y 1) ≤ ‖p.1 j‖⁻¹ := by
        calc Real.exp (y 1) ≤ Real.exp (6 * length (p.1 j)) := Real.exp_le_exp.mpr hy1_hi
          _ = Real.exp (-Real.log ‖p.1 j‖) := by unfold length; ring_nf
          _ = (Real.exp (Real.log ‖p.1 j‖))⁻¹ := Real.exp_neg _
          _ = ‖p.1 j‖⁻¹ := by rw [Real.exp_log ha_pos]
      have hmul : ‖p.1 j‖ * Real.exp (y 1) ≤ 1 := by
        calc ‖p.1 j‖ * Real.exp (y 1) ≤ ‖p.1 j‖ * ‖p.1 j‖⁻¹ :=
              mul_le_mul_of_nonneg_left hexp_le ha_pos.le
          _ = 1 := mul_inv_cancel₀ ha_pos.ne'
      linarith
    simp only [box, ↓reduceIte, ann, Set.mem_setOf_eq, mul_div_cancel₀ _ hdisc_ne]
    exact ⟨trivial, h1, h2⟩
  have hnode := hg.2.2.1.2 p hp
  have hν_eq : (g.D.norm p).ν (nodeDiscMap hg hp e z) = (g.D.norm p).ν (g.c.cyl p j true y) :=
    congrArg (g.D.norm p).ν hzeq
  rw [nodeDiscMap_nu hg hp e hz_disk] at hν_eq
  have hcyl_nu : (g.D.norm p).ν (g.c.cyl p j true y) = g.c.pair p j (box (p.1 j) true y) :=
    (((hnode.2.2 j).2.2.2 true).2 y hy_wide).1
  rw [hcyl_nu] at hν_eq
  exact Set.disjoint_left.mp (hnode.2.1 e.1.1 j he_ne)
    ⟨_, hz_ann, rfl⟩ ⟨_, hbox_ann, hν_eq.symm⟩

lemma bubble_collar_mem_coreSurf {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (j : Fin g.D.N) (ha : p.1 j = 0) (b : Bool) {y : PlaneCoord}
    (hy1_lo : 0 ≤ y 1) (hy1_hi : y 1 ≤ 1) :
    g.c.cyl p j b y ∈ (modelWeightedAtlasData hg hp).dummyData.coreSurf := by
  intro hexc
  obtain ⟨S, ⟨e', rfl⟩, z, hz_exc, hzeq⟩ := hexc
  have hz_norm : ‖z‖ ≤ Real.exp (-2) := by
    change z ∈ Metric.closedBall (0 : PlaneCoord) (Real.exp (-2)) at hz_exc
    simpa [Metric.mem_closedBall, dist_zero_right] using hz_exc
  have hz_disk : z ∈ disk 1 := by
    simp only [disk, Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hz_norm (Real.exp_lt_one_iff.mpr (by norm_num))
  have hz_ann : (if e'.1.2 then (planeToC z, (0 : ℂ)) else ((0 : ℂ), planeToC z)) ∈
      ann (p.1 e'.1.1) 2 := by
    have hz2 : ‖planeToC z‖ < 2 := by
      rw [norm_planeToC]; linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)]
    rw [e'.2]; cases e'.1.2 <;> simp [ann, ← Complex.norm_eq_abs, hz2]
  have hy_wide : y ∈ wide (p.1 j) := ⟨by linarith, Or.inl ha⟩
  have hdisc_norm : ‖disc y‖ = Real.exp (-y 1) := by
    change ‖planeToC (endToDisc y)‖ = Real.exp (-y 1)
    rw [norm_planeToC, norm_endToDisc]
  have hdisc_ne : disc y ≠ 0 := by
    rw [← norm_pos_iff, hdisc_norm]; exact Real.exp_pos _
  have hbox_ann : box (p.1 j) b y ∈ ann (p.1 j) 2 := by
    have h1 : ‖disc y‖ < 2 := by
      rw [hdisc_norm]
      exact lt_of_le_of_lt (Real.exp_le_one_iff.mpr (by linarith)) (by norm_num)
    rw [ha]; cases b <;> simp [box, ann, zero_div, ← Complex.norm_eq_abs, h1]
  have hnode := hg.2.2.1.2 p hp
  have hν_eq : (g.D.norm p).ν (nodeDiscMap hg hp e' z) = (g.D.norm p).ν (g.c.cyl p j b y) :=
    congrArg (g.D.norm p).ν hzeq
  rw [nodeDiscMap_nu hg hp e' hz_disk] at hν_eq
  have hcyl_nu : (g.D.norm p).ν (g.c.cyl p j b y) = g.c.pair p j (box (p.1 j) b y) :=
    (((hnode.2.2 j).2.2.2 b).2 y hy_wide).1
  rw [hcyl_nu] at hν_eq
  by_cases hj : e'.1.1 = j
  · have hxy := (hnode.2.2 j).2.2.1
    have hpair_eq : (if e'.1.2 then (planeToC z, (0 : ℂ)) else ((0 : ℂ), planeToC z)) =
        box (p.1 j) b y := by
      have hz_ann_j : (if e'.1.2 then (planeToC z, (0 : ℂ)) else ((0 : ℂ), planeToC z)) ∈
          ann (p.1 j) 2 := hj ▸ hz_ann
      have hν_j : g.c.pair p j (if e'.1.2 then (planeToC z, (0 : ℂ)) else ((0 : ℂ), planeToC z)) =
          g.c.pair p j (box (p.1 j) b y) := by
        cases e' with | mk jb hjb => dsimp only at hj hν_eq ⊢; subst hj; exact hν_eq
      rw [← hxy _ hz_ann_j, ← hxy _ hbox_ann, congrArg Subtype.val hν_j]
    rw [ha] at hpair_eq
    simp only [box, zero_div] at hpair_eq
    cases hb' : e'.1.2 <;> cases b
    · have h2 : planeToC z = disc y := by simpa [hb'] using hpair_eq
      have hnorm_eq : ‖z‖ = Real.exp (-y 1) := by rw [← norm_planeToC, h2, hdisc_norm]
      have hle : Real.exp (-1 : ℝ) ≤ Real.exp (-2 : ℝ) := by
        calc Real.exp (-1 : ℝ) ≤ Real.exp (-y 1) := Real.exp_le_exp.mpr (by linarith)
          _ = ‖z‖ := hnorm_eq.symm
          _ ≤ Real.exp (-2 : ℝ) := hz_norm
      linarith [Real.exp_le_exp.mp hle]
    · have h1 : (0 : ℂ) = disc y := (Prod.mk.inj (by simpa [hb'] using hpair_eq)).1
      exact hdisc_ne h1.symm
    · have h2 : (0 : ℂ) = disc y := (Prod.mk.inj (by simpa [hb'] using hpair_eq)).2
      exact hdisc_ne h2.symm
    · have h1 : planeToC z = disc y := by simpa [hb'] using hpair_eq
      have hnorm_eq : ‖z‖ = Real.exp (-y 1) := by rw [← norm_planeToC, h1, hdisc_norm]
      have hle : Real.exp (-1 : ℝ) ≤ Real.exp (-2 : ℝ) := by
        calc Real.exp (-1 : ℝ) ≤ Real.exp (-y 1) := Real.exp_le_exp.mpr (by linarith)
          _ = ‖z‖ := hnorm_eq.symm
          _ ≤ Real.exp (-2 : ℝ) := hz_norm
      linarith [Real.exp_le_exp.mp hle]
  · exact Set.disjoint_left.mp (hnode.2.1 e'.1.1 j hj)
      ⟨_, hz_ann, rfl⟩ ⟨_, hbox_ann, hν_eq.symm⟩

/-! ### 5. Finite neck and bubble end lower bounds -/

lemma finite_neck_lower_bound {I : Context} {g : G I} (w : W g) (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (j : Fin g.D.N) (ha : p.1 j ≠ 0) :
    let A := modelWeightedAtlasData hg hp
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (η : (w.f p).H) (bj : ℝ),
      g.TargetSq p (w.form p η) (‖η‖ ^ 2) →
      CylSq false (g.D.k - 1) g.D.δ (p.1 j) (g.neckForm p (w.form p η) j) 0 bj →
      bj ≤ C * (tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η)) ^ 2 := by
  dsimp only
  let A := modelWeightedAtlasData hg hp
  have hk : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hδ0 : 0 ≤ g.D.δ := le_of_lt hg.1.2.2.2.2.2.2.2.2.2.1
  let T : ℝ := 6 * length (p.1 j)
  have hlen : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have hT_pos : 0 < T := by dsimp only [T]; linarith
  have hcover : ∀ y : PlaneCoord, 0 ≤ y 0 → y 0 ≤ 1 → 0 ≤ y 1 → y 1 ≤ T →
      y ∈ wide (p.1 j) ∧ valid (p.1 j) (y 1) ∧ g.c.cyl p j true y ∈ A.dummyData.coreSurf :=
    fun y _ _ hy1_lo hy1_hi =>
      ⟨⟨by linarith, Or.inr (by dsimp only [T] at hy1_hi; linarith)⟩, ⟨hy1_lo, Or.inr hy1_hi⟩,
        finite_neck_mem_coreSurf hg hp j ha hy1_lo hy1_hi⟩
  obtain ⟨Cneck, hCneck, hbound⟩ := compact_cyl_lower_bound w hg hp j true hT_pos hcover
  refine ⟨Real.exp (2 * g.D.δ * T) * Cneck, by positivity, fun η bj hT hCyl => ?_⟩
  simp only [CylSq, ha, ↓reduceIte] at hCyl
  rcases hCyl with ⟨c, -, -, hc0, G, hG, hfin, hbj_eq⟩
  subst hc0
  let reg := (PieceKind.bubbleNeck (length (p.1 j))).region
  let U : Set PlaneCoord := {y : PlaneCoord | 0 < y 0 ∧ y 0 < 1 ∧ 0 < y 1 ∧ y 1 < T}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).inter
    ((isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
     (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)))
  have hU_sub : U ⊆ reg.strip := fun y hy => ⟨hy.2.2.1, hy.2.2.2⟩
  have hGU : HasCovJet U 0 (g.D.k - 1) (g.neckForm p (w.form p η) j true) G :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.hasCovJet_mono
      hU_sub hU_open.measurableSet hG
  have hbox_eq : volume.restrict reg.period = volume.restrict U := restrict_finite_period_eq_box T
  have hk_eq : g.D.k - 1 + 1 = g.D.k := by omega
  have hframe0 : frameNormSq (0 : Fin 2 × AtlasFamily.G.UnitFrame (I := I) → ℝ) = 0 := by
    simp [frameNormSq]
  rw [hframe0, zero_add] at hbj_eq
  let F0 : PlaneCoord → ℝ := fun y =>
    ∑ r ∈ Finset.range g.D.k, (pieceJets 0 (g.neckForm p (w.form p η) j true) G y r) ^ 2
  have hF0_nn : ∀ y, 0 ≤ F0 y := fun y => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hfin_U : Integrable (fun y => F0 y * Real.exp (2 * g.D.δ * reg.distance y))
      (volume.restrict U) := by
    rw [← hbox_eq]; simpa only [weightedFinite, hk_eq, F0] using hfin
  have hF0_int : Integrable F0 (volume.restrict U) := by
    have hcont_exp : Continuous (fun y : PlaneCoord => Real.exp (-(2 * g.D.δ * reg.distance y))) :=
      Real.continuous_exp.comp (continuous_const.mul reg.continuous_distance).neg
    have hmeas : AEStronglyMeasurable F0 (volume.restrict U) := by
      have heq : F0 = fun y => (F0 y * Real.exp (2 * g.D.δ * reg.distance y)) *
          Real.exp (-(2 * g.D.δ * reg.distance y)) := by
        funext y; rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      rw [heq]
      exact hfin_U.aestronglyMeasurable.mul hcont_exp.aestronglyMeasurable
    refine hfin_U.mono' hmeas (ae_restrict_of_forall_mem hU_open.measurableSet fun y hy => ?_)
    have hdist_nn : 0 ≤ reg.distance y := by
      simp only [reg, PieceKind.region, CylinderRegion.distance, le_min_iff]
      have hy1 : 0 < y 1 := hy.2.2.1
      have hy2 : y 1 < 6 * length (p.1 j) := hy.2.2.2
      exact ⟨by linarith, by linarith⟩
    have hexp_ge : 1 ≤ Real.exp (2 * g.D.δ * reg.distance y) :=
      Real.one_le_exp (by positivity)
    rw [Real.norm_of_nonneg (hF0_nn y)]
    nlinarith [hF0_nn y]
  have hbj_U : bj = ∫ y in U, F0 y * Real.exp (2 * g.D.δ * reg.distance y) := by
    rw [hbj_eq, weightedIntegral, hbox_eq]; simp only [hk_eq, F0, reg]
  have hint_le : ∫ y in U, F0 y * Real.exp (2 * g.D.δ * reg.distance y) ≤
      ∫ y in U, Real.exp (2 * g.D.δ * T) * F0 y := by
    refine integral_mono_ae hfin_U (hF0_int.const_mul _)
      (ae_restrict_of_forall_mem hU_open.measurableSet fun y hy => ?_)
    have hdist_le : reg.distance y ≤ T := by
      simp only [reg, PieceKind.region, CylinderRegion.distance]
      exact (min_le_left _ _).trans (by linarith [hy.2.2.2])
    have hexp_le : Real.exp (2 * g.D.δ * reg.distance y) ≤ Real.exp (2 * g.D.δ * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdist_le (by positivity))
    dsimp only
    rw [mul_comm (Real.exp (2 * g.D.δ * T))]
    exact mul_le_mul_of_nonneg_left hexp_le (hF0_nn y)
  calc bj = ∫ y in U, F0 y * Real.exp (2 * g.D.δ * reg.distance y) := hbj_U
    _ ≤ ∫ y in U, Real.exp (2 * g.D.δ * T) * F0 y := hint_le
    _ = Real.exp (2 * g.D.δ * T) * ∫ y in U, F0 y := integral_mul_left _ _
    _ ≤ Real.exp (2 * g.D.δ * T) * (Cneck * (tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η)) ^ 2) :=
        mul_le_mul_of_nonneg_left (hbound η G hT hGU) (Real.exp_pos _).le
    _ = (Real.exp (2 * g.D.δ * T) * Cneck) *
        (tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η)) ^ 2 := by ring

lemma bubble_end_piece_lower_bound {I : Context} {g : G I} (w : W g) (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (j : Fin g.D.N) (ha : p.1 j = 0) (b : Bool) :
    let A := modelWeightedAtlasData hg hp
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (η : (w.f p).H) (s : ℝ),
      g.TargetSq p (w.form p η) (‖η‖ ^ 2) →
      IsPeriodicIn (CylinderRegion.positive 0) (g.neckForm p (w.form p η) j b) →
      HasPieceNormSq (CylinderRegion.positive 0) 0 (g.D.k - 1) g.D.δ 0
        (g.neckForm p (w.form p η) j b) s →
      s ≤ C * (tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η)) ^ 2 := by
  dsimp only
  let A := modelWeightedAtlasData hg hp
  have hk : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hm : 1 ≤ g.D.k - 1 := by omega
  have hδ0 : 0 ≤ g.D.δ := le_of_lt hg.1.2.2.2.2.2.2.2.2.2.1
  let e : NodeEnd g p := ⟨(j, b), ha⟩
  -- 1. Collar bound on [0, 1] × [0, 1]
  have hcover_col : ∀ y : PlaneCoord, 0 ≤ y 0 → y 0 ≤ 1 → 0 ≤ y 1 → y 1 ≤ 1 →
      y ∈ wide (p.1 j) ∧ valid (p.1 j) (y 1) ∧ g.c.cyl p j b y ∈ A.dummyData.coreSurf :=
    fun y _ _ hy1_lo hy1_hi =>
      ⟨⟨by linarith, Or.inl ha⟩, ⟨hy1_lo, Or.inl ha⟩,
        bubble_collar_mem_coreSurf hg hp j ha b hy1_lo hy1_hi⟩
  obtain ⟨Ccol, hCcol, hcol_bound⟩ := compact_cyl_lower_bound w hg hp j b zero_lt_one hcover_col
  -- 2. Tail bound on [1, ∞) via `exp_weighted_end_bound`
  obtain ⟨Ctail, hCtail, htail_bound⟩ :=
    exp_weighted_end_bound (ι := Fin 2 × G.UnitFrame (I := I)) (g.D.k - 1) hm g.D.δ hδ0
  -- Matrix norm constant for `(-2π) • endJ g j`
  let MJ : ℝ := 1 + ∑ r : G.UnitFrame (I := I), ∑ c : G.UnitFrame (I := I),
    |(-2 * Real.pi) * endJ g j r c|
  have hMJ_pos : 0 < MJ := by
    have hnn : 0 ≤ ∑ r : G.UnitFrame (I := I), ∑ c : G.UnitFrame (I := I),
        |(-2 * Real.pi) * endJ g j r c| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [MJ]; linarith
  refine ⟨Real.exp (2 * g.D.δ) * Ccol + Ctail * MJ ^ 2, by positivity, fun η s hT hper hpiece => ?_⟩
  rcases hpiece with ⟨G, hG, hfin, hs_eq⟩
  have hframe0 : frameNormSq (0 : Fin 2 × AtlasFamily.G.UnitFrame (I := I) → ℝ) = 0 := by
    simp [frameNormSq]
  rw [hframe0, zero_add] at hs_eq
  have hk_eq : g.D.k - 1 + 1 = g.D.k := by omega
  let F0 : PlaneCoord → ℝ := fun y =>
    ∑ r ∈ Finset.range g.D.k, (pieceJets 0 (g.neckForm p (w.form p η) j b) G y r) ^ 2
  let Fw : PlaneCoord → ℝ := fun y =>
    F0 y * Real.exp (2 * g.D.δ * (CylinderRegion.positive 0).distance y)
  have hF0_nn : ∀ y, 0 ≤ F0 y := fun y => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hFw_int : IntegrableOn Fw (CylinderRegion.positive 0).period volume := by
    simpa only [weightedFinite, hk_eq, Fw, F0] using hfin
  -- Split `(positive 0).period = C₀ ∪ (positive 1).period`
  let P0 := (CylinderRegion.positive 0).period
  let P1 := (CylinderRegion.positive 1).period
  let C0 := P0 \ P1
  have hP1_sub : P1 ⊆ P0 := fun y hy => ⟨hy.1, hy.2.1, by linarith [hy.2.2]⟩
  have hP1_meas : MeasurableSet P1 := by
    have h0 : Continuous (fun y : PlaneCoord => y 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous (fun y : PlaneCoord => y 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
    exact (isClosed_le continuous_const h0).measurableSet.inter
      ((isOpen_lt h0 continuous_const).measurableSet.inter
        (isClosed_le continuous_const h1).measurableSet)
  have hC0_meas : MeasurableSet C0 := by
    have h0 : Continuous (fun y : PlaneCoord => y 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous (fun y : PlaneCoord => y 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
    have hP0_meas : MeasurableSet P0 :=
      (isClosed_le continuous_const h0).measurableSet.inter
        ((isOpen_lt h0 continuous_const).measurableSet.inter
          (isClosed_le continuous_const h1).measurableSet)
    exact hP0_meas.diff hP1_meas
  have hs_split : s = (∫ y in C0, Fw y) + ∫ y in P1, Fw y := by
    rw [hs_eq, weightedIntegral]
    have hFw_eq : (∫ y in P0, Fw y) = (∫ y in C0, Fw y) + ∫ y in P1, Fw y := by
      have hunion : P0 = C0 ∪ P1 := (Set.diff_union_of_subset hP1_sub).symm
      rw [hunion, setIntegral_union Set.disjoint_sdiff_left hP1_meas
        (hFw_int.mono_set Set.diff_subset) (hFw_int.mono_set hP1_sub)]
    simpa only [hk_eq, Fw, F0] using hFw_eq
  -- Collar piece bound
  let U1 : Set PlaneCoord := {y : PlaneCoord | 0 < y 0 ∧ y 0 < 1 ∧ 0 < y 1 ∧ y 1 < 1}
  have hU1_open : IsOpen U1 :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).inter
    ((isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
     (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)))
  have hC0_U1 : volume.restrict C0 = volume.restrict U1 := restrict_positive_collar_eq_box
  have hFw_U1 : Integrable Fw (volume.restrict U1) := by
    rw [← hC0_U1]; exact hFw_int.mono_set Set.diff_subset
  have hF0_U1 : Integrable F0 (volume.restrict U1) := by
    have hcont_exp : Continuous (fun y : PlaneCoord =>
        Real.exp (-(2 * g.D.δ * (CylinderRegion.positive 0).distance y))) :=
      Real.continuous_exp.comp (continuous_const.mul (CylinderRegion.positive 0).continuous_distance).neg
    have hmeas : AEStronglyMeasurable F0 (volume.restrict U1) := by
      have heq : F0 = fun y => Fw y *
          Real.exp (-(2 * g.D.δ * (CylinderRegion.positive 0).distance y)) := by
        funext y; dsimp only [Fw]; rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      rw [heq]; exact hFw_U1.aestronglyMeasurable.mul hcont_exp.aestronglyMeasurable
    refine hFw_U1.mono' hmeas (ae_restrict_of_forall_mem hU1_open.measurableSet fun y hy => ?_)
    have hexp_ge : 1 ≤ Real.exp (2 * g.D.δ * (CylinderRegion.positive 0).distance y) := by
      refine Real.one_le_exp ?_
      simp only [CylinderRegion.distance, sub_zero]
      have : 0 ≤ y 1 := le_of_lt hy.2.2.1
      positivity
    rw [Real.norm_of_nonneg (hF0_nn y)]
    dsimp only [Fw]; nlinarith [hF0_nn y]
  have hGU1 : HasCovJet U1 0 (g.D.k - 1) (g.neckForm p (w.form p η) j b) G :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.hasCovJet_mono
      (fun y hy => hy.2.2.1) hU1_open.measurableSet hG
  have hcol_le : ∫ y in C0, Fw y ≤
      Real.exp (2 * g.D.δ) * Ccol * (tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η)) ^ 2 := by
    rw [hC0_U1]
    have hint_le : ∫ y in U1, Fw y ≤ ∫ y in U1, Real.exp (2 * g.D.δ) * F0 y := by
      refine integral_mono_ae hFw_U1 (hF0_U1.const_mul _)
        (ae_restrict_of_forall_mem hU1_open.measurableSet fun y hy => ?_)
      have hexp_le : Real.exp (2 * g.D.δ * (CylinderRegion.positive 0).distance y) ≤
          Real.exp (2 * g.D.δ) := by
        refine Real.exp_le_exp.mpr ?_
        simp only [CylinderRegion.distance, sub_zero]
        nlinarith [hy.2.2.2]
      dsimp only [Fw]
      rw [mul_comm (Real.exp (2 * g.D.δ))]
      exact mul_le_mul_of_nonneg_left hexp_le (hF0_nn y)
    calc ∫ y in U1, Fw y ≤ ∫ y in U1, Real.exp (2 * g.D.δ) * F0 y := hint_le
      _ = Real.exp (2 * g.D.δ) * ∫ y in U1, F0 y := integral_mul_left _ _
      _ ≤ Real.exp (2 * g.D.δ) * (Ccol * (tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η)) ^ 2) :=
          mul_le_mul_of_nonneg_left (hcol_bound η G hT hGU1) (Real.exp_pos _).le
      _ = Real.exp (2 * g.D.δ) * Ccol *
          (tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η)) ^ 2 := by ring
  -- Tail piece bound
  have htail := htail_bound (g.neckForm p (w.form p η) j b) G s hper hG
    ⟨hfin, by rw [zero_add]; exact hs_eq⟩
  let wf : PlaneCoord → (Fin 2 × AtlasFamily.G.UnitFrame (I := I)) → ℝ :=
    fun y => Real.exp (g.D.δ * (y 1 - 1)) • g.neckForm p (w.form p η) j b y
  have hwf_sob : IsEndSobolevVec (CylinderRegion.positive 1) (g.D.k - 1) wf := htail.1
  have hwf_int : ∫ y in P1, Fw y ≤ Ctail * (endSobolevNormVec (CylinderRegion.positive 1) (g.D.k - 1) wf) ^ 2 := by
    simpa only [P1, Fw, F0, hk_eq, wf] using htail.2
  have hwf1_eq : (fun y (r : AtlasFamily.G.UnitFrame (I := I)) => wf y (1, r)) =
      tgtWeighted A.dummyData g.D.δ (1 / 2) (A.tgtMap w η) e := by
    funext y r
    rfl
  have hwf1_norm_le : endSobolevNormVec (CylinderRegion.positive 1) (g.D.k - 1)
        (fun y (r : AtlasFamily.G.UnitFrame (I := I)) => wf y (1, r)) ≤
      tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η) := by
    rw [hwf1_eq]
    exact end_le_tgtNorm (D := A.dummyData) (k := g.D.k) (δb := g.D.δ) (δm := 1 / 2) (A.tgtMap w η) e
  have hwf0_norm_le : ∀ r : AtlasFamily.G.UnitFrame (I := I),
      endSobolevNorm (CylinderRegion.positive 1) (g.D.k - 1) (fun y => wf y (0, r)) ≤
        (∑ c : AtlasFamily.G.UnitFrame (I := I), |(-2 * Real.pi) * endJ g j r c|) *
          endSobolevNormVec (CylinderRegion.positive 1) (g.D.k - 1)
            (fun y (c : AtlasFamily.G.UnitFrame (I := I)) => wf y (1, c)) := by
    intro r
    have hlin := endSobolev_finset_linear (dir := EndDirection.positive) (N := 1) hm
      Finset.univ (fun c => (-2 * Real.pi) * endJ g j r c)
      (fun c y => wf y (1, c)) (fun c _ => hwf_sob (1, c))
    have hcongr : endSobolevNorm (CylinderRegion.positive 1) (g.D.k - 1) (fun y => wf y (0, r)) =
        endSobolevNorm (CylinderRegion.positive 1) (g.D.k - 1)
          (fun y => ∑ c : AtlasFamily.G.UnitFrame (I := I), ((-2 * Real.pi) * endJ g j r c) * wf y (1, c)) := by
      refine endSobolevNorm_congr_strip (dir := EndDirection.positive) (N := 1)
        (hwf_sob (0, r)) hlin.1 fun y hy => ?_
      have hy1 : 1 < y 1 := hy
      have hrel := neckForm_zero_eq_endJ w hg hp η hT j b (y := y)
        ⟨by linarith, Or.inl ha⟩ ⟨by linarith, Or.inl ha⟩ r
      simp only [wf, Pi.smul_apply, smul_eq_mul, hrel, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [hcongr]
    refine hlin.2.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun c _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact Finset.single_le_sum
      (f := fun c' : AtlasFamily.G.UnitFrame (I := I) =>
        endSobolevNorm (CylinderRegion.positive 1) (g.D.k - 1) (fun y => wf y (1, c')))
      (fun _ _ => endNorm_nonneg _ _ _) (Finset.mem_univ c)
  have hwf_total_le : endSobolevNormVec (CylinderRegion.positive 1) (g.D.k - 1) wf ≤
      MJ * tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η) := by
    have hsplit : endSobolevNormVec (CylinderRegion.positive 1) (g.D.k - 1) wf =
        (∑ r : AtlasFamily.G.UnitFrame (I := I),
          endSobolevNorm (CylinderRegion.positive 1) (g.D.k - 1) (fun y => wf y (0, r))) +
        endSobolevNormVec (CylinderRegion.positive 1) (g.D.k - 1)
          (fun y (r : AtlasFamily.G.UnitFrame (I := I)) => wf y (1, r)) := by
      unfold endSobolevNormVec
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    rw [hsplit]
    have hsum0 : (∑ r : AtlasFamily.G.UnitFrame (I := I),
          endSobolevNorm (CylinderRegion.positive 1) (g.D.k - 1) (fun y => wf y (0, r))) ≤
        (∑ r : AtlasFamily.G.UnitFrame (I := I), ∑ c : AtlasFamily.G.UnitFrame (I := I), |(-2 * Real.pi) * endJ g j r c|) *
          endSobolevNormVec (CylinderRegion.positive 1) (g.D.k - 1)
            (fun y (c : AtlasFamily.G.UnitFrame (I := I)) => wf y (1, c)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun r _ => hwf0_norm_le r
    calc _ ≤ (∑ r : AtlasFamily.G.UnitFrame (I := I), ∑ c : AtlasFamily.G.UnitFrame (I := I), |(-2 * Real.pi) * endJ g j r c|) *
              endSobolevNormVec (CylinderRegion.positive 1) (g.D.k - 1)
                (fun y (c : AtlasFamily.G.UnitFrame (I := I)) => wf y (1, c)) +
            endSobolevNormVec (CylinderRegion.positive 1) (g.D.k - 1)
              (fun y (r : AtlasFamily.G.UnitFrame (I := I)) => wf y (1, r)) := add_le_add_right hsum0 _
      _ = MJ * endSobolevNormVec (CylinderRegion.positive 1) (g.D.k - 1)
            (fun y (r : AtlasFamily.G.UnitFrame (I := I)) => wf y (1, r)) := by dsimp only [MJ]; ring
      _ ≤ MJ * tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η) :=
          mul_le_mul_of_nonneg_left hwf1_norm_le hMJ_pos.le
  have hwf_sq_le : (endSobolevNormVec (CylinderRegion.positive 1) (g.D.k - 1) wf) ^ 2 ≤
      (MJ * tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η)) ^ 2 := by
    nlinarith [endNormVec_nonneg (CylinderRegion.positive 1) (g.D.k - 1) wf,
      tgtNorm_nonneg (D := A.dummyData) (k := g.D.k) (δb := g.D.δ) (δm := 1 / 2) (A.tgtMap w η)]
  have htail_le : ∫ y in P1, Fw y ≤
      Ctail * MJ ^ 2 * (tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η)) ^ 2 := by
    calc ∫ y in P1, Fw y
        ≤ Ctail * (endSobolevNormVec (CylinderRegion.positive 1) (g.D.k - 1) wf) ^ 2 := hwf_int
      _ ≤ Ctail * (MJ * tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η)) ^ 2 :=
          mul_le_mul_of_nonneg_left hwf_sq_le hCtail.le
      _ = Ctail * MJ ^ 2 * (tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η)) ^ 2 := by ring
  rw [hs_split]
  linarith

lemma cyl_piece_lower_bound {I : Context} {g : G I} (w : W g) (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (j : Fin g.D.N) :
    let A := modelWeightedAtlasData hg hp
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (η : (w.f p).H) (bj : ℝ),
      g.TargetSq p (w.form p η) (‖η‖ ^ 2) →
      CylSq false (g.D.k - 1) g.D.δ (p.1 j) (g.neckForm p (w.form p η) j) 0 bj →
      bj ≤ C * (tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η)) ^ 2 := by
  by_cases ha : p.1 j = 0
  · obtain ⟨Ct, hCt, ht⟩ := bubble_end_piece_lower_bound w hg hp j ha true
    obtain ⟨Cf, hCf, hf⟩ := bubble_end_piece_lower_bound w hg hp j ha false
    refine ⟨Ct + Cf, add_nonneg hCt hCf, fun η bj hT hCyl => ?_⟩
    simp only [CylSq, ha, ↓reduceIte] at hCyl
    rcases hCyl with ⟨sx, sy, ⟨-, hpert, -, hpt⟩, ⟨-, hperf, -, hpf⟩, rfl⟩
    have hx := ht η sx hT hpert hpt
    have hy := hf η sy hT hperf hpf
    linarith
  · exact finite_neck_lower_bound w hg hp j ha

/-! ### 6. Main theorem -/

theorem proved :
    ∀ (I : Context) [Nontrivial I.V] (g : G I) (w : W g) (hg : g.Good), w.Good →
      ∀ᶠ p in nhds (0 : g.D.P), ∀ (hp : p ∈ g.D.Ω),
        let A := modelWeightedAtlasData hg hp
        ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ η : (w.f p).H,
          C₃ * ‖η‖ ≤ tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η) := by
  intro I _ g w hg hw
  filter_upwards [hw.2.2.2.2.2] with p hSp hp
  dsimp only
  let A := modelWeightedAtlasData hg hp
  have hcore : ∀ i : Fin g.c.m, ∃ C : ℝ, 0 ≤ C ∧ ∀ (η : (w.f p).H) (ai : ℝ),
      g.TargetSq p (w.form p η) (‖η‖ ^ 2) →
      CompactSq (g.D.k - 1) (g.coreForm p (w.form p η) i) ai →
      ai ≤ C * (tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η)) ^ 2 :=
    fun i => core_chart_lower_bound w hg hp i
  have hcyl : ∀ j : Fin g.D.N, ∃ C : ℝ, 0 ≤ C ∧ ∀ (η : (w.f p).H) (bj : ℝ),
      g.TargetSq p (w.form p η) (‖η‖ ^ 2) →
      CylSq false (g.D.k - 1) g.D.δ (p.1 j) (g.neckForm p (w.form p η) j) 0 bj →
      bj ≤ C * (tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η)) ^ 2 :=
    fun j => cyl_piece_lower_bound w hg hp j
  choose Cc hCc_nn hCc using hcore
  choose Cn hCn_nn hCn using hcyl
  let K : ℝ := (∑ i : Fin g.c.m, Cc i) + (∑ j : Fin g.D.N, Cn j) + 1
  have hK_pos : 0 < K := by
    have h1 : 0 ≤ ∑ i : Fin g.c.m, Cc i := Finset.sum_nonneg fun i _ => hCc_nn i
    have h2 : 0 ≤ ∑ j : Fin g.D.N, Cn j := Finset.sum_nonneg fun j _ => hCn_nn j
    dsimp only [K]; linarith
  refine ⟨1 / Real.sqrt K, by positivity, fun η => ?_⟩
  have hT : g.TargetSq p (w.form p η) (‖η‖ ^ 2) := hSp.1.2.2.2.1 η
  rcases hT with ⟨hanti, a, b, ha_c, hb_c, hnorm_eq⟩
  have hT_full : g.TargetSq p (w.form p η) (‖η‖ ^ 2) := ⟨hanti, a, b, ha_c, hb_c, hnorm_eq⟩
  have hsum_a : ∑ i : Fin g.c.m, a i ≤
      (∑ i : Fin g.c.m, Cc i) * (tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η)) ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hCc i η (a i) hT_full (ha_c i)
  have hsum_b : ∑ j : Fin g.D.N, b j ≤
      (∑ j : Fin g.D.N, Cn j) * (tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η)) ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => hCn j η (b j) hT_full (hb_c j)
  have hsq_le : ‖η‖ ^ 2 ≤ K * (tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η)) ^ 2 := by
    have h0 : 0 ≤ (tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η)) ^ 2 := sq_nonneg _
    dsimp only [K]
    nlinarith
  have htgt_nn : 0 ≤ tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η) :=
    tgtNorm_nonneg _
  have hnorm_le : ‖η‖ ≤ Real.sqrt K * tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η) := by
    have hsq : (Real.sqrt K * tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η)) ^ 2 =
        K * (tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hK_pos.le]
    nlinarith [norm_nonneg η, mul_nonneg (Real.sqrt_nonneg K) htgt_nn]
  rw [one_div, inv_mul_le_iff₀ (Real.sqrt_pos.mpr hK_pos)]
  exact hnorm_le

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtNorm.Lower.Basic
