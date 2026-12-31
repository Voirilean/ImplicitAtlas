import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.WeakJet
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.Reps

/-!
# Angular `1`-Periodicity of Weak Covariant Jets on Cylindrical Strips

Proves that any `HasCovJet r.strip 0 k f G` of a `1`-periodic function `IsPeriodicIn r f`
is itself `1`-periodic almost everywhere on `r.strip`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge (weak_congr)
open MeasureTheory Set Filter Metric
open scoped Topology

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise

lemma preimage_add_planeDir0_strip (r : CylinderRegion) :
    (fun y : PlaneCoord => y + planeDir 0) ⁻¹' r.strip = r.strip := by
  ext y
  cases r <;> simp [CylinderRegion.strip, planeDir_zero_apply]

private lemma chartWeakDeriv_shift_dir0_local {U : Set PlaneCoord} (hU : IsOpen U)
    (hpre : (fun y : PlaneCoord => y + planeDir 0) ⁻¹' U = U)
    {d : Fin 2} {u v : PlaneCoord → ℝ}
    (huv : chartWeakDeriv U (planeDir d) u v) :
    chartWeakDeriv U (planeDir d) (fun y => u (y + planeDir 0)) (fun y => v (y + planeDir 0)) := by
  let e : PlaneCoord ≃ᵐ PlaneCoord :=
    { toFun := fun y => y + planeDir 0
      invFun := fun y => y - planeDir 0
      left_inv := fun y => add_sub_cancel_right y _
      right_inv := fun y => sub_add_cancel y _
      measurable_toFun := measurable_id.add_const _
      measurable_invFun := measurable_id.sub_const _ }
  have hmp : MeasurePreserving e (volume.restrict U) (volume.restrict U) := by
    have h := (measurePreserving_add_right volume (planeDir 0)).restrict_preimage hU.measurableSet
    rwa [hpre] at h
  have hloc_t : ∀ {z : PlaneCoord → ℝ}, LocallyIntegrableOn z U volume →
      LocallyIntegrableOn (fun y => z (y + planeDir 0)) U volume := by
    intro z hz x hx
    have hfx : e x ∈ U := by
      have : x ∈ (fun y : PlaneCoord => y + planeDir 0) ⁻¹' U := by rwa [hpre]
      exact this
    obtain ⟨s, hs, hint⟩ := hz (e x) hfx
    rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hfx)] at hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
    have hint_cb : IntegrableOn z (Metric.closedBall (e x) (ε / 2)) volume :=
      hint.mono_set ((Metric.closedBall_subset_ball (half_lt_self hε)).trans hball)
    refine ⟨e ⁻¹' Metric.closedBall (e x) (ε / 2),
      nhdsWithin_le_nhds ((continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
        (Metric.closedBall_mem_nhds _ (half_pos hε))), ?_⟩
    exact (((measurePreserving_add_right volume (planeDir 0)).restrict_preimage
      measurableSet_closedBall).integrable_comp_emb e.measurableEmbedding).mpr hint_cb
  refine ⟨hloc_t huv.1, hloc_t huv.2.1, fun φ hφ => ?_⟩
  have hφ' : IsChartTestFunction U (fun y => φ (y - planeDir 0)) := by
    let hhomeo : Homeomorph PlaneCoord PlaneCoord := Homeomorph.subRight (planeDir 0)
    have hts : tsupport (fun y => φ (y - planeDir 0)) = (· - planeDir 0) ⁻¹' tsupport φ := by
      simpa [hhomeo] using tsupport_comp_homeomorph φ hhomeo
    refine ⟨fun m => (hφ.1 m).comp (contDiff_id.sub contDiff_const), ?_, ?_⟩
    · rw [HasCompactSupport, hts]
      have : (· - planeDir 0) ⁻¹' tsupport φ = (· + planeDir 0) '' tsupport φ := by
        ext y; constructor
        · intro hy; exact ⟨y - planeDir 0, hy, sub_add_cancel y _⟩
        · rintro ⟨z, hz, rfl⟩; simpa using hz
      rw [this]
      exact hφ.2.1.image (continuous_id.add continuous_const)
    · rw [hts]
      intro y hy
      have hz : y - planeDir 0 ∈ U := hφ.2.2 hy
      have : y - planeDir 0 ∈ (fun z : PlaneCoord => z + planeDir 0) ⁻¹' U := by rwa [hpre]
      simpa [sub_add_cancel] using this
  have hderiv : ∀ y, fderiv ℝ (fun z => φ (z - planeDir 0)) y (planeDir d) =
      fderiv ℝ φ (y - planeDir 0) (planeDir d) := fun y => by
    have h1 : HasFDerivAt (fun z : PlaneCoord => z - planeDir 0)
        (ContinuousLinearMap.id ℝ PlaneCoord) y := (hasFDerivAt_id y).sub_const _
    have h2 : HasFDerivAt φ (fderiv ℝ φ (y - planeDir 0)) (y - planeDir 0) :=
      ((hφ.1 1).differentiable le_rfl (y - planeDir 0)).hasFDerivAt
    have hcomp : (fun z => φ (z - planeDir 0)) = φ ∘ (fun z => z - planeDir 0) := rfl
    rw [hcomp, (h2.comp y h1).fderiv]; simp
  have hkey := huv.2.2 (fun z => φ (z - planeDir 0)) hφ'
  have h1 : ∫ y in U, u (y + planeDir 0) * fderiv ℝ φ y (planeDir d) =
      ∫ y in U, u y * fderiv ℝ (fun z => φ (z - planeDir 0)) y (planeDir d) := by
    have h1a := hmp.integral_comp' (g := fun y => u y * fderiv ℝ (fun z => φ (z - planeDir 0)) y (planeDir d))
    have h1b : (fun y => u (e y) * fderiv ℝ (fun z => φ (z - planeDir 0)) (e y) (planeDir d)) =
        fun y => u (y + planeDir 0) * fderiv ℝ φ y (planeDir d) := by
      ext y; simp only [e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, hderiv, add_sub_cancel_right]
    rwa [h1b] at h1a
  have h2 : ∫ y in U, v (y + planeDir 0) * φ y =
      ∫ y in U, v y * φ (y - planeDir 0) := by
    have := hmp.integral_comp' (g := fun y => v y * φ (y - planeDir 0))
    simp only [e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, add_sub_cancel_right] at this
    exact this
  rw [h1, h2]; exact hkey

/-- `HasCovJet` on `r.strip` is `1`-periodic a.e. whenever `f` is `IsPeriodicIn r`. -/
theorem hasCovJet_region_periodic_ae {ι : Type*} [Fintype ι] {r : CylinderRegion} {k : ℕ}
    {f : PlaneCoord → ι → ℝ} {G : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hper : IsPeriodicIn r f) (hG : HasCovJet r.strip 0 k f G)
    (w : List (Fin 2)) (hw : w.length ≤ k) :
    (fun y => G w (y + planeDir 0)) =ᵐ[volume.restrict r.strip] G w := by
  have hpre := preimage_add_planeDir0_strip r
  have hmp : MeasurePreserving (fun y : PlaneCoord => y + planeDir 0)
      (volume.restrict r.strip) (volume.restrict r.strip) := by
    have h := (measurePreserving_add_right volume (planeDir 0)).restrict_preimage
      r.isOpen_strip.measurableSet
    rwa [hpre] at h
  have htr : HasCovJet r.strip 0 k (fun y => f (y + planeDir 0))
      (fun u y => G u (y + planeDir 0)) := by
    intro u hu
    induction u with
    | nil => exact hmp.quasiMeasurePreserving.ae_eq_comp (hG [] hu)
    | cons d u' ih =>
      refine ⟨fun y => G u' (y + planeDir 0), ih (Nat.le_of_succ_le hu), ?_⟩
      rw [chartWeakCovDeriv_zero_iff]
      intro i
      rcases hG (d :: u') hu with ⟨m, hm, hd⟩
      have heq := chartWeakCovWord_zero_ae_unique r.isOpen_strip u'
        EventuallyEq.rfl (hG u' (Nat.le_of_succ_le hu)) hm
      have hd' := (chartWeakCovDeriv_zero_iff d m (G (d :: u'))).mp hd i
      have hd'' := weak_congr r.isOpen_strip hd'
        (heq.symm.mono fun x hx => congrFun hx i) EventuallyEq.rfl
      exact chartWeakDeriv_shift_dir0_local r.isOpen_strip hpre hd''
  exact HasCovJet.ae_unique r.isOpen_strip hper htr hG w hw

lemma cylinderRegion_distance_nonneg (r : CylinderRegion) {x : PlaneCoord} (hx : x ∈ r.period) :
    0 ≤ r.distance x := by
  cases r with
  | positive a => simp only [CylinderRegion.period, mem_setOf_eq] at hx; simp [CylinderRegion.distance]; linarith
  | negative b => simp only [CylinderRegion.period, mem_setOf_eq] at hx; simp [CylinderRegion.distance]; linarith
  | finite a b =>
    simp only [CylinderRegion.period, mem_setOf_eq] at hx
    simp only [CylinderRegion.distance, le_min_iff]; constructor <;> linarith

lemma cylinderRegion_period_measurableSet (r : CylinderRegion) : MeasurableSet r.period := by
  have hm0 : Measurable (fun x : PlaneCoord => x 0) := (continuous_apply 0).measurable
  have hm1 : Measurable (fun x : PlaneCoord => x 1) := (continuous_apply 1).measurable
  cases r with
  | positive a =>
    exact (measurableSet_le measurable_const hm0).inter
      ((measurableSet_lt hm0 measurable_const).inter (measurableSet_le measurable_const hm1))
  | negative b =>
    exact (measurableSet_le measurable_const hm0).inter
      ((measurableSet_lt hm0 measurable_const).inter (measurableSet_le hm1 measurable_const))
  | finite a b =>
    exact (measurableSet_le measurable_const hm0).inter
      ((measurableSet_lt hm0 measurable_const).inter
        ((measurableSet_le measurable_const hm1).inter (measurableSet_le hm1 measurable_const)))

lemma ball_subset_period_union (r : CylinderRegion) {y₀ : PlaneCoord} {ρ' : ℝ}
    (hsub : Metric.ball y₀ ρ' ⊆ r.strip) (hy0_lo : 0 ≤ y₀ 0) (hy0_hi : y₀ 0 < 1)
    (hρ1 : ρ' ≤ 1 / 4) (hρ2 : ρ' ≤ (1 - y₀ 0) / 2) :
    Metric.ball y₀ ρ' ⊆ r.period ∪ ((fun x => x + planeDir 0) ⁻¹' r.period) := by
  intro x hx
  have hxs : x ∈ r.strip := hsub hx
  have hdx : |x 0 - y₀ 0| < ρ' := by
    have hle : |x 0 - y₀ 0| ≤ ‖x - y₀‖ := by
      rw [← Real.sqrt_sq_eq_abs, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      have hsq := Finset.single_le_sum (f := fun i : Fin 2 => ‖(x - y₀) i‖ ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 2))
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    exact lt_of_le_of_lt hle (Metric.mem_ball.mp hx)
  have hx_hi : x 0 < 1 := by linarith [(abs_lt.mp hdx).2]
  have hx_lo : -1 / 4 < x 0 := by linarith [(abs_lt.mp hdx).1]
  by_cases hx0 : 0 ≤ x 0
  · left
    cases r with
    | positive a => simp only [CylinderRegion.strip, mem_setOf_eq] at hxs; exact ⟨hx0, hx_hi, le_of_lt hxs⟩
    | negative b => simp only [CylinderRegion.strip, mem_setOf_eq] at hxs; exact ⟨hx0, hx_hi, le_of_lt hxs⟩
    | finite a b => simp only [CylinderRegion.strip, mem_setOf_eq] at hxs; exact ⟨hx0, hx_hi, le_of_lt hxs.1, le_of_lt hxs.2⟩
  · right
    push_neg at hx0
    have h0 : (x + planeDir 0) 0 = x 0 + 1 := by simp [planeDir_zero_apply]
    have h1 : (x + planeDir 0) 1 = x 1 := by simp [planeDir_zero_apply]
    cases r with
    | positive a => simp only [CylinderRegion.strip, mem_setOf_eq] at hxs; exact ⟨by linarith, by linarith, by linarith⟩
    | negative b => simp only [CylinderRegion.strip, mem_setOf_eq] at hxs; exact ⟨by linarith, by linarith, by linarith⟩
    | finite a b => simp only [CylinderRegion.strip, mem_setOf_eq] at hxs; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise
end
