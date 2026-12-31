import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return.StripExt

/-! Seam reflection `y ↦ seam a y` preserves `IsPeriodicIn` and `HasPieceNormSq` on finite necks. -/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW.AtlasFamily

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return

set_option maxHeartbeats 1200000

section SeamRefl

variable {ι : Type*} [Fintype ι]

lemma seam_eq_sub (a : ℂ) (y : PlaneCoord) :
    seam a y = plane (6 * length a) (twist a) - y := by
  ext i; fin_cases i <;> simp [seam, plane]

lemma seam_invol (a : ℂ) (y : PlaneCoord) : seam a (seam a y) = y := by
  simp [seam_eq_sub]

private lemma volume_coord_eq_zero (i : Fin 2) (r : ℝ) :
    volume {y : PlaneCoord | y i = r} = 0 := by
  let S : AffineSubspace ℝ PlaneCoord :=
    { carrier := {y : PlaneCoord | y i = r}
      smul_vsub_vadd_mem := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ => by
        simp only [mem_setOf_eq] at hp₁ hp₂ hp₃ ⊢
        show (c • (p₁ -ᵥ p₂) +ᵥ p₃) i = r
        simp [hp₁, hp₂, hp₃] }
  have hne : S ≠ ⊤ := by
    intro h
    have hm : (r + 1) • planeDir i ∈ S := h.symm ▸ AffineSubspace.mem_top ℝ PlaneCoord _
    have : ((r + 1) • planeDir i) i = r := hm
    simp [planeDir, EuclideanSpace.single_apply] at this
  exact Measure.addHaar_affineSubspace volume S hne

private lemma measurePreserving_sub_left_restrict (c : PlaneCoord) {U : Set PlaneCoord}
    (hU : (fun y : PlaneCoord => c - y) ⁻¹' U = U) :
    MeasurePreserving (fun y : PlaneCoord => c - y) (volume.restrict U) (volume.restrict U) := by
  have hmp := (Measure.measurePreserving_sub_left (volume : Measure PlaneCoord) c).restrict_preimage_emb
    (Homeomorph.subLeft c).measurableEmbedding U
  simpa [hU] using hmp

private lemma measurePreserving_add_right_restrict (v : PlaneCoord) {U : Set PlaneCoord}
    (hU : (fun y : PlaneCoord => y + v) ⁻¹' U = U) :
    MeasurePreserving (fun y : PlaneCoord => y + v) (volume.restrict U) (volume.restrict U) := by
  have hmp := (measurePreserving_add_right (volume : Measure PlaneCoord) v).restrict_preimage_emb
    (Homeomorph.addRight v).measurableEmbedding U
  simpa [hU] using hmp

private lemma tsupport_comp_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : Y → ℝ) (e : X ≃ₜ Y) : tsupport (φ ∘ e) = e ⁻¹' tsupport φ := by
  rw [tsupport, tsupport, e.preimage_closure]
  rfl

private lemma chartWeakDeriv_comp_sub_left {U : Set PlaneCoord} (hU_open : IsOpen U)
    (c : PlaneCoord) (hU : (fun y : PlaneCoord => c - y) ⁻¹' U = U)
    {d : Fin 2} {f g : PlaneCoord → ℝ}
    (hfg : chartWeakDeriv U (planeDir d) f g) :
    chartWeakDeriv U (planeDir d) (fun y => f (c - y)) (fun y => -g (c - y)) := by
  have hmp := measurePreserving_sub_left_restrict c hU
  have hmp_vol := Measure.measurePreserving_sub_left (volume : Measure PlaneCoord) c
  have hloc : ∀ {F : PlaneCoord → ℝ}, LocallyIntegrableOn F U volume →
      LocallyIntegrableOn (fun y => F (c - y)) U volume := by
    intro F hF x hx
    have hcx : c - x ∈ U := by rw [← hU] at hx; exact hx
    obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp hU_open (c - x) hcx
    have hKU : Metric.closedBall (c - x) (r / 2) ⊆ U :=
      (Metric.closedBall_subset_ball (by linarith)).trans hbr
    have hFi : IntegrableOn F (Metric.closedBall (c - x) (r / 2)) volume :=
      (hF.mono_set hKU).integrableOn_isCompact (isCompact_closedBall _ _)
    refine ⟨Metric.closedBall x (r / 2),
      nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x (by linarith)), ?_⟩
    have hpre : (fun y => c - y) ⁻¹' Metric.closedBall (c - x) (r / 2) =
        Metric.closedBall x (r / 2) := by
      ext y; simp [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    rw [← hpre]
    exact (hmp_vol.integrableOn_comp_preimage (Homeomorph.subLeft c).measurableEmbedding).mpr hFi
  refine ⟨hloc hfg.1, (hloc hfg.2.1).neg, fun φ hφ => ?_⟩
  let ψ : PlaneCoord → ℝ := fun y => φ (c - y)
  have hψ_ts : tsupport ψ = (Homeomorph.subLeft c) ⁻¹' tsupport φ :=
    tsupport_comp_homeomorph φ (Homeomorph.subLeft c)
  have hψ_test : IsChartTestFunction U ψ := by
    refine ⟨fun m => (hφ.1 m).comp (contDiff_const.sub contDiff_id), ?_, ?_⟩
    · change IsCompact (tsupport ψ)
      rw [hψ_ts]; exact (Homeomorph.subLeft c).isCompact_preimage.mpr hφ.2.1
    · rw [hψ_ts, ← hU]; exact preimage_mono hφ.2.2
  have hfd : ∀ y, fderiv ℝ ψ y (planeDir d) = -fderiv ℝ φ (c - y) (planeDir d) := by
    intro y
    have h1 : HasFDerivAt (fun z : PlaneCoord => c - z)
        (-ContinuousLinearMap.id ℝ PlaneCoord) y := by
      simpa using (hasFDerivAt_const (𝕜 := ℝ) c y).sub (hasFDerivAt_id (𝕜 := ℝ) y)
    have h2 : HasFDerivAt φ (fderiv ℝ φ (c - y)) (c - y) :=
      ((hφ.1 1).differentiable (by decide) (c - y)).hasFDerivAt
    have h3 : HasFDerivAt ψ ((fderiv ℝ φ (c - y)).comp (-ContinuousLinearMap.id ℝ PlaneCoord)) y :=
      h2.comp y h1
    rw [h3.fderiv]; simp
  have h1 : ∫ y in U, f (c - y) * fderiv ℝ φ y (planeDir d) =
      ∫ y in U, f y * fderiv ℝ φ (c - y) (planeDir d) := by
    have := hmp.integral_comp (Homeomorph.subLeft c).measurableEmbedding
      (fun y => f y * fderiv ℝ φ (c - y) (planeDir d))
    simpa [sub_sub_cancel] using this
  have h2 : ∫ y in U, f y * fderiv ℝ φ (c - y) (planeDir d) =
      -(∫ y in U, f y * fderiv ℝ ψ y (planeDir d)) := by
    rw [← integral_neg]
    congr 1; ext y; rw [hfd y]; ring
  have h3 : ∫ y in U, g y * ψ y = ∫ y in U, g (c - y) * φ y := by
    have := hmp.integral_comp (Homeomorph.subLeft c).measurableEmbedding
      (fun y => g y * φ (c - y))
    simpa [ψ, sub_sub_cancel] using this.symm
  rw [h1, h2, hfg.2.2 ψ hψ_test, neg_neg, h3]
  simp only [neg_mul, integral_neg, neg_neg]

private lemma chartWeakDeriv_comp_add_right {U : Set PlaneCoord} (hU_open : IsOpen U)
    (v : PlaneCoord) (hU : (fun y : PlaneCoord => y + v) ⁻¹' U = U)
    {d : Fin 2} {f g : PlaneCoord → ℝ}
    (hfg : chartWeakDeriv U (planeDir d) f g) :
    chartWeakDeriv U (planeDir d) (fun y => f (y + v)) (fun y => g (y + v)) := by
  have hmp := measurePreserving_add_right_restrict v hU
  have hmp_vol := measurePreserving_add_right (volume : Measure PlaneCoord) v
  have hloc : ∀ {F : PlaneCoord → ℝ}, LocallyIntegrableOn F U volume →
      LocallyIntegrableOn (fun y => F (y + v)) U volume := by
    intro F hF x hx
    have hxv : x + v ∈ U := by rw [← hU] at hx; exact hx
    obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp hU_open (x + v) hxv
    have hKU : Metric.closedBall (x + v) (r / 2) ⊆ U :=
      (Metric.closedBall_subset_ball (by linarith)).trans hbr
    have hFi : IntegrableOn F (Metric.closedBall (x + v) (r / 2)) volume :=
      (hF.mono_set hKU).integrableOn_isCompact (isCompact_closedBall _ _)
    refine ⟨Metric.closedBall x (r / 2),
      nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x (by linarith)), ?_⟩
    have hpre : (fun y => y + v) ⁻¹' Metric.closedBall (x + v) (r / 2) =
        Metric.closedBall x (r / 2) := by
      ext y; simp [Metric.mem_closedBall, dist_eq_norm]
    rw [← hpre]
    exact (hmp_vol.integrableOn_comp_preimage (Homeomorph.addRight v).measurableEmbedding).mpr hFi
  refine ⟨hloc hfg.1, hloc hfg.2.1, fun φ hφ => ?_⟩
  let ψ : PlaneCoord → ℝ := fun y => φ (y - v)
  have hU_sub : (fun y : PlaneCoord => y - v) ⁻¹' U = U := by
    ext y; change y - v ∈ U ↔ y ∈ U
    have := congr_arg (fun s => y - v ∈ s) hU
    simpa [sub_add_cancel] using this.symm
  have hψ_ts : tsupport ψ = (Homeomorph.addRight (-v)) ⁻¹' tsupport φ := by
    have : ψ = φ ∘ Homeomorph.addRight (-v) := funext fun y => by simp [ψ, sub_eq_add_neg]
    rw [this]; exact tsupport_comp_homeomorph φ (Homeomorph.addRight (-v))
  have hψ_test : IsChartTestFunction U ψ := by
    refine ⟨fun m => (hφ.1 m).comp (contDiff_id.sub contDiff_const), ?_, ?_⟩
    · change IsCompact (tsupport ψ)
      rw [hψ_ts]; exact (Homeomorph.addRight (-v)).isCompact_preimage.mpr hφ.2.1
    · rw [hψ_ts]; intro y hy
      have : y - v ∈ tsupport φ := by simpa [sub_eq_add_neg] using hy
      rw [← hU_sub]; exact hφ.2.2 this
  have hfd : ∀ y, fderiv ℝ ψ (y + v) (planeDir d) = fderiv ℝ φ y (planeDir d) := by
    intro y
    have h1 : HasFDerivAt (fun z : PlaneCoord => z - v)
        (ContinuousLinearMap.id ℝ PlaneCoord) (y + v) := by
      simpa using (hasFDerivAt_id (𝕜 := ℝ) (y + v)).sub (hasFDerivAt_const (𝕜 := ℝ) v (y + v))
    have h2 : HasFDerivAt φ (fderiv ℝ φ y) ((y + v) - v) := by
      simpa [add_sub_cancel_right] using ((hφ.1 1).differentiable (by decide) y).hasFDerivAt
    have h3 : HasFDerivAt ψ ((fderiv ℝ φ y).comp (ContinuousLinearMap.id ℝ PlaneCoord)) (y + v) :=
      h2.comp (y + v) h1
    rw [h3.fderiv]; simp
  have h1 : ∫ y in U, f (y + v) * fderiv ℝ φ y (planeDir d) =
      ∫ y in U, f y * fderiv ℝ ψ y (planeDir d) := by
    have := hmp.integral_comp (Homeomorph.addRight v).measurableEmbedding
      (fun y => f y * fderiv ℝ ψ y (planeDir d))
    simpa [hfd] using this
  have h2 : ∫ y in U, g (y + v) * φ y = ∫ y in U, g y * ψ y := by
    have := hmp.integral_comp (Homeomorph.addRight v).measurableEmbedding
      (fun y => g y * ψ y)
    simpa [ψ, add_sub_cancel_right] using this
  rw [h1, hfg.2.2 ψ hψ_test, h2]

private lemma strip_preimage_add_period (S : ℝ) (c : ℝ) :
    (fun y : PlaneCoord => y + c • planeDir 0) ⁻¹' (CylinderRegion.finite 0 (6 * S)).strip =
      (CylinderRegion.finite 0 (6 * S)).strip := by
  ext y
  simp [CylinderRegion.strip, planeDir, EuclideanSpace.single_apply]

private lemma strip_preimage_seam (a : ℂ) :
    (fun y : PlaneCoord => plane (6 * length a) (twist a) - y) ⁻¹'
        (CylinderRegion.finite 0 (6 * length a)).strip =
      (CylinderRegion.finite 0 (6 * length a)).strip := by
  ext y
  have h1 : (plane (6 * length a) (twist a) - y) 1 = 6 * length a - y 1 := by simp [plane]
  simp only [mem_preimage, CylinderRegion.strip, mem_setOf_eq, h1]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma hasCovJet_periodic_one {S : ℝ} {k : ℕ} {f : PlaneCoord → ι → ℝ}
    {J : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hper : IsPeriodicIn (CylinderRegion.finite 0 (6 * S)) f)
    (hJ : HasCovJet (CylinderRegion.finite 0 (6 * S)).strip 0 k f J) :
    ∀ w : List (Fin 2), w.length ≤ k →
      (fun y => J w (y + planeDir 0)) =ᵐ[volume.restrict (CylinderRegion.finite 0 (6 * S)).strip]
        J w := by
  set U := (CylinderRegion.finite 0 (6 * S)).strip
  have hU_open : IsOpen U := (CylinderRegion.finite 0 (6 * S)).isOpen_strip
  have hU_add : (fun y : PlaneCoord => y + planeDir 0) ⁻¹' U = U := by
    simpa using strip_preimage_add_period S 1
  have hmp := measurePreserving_add_right_restrict (planeDir 0) hU_add
  intro w
  induction w with
  | nil =>
    intro _
    have h0 : f =ᵐ[volume.restrict U] J [] := hJ [] (Nat.zero_le k)
    have h0_shift : (fun y => f (y + planeDir 0)) =ᵐ[volume.restrict U]
        (fun y => J [] (y + planeDir 0)) := hmp.quasiMeasurePreserving.ae_eq_comp h0
    exact h0_shift.symm.trans (EventuallyEq.trans hper h0)
  | cons d w' ih =>
    intro hlen
    have hlen' : w'.length < k := by simp at hlen; omega
    have hih := ih (le_of_lt hlen')
    have hcomp : ∀ a : ι, (fun y => J (d :: w') (y + planeDir 0) a) =ᵐ[volume.restrict U]
        (fun y => J (d :: w') y a) := by
      intro a
      have hwd : chartWeakDeriv U (planeDir d) (fun y => J w' y a) (fun y => J (d :: w') y a) :=
        hasCovJet_step hU_open hJ hlen' a
      have hwd_shift := chartWeakDeriv_comp_add_right hU_open (planeDir 0) hU_add hwd
      have hwd_congr : chartWeakDeriv U (planeDir d) (fun y => J w' y a)
          (fun y => J (d :: w') (y + planeDir 0) a) :=
        chartWeakDeriv_congr (hih.mono fun y hy => congrFun hy a) EventuallyEq.rfl hwd_shift
      exact chartWeakDeriv.ae_unique hU_open hwd_congr hwd
    have hall : ∀ᵐ y ∂(volume.restrict U),
        ∀ a : ι, J (d :: w') (y + planeDir 0) a = J (d :: w') y a :=
      ae_all_iff.mpr hcomp
    exact hall.mono fun y hy => funext hy

private lemma ae_periodic_int {S : ℝ} {α : Type*} {F : PlaneCoord → α}
    (h1 : (fun y => F (y + planeDir 0)) =ᵐ[volume.restrict (CylinderRegion.finite 0 (6 * S)).strip] F)
    (n : ℤ) :
    (fun y => F (y + (n : ℝ) • planeDir 0)) =ᵐ[volume.restrict (CylinderRegion.finite 0 (6 * S)).strip] F := by
  set U := (CylinderRegion.finite 0 (6 * S)).strip
  have hmp_shift : ∀ c : ℝ,
      MeasurePreserving (fun y : PlaneCoord => y + c • planeDir 0) (volume.restrict U) (volume.restrict U) :=
    fun c => measurePreserving_add_right_restrict (c • planeDir 0) (strip_preimage_add_period S c)
  have hneg : (fun y => F (y + (-1 : ℝ) • planeDir 0)) =ᵐ[volume.restrict U] F := by
    have h := (hmp_shift (-1)).quasiMeasurePreserving.ae_eq_comp h1
    filter_upwards [h] with y hy
    have heq : y + (-1 : ℝ) • planeDir 0 + planeDir 0 = y := by
      rw [add_assoc]; simp
    simpa [heq] using hy.symm
  induction n using Int.induction_on with
  | hz => simp
  | hp k ih =>
    have hk := (hmp_shift (k : ℝ)).quasiMeasurePreserving.ae_eq_comp h1
    filter_upwards [hk, ih] with y hy1 hy2
    dsimp only [Function.comp_apply] at hy1
    have heq' : y + (↑(k + 1 : ℤ) : ℝ) • planeDir 0 = (y + (k : ℝ) • planeDir 0) + planeDir 0 := by
      push_cast; rw [add_smul, one_smul, add_assoc]
    rw [heq', hy1]; simpa using hy2
  | hn k ih =>
    have hk := (hmp_shift (-(k : ℝ))).quasiMeasurePreserving.ae_eq_comp hneg
    filter_upwards [hk, ih] with y hy1 hy2
    dsimp only [Function.comp_apply] at hy1
    have heq' : y + (↑(-(k : ℤ) - 1) : ℝ) • planeDir 0 =
        (y + (-(k : ℝ)) • planeDir 0) + (-1 : ℝ) • planeDir 0 := by
      push_cast; rw [sub_eq_add_neg, add_smul, add_assoc]
    rw [heq', hy1]; simpa using hy2

omit [Fintype ι] in
/-- Seam reflection `y ↦ seam a y` preserves `IsPeriodicIn` on a finite neck. -/
lemma isPeriodicIn_seam {a : ℂ} {f : PlaneCoord → ι → ℝ}
    (hper : IsPeriodicIn (CylinderRegion.finite 0 (6 * length a)) f) :
    IsPeriodicIn (CylinderRegion.finite 0 (6 * length a)) (fun y => f (seam a y)) := by
  have hmp_s := measurePreserving_sub_left_restrict (plane (6 * length a) (twist a))
    (strip_preimage_seam a)
  have hmp_m := measurePreserving_add_right_restrict ((-1 : ℝ) • planeDir 0)
    (strip_preimage_add_period (length a) (-1))
  have h1 := hmp_m.quasiMeasurePreserving.ae_eq_comp hper
  have h2 := hmp_s.quasiMeasurePreserving.ae_eq_comp h1
  filter_upwards [h2] with y hy
  have hseam_add : seam a (y + planeDir 0) = seam a y + (-1 : ℝ) • planeDir 0 := by
    ext i; fin_cases i <;> (simp [seam, plane, planeDir, EuclideanSpace.single_apply, sub_eq_add_neg]; try ring)
  have hcancel : (plane (6 * length a) (twist a) - y) + (-1 : ℝ) • planeDir 0 + planeDir 0 =
      plane (6 * length a) (twist a) - y := by rw [add_assoc]; simp
  rw [hseam_add]
  simpa [seam_eq_sub, hcancel] using hy.symm

private lemma integral_seam_eq {S t : ℝ} {I I' : PlaneCoord → ℝ}
    (hI_int : IntegrableOn I (CylinderRegion.finite 0 (6 * S)).period volume)
    (hI_per1 : (fun y => I (y + planeDir 0)) =ᵐ[volume.restrict (CylinderRegion.finite 0 (6 * S)).strip] I)
    (hI'_eq : ∀ y, I' y = I (plane (6 * S) t - y)) :
    IntegrableOn I' (CylinderRegion.finite 0 (6 * S)).period volume ∧
      ∫ y in (CylinderRegion.finite 0 (6 * S)).period, I' y =
        ∫ y in (CylinderRegion.finite 0 (6 * S)).period, I y := by
  set U := (CylinderRegion.finite 0 (6 * S)).strip
  set P := (CylinderRegion.finite 0 (6 * S)).period
  set n : ℤ := ⌊t⌋
  set α : ℝ := t - (n : ℝ)
  have hα0 : 0 ≤ α := sub_nonneg.mpr (Int.floor_le t)
  have hα1 : α < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)
  set Pa : Set PlaneCoord := {y | 0 < y 0 ∧ y 0 < α ∧ 0 < y 1 ∧ y 1 < 6 * S}
  set Pb : Set PlaneCoord := {y | α < y 0 ∧ y 0 < 1 ∧ 0 < y 1 ∧ y 1 < 6 * S}
  have h0 : Continuous (fun y : PlaneCoord => y 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous (fun y : PlaneCoord => y 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hPb_m : MeasurableSet Pb :=
    (isOpen_lt continuous_const h0).measurableSet.inter
      ((isOpen_lt h0 continuous_const).measurableSet.inter
        ((isOpen_lt continuous_const h1).measurableSet.inter
          (isOpen_lt h1 continuous_const).measurableSet))
  have hPa_sub_P : Pa ⊆ P := fun y hy => ⟨le_of_lt hy.1, lt_trans hy.2.1 hα1, le_of_lt hy.2.2.1, le_of_lt hy.2.2.2⟩
  have hPb_sub_P : Pb ⊆ P := fun y hy => ⟨le_trans hα0 (le_of_lt hy.1), hy.2.1, le_of_lt hy.2.2.1, le_of_lt hy.2.2.2⟩
  have hPa_sub_U : Pa ⊆ U := fun y hy => ⟨hy.2.2.1, hy.2.2.2⟩
  have hPb_sub_U : Pb ⊆ U := fun y hy => ⟨hy.2.2.1, hy.2.2.2⟩
  have hdisj : Disjoint Pa Pb := Set.disjoint_left.mpr fun _ h1 h2 => lt_asymm h1.2.1 h2.1
  have hP_ae_eq : (Pa ∪ Pb : Set PlaneCoord) =ᵐ[volume] P := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · rw [diff_eq_empty.mpr (union_subset hPa_sub_P hPb_sub_P)]; simp
    · refine measure_mono_null (t := {y : PlaneCoord | y 0 = 0} ∪ {y | y 0 = α} ∪
          {y | y 1 = 0} ∪ {y | y 1 = 6 * S}) (fun y hy => ?_) ?_
      · rcases hy with ⟨⟨h0l, h0u, h1l, h1u⟩, hnot⟩
        by_contra hnone
        simp only [mem_union, mem_setOf_eq, not_or] at hnone
        rcases hnone with ⟨⟨⟨h00, h0α⟩, h10⟩, h16⟩
        have hy0_pos : 0 < y 0 := lt_of_le_of_ne h0l (Ne.symm h00)
        have hy1_pos : 0 < y 1 := lt_of_le_of_ne h1l (Ne.symm h10)
        have hy1_lt : y 1 < 6 * S := lt_of_le_of_ne h1u h16
        rcases lt_or_gt_of_ne h0α with hlt | hgt
        · exact hnot (Or.inl ⟨hy0_pos, hlt, hy1_pos, hy1_lt⟩)
        · exact hnot (Or.inr ⟨hgt, h0u, hy1_pos, hy1_lt⟩)
      · exact measure_union_null
          (measure_union_null
            (measure_union_null (volume_coord_eq_zero 0 0) (volume_coord_eq_zero 0 α))
            (volume_coord_eq_zero 1 0))
          (volume_coord_eq_zero 1 (6 * S))
  have hca_pre : (fun y : PlaneCoord => plane (6 * S) α - y) ⁻¹' Pa = Pa := by
    ext y; simp only [mem_preimage, Pa, mem_setOf_eq]
    have h0' : (plane (6 * S) α - y) 0 = α - y 0 := by simp [plane]
    have h1' : (plane (6 * S) α - y) 1 = 6 * S - y 1 := by simp [plane]
    rw [h0', h1']; constructor <;> rintro ⟨a1, a2, a3, a4⟩ <;> refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hcb_pre : (fun y : PlaneCoord => plane (6 * S) (1 + α) - y) ⁻¹' Pb = Pb := by
    ext y; simp only [mem_preimage, Pb, mem_setOf_eq]
    have h0' : (plane (6 * S) (1 + α) - y) 0 = 1 + α - y 0 := by simp [plane]
    have h1' : (plane (6 * S) (1 + α) - y) 1 = 6 * S - y 1 := by simp [plane]
    rw [h0', h1']; constructor <;> rintro ⟨a1, a2, a3, a4⟩ <;> refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hmp_a := measurePreserving_sub_left_restrict (plane (6 * S) α) hca_pre
  have hmp_b := measurePreserving_sub_left_restrict (plane (6 * S) (1 + α)) hcb_pre
  have hI'_Pa : I' =ᵐ[volume.restrict Pa] (fun y => I (plane (6 * S) α - y)) := by
    have hper_Pa := hmp_a.quasiMeasurePreserving.ae_eq_comp
      (ae_restrict_of_ae_restrict_of_subset hPa_sub_U (ae_periodic_int hI_per1 n))
    filter_upwards [hper_Pa] with y hy
    have hce : plane (6 * S) t - y = plane (6 * S) α - y + (n : ℝ) • planeDir 0 := by
      ext i; fin_cases i <;> (simp [plane, planeDir, EuclideanSpace.single_apply, α]; try ring)
    rw [hI'_eq y, hce]; exact hy
  have hI'_Pb : I' =ᵐ[volume.restrict Pb] (fun y => I (plane (6 * S) (1 + α) - y)) := by
    have hper_Pb := hmp_b.quasiMeasurePreserving.ae_eq_comp
      (ae_restrict_of_ae_restrict_of_subset hPb_sub_U (ae_periodic_int hI_per1 (n - 1)))
    filter_upwards [hper_Pb] with y hy
    have hce : plane (6 * S) t - y = plane (6 * S) (1 + α) - y + ((n - 1 : ℤ) : ℝ) • planeDir 0 := by
      ext i; fin_cases i <;> (simp [plane, planeDir, EuclideanSpace.single_apply, α]; try ring)
    rw [hI'_eq y, hce]; exact hy
  have hI_Pa : IntegrableOn I Pa volume := hI_int.mono_set hPa_sub_P
  have hI_Pb : IntegrableOn I Pb volume := hI_int.mono_set hPb_sub_P
  have hI'_Pa_int : IntegrableOn I' Pa volume :=
    ((hmp_a.integrable_comp_emb (Homeomorph.subLeft _).measurableEmbedding).mpr hI_Pa).congr hI'_Pa.symm
  have hI'_Pb_int : IntegrableOn I' Pb volume :=
    ((hmp_b.integrable_comp_emb (Homeomorph.subLeft _).measurableEmbedding).mpr hI_Pb).congr hI'_Pb.symm
  refine ⟨(hI'_Pa_int.union hI'_Pb_int).congr_set_ae hP_ae_eq.symm, ?_⟩
  rw [← setIntegral_congr_set hP_ae_eq, ← setIntegral_congr_set hP_ae_eq,
    setIntegral_union hdisj hPb_m hI'_Pa_int hI'_Pb_int,
    setIntegral_union hdisj hPb_m hI_Pa hI_Pb]
  congr 1
  · rw [integral_congr_ae hI'_Pa]
    exact hmp_a.integral_comp (Homeomorph.subLeft _).measurableEmbedding I
  · rw [integral_congr_ae hI'_Pb]
    exact hmp_b.integral_comp (Homeomorph.subLeft _).measurableEmbedding I

/-- Seam reflection `y ↦ seam a y` preserves `HasPieceNormSq` with the exact same norm squared `r`. -/
lemma hasPieceNormSq_seam {a : ℂ} {k : ℕ} {δ r : ℝ} {f : PlaneCoord → ι → ℝ}
    (hper : IsPeriodicIn (CylinderRegion.finite 0 (6 * length a)) f)
    (h : HasPieceNormSq (CylinderRegion.finite 0 (6 * length a)) 0 k δ 0 f r) :
    HasPieceNormSq (CylinderRegion.finite 0 (6 * length a)) 0 k δ 0 (fun y => f (seam a y)) r := by
  set S := length a
  set t := twist a
  set c := plane (6 * S) t
  set R := CylinderRegion.finite 0 (6 * S)
  set U := R.strip
  obtain ⟨J, hJ, hwn⟩ := h
  have hU_open : IsOpen U := R.isOpen_strip
  have hU_seam : (fun y : PlaneCoord => c - y) ⁻¹' U = U := strip_preimage_seam a
  have hmp_seam := measurePreserving_sub_left_restrict c hU_seam
  let J' : List (Fin 2) → PlaneCoord → ι → ℝ :=
    fun w y => ((-1 : ℝ) ^ w.length) • J w (c - y)
  have hJ' : HasCovJet U 0 k (fun y => f (seam a y)) J' := by
    intro w hw
    induction w with
    | nil =>
      have h0 := hmp_seam.quasiMeasurePreserving.ae_eq_comp (hJ [] (Nat.zero_le k))
      filter_upwards [h0] with y hy
      simpa [J', seam_eq_sub] using hy
    | cons d w' ih =>
      have hlen' : w'.length < k := by simp at hw; omega
      refine ⟨J' w', ih (le_of_lt hlen'), J' (d :: w'), fun a_idx => ?_, by simp⟩
      have hwd : chartWeakDeriv U (planeDir d) (fun y => J w' y a_idx)
          (fun y => J (d :: w') y a_idx) := hasCovJet_step hU_open hJ hlen' a_idx
      have hwd_sub := chartWeakDeriv_comp_sub_left hU_open c hU_seam hwd
      refine ⟨fun x hx => by
          obtain ⟨s, hs, hint⟩ := hwd_sub.1 x hx
          exact ⟨s, hs, by simpa [J'] using hint.const_mul ((-1 : ℝ) ^ w'.length)⟩,
        fun x hx => by
          obtain ⟨s, hs, hint⟩ := hwd_sub.2.1 x hx
          refine ⟨s, hs, ?_⟩
          have h := hint.const_mul ((-1 : ℝ) ^ w'.length)
          have hfun : (fun y => (-1 : ℝ) ^ w'.length * (-J (d :: w') (c - y) a_idx)) =
              (fun y => J' (d :: w') y a_idx) := by
            ext y; simp [J', pow_succ]
          rwa [hfun] at h,
        fun φ hφ => ?_⟩
      have h := congrArg (((-1 : ℝ) ^ w'.length) * ·) (hwd_sub.2.2 φ hφ)
      dsimp only at h
      have hL : ∫ x in U, J' w' x a_idx * fderiv ℝ φ x (planeDir d) =
          (-1 : ℝ) ^ w'.length * ∫ x in U, J w' (c - x) a_idx * fderiv ℝ φ x (planeDir d) := by
        rw [← integral_mul_left]; congr 1; ext x; simp [J', mul_assoc]
      have hR : ∫ x in U, J' (d :: w') x a_idx * φ x =
          (-1 : ℝ) ^ w'.length * ∫ x in U, -J (d :: w') (c - x) a_idx * φ x := by
        rw [← integral_mul_left]; congr 1; ext x; simp [J', pow_succ]; ring
      rw [hL, hR, h, mul_neg]
  set I := weightedIntegrand k δ R.distance (pieceJets 0 f J)
  set I' := weightedIntegrand k δ R.distance (pieceJets 0 (fun y => f (seam a y)) J')
  have hI'_eq : ∀ y, I' y = I (c - y) := by
    intro y
    have hdist : R.distance (c - y) = R.distance y := by
      have h1 : (c - y) 1 = 6 * S - y 1 := by simp [c, plane]
      simp only [R, CylinderRegion.distance, h1, sub_zero]
      rw [min_comm]; congr 1; ring
    have hpj : ∀ j, pieceJets 0 (fun z => f (seam a z)) J' y j = pieceJets 0 f J (c - y) j := by
      intro j; cases j with
      | zero => simp [pieceJets, seam_eq_sub, c, S, t]
      | succ m =>
        simp only [pieceJets, covTensorNormSq, J', frameNormSq, Pi.smul_apply, smul_eq_mul,
          List.length_ofFn]
        congr 1
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun a_idx _ => ?_
        rw [mul_pow, ← pow_mul, mul_comm (m + 1) 2, pow_mul]
        norm_num
    simp only [I', I, weightedIntegrand, hpj, hdist]
  have hI_per1 : (fun y => I (y + planeDir 0)) =ᵐ[volume.restrict U] I := by
    have hJper := hasCovJet_periodic_one hper hJ
    have hJall : ∀ᵐ y ∂(volume.restrict U),
        f (y + planeDir 0) = f y ∧
        ∀ (m : Fin (k + 1)) (w : Fin m.1 → Fin 2),
          J (List.ofFn w) (y + planeDir 0) = J (List.ofFn w) y := by
      refine hper.and ?_
      rw [ae_all_iff]; intro m
      rw [ae_all_iff]; intro w
      exact hJper (List.ofFn w) (by simp; omega)
    filter_upwards [hJall] with y ⟨hf_y, hJ_y⟩
    have hdist : R.distance (y + planeDir 0) = R.distance y := by
      simpa using R.distance_add_period y 1
    have hpj : ∀ j ∈ Finset.range (k + 1),
        pieceJets 0 f J (y + planeDir 0) j = pieceJets 0 f J y j := by
      intro j hj
      have hjk : j < k + 1 := Finset.mem_range.mp hj
      cases j with
      | zero => simp [pieceJets, hf_y]
      | succ m =>
        simp only [pieceJets, covTensorNormSq]
        congr 1
        exact Finset.sum_congr rfl fun w _ => by rw [hJ_y ⟨m + 1, hjk⟩ w]
    simp only [I, weightedIntegrand, hdist]
    rw [Finset.sum_congr rfl fun j hj => by rw [hpj j hj]]
  obtain ⟨hI'_all, hint_eq⟩ := integral_seam_eq hwn.1 hI_per1 hI'_eq
  refine ⟨J', hJ', hI'_all, ?_⟩
  rw [hwn.2]
  simp only [weightedIntegral, weightedIntegrand, I', R] at hint_eq ⊢
  exact congrArg (frameNormSq 0 + ·) hint_eq.symm

end SeamRefl

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return
