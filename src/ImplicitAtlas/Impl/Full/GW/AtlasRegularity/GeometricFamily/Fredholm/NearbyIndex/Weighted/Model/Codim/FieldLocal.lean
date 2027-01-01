import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim.Constraint
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange.Probes
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.CylGraph

/-! # Local Representatives and Collar Compatibility for Model Sections -/
noncomputable section
open scoped Manifold ContDiff Topology ENNReal BigOperators
open MeasureTheory Set Metric Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart (localChartAnalysis)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange (end_local)
open ImplicitAtlas.Impl.Full.EL.PuncturedTargetRegression (ae_periodic_int)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces (localRepresentative)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
variable {I : Context} {g : G I} {p : g.D.P}

/-! ### 1. Continuous core representative `coreVal` on `D.coreSurf` -/

lemma exists_coreVal (hg : g.Good) (hp : p ∈ g.D.Ω)
    {s : SrcTuple (modelWeightedAtlasData hg hp).dummyData}
    (hs : s ∈ srcSections (modelWeightedAtlasData hg hp).dummyData g.D.k g.D.δ (1 / 2)) :
    ∃ coreVal : g.D.Riem p → I.V,
      (∀ (a : ModelChart g p) (z : g.D.Riem p),
        z ∈ ((modelWeightedAtlasData hg hp).S.chart a).source →
        z ∈ (modelWeightedAtlasData hg hp).dummyData.coreSurf →
        IsPointValue (modelWeightedAtlasData hg hp).S s.1 a z
          ((modelWeightedAtlasData hg hp).srcTriv a z (coreVal z))) ∧
      (∀ a : ModelChart g p,
        ContinuousOn (fun y => (modelWeightedAtlasData hg hp).srcTriv a
            (((modelWeightedAtlasData hg hp).S.chart a).symm y)
            (coreVal (((modelWeightedAtlasData hg hp).S.chart a).symm y)))
          ((modelWeightedAtlasData hg hp).dummyData.puncturedCore a) ∧
        s.1 a =ᵐ[volume.restrict ((modelWeightedAtlasData hg hp).dummyData.puncturedCore a)]
          (fun y => (modelWeightedAtlasData hg hp).srcTriv a
            (((modelWeightedAtlasData hg hp).S.chart a).symm y)
            (coreVal (((modelWeightedAtlasData hg hp).S.chart a).symm y)))) := by
  classical
  let A := modelWeightedAtlasData hg hp
  let D := A.dummyData
  have hk6 : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hval_ex : ∀ z : g.D.Riem p, z ∈ D.coreSurf →
      ∃ v : I.V, ∀ a : ModelChart g p, z ∈ (A.S.chart a).source →
        IsPointValue A.S s.1 a z (A.srcTriv a z v) := by
    intro z hzc
    obtain ⟨a₀, hza₀, _⟩ := D.puncturedCore_cover hzc
    obtain ⟨_, _, hval⟩ := exists_core_value_model hg hp a₀ z hza₀ hzc
    obtain ⟨w₀, hw₀, _⟩ := hval s.1 hs.1
    refine ⟨(A.srcTriv a₀ z).symm w₀, fun b hzb => ?_⟩
    have htr := punctured_change_model hg hp hs.1.1 a₀ b z hzc w₀ hw₀ hzb
    have hmat : (A.src.trans a₀ b z).mulVec w₀ = A.srcTriv b z ((A.srcTriv a₀ z).symm w₀) := by
      have h1 := A.srcTriv_trans a₀ b z hza₀ hzb ((A.srcTriv a₀ z).symm w₀)
      rw [LinearEquiv.apply_symm_apply] at h1
      exact h1.symm
    rwa [hmat] at htr
  let coreVal : g.D.Riem p → I.V := fun z =>
    if hz : z ∈ D.coreSurf then (hval_ex z hz).choose else 0
  have hcore_pv : ∀ (a : ModelChart g p) (z : g.D.Riem p),
      z ∈ (A.S.chart a).source → z ∈ D.coreSurf →
      IsPointValue A.S s.1 a z (A.srcTriv a z (coreVal z)) := by
    intro a z hza hzc
    simp only [coreVal, dif_pos hzc]
    exact (hval_ex z hzc).choose_spec a hza
  refine ⟨coreVal, hcore_pv, fun a => ?_⟩
  set U := D.puncturedCore a
  have hU : IsOpen U := isOpen_puncturedCore_model hg hp a
  have hUt : U ⊆ (A.S.chart a).target := fun y hy =>
    (subset_closure.trans (A.S.relCompact_core a).2) hy.1
  have hrep : ∀ i : G.UnitFrame (I := I), ∃ G : PlaneCoord → ℝ,
      ContDiffOn ℝ ((0 : ℕ) : ℕ) G U ∧ (fun y => s.1 a y i) =ᵐ[volume.restrict U] G := fun i =>
    localChartAnalysis.2.2.2.2 U hU g.D.k 0 2 exponent_two (pointwise_two hk6) _ (hs.1.2 a i)
  choose G hGc hGae using hrep
  set F : PlaneCoord → I.R := fun y i => G i y
  have hFc : ContinuousOn F U := continuousOn_pi.2 fun i => (hGc i).continuousOn
  have hFae : s.1 a =ᵐ[volume.restrict U] F := by
    filter_upwards [eventually_all.2 hGae] with y hy
    exact funext hy
  have hFeq : EqOn F (fun y => A.srcTriv a ((A.S.chart a).symm y) (coreVal ((A.S.chart a).symm y))) U := by
    intro y hy
    have hysrc : (A.S.chart a).symm y ∈ (A.S.chart a).source :=
      (A.S.chart a).map_target (hUt hy)
    have hrinv : (A.S.chart a) ((A.S.chart a).symm y) = y :=
      (A.S.chart a).right_inv (hUt hy)
    have hpvF : IsPointValue A.S s.1 a ((A.S.chart a).symm y) (F y) :=
      ⟨hysrc, F, U, hU, by rwa [hrinv], hUt, hFc, hFae, by rw [hrinv]⟩
    have hpvC := hcore_pv a ((A.S.chart a).symm y) hysrc hy.2
    exact pointValue_unique hpvF hpvC
  refine ⟨hFc.congr (fun y hy => (hFeq hy).symm), ?_⟩
  filter_upwards [hFae, ae_restrict_mem hU.measurableSet] with y hy1 hyU
  exact hy1.trans (hFeq hyU)

/-! ### 2. Continuous `1`-periodic end remainders `ρ` -/

lemma eqOn_open_of_ae_eq {α : Type*} [TopologicalSpace α] [T2Space α]
    {U : Set PlaneCoord} (hU : IsOpen U) {f₁ f₂ : PlaneCoord → α}
    (h1 : ContinuousOn f₁ U) (h2 : ContinuousOn f₂ U)
    (hae : f₁ =ᵐ[volume.restrict U] f₂) : EqOn f₁ f₂ U := by
  intro x hx
  by_contra hne
  have hopen : IsOpen {y ∈ U | f₁ y ≠ f₂ y} := by
    have hc : ContinuousOn (fun y => (f₁ y, f₂ y)) U := h1.prod h2
    simpa [Set.preimage, Set.setOf_and] using
      hc.isOpen_inter_preimage hU isClosed_diagonal.isOpen_compl
  have hnonempty : ({y ∈ U | f₁ y ≠ f₂ y}).Nonempty := ⟨x, hx, hne⟩
  have hpos : 0 < volume {y ∈ U | f₁ y ≠ f₂ y} := hopen.measure_pos volume hnonempty
  have hzero : volume {y ∈ U | f₁ y ≠ f₂ y} = 0 := by
    have h := (ae_restrict_iff' hU.measurableSet).mp hae
    exact measure_mono_null (fun y hy => fun h' => hy.2 (h' hy.1)) (ae_iff.mp h)
  exact hpos.ne' hzero

lemma exists_endRem (hg : g.Good) (hp : p ∈ g.D.Ω)
    {s : SrcTuple (modelWeightedAtlasData hg hp).dummyData}
    (hs : s ∈ srcSections (modelWeightedAtlasData hg hp).dummyData g.D.k g.D.δ (1 / 2))
    (e : NodeEnd g p) :
    ∃ ρ : PlaneCoord → I.R,
      ContinuousOn ρ ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip ∧
      s.2.2 e =ᵐ[volume.restrict ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip] ρ ∧
      ∀ (m : ℤ) (y : PlaneCoord),
        y ∈ ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip →
        ρ (y + (m : ℝ) • planeDir 0) = ρ y := by
  let A := modelWeightedAtlasData hg hp
  let D := A.dummyData
  have hk6 : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hstrip_open : IsOpen (D.endData e).region.strip :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have hloc : IsChartSobolevLocVec (D.endData e).region.strip g.D.k 2 (s.2.2 e) := by
    intro i V hV hVc
    obtain ⟨_, _, h⟩ := end_local .positive 1 (m := g.D.k) (by omega) hVc.1 hVc.2 hV subset_closure
    exact (h (fun y => s.2.2 e y i) (hs.2.2.1 e i)).1
  obtain ⟨ρ, hρc, hρae⟩ := localRepresentative hstrip_open (by omega) hloc
  refine ⟨ρ, hρc, hρae, fun m => ?_⟩
  have hshift_mem : ∀ y, y ∈ (D.endData e).region.strip →
      y + (m : ℝ) • planeDir 0 ∈ (D.endData e).region.strip := by
    intro y hy
    change 1 < (y + (m : ℝ) • planeDir 0) 1
    simpa [planeDir, EuclideanSpace.single_apply] using hy
  have hρc_shift : ContinuousOn (fun y => ρ (y + (m : ℝ) • planeDir 0)) (D.endData e).region.strip :=
    hρc.comp (continuous_id.add continuous_const).continuousOn hshift_mem
  have hmp : MeasurePreserving (fun y : PlaneCoord => y + (m : ℝ) • planeDir 0) volume volume :=
    measurePreserving_add_right volume ((m : ℝ) • planeDir 0)
  have hρae_shift : (fun y => s.2.2 e (y + (m : ℝ) • planeDir 0)) =ᵐ[volume.restrict (D.endData e).region.strip]
      (fun y => ρ (y + (m : ℝ) • planeDir 0)) := by
    have h1 := (ae_restrict_iff' hstrip_open.measurableSet).mp hρae
    have h2 : ∀ᵐ y ∂volume, y + (m : ℝ) • planeDir 0 ∈ (D.endData e).region.strip →
        s.2.2 e (y + (m : ℝ) • planeDir 0) = ρ (y + (m : ℝ) • planeDir 0) :=
      hmp.quasiMeasurePreserving.ae h1
    change ∀ᵐ y ∂volume.restrict (D.endData e).region.strip,
      s.2.2 e (y + (m : ℝ) • planeDir 0) = ρ (y + (m : ℝ) • planeDir 0)
    rw [ae_restrict_iff' hstrip_open.measurableSet]
    filter_upwards [h2] with y hy hyS
    exact hy (hshift_mem y hyS)
  have hper_s : (fun y => s.2.2 e (y + (m : ℝ) • planeDir 0)) =ᵐ[volume.restrict (D.endData e).region.strip]
      s.2.2 e := by
    have hall : ∀ i : G.UnitFrame (I := I),
        ∀ᵐ y ∂volume.restrict (D.endData e).region.strip,
          s.2.2 e (y + (m : ℝ) • planeDir 0) i = s.2.2 e y i :=
      fun i => ae_periodic_int (hs.2.2.1 e i).1 m
    filter_upwards [eventually_all.2 hall] with y hy
    exact funext hy
  exact eqOn_open_of_ae_eq hstrip_open hρc_shift hρc ((hρae_shift.symm.trans hper_s).trans hρae)

/-! ### 3. Collar compatibility between `coreVal` and `ρ` -/

lemma endToDisc_ae_pullback {U C : Set PlaneCoord} (hU : IsOpen U) (hC : IsOpen C)
    (hmaps : MapsTo endToDisc C U) {f₁ f₂ : PlaneCoord → I.R}
    (hae : f₁ =ᵐ[volume.restrict U] f₂) :
    (fun y => f₁ (endToDisc y)) =ᵐ[volume.restrict C] (fun y => f₂ (endToDisc y)) := by
  have hlocal : ∀ y₀ ∈ C, ∃ B, IsOpen B ∧ y₀ ∈ B ∧ B ⊆ C ∧
      (fun y => f₁ (endToDisc y)) =ᵐ[volume.restrict B] (fun y => f₂ (endToDisc y)) := by
    intro y₀ hy₀
    let e₀ : PlaneCoord ≃L[ℝ] PlaneCoord :=
      (LinearEquiv.ofBijective (fderiv ℝ endToDisc y₀).toLinearMap
        (fderiv_endToDisc_bijective y₀)).toContinuousLinearEquiv
    have hstr : HasStrictFDerivAt endToDisc (e₀ : PlaneCoord →L[ℝ] PlaneCoord) y₀ := by
      have h1 := endToDisc_contDiff.contDiffAt.hasStrictFDerivAt (x := y₀) (by simp)
      convert h1 using 1
    let hφ := hstr.toPartialHomeomorph endToDisc
    let B := hφ.source ∩ C
    have hB_open : IsOpen B := hφ.open_source.inter hC
    have hy₀B : y₀ ∈ B := ⟨hstr.mem_toPartialHomeomorph_source, hy₀⟩
    have hN0 : volume {z ∈ U | f₁ z ≠ f₂ z} = 0 := by
      have h := (ae_restrict_iff' hU.measurableSet).mp hae
      exact measure_mono_null (fun z hz => fun h' => hz.2 (h' hz.1)) (ae_iff.mp h)
    have hsymm_diff : DifferentiableOn ℝ hφ.symm hφ.target := by
      intro z hz
      have hy : hφ.symm z ∈ hφ.source := hφ.map_target hz
      let ey : PlaneCoord ≃L[ℝ] PlaneCoord :=
        (LinearEquiv.ofBijective (fderiv ℝ endToDisc (hφ.symm z)).toLinearMap
          (fderiv_endToDisc_bijective (hφ.symm z))).toContinuousLinearEquiv
      have hfd : HasFDerivAt endToDisc (ey : PlaneCoord →L[ℝ] PlaneCoord) (hφ.symm z) := by
        have h1 := (endToDisc_contDiff.differentiable (by simp) (hφ.symm z)).hasFDerivAt
        convert h1 using 1
      have hcont : ContinuousAt hφ.symm z :=
        hφ.continuousOn_symm.continuousAt (hφ.open_target.mem_nhds hz)
      have hlinv : ∀ᶠ w in 𝓝 z, endToDisc (hφ.symm w) = w := by
        filter_upwards [hφ.open_target.mem_nhds hz] with w hw
        exact hφ.right_inv hw
      exact (hfd.of_local_left_inverse hcont hlinv).differentiableAt.differentiableWithinAt
    have himg0 : volume (hφ.symm '' ({z ∈ U | f₁ z ≠ f₂ z} ∩ hφ.target)) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (hsymm_diff.mono inter_subset_right) (measure_mono_null inter_subset_left hN0)
    refine ⟨B, hB_open, hy₀B, inter_subset_right, ?_⟩
    change ∀ᵐ y ∂volume.restrict B, f₁ (endToDisc y) = f₂ (endToDisc y)
    rw [ae_restrict_iff' hB_open.measurableSet, ae_iff]
    refine measure_mono_null ?_ himg0
    intro y hy
    obtain ⟨hyB, hne⟩ := Classical.not_imp.mp hy
    refine ⟨endToDisc y, ⟨⟨hmaps hyB.2, hne⟩, hφ.map_source hyB.1⟩, ?_⟩
    exact hφ.left_inv hyB.1
  choose B hBo hyB hBC hBae using hlocal
  obtain ⟨t, ht_cnt, ht_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun y : C => B y.1 y.2) (fun y => hBo y.1 y.2)
  have hCsub : C ⊆ ⋃ y ∈ t, B y.1 y.2 := by
    intro y hy
    have : y ∈ ⋃ x : C, B x.1 x.2 := mem_iUnion.mpr ⟨⟨y, hy⟩, hyB y hy⟩
    rwa [← ht_cov] at this
  have hnull_each : ∀ y : C, volume ({w ∈ B y.1 y.2 | f₁ (endToDisc w) ≠ f₂ (endToDisc w)}) = 0 := by
    intro y
    have h := (ae_restrict_iff' (hBo y.1 y.2).measurableSet).mp (hBae y.1 y.2)
    exact measure_mono_null (fun w hw => fun h' => hw.2 (h' hw.1)) (ae_iff.mp h)
  change ∀ᵐ w ∂volume.restrict C, f₁ (endToDisc w) = f₂ (endToDisc w)
  rw [ae_restrict_iff' hC.measurableSet, ae_iff]
  refine measure_mono_null ?_ ((measure_biUnion_null_iff ht_cnt).mpr fun y _ => hnull_each y)
  intro w hw
  obtain ⟨hwC, hne⟩ := Classical.not_imp.mp hw
  obtain ⟨y, hyt, hwB⟩ := mem_iUnion₂.mp (hCsub hwC)
  exact mem_iUnion₂.mpr ⟨y, hyt, hwB, hne⟩

lemma collar_agree (hg : g.Good) (hp : p ∈ g.D.Ω)
    {s : SrcTuple (modelWeightedAtlasData hg hp).dummyData}
    (hs : s ∈ srcSections (modelWeightedAtlasData hg hp).dummyData g.D.k g.D.δ (1 / 2))
    {coreVal : g.D.Riem p → I.V}
    (hcore : ∀ a : ModelChart g p,
      ContinuousOn (fun y => (modelWeightedAtlasData hg hp).srcTriv a
          (((modelWeightedAtlasData hg hp).S.chart a).symm y)
          (coreVal (((modelWeightedAtlasData hg hp).S.chart a).symm y)))
        ((modelWeightedAtlasData hg hp).dummyData.puncturedCore a) ∧
      s.1 a =ᵐ[volume.restrict ((modelWeightedAtlasData hg hp).dummyData.puncturedCore a)]
        (fun y => (modelWeightedAtlasData hg hp).srcTriv a
          (((modelWeightedAtlasData hg hp).S.chart a).symm y)
          (coreVal (((modelWeightedAtlasData hg hp).S.chart a).symm y))))
    {ρ : NodeEnd g p → PlaneCoord → I.R}
    (hρc : ∀ e, ContinuousOn (ρ e) ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip)
    (hρae : ∀ e, s.2.2 e =ᵐ[volume.restrict ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip] ρ e)
    (e : NodeEnd g p) {y : PlaneCoord}
    (hy : y ∈ ((modelWeightedAtlasData hg hp).dummyData.endData e).collar) :
    g.anchored p e.1.1 e.1.2 y (coreVal (g.c.cyl p e.1.1 e.1.2 y)) =
      s.2.1 e + Real.exp (-g.D.δ * (y 1 - 1)) • ρ e y := by
  let A := modelWeightedAtlasData hg hp
  let D := A.dummyData
  let a : ModelChart g p := .inr (.inl e)
  let U := D.puncturedCore a
  let C := (D.endData e).collar
  have hU_open : IsOpen U := isOpen_puncturedCore_model hg hp a
  have hC_open : IsOpen C := (D.endData e).isOpen_collar
  have hmaps : MapsTo endToDisc C U := by
    intro w hw
    have hw1 : 1 < w 1 := by
      simpa [D, A, modelWeightedAtlasData, WeightedAtlasData.dummyData, WeightedAtlasData.toData,
        WeightedEndGeom.toCylindricalEnd, modelEndGeom, EndDirection.region,
        CylinderRegion.collarStrip, CylinderRegion.distance, sub_pos] using hw.1
    have hw2 : w 1 < 2 := by
      have h := hw.2
      simp only [D, A, modelWeightedAtlasData, WeightedAtlasData.dummyData, WeightedAtlasData.toData,
        WeightedEndGeom.toCylindricalEnd, modelEndGeom, EndDirection.region,
        CylinderRegion.collarStrip, CylinderRegion.distance] at h
      linarith
    have hw_d1 : endToDisc w ∈ disk 1 := by
      simp only [disk, Metric.mem_ball, dist_zero_right, norm_endToDisc]
      exact Real.exp_lt_one_iff.mpr (by linarith)
    have hw_core : endToDisc w ∈ disk (Real.exp (-1 / 8)) := by
      simp only [disk, Metric.mem_ball, dist_zero_right, norm_endToDisc]
      exact Real.exp_lt_exp.mpr (by linarith)
    refine ⟨?_, ?_⟩
    · simpa [D, A, modelWeightedAtlasData, WeightedAtlasData.dummyData, WeightedAtlasData.toData,
        modelChartSystem, modelCore, a] using hw_core
    · intro hexc
      obtain ⟨e', z, hz, hzx⟩ := mem_iUnion.mp hexc
      have hznorm : ‖z‖ ≤ Real.exp (-2) := by
        simpa [D, A, modelWeightedAtlasData, WeightedAtlasData.dummyData, WeightedAtlasData.toData,
          WeightedEndGeom.toCylindricalEnd, modelEndGeom, Metric.mem_closedBall, dist_zero_right] using hz
      have hz_d1 : z ∈ disk 1 := by
        simp only [disk, Metric.mem_ball, dist_zero_right]
        exact lt_of_le_of_lt hznorm (Real.exp_lt_one_iff.mpr (by norm_num))
      have hsub : (A.S.chart a).symm (endToDisc w) ∈ (D.endData e).filledDiscSurf :=
        ⟨endToDisc w, Or.inr ⟨w, hw, rfl⟩, rfl⟩
      have hsub' : (A.S.chart a).symm (endToDisc w) ∈ (D.endData e').filledDiscSurf :=
        ⟨z, Or.inl hz, hzx⟩
      have heeq : e' = e := by
        by_contra hne
        exact Set.disjoint_left.mp (A.ends_disjoint hne) hsub' hsub
      rcases heeq with rfl
      have hzx' : (A.S.chart a).symm z = (A.S.chart a).symm (endToDisc w) := hzx
      have h1 : (A.S.chart a) ((A.S.chart a).symm z) = z :=
        (A.S.chart a).right_inv (Metric.ball_subset_ball (by norm_num) hz_d1)
      have h2 : (A.S.chart a) ((A.S.chart a).symm (endToDisc w)) = endToDisc w :=
        (A.S.chart a).right_inv (Metric.ball_subset_ball (by norm_num) hw_d1)
      have hz_eq : z = endToDisc w := by rw [← h1, hzx', h2]
      rw [hz_eq, norm_endToDisc, Real.exp_le_exp] at hznorm
      linarith
  have h1 := endToDisc_ae_pullback hU_open hC_open hmaps (hcore a).2
  have h2 : (fun w => s.1 a (endToDisc w)) =ᵐ[volume.restrict C]
      (fun w => s.2.1 e + Real.exp (-g.D.δ * (w 1 - 1)) • s.2.2 e w) := by
    filter_upwards [hs.2.2.2 e] with w hw
    simpa [D, A, modelWeightedAtlasData, WeightedAtlasData.dummyData, WeightedAtlasData.toData,
      WeightedEndGeom.toCylindricalEnd, modelEndGeom, srcEndExpr, CylindricalEllipticData.endWeight,
      EndDirection.region, CylinderRegion.distance, Matrix.one_mulVec] using hw
  have h3 : (fun w => s.2.1 e + Real.exp (-g.D.δ * (w 1 - 1)) • s.2.2 e w)
      =ᵐ[volume.restrict C] (fun w => s.2.1 e + Real.exp (-g.D.δ * (w 1 - 1)) • ρ e w) := by
    have hρC := ae_restrict_of_ae_restrict_of_subset (D.endData e).collar_sub (hρae e)
    filter_upwards [hρC] with w hw
    rw [hw]
  have hae_C : (fun w => A.srcTriv a ((A.S.chart a).symm (endToDisc w))
      (coreVal ((A.S.chart a).symm (endToDisc w))))
      =ᵐ[volume.restrict C] (fun w => s.2.1 e + Real.exp (-g.D.δ * (w 1 - 1)) • ρ e w) :=
    (h1.symm.trans h2).trans h3
  have hcL : ContinuousOn (fun w => A.srcTriv a ((A.S.chart a).symm (endToDisc w))
      (coreVal ((A.S.chart a).symm (endToDisc w)))) C :=
    (hcore a).1.comp endToDisc_contDiff.continuous.continuousOn hmaps
  have hcR : ContinuousOn (fun w => s.2.1 e + Real.exp (-g.D.δ * (w 1 - 1)) • ρ e w) C :=
    continuousOn_const.add
      ((Real.continuous_exp.comp (continuous_const.mul
        (((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).sub continuous_const))).continuousOn.smul
        ((hρc e).mono (D.endData e).collar_sub))
  have heq := eqOn_open_of_ae_eq hC_open hcL hcR hae_C hy
  have hchg : (A.S.chart a).symm (endToDisc y) = g.c.cyl p e.1.1 e.1.2 y :=
    A.end_change_eq e y hy
  have hfr : A.srcTriv a (g.c.cyl p e.1.1 e.1.2 y) (coreVal (g.c.cyl p e.1.1 e.1.2 y)) =
      g.anchored p e.1.1 e.1.2 y (coreVal (g.c.cyl p e.1.1 e.1.2 y)) := by
    simpa [A, modelWeightedAtlasData, modelEndGeom, Matrix.one_mulVec] using
      A.end_srcFrame_eq e y hy (coreVal (g.c.cyl p e.1.1 e.1.2 y))
  rwa [hchg, hfr] at heq

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim
