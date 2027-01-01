import ImplicitAtlas.Specs.Full.GW.AtlasFredholmInclusionsParts
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift.Defs
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.PullbackMeasure.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Norm

/-!
# Continuous `C¹` Representatives and `(0,1)`-Form Construction for `TargetLift`

Given a `SobolevRealization` of the unweighted `(0,1)`-bundle `B.bundle.F` of order `k - 1 ≥ 5`,
constructs chartwise `C¹` representatives `H a` on `B.bundle.S.core a` via `representativeEmbedding`,
proves pointwise `B.bundle.F`-compatibility on overlaps, and assembles the global `(0,1)`-form
`formOfRep B H : g.Form p` (set to `0` over singular points) satisfying `FormRealizes`.
-/

noncomputable section

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts.InclusionsParts
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative
  (representativeEmbedding)
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd
  (contMDiff_norm_real contMDiff_norm_symm_real)

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Target

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

variable {I : Context} {g : G I} {p : g.D.P}

/-- The pushforward tangent vector `d(norm ∘ chart_a⁻¹)_y (e₀) ∈ ℂ` at `y ∈ (chart a).target`. -/
def chartDir0 (B : BundleData I g p) (a : B.A) (y : PlaneCoord) : ℂ :=
  mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ)
    (fun u => toRiem g p ((B.bundle.S.chart a).symm u)) y (planeDir 0)

/-- The pushforward tangent vector `chartDir0 B a y` is nonzero on `(chart a).target`. -/
lemma chartDir0_ne_zero (B : BundleData I g p) (a : B.A) {y : PlaneCoord}
    (hy : y ∈ (B.bundle.S.chart a).target) :
    chartDir0 B a y ≠ 0 := by
  set f : PlaneCoord → g.D.Riem p := fun u => toRiem g p ((B.bundle.S.chart a).symm u)
  set fInv : g.D.Riem p → PlaneCoord :=
    fun q => B.bundle.S.chart a ((g.D.S.P.norm (g.D.base p)).symm q)
  have hf_md : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) f y :=
    ((toRiem_chart_symm_contMDiffOn B a).contMDiffAt
      ((B.bundle.S.isOpen_target a).mem_nhds hy)).mdifferentiableAt (by simp)
  have hza : (B.bundle.S.chart a).symm y ∈ (B.bundle.S.chart a).source :=
    (B.bundle.S.chart a).map_target hy
  have hfInv_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) fInv (f y) := by
    have hns : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g.D.S.P.norm (g.D.base p)).symm (f y) :=
      (contMDiff_norm_symm_real (g.D.base p)).mdifferentiable (by simp) (f y)
    have hch : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (B.bundle.S.chart a)
        ((g.D.S.P.norm (g.D.base p)).symm (f y)) := by
      have hsymm : (g.D.S.P.norm (g.D.base p)).symm (f y) = (B.bundle.S.chart a).symm y :=
        (g.D.S.P.norm (g.D.base p)).symm_apply_apply _
      rw [hsymm]
      exact ((chart_contMDiffOn B a).contMDiffAt
        ((B.chart_holo a).1.mem_nhds hza)).mdifferentiableAt (by simp)
    exact hch.comp (f y) hns
  have hcomp_eq : fInv ∘ f =ᶠ[𝓝 y] id := by
    filter_upwards [(B.bundle.S.isOpen_target a).mem_nhds hy] with u hu
    simp only [Function.comp_apply, fInv, f, toRiem, id_eq]
    rw [(g.D.S.P.norm (g.D.base p)).symm_apply_apply, (B.bundle.S.chart a).right_inv hu]
  have hderiv : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) fInv (f y)).comp
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) f y) = ContinuousLinearMap.id ℝ PlaneCoord := by
    rw [← mfderiv_comp y hfInv_md hf_md, hcomp_eq.mfderiv_eq, mfderiv_id]
    rfl
  intro h0
  have h1 := DFunLike.congr_fun hderiv (planeDir 0)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
  change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) fInv (f y) (chartDir0 B a y) = planeDir 0 at h1
  rw [h0, map_zero] at h1
  have hne : (planeDir 0 : PlaneCoord) ≠ 0 := by
    intro hz
    have := congrFun hz 0
    simp [planeDir, EuclideanSpace.single_apply] at this
  exact hne h1.symm

/-- Holomorphic chart change formula for `chartDir0`. -/
lemma chartDir0_change (B : BundleData I g p) (a b : B.A) {y : PlaneCoord}
    (hy : y ∈ B.bundle.S.overlap a b) :
    chartDir0 B a y =
      (((fderiv ℝ (B.bundle.S.change a b) y (planeDir 0)) 0 : ℝ) +
        ((fderiv ℝ (B.bundle.S.change a b) y (planeDir 0)) 1 : ℝ) * Complex.I) *
        chartDir0 B b (B.bundle.S.change a b y) := by
  set φ := B.bundle.S.change a b
  set fa : PlaneCoord → g.D.Riem p := fun u => toRiem g p ((B.bundle.S.chart a).symm u)
  set fb : PlaneCoord → g.D.Riem p := fun u => toRiem g p ((B.bundle.S.chart b).symm u)
  have hopen : IsOpen (B.bundle.S.overlap a b) := B.bundle.hasOpenOverlaps a b
  have hy2 : (B.bundle.S.chart a).symm y ∈ (B.bundle.S.chart b).source := by
    simpa only [ChartSystem.overlap, PartialEquiv.trans_source, PartialEquiv.symm_source,
      mem_inter_iff, mem_preimage] using hy.2
  have hyb : φ y ∈ (B.bundle.S.chart b).target := (B.bundle.S.chart b).map_source hy2
  have heq : fa =ᶠ[𝓝 y] fb ∘ φ := by
    filter_upwards [hopen.mem_nhds hy] with u hu
    have hu2 : (B.bundle.S.chart a).symm u ∈ (B.bundle.S.chart b).source := by
      simpa only [ChartSystem.overlap, PartialEquiv.trans_source, PartialEquiv.symm_source,
        mem_inter_iff, mem_preimage] using hu.2
    simp only [Function.comp_apply, fa, fb, φ, ChartSystem.change]
    rw [(B.bundle.S.chart b).left_inv hu2]
  have hφ_cd : ContDiffAt ℝ ∞ φ y :=
    (contDiffOn_infty.mpr fun m => B.bundle.smoothAtlas m a b).contDiffAt (hopen.mem_nhds hy)
  have hφ_md : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) φ y :=
    (hφ_cd.differentiableAt (by simp)).mdifferentiableAt
  have hfb_md : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) fb (φ y) :=
    ((toRiem_chart_symm_contMDiffOn B b).contMDiffAt
      ((B.bundle.S.isOpen_target b).mem_nhds hyb)).mdifferentiableAt (by simp)
  have hchain : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) fa y =
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) fb (φ y)).comp
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) φ y) := by
    rw [heq.mfderiv_eq]
    exact mfderiv_comp y hfb_md hφ_md
  set w : PlaneCoord := fderiv ℝ φ y (planeDir 0)
  have hw_decomp : w = w 0 • planeDir 0 + w 1 • planeDir 1 := by
    ext i
    fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply]
  have hval : chartDir0 B a y =
      mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) fb (φ y) w := by
    change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) fa y (planeDir 0) = _
    rw [hchain]
    change (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) fb (φ y))
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) φ y (planeDir 0)) = _
    rw [mfderiv_eq_fderiv]
    rfl
  conv_lhs => rw [hval, hw_decomp, map_add, _root_.map_smul, _root_.map_smul]
  have hhol : (show ℂ from mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) fb (φ y) (planeDir 1)) =
      Complex.I * chartDir0 B b (φ y) :=
    toRiem_chart_symm_holo B b hyb
  change (w 0 : ℝ) • chartDir0 B b (φ y) +
    (w 1 : ℝ) • (show ℂ from mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) fb (φ y) (planeDir 1)) =
    ((w 0 : ℝ) + (w 1 : ℝ) * Complex.I) * chartDir0 B b (φ y)
  rw [hhol, Complex.real_smul, Complex.real_smul]
  ring

/-- `B.bundle.S.change a b` has a smooth inverse on `B.bundle.S.overlap a b`. -/
lemma hasSmoothChartInverse_overlap (B : BundleData I g p) (a b : B.A) :
    HasSmoothChartInverse (B.bundle.S.overlap a b) (B.bundle.S.change a b) := by
  have him : B.bundle.S.change a b '' B.bundle.S.overlap a b = B.bundle.S.overlap b a := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx1 : x ∈ (B.bundle.S.chart a).target := hx.1
      have hx2 : (B.bundle.S.chart a).symm x ∈ (B.bundle.S.chart b).source := by
        simpa only [ChartSystem.overlap, PartialEquiv.trans_source, PartialEquiv.symm_source,
          PartialEquiv.symm_symm, mem_inter_iff, mem_preimage] using hx.2
      simp only [ChartSystem.overlap, PartialEquiv.trans_source, PartialEquiv.symm_source,
        PartialEquiv.symm_symm, mem_inter_iff, mem_preimage]
      refine ⟨(B.bundle.S.chart b).map_source hx2, ?_⟩
      change (B.bundle.S.chart b).symm (B.bundle.S.chart b ((B.bundle.S.chart a).symm x)) ∈
        (B.bundle.S.chart a).source
      rw [(B.bundle.S.chart b).left_inv hx2]
      exact (B.bundle.S.chart a).map_target hx1
    · intro hy
      have hy1 : y ∈ (B.bundle.S.chart b).target := hy.1
      have hy2 : (B.bundle.S.chart b).symm y ∈ (B.bundle.S.chart a).source := by
        simpa only [ChartSystem.overlap, PartialEquiv.trans_source, PartialEquiv.symm_source,
          PartialEquiv.symm_symm, mem_inter_iff, mem_preimage] using hy.2
      refine ⟨B.bundle.S.change b a y, ?_, ?_⟩
      · simp only [ChartSystem.overlap, PartialEquiv.trans_source, PartialEquiv.symm_source,
          PartialEquiv.symm_symm, mem_inter_iff, mem_preimage]
        refine ⟨(B.bundle.S.chart a).map_source hy2, ?_⟩
        change (B.bundle.S.chart a).symm (B.bundle.S.chart a ((B.bundle.S.chart b).symm y)) ∈
          (B.bundle.S.chart b).source
        rw [(B.bundle.S.chart a).left_inv hy2]
        exact (B.bundle.S.chart b).map_target hy1
      · simp only [ChartSystem.change]
        rw [(B.bundle.S.chart a).left_inv hy2, (B.bundle.S.chart b).right_inv hy1]
  rw [HasSmoothChartInverse, him]
  refine ⟨B.bundle.hasOpenOverlaps b a, B.bundle.S.change b a,
    fun r => B.bundle.smoothAtlas r b a, ?_⟩
  intro x hx
  have hx1 : x ∈ (B.bundle.S.chart a).target := hx.1
  have hx2 : (B.bundle.S.chart a).symm x ∈ (B.bundle.S.chart b).source := by
    simpa only [ChartSystem.overlap, PartialEquiv.trans_source, PartialEquiv.symm_source,
      PartialEquiv.symm_symm, mem_inter_iff, mem_preimage] using hx.2
  simp only [ChartSystem.change]
  rw [(B.bundle.S.chart b).left_inv hx2, (B.bundle.S.chart a).right_inv hx1]

/-- For `k ≥ 6`, every unweighted `W^{k-1,2}` section of `B.bundle.F` has chartwise `C¹`
representatives on every `B.bundle.S.core a` that satisfy pointwise `B.bundle.F`-compatibility
on all core overlaps. -/
lemma exists_c1_reps (hk : 6 ≤ g.D.k) (B : BundleData I g p)
    {Ysp : Type} [NormedAddCommGroup Ysp] [NormedSpace ℝ Ysp]
    (RY : SobolevRealization B.bundle.S B.bundle.F (g.D.k - 1) 2 Ysp) (η : Ysp) :
    ∃ H : B.A → PlaneCoord → I.R,
      (∀ a, ContDiffOn ℝ 1 (H a) (B.bundle.S.core a)) ∧
      (∀ a, RY.sec η a =ᵐ[volume.restrict (B.bundle.S.core a)] H a) ∧
      (∀ a b, ∀ y ∈ B.bundle.S.core a,
        (B.bundle.S.chart a).symm y ∈ (B.bundle.S.chart b).source →
        B.bundle.S.chart b ((B.bundle.S.chart a).symm y) ∈ B.bundle.S.core b →
        H b (B.bundle.S.chart b ((B.bundle.S.chart a).symm y)) =
          Matrix.mulVec (B.bundle.F.trans a b ((B.bundle.S.chart a).symm y)) (H a y)) := by
  have hmem := RY.mem η
  have hpt : ChartSobolevPointwiseCondition (g.D.k - 1) 1 2 := by
    unfold ChartSobolevPointwiseCondition
    have h5 : (5 : ℝ) ≤ (g.D.k - 1 : ℕ) := by exact_mod_cast (by omega : 5 ≤ g.D.k - 1)
    simp only [Nat.cast_one, ENNReal.toReal_ofNat]
    linarith
  have hp2 : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩
  have hex : ∀ a : B.A, ∃ Ha : PlaneCoord → I.R,
      ContDiffOn ℝ 1 Ha (B.bundle.S.core a) ∧
      RY.sec η a =ᵐ[volume.restrict (B.bundle.S.core a)] Ha := by
    intro a
    have hcomp : ∀ i : G.UnitFrame (I := I),
        HasChartCkRepresentative (B.bundle.S.core a) 1 (fun y => RY.sec η a y i) := fun i =>
      representativeEmbedding (B.bundle.S.core a) (B.bundle.S.isOpen_core a)
        (g.D.k - 1) 1 2 hp2 hpt _ (hmem.2 a i)
    choose F hF hE using hcomp
    refine ⟨fun y i => F i y, contDiffOn_pi.mpr hF, ?_⟩
    filter_upwards [ae_all_iff.mpr hE] with y hy using funext hy
  choose H hHcd hHae using hex
  refine ⟨H, hHcd, hHae, ?_⟩
  intro a b y₀ hy₀a hy₀b hy₀cb
  have hy₀_ov : y₀ ∈ B.bundle.S.overlap a b :=
    ⟨(B.bundle.S.relCompact_core a).2 (subset_closure hy₀a), hy₀b⟩
  set U : Set PlaneCoord :=
    B.bundle.S.overlap a b ∩ B.bundle.S.core a ∩
      (B.bundle.S.change a b) ⁻¹' (B.bundle.S.core b)
  have hφ_cont : ContinuousOn (B.bundle.S.change a b) (B.bundle.S.overlap a b) :=
    (B.bundle.smoothAtlas 0 a b).continuousOn
  have hU_open : IsOpen U := by
    have h1 : IsOpen (B.bundle.S.overlap a b ∩ B.bundle.S.core a) :=
      (B.bundle.hasOpenOverlaps a b).inter (B.bundle.S.isOpen_core a)
    have h2 : U = (B.bundle.S.overlap a b ∩ B.bundle.S.core a) ∩
        (B.bundle.S.change a b) ⁻¹' (B.bundle.S.core b) := rfl
    rw [h2]
    exact (hφ_cont.mono inter_subset_left).isOpen_inter_preimage h1 (B.bundle.S.isOpen_core b)
  have hy₀U : y₀ ∈ U := ⟨⟨hy₀_ov, hy₀a⟩, hy₀cb⟩
  obtain ⟨W, hWo, hy₀W, hWcl, hWcomp⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := y₀)) hU_open (singleton_subset_iff.mpr hy₀U)
  have hWU : W ⊆ U := subset_closure.trans hWcl
  have hW_rel : IsChartRelCompact W (B.bundle.S.overlap a b) :=
    ⟨hWcomp, hWcl.trans (inter_subset_left.trans inter_subset_left)⟩
  have hmaps : MapsTo (B.bundle.S.change a b) (closure W) (B.bundle.S.core b) :=
    fun y hy => (hWcl hy).2
  obtain ⟨C, -, hmap_le⟩ := map_restrict_le (B.bundle.S.overlap a b) (B.bundle.hasOpenOverlaps a b)
    (B.bundle.S.change a b) (fun r => B.bundle.smoothAtlas r a b) (hasSmoothChartInverse_overlap B a b)
    W hWo hW_rel (B.bundle.S.core b) (B.bundle.S.isOpen_core b) hmaps
  -- Pull back `RY.sec η b =ᵐ H b` from `core b` to `W` along `B.bundle.S.change a b`
  have hpb_ae : (fun y => RY.sec η b (B.bundle.S.change a b y)) =ᵐ[volume.restrict W]
      (fun y => H b (B.bundle.S.change a b y)) := by
    have hmeas_φ : AEMeasurable (B.bundle.S.change a b) (volume.restrict W) :=
      (hφ_cont.mono (hWU.trans (inter_subset_left.trans inter_subset_left))).aemeasurable
        hWo.measurableSet
    set S := toMeasurable (volume.restrict (B.bundle.S.core b)) {z | RY.sec η b z ≠ H b z}
    have hSm : MeasurableSet S := measurableSet_toMeasurable _ _
    have hS0 : volume.restrict (B.bundle.S.core b) S = 0 := by
      rw [measure_toMeasurable]
      exact ae_iff.mp (hHae b)
    have hpre0 : volume.restrict W ((B.bundle.S.change a b) ⁻¹' S) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable hmeas_φ hSm]
      have hle := hmap_le S
      simp only [Measure.smul_apply, smul_eq_mul, hS0, mul_zero] at hle
      exact le_antisymm hle (zero_le _)
    have hsub : {y | RY.sec η b (B.bundle.S.change a b y) ≠ H b (B.bundle.S.change a b y)} ⊆
        (B.bundle.S.change a b) ⁻¹' S :=
      fun y hy => subset_toMeasurable _ _ hy
    exact ae_iff.mpr (measure_mono_null hsub hpre0)
  -- Compare both sides on `W`
  have hcompat_W : (fun y => RY.sec η b (B.bundle.S.change a b y)) =ᵐ[volume.restrict W]
      (fun y => Matrix.mulVec (B.bundle.F.trans a b ((B.bundle.S.chart a).symm y))
        (RY.sec η a y)) :=
    ae_restrict_of_ae_restrict_of_subset
      (hWU.trans (inter_subset_left.trans inter_subset_left)) (hmem.1 a b)
  have hHa_W : (fun y => Matrix.mulVec (B.bundle.F.trans a b ((B.bundle.S.chart a).symm y))
        (RY.sec η a y)) =ᵐ[volume.restrict W]
      (fun y => Matrix.mulVec (B.bundle.F.trans a b ((B.bundle.S.chart a).symm y)) (H a y)) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (hWU.trans (inter_subset_left.trans inter_subset_right)) (hHae a)] with y hy
    rw [hy]
  have hae_W : (fun y => H b (B.bundle.S.change a b y)) =ᵐ[volume.restrict W]
      (fun y => Matrix.mulVec (B.bundle.F.trans a b ((B.bundle.S.chart a).symm y)) (H a y)) :=
    hpb_ae.symm.trans (hcompat_W.trans hHa_W)
  have hcont_lhs : ContinuousOn (fun y => H b (B.bundle.S.change a b y)) W :=
    (hHcd b).continuousOn.comp
      (hφ_cont.mono (hWU.trans (inter_subset_left.trans inter_subset_left)))
      (fun y hy => (hWU hy).2)
  have hcont_rhs : ContinuousOn
      (fun y => Matrix.mulVec (B.bundle.F.trans a b ((B.bundle.S.chart a).symm y)) (H a y)) W := by
    have hFcont : ContinuousOn
        (fun y => fun i j => B.bundle.F.trans a b ((B.bundle.S.chart a).symm y) i j) W :=
      (B.bundle.F.contDiffOn_trans a b).continuousOn.mono
        (hWU.trans (inter_subset_left.trans inter_subset_left))
    have hHacont : ContinuousOn (H a) W :=
      (hHcd a).continuousOn.mono (hWU.trans (inter_subset_left.trans inter_subset_right))
    refine continuousOn_pi.mpr fun i => ?_
    change ContinuousOn (fun y => ∑ j, B.bundle.F.trans a b ((B.bundle.S.chart a).symm y) i j *
      H a y j) W
    exact continuousOn_finset_sum _ fun j _ =>
      ((continuousOn_pi.mp (continuousOn_pi.mp hFcont i) j).mul (continuousOn_pi.mp hHacont j))
  exact Measure.eqOn_open_of_ae_eq (μ := volume) hae_W hWo hcont_lhs hcont_rhs
    (hy₀W (mem_singleton y₀))

/-- Local `(0,1)`-form formula in chart `a` at `z ∈ (chart a).source`. -/
def chartFormAt (B : BundleData I g p) (H : B.A → PlaneCoord → I.R) (a : B.A)
    (z : (fibCurve g p).N) (v : ℂ) : I.V :=
  let y := B.bundle.S.chart a z
  let c := v / chartDir0 B a y
  let w : I.V := B.e a z (H a y)
  let jw : I.V := I.J.ac.endo (g.u p ((g.D.norm p).ν (toRiem g p z))) w
  c.re • w - c.im • jw

lemma chartFormAt_add (B : BundleData I g p) (H : B.A → PlaneCoord → I.R) (a : B.A)
    (z : (fibCurve g p).N) (v₁ v₂ : ℂ) :
    chartFormAt B H a z (v₁ + v₂) = chartFormAt B H a z v₁ + chartFormAt B H a z v₂ := by
  simp only [chartFormAt, add_div, Complex.add_re, Complex.add_im, add_smul]
  abel

lemma chartFormAt_smul (B : BundleData I g p) (H : B.A → PlaneCoord → I.R) (a : B.A)
    (z : (fibCurve g p).N) (r : ℝ) (v : ℂ) :
    chartFormAt B H a z (r • v) = r • chartFormAt B H a z v := by
  simp only [chartFormAt, Complex.real_smul, mul_div_assoc, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero, smul_sub, ← mul_smul]

def chartFormAtLM (B : BundleData I g p) (H : B.A → PlaneCoord → I.R) (a : B.A)
    (z : (fibCurve g p).N) : ℂ →ₗ[ℝ] I.V where
  toFun := chartFormAt B H a z
  map_add' := chartFormAt_add B H a z
  map_smul' := chartFormAt_smul B H a z

lemma chartFormAt_anti (B : BundleData I g p) (H : B.A → PlaneCoord → I.R) (a : B.A)
    (z : (fibCurve g p).N) (v : ℂ) :
    chartFormAt B H a z (Complex.I * v) =
      -I.J.ac.endo (g.u p ((g.D.norm p).ν (toRiem g p z))) (chartFormAt B H a z v) := by
  have hdiv : Complex.I * v / chartDir0 B a (B.bundle.S.chart a z) =
      Complex.I * (v / chartDir0 B a (B.bundle.S.chart a z)) :=
    mul_div_assoc _ _ _
  have hre : (Complex.I * (v / chartDir0 B a (B.bundle.S.chart a z))).re =
      -(v / chartDir0 B a (B.bundle.S.chart a z)).im := by simp
  have him : (Complex.I * (v / chartDir0 B a (B.bundle.S.chart a z))).im =
      (v / chartDir0 B a (B.bundle.S.chart a z)).re := by simp
  simp only [chartFormAt, hdiv, hre, him, map_sub, _root_.map_smul]
  have hsq : (I.J.ac.endo (g.u p ((g.D.norm p).ν (toRiem g p z)))
      (I.J.ac.endo (g.u p ((g.D.norm p).ν (toRiem g p z))) (B.e a z (H a (B.bundle.S.chart a z)))) : I.V) =
      -(B.e a z (H a (B.bundle.S.chart a z))) :=
    I.J.ac.sq _ _
  rw [hsq]
  simp only [neg_smul, smul_neg, sub_neg_eq_add, neg_add_rev, neg_neg]
  abel

lemma chartFormAt_dir0 (B : BundleData I g p) (H : B.A → PlaneCoord → I.R) (a : B.A)
    {z : (fibCurve g p).N} (hz : z ∈ (B.bundle.S.chart a).source) :
    chartFormAt B H a z (chartDir0 B a (B.bundle.S.chart a z)) =
      B.e a z (H a (B.bundle.S.chart a z)) := by
  have hne : chartDir0 B a (B.bundle.S.chart a z) ≠ 0 :=
    chartDir0_ne_zero B a ((B.bundle.S.chart a).map_source hz)
  simp only [chartFormAt, div_self hne, Complex.one_re, Complex.one_im, one_smul, zero_smul,
    sub_zero]

/-- Chart independence of `chartFormAt` on core overlaps for compatible `H`. -/
lemma chartFormAt_indep (B : BundleData I g p) (H : B.A → PlaneCoord → I.R)
    (hcompat : ∀ a b, ∀ y ∈ B.bundle.S.core a,
      (B.bundle.S.chart a).symm y ∈ (B.bundle.S.chart b).source →
      B.bundle.S.chart b ((B.bundle.S.chart a).symm y) ∈ B.bundle.S.core b →
      H b (B.bundle.S.chart b ((B.bundle.S.chart a).symm y)) =
        Matrix.mulVec (B.bundle.F.trans a b ((B.bundle.S.chart a).symm y)) (H a y))
    (a b : B.A) {z : (fibCurve g p).N}
    (hza : z ∈ (B.bundle.S.chart a).source) (hya : B.bundle.S.chart a z ∈ B.bundle.S.core a)
    (hzb : z ∈ (B.bundle.S.chart b).source) (hyb : B.bundle.S.chart b z ∈ B.bundle.S.core b)
    (v : ℂ) :
    chartFormAt B H a z v = chartFormAt B H b z v := by
  set ya := B.bundle.S.chart a z
  set yb := B.bundle.S.chart b z
  have hza_symm : (B.bundle.S.chart a).symm ya = z := (B.bundle.S.chart a).left_inv hza
  have hy_ov : ya ∈ B.bundle.S.overlap a b := by
    simp only [ChartSystem.overlap, PartialEquiv.trans_source, PartialEquiv.symm_source,
      PartialEquiv.symm_symm, mem_inter_iff, mem_preimage]
    exact ⟨(B.bundle.S.chart a).map_source hza, by rwa [hza_symm]⟩
  have hchg : B.bundle.S.change a b ya = yb := by
    simp only [ChartSystem.change, hza_symm]; rfl
  have hne_a : chartDir0 B a ya ≠ 0 := chartDir0_ne_zero B a ((B.bundle.S.chart a).map_source hza)
  have hne_b : chartDir0 B b yb ≠ 0 := chartDir0_ne_zero B b ((B.bundle.S.chart b).map_source hzb)
  -- First check agreement on `chartDir0 B a ya`
  have hdir0 : chartFormAt B H a z (chartDir0 B a ya) = chartFormAt B H b z (chartDir0 B a ya) := by
    rw [chartFormAt_dir0 B H a hza]
    set c₀ := (fderiv ℝ (B.bundle.S.change a b) ya (planeDir 0)) 0
    set c₁ := (fderiv ℝ (B.bundle.S.change a b) ya (planeDir 0)) 1
    have hch_dir : chartDir0 B a ya = ((c₀ : ℂ) + (c₁ : ℂ) * Complex.I) * chartDir0 B b yb := by
      simpa only [hchg] using chartDir0_change B a b hy_ov
    have hdiv : chartDir0 B a ya / chartDir0 B b yb = (c₀ : ℂ) + (c₁ : ℂ) * Complex.I := by
      rw [hch_dir, mul_div_cancel_right₀ _ hne_b]
    have hre : (chartDir0 B a ya / chartDir0 B b yb).re = c₀ := by
      rw [hdiv]; simp
    have him : (chartDir0 B a ya / chartDir0 B b yb).im = c₁ := by
      rw [hdiv]; simp
    have hH : H b yb = Matrix.mulVec (B.bundle.F.trans a b z) (H a ya) := by
      have := hcompat a b ya hya (by rwa [hza_symm]) (by rwa [hza_symm])
      rwa [hza_symm] at this
    have hzo := B.bundle.zeroOne a b ya hy_ov
    rw [hza_symm, hchg] at hzo
    -- Unfold RHS
    let J_endo : I.X → I.V → I.V := fun x w => I.J.ac.endo x w
    have hJeq : J_endo (g.u p ((g.D.norm p).ν (toRiem g p z))) (B.e b z (H b yb)) =
        B.e b z (Matrix.mulVec (B.bundle.J.J b yb) (H b yb)) := by
      have h := B.e_J b z hzb (H b yb)
      have hpt : fibMap g p ((fibCurve g p).ν z) = g.u p ((g.D.norm p).ν (toRiem g p z)) :=
        fibMap_eq_u_norm_nu g p z
      change B.e b z (Matrix.mulVec (B.bundle.J.J b yb) (H b yb)) =
        J_endo (fibMap g p ((fibCurve g p).ν z)) (B.e b z (H b yb)) at h
      rw [← hpt]
      exact h.symm
    have hvec : c₀ • H b yb - c₁ • Matrix.mulVec (B.bundle.J.J b yb) (H b yb) =
        Matrix.mulVec (B.bundle.T.trans a b z) (H a ya) := by
      rw [← hzo, ← Matrix.mulVec_mulVec, ← hH]
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, c₀, c₁]
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      congr 1
      simp [ite_mul, one_mul, zero_mul]
    let eb : I.R →ₗ[ℝ] I.V :=
      { toFun := fun w => B.e b z w
        map_add' := fun x y => map_add (B.e b z) x y
        map_smul' := fun r x => _root_.map_smul (B.e b z) r x }
    have hstep : eb (c₀ • H b yb - c₁ • Matrix.mulVec (B.bundle.J.J b yb) (H b yb)) =
        c₀ • eb (H b yb) - c₁ • eb (Matrix.mulVec (B.bundle.J.J b yb) (H b yb)) := by
      simp only [map_sub, _root_.map_smul]
    change (B.e a z (H a ya) : I.V) =
      (chartDir0 B a ya / chartDir0 B b yb).re • eb (H b yb) -
        (chartDir0 B a ya / chartDir0 B b yb).im •
          J_endo (g.u p ((g.D.norm p).ν (toRiem g p z))) (B.e b z (H b yb))
    rw [hre, him, hJeq]
    change (B.e a z (H a ya) : I.V) =
      c₀ • eb (H b yb) - c₁ • eb (Matrix.mulVec (B.bundle.J.J b yb) (H b yb))
    rw [← hstep, hvec]
    exact (B.e_trans a b z hza hzb (H a ya)).symm
  -- Deduce agreement on all `v : ℂ` by decomposing `v = r • v₀ + s • (I * v₀)`
  set c := v / chartDir0 B a ya
  have hv : v = c.re • chartDir0 B a ya + c.im • (Complex.I * chartDir0 B a ya) := by
    rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul,
      Complex.re_add_im, div_mul_cancel₀ v hne_a]
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  rw [chartFormAt_add, chartFormAt_add, chartFormAt_smul, chartFormAt_smul,
    chartFormAt_smul, chartFormAt_smul, chartFormAt_anti, chartFormAt_anti, hdir0]

open Classical in
/-- Global `(0,1)`-form `g.Form p` assembled from chartwise `C¹` representatives `H`,
set to `0` over singular points. -/
def formOfRep (B : BundleData I g p) (H : B.A → PlaneCoord → I.R) : g.Form p :=
  fun q v =>
    if ((g.D.norm p).ν q).val ∈ g.D.reg then
      let z := (g.D.S.P.norm (g.D.base p)).symm q
      let a := (B.bundle.S.core_cover z).choose
      chartFormAt B H a z v
    else 0

lemma formOfRep_eq_chart (B : BundleData I g p) (H : B.A → PlaneCoord → I.R)
    (hcompat : ∀ a b, ∀ y ∈ B.bundle.S.core a,
      (B.bundle.S.chart a).symm y ∈ (B.bundle.S.chart b).source →
      B.bundle.S.chart b ((B.bundle.S.chart a).symm y) ∈ B.bundle.S.core b →
      H b (B.bundle.S.chart b ((B.bundle.S.chart a).symm y)) =
        Matrix.mulVec (B.bundle.F.trans a b ((B.bundle.S.chart a).symm y)) (H a y))
    (a : B.A) {z : (fibCurve g p).N}
    (hza : z ∈ (B.bundle.S.chart a).source) (hya : B.bundle.S.chart a z ∈ B.bundle.S.core a)
    (hreg : ((g.D.norm p).ν (toRiem g p z)).val ∈ g.D.reg) (v : ℂ) :
    formOfRep B H (toRiem g p z) v = chartFormAt B H a z v := by
  classical
  simp only [formOfRep, if_pos hreg]
  have hsymm : (g.D.S.P.norm (g.D.base p)).symm (toRiem g p z) = z :=
    (g.D.S.P.norm (g.D.base p)).symm_apply_apply z
  simp only [hsymm]
  have hcov := (B.bundle.S.core_cover z).choose_spec
  exact chartFormAt_indep B H hcompat _ a hcov.1 hcov.2 hza hya v

lemma formOfRep_zeroOne (B : BundleData I g p) (H : B.A → PlaneCoord → I.R) (q : g.D.Riem p) :
    (∃ l : ℂ →ₗ[ℝ] I.V, formOfRep B H q = ⇑l) ∧
    (((g.D.norm p).ν q).val ∉ g.D.reg → formOfRep B H q = 0) ∧
    ∀ v : ℂ, formOfRep B H q (Complex.I * v) =
      -I.J.ac.endo (g.u p ((g.D.norm p).ν q)) (formOfRep B H q v) := by
  classical
  obtain ⟨z, rfl⟩ := (g.D.S.P.norm (g.D.base p)).surjective q
  change (∃ l : ℂ →ₗ[ℝ] I.V, formOfRep B H (toRiem g p z) = ⇑l) ∧
    (((g.D.norm p).ν (toRiem g p z)).val ∉ g.D.reg → formOfRep B H (toRiem g p z) = 0) ∧
    ∀ v : ℂ, formOfRep B H (toRiem g p z) (Complex.I * v) =
      -I.J.ac.endo (g.u p ((g.D.norm p).ν (toRiem g p z))) (formOfRep B H (toRiem g p z) v)
  have hsymm : (g.D.S.P.norm (g.D.base p)).symm (toRiem g p z) = z :=
    (g.D.S.P.norm (g.D.base p)).symm_apply_apply z
  refine ⟨?_, ?_, ?_⟩
  · by_cases hreg : ((g.D.norm p).ν (toRiem g p z)).val ∈ g.D.reg
    · refine ⟨chartFormAtLM B H (B.bundle.S.core_cover z).choose z, funext fun v => ?_⟩
      simp only [formOfRep, if_pos hreg, hsymm, chartFormAtLM, LinearMap.coe_mk, AddHom.coe_mk]
    · refine ⟨0, funext fun v => ?_⟩
      simp only [formOfRep, if_neg hreg, LinearMap.zero_apply]
  · intro hreg
    funext v
    simp only [formOfRep, if_neg hreg, Pi.zero_apply]
  · intro v
    by_cases hreg : ((g.D.norm p).ν (toRiem g p z)).val ∈ g.D.reg
    · simp only [formOfRep, if_pos hreg, hsymm]
      exact chartFormAt_anti B H (B.bundle.S.core_cover z).choose z v
    · simp only [formOfRep, if_neg hreg, map_zero, neg_zero]

/-- The set of singular points in `g.D.Riem p` is finite. -/
lemma finite_singular_riem (hg : g.Good) (hp : p ∈ g.D.Ω) :
    Set.Finite {q : g.D.Riem p | ((g.D.norm p).ν q).val ∉ g.D.reg} := by
  have hn := (hg.2.2.1.2 p hp).1
  have hsub : {q : g.D.Riem p | ((g.D.norm p).ν q).val ∉ g.D.reg} ⊆
      ⋃ j : Fin g.D.N, {q : g.D.Riem p | p.1 j = 0 ∧ (g.D.norm p).ν q = g.c.pair p j 0} := by
    intro q hq
    obtain ⟨j, hj0, hqj⟩ := (hn ((g.D.norm p).ν q)).mp hq
    exact mem_iUnion.mpr ⟨j, hj0, hqj⟩
  refine (Set.finite_iUnion fun j => ?_).subset hsub
  by_cases hj0 : p.1 j = 0
  · have hns : (g.c.pair p j 0).val ∉ g.D.reg := (hn _).mpr ⟨j, hj0, rfl⟩
    obtain ⟨z₁, z₂, -, hz12⟩ := (g.D.norm p).two_lifts _ hns
    exact (Set.toFinite ({z₁, z₂} : Set (g.D.Riem p))).subset fun q hq => (hz12 q).mp hq.2
  · convert Set.finite_empty
    ext q
    simp [hj0]

/-- `formOfRep B H` realizes `η` in the sense of `FormRealizes`. -/
lemma formOfRep_realizes (hg : g.Good) (hp : p ∈ g.D.Ω) (B : BundleData I g p)
    {Ysp : Type} [NormedAddCommGroup Ysp] [NormedSpace ℝ Ysp]
    (RY : SobolevRealization B.bundle.S B.bundle.F (g.D.k - 1) 2 Ysp) (η : Ysp)
    (H : B.A → PlaneCoord → I.R)
    (hHae : ∀ a, RY.sec η a =ᵐ[volume.restrict (B.bundle.S.core a)] H a)
    (hcompat : ∀ a b, ∀ y ∈ B.bundle.S.core a,
      (B.bundle.S.chart a).symm y ∈ (B.bundle.S.chart b).source →
      B.bundle.S.chart b ((B.bundle.S.chart a).symm y) ∈ B.bundle.S.core b →
      H b (B.bundle.S.chart b ((B.bundle.S.chart a).symm y)) =
        Matrix.mulVec (B.bundle.F.trans a b ((B.bundle.S.chart a).symm y)) (H a y)) :
    FormRealizes B RY η (formOfRep B H) := by
  intro a
  -- Bad set of `y ∈ core a` mapping to a singular point is finite, hence measure zero
  set bad : Set PlaneCoord :=
    {y ∈ B.bundle.S.core a |
      ((g.D.norm p).ν (toRiem g p ((B.bundle.S.chart a).symm y))).val ∉ g.D.reg}
  have hbad_fin : bad.Finite := by
    have hfin := finite_singular_riem hg hp
    have hinj : Set.InjOn (fun y => toRiem g p ((B.bundle.S.chart a).symm y)) bad := by
      intro y₁ hy₁ y₂ hy₂ heq
      have h1 : y₁ ∈ (B.bundle.S.chart a).target :=
        (B.bundle.S.relCompact_core a).2 (subset_closure hy₁.1)
      have h2 : y₂ ∈ (B.bundle.S.chart a).target :=
        (B.bundle.S.relCompact_core a).2 (subset_closure hy₂.1)
      have hz : (B.bundle.S.chart a).symm y₁ = (B.bundle.S.chart a).symm y₂ :=
        (g.D.S.P.norm (g.D.base p)).injective heq
      have := congrArg (B.bundle.S.chart a) hz
      rwa [(B.bundle.S.chart a).right_inv h1, (B.bundle.S.chart a).right_inv h2] at this
    exact Set.Finite.of_finite_image (hfin.subset (by rintro _ ⟨y, hy, rfl⟩; exact hy.2)) hinj
  have hae_reg : ∀ᵐ y ∂(volume.restrict (B.bundle.S.core a)),
      ((g.D.norm p).ν (toRiem g p ((B.bundle.S.chart a).symm y))).val ∈ g.D.reg := by
    have h0 : volume bad = 0 := hbad_fin.measure_zero volume
    have h0' : volume.restrict (B.bundle.S.core a) bad = 0 := by
      rw [Measure.restrict_apply' (B.bundle.S.isOpen_core a).measurableSet]
      exact measure_mono_null inter_subset_left h0
    have hnb : ∀ᵐ y ∂(volume.restrict (B.bundle.S.core a)), y ∉ bad :=
      ae_iff.mpr (by simpa only [Classical.not_not] using h0')
    filter_upwards [ae_restrict_mem (B.bundle.S.isOpen_core a).measurableSet, hnb] with y hya hyb
    by_contra hnr
    exact hyb ⟨hya, hnr⟩
  filter_upwards [hHae a, ae_restrict_mem (B.bundle.S.isOpen_core a).measurableSet,
    hae_reg] with y hy_ae hya hreg
  have hyt : y ∈ (B.bundle.S.chart a).target :=
    (B.bundle.S.relCompact_core a).2 (subset_closure hya)
  set z := (B.bundle.S.chart a).symm y
  have hza : z ∈ (B.bundle.S.chart a).source := (B.bundle.S.chart a).map_target hyt
  have hcy : B.bundle.S.chart a z = y := (B.bundle.S.chart a).right_inv hyt
  rw [hy_ae]
  have h1 := formOfRep_eq_chart B H hcompat a hza (by rwa [hcy]) hreg (chartDir0 B a y)
  have h2 := chartFormAt_dir0 B H a hza
  rw [hcy] at h2
  change H a y = (B.e a z).symm (formOfRep B H (toRiem g p z) (chartDir0 B a y))
  rw [h1, h2, ContinuousLinearEquiv.symm_apply_apply]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Target
end
