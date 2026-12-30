import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.Homotopy
import ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Mesh
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-!
# Smooth approximation of continuous caps rel boundary

Given a smooth null-homologous loop `l : NullLoop M x` on a closed symplectic manifold `M`
and any continuous cap `u₀ : Cap l.loop`, constructs a smooth cap `SmoothDisk M u f`
homotopic to `u₀` rel `∂D²` (and hence having `capClass D u = capClass D u₀`).

The construction has two elementary steps:
1. Radial collar deformation: squeeze `u₀` onto `{‖z‖ ≤ 1/2}` and extend radially by
   `z ↦ l.loop (z / ‖z‖)` on `{‖z‖ ≥ 1/2}`, which is already `C^∞` on `{1/2 < ‖z‖}` and
   homotopic to `u₀` rel `∂D²`.
2. Finite chart-by-chart mollification on a finite cover of `closedBall (0 : ℂ) (3/4)` by
   balls whose doubles lie inside `ball (0 : ℂ) (7/8)` and map into single coordinate chart
   balls of `M`. Each step convolves with a `ContDiffBump` kernel in the chart, blends with
   a smooth cutoff bump, stays `C^0`-close to keep all remaining balls inside their charts,
   and connects by a straight-line homotopy inside the chart rel `{‖z‖ ≥ 7/8}`.
-/

set_option maxSynthPendingDepth 3

noncomputable section

open scoped Classical Manifold ContDiff Topology Convolution
open Set Metric Filter MeasureTheory Complex
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.HF
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.Homotopy

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.SmoothApprox

private theorem continuous_of_two_closed {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} {s t : Set α} (hs : IsClosed s) (ht : IsClosed t)
    (hst : s ∪ t = univ) (hfs : ContinuousOn f s) (hft : ContinuousOn f t) : Continuous f := by
  rw [continuous_iff_isClosed]
  intro u hu
  have h1 : f ⁻¹' u = (s ∩ f ⁻¹' u) ∪ (t ∩ f ⁻¹' u) := by
    rw [← Set.union_inter_distrib_right, hst, Set.univ_inter]
  rw [h1]
  exact (hfs.preimage_isClosed_of_isClosed hs hu).union (hft.preimage_isClosed_of_isClosed ht hu)

section Collar

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X]

/-! ### Step 1: Radial collar extension and smoothness outside `‖z‖ ≤ 1/2` -/

private def unitDir (z : ℂ) (hz : z ≠ 0) : LoopCircle :=
  ⟨(‖z‖⁻¹ : ℝ) • z, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hz)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩

private theorem unitDir_of_norm_one (z : LoopCircle) :
    unitDir z.1 (by intro h; have := z.2; simp [h] at this) = z := by
  ext
  simp [unitDir, z.2]

private def rayLoop {M : GW.ClosedSymplectic E X} {x : X} (l : NullLoop M x) (z : ℂ) : X :=
  if h : z = 0 then l.loop (turn 0) else l.loop (unitDir z h)

private theorem rayLoop_eq_loop {M : GW.ClosedSymplectic E X} {x : X} (l : NullLoop M x)
    (z : LoopCircle) : rayLoop l z.1 = l.loop z := by
  have hz : z.1 ≠ 0 := by intro h; have := z.2; simp [h] at this
  simp only [rayLoop, dif_neg hz, unitDir_of_norm_one]

private theorem exp_arctan_eq_unit {w : ℂ} (hw : 0 < w.re) :
    Complex.exp ((Real.arctan (w.im / w.re) : ℝ) * Complex.I) = (‖w‖⁻¹ : ℝ) • w := by
  have hsq : Real.sqrt (1 + (w.im / w.re) ^ 2) = ‖w‖ / w.re := by
    have hnorm : ‖w‖ = Real.sqrt (w.re ^ 2 + w.im ^ 2) := by
      rw [Complex.norm_eq_abs, Complex.abs_apply, Complex.normSq_apply]
      congr 1; ring
    have h1 : 1 + (w.im / w.re) ^ 2 = (w.re ^ 2 + w.im ^ 2) / (w.re ^ 2) := by
      field_simp [hw.ne']
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hw.le, ← hnorm]
  have hnw : ‖w‖ ≠ 0 := by
    intro h0
    have := norm_eq_zero.mp h0
    rw [this, Complex.zero_re] at hw
    exact lt_irrefl 0 hw
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_arctan, hsq, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    field_simp [hnw, hw.ne']
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_arctan, hsq, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    field_simp [hnw, hw.ne']

private theorem rayLoop_smooth {M : GW.ClosedSymplectic E X} {x : X} (l : NullLoop M x)
    {z0 : ℂ} (hz0 : z0 ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (rayLoop l) z0 := by
  haveI := M.symp.manifold
  set w0 : LoopCircle := unitDir z0 hz0
  obtain ⟨t0, ht0⟩ := QuotientAddGroup.mk_surjective (turn.symm w0)
  have hturn0 : turn (t0 : AN.FloerTime) = w0 := by
    have : ((t0 : ℝ) : AN.FloerTime) = turn.symm w0 := ht0
    rw [this, Homeomorph.apply_symm_apply]
  set q : ℂ → ℂ := fun z => z / z0
  set θ : ℂ → ℝ := fun z => t0 + Real.arctan ((q z).im / (q z).re) / (2 * Real.pi)
  have hq_sm : ContDiff ℝ ∞ q := by
    have hmul : q = fun z : ℂ => z0⁻¹ * z := by funext z; simp [q, div_eq_inv_mul]
    rw [hmul]
    exact ((contDiff_const (𝕜 := ℂ)).mul contDiff_id).restrict_scalars ℝ
  have hq_re_sm : ContDiff ℝ ∞ (fun z : ℂ => (q z).re) := Complex.reCLM.contDiff.comp hq_sm
  have hq_im_sm : ContDiff ℝ ∞ (fun z : ℂ => (q z).im) := Complex.imCLM.contDiff.comp hq_sm
  have hq0_re : (q z0).re = 1 := by simp [q, div_self hz0]
  have hratio_sm : ContDiffAt ℝ ∞ (fun z : ℂ => (q z).im / (q z).re) z0 :=
    hq_im_sm.contDiffAt.div hq_re_sm.contDiffAt (by rw [hq0_re]; exact one_ne_zero)
  have harctan_sm : ContDiffAt ℝ ∞ (fun z : ℂ => Real.arctan ((q z).im / (q z).re)) z0 :=
    Real.contDiff_arctan.contDiffAt.comp z0 hratio_sm
  have hθ_sm : ContDiffAt ℝ ∞ θ z0 :=
    contDiffAt_const.add (harctan_sm.div contDiffAt_const (by positivity))
  have hcomp_sm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞
      (fun z => l.loop (turn ((θ z : ℝ) : AN.FloerTime))) z0 :=
    l.smooth.contMDiffAt.comp z0 hθ_sm.contMDiffAt
  have hre_open : IsOpen {z : ℂ | 0 < (q z).re} :=
    isOpen_lt continuous_const hq_re_sm.continuous
  have hre_nhds : {z : ℂ | 0 < (q z).re} ∈ 𝓝 z0 :=
    hre_open.mem_nhds (by show 0 < (q z0).re; rw [hq0_re]; exact zero_lt_one)
  refine hcomp_sm.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hz0, hre_nhds] with z hz hzre
  have hne_z : z ≠ 0 := hz
  have hturn_z : turn ((θ z : ℝ) : AN.FloerTime) = unitDir z hne_z := by
    rw [turn_real]
    ext
    change (Circle.exp (2 * Real.pi * (t0 + Real.arctan ((q z).im / (q z).re) / (2 * Real.pi))) : ℂ) =
      (‖z‖⁻¹ : ℝ) • z
    have hmul : 2 * Real.pi * (t0 + Real.arctan ((q z).im / (q z).re) / (2 * Real.pi)) =
        2 * Real.pi * t0 + Real.arctan ((q z).im / (q z).re) := by
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      field_simp [hpi]
      ring
    rw [hmul, Circle.exp_add, Circle.coe_mul]
    have hexp0 : (Circle.exp (2 * Real.pi * t0) : ℂ) = (‖z0‖⁻¹ : ℝ) • z0 := by
      have h := congrArg Subtype.val hturn0
      rw [turn_real] at h
      exact h
    have hexp1 : (Circle.exp (Real.arctan ((q z).im / (q z).re)) : ℂ) =
        (‖q z‖⁻¹ : ℝ) • (q z) := exp_arctan_eq_unit hzre
    rw [hexp0, hexp1, Complex.real_smul, Complex.real_smul, Complex.real_smul]
    simp only [q, norm_div]
    have hn0 : (Complex.abs z0 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Complex.abs.ne_zero hz0)
    have hnz : (Complex.abs z : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Complex.abs.ne_zero hne_z)
    rw [Complex.norm_eq_abs, Complex.norm_eq_abs]
    push_cast
    field_simp [hn0, hnz, hz0]
    ring
  simp only [rayLoop, dif_neg hne_z, hturn_z]

private def collarFun {M : GW.ClosedSymplectic E X} {x : X} (l : NullLoop M x)
    (u0 : Cap l.loop) (z : ℂ) : X :=
  if h : ‖z‖ ≤ 1 / 2 then
    u0.val ⟨(2 : ℝ) • z, by
      rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
      linarith⟩
  else rayLoop l z

private theorem collarFun_eq_rayLoop {M : GW.ClosedSymplectic E X} {x : X} (l : NullLoop M x)
    (u0 : Cap l.loop) {z : ℂ} (hz : 1 / 2 ≤ ‖z‖) : collarFun l u0 z = rayLoop l z := by
  by_cases hle : ‖z‖ ≤ 1 / 2
  · have heq : ‖z‖ = 1 / 2 := le_antisymm hle hz
    have hne : z ≠ 0 := by intro h0; simp [h0] at heq
    have h2 : ‖(2 : ℝ) • z‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2), heq]; norm_num
    have hpt : (⟨(2 : ℝ) • z, h2.le⟩ : CappingDisk) = boundaryPoint ⟨(2 : ℝ) • z, h2⟩ := rfl
    simp only [collarFun, dif_pos hle, hpt, u0.property]
    simp only [rayLoop, dif_neg hne]
    congr 1
    ext
    simp only [unitDir, heq]
    norm_num
  · simp only [collarFun, dif_neg hle]

private theorem collarFun_continuous {M : GW.ClosedSymplectic E X} {x : X} (l : NullLoop M x)
    (u0 : Cap l.loop) : Continuous (collarFun l u0) := by
  haveI := M.symp.manifold
  have hc1 : ContinuousOn (collarFun l u0) {z : ℂ | ‖z‖ ≤ 1 / 2} := by
    have hmap : Continuous fun z : {z : ℂ // ‖z‖ ≤ 1 / 2} =>
        u0.val ⟨(2 : ℝ) • z.1, by
          rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]; linarith [z.2]⟩ := by
      refine u0.val.continuous.comp (Continuous.subtype_mk ?_ _)
      exact continuous_const.smul continuous_subtype_val
    rw [continuousOn_iff_continuous_restrict]
    refine hmap.congr fun z => ?_
    simp only [Set.restrict_apply, collarFun, dif_pos z.2]
  have hc2 : ContinuousOn (collarFun l u0) {z : ℂ | 1 / 2 ≤ ‖z‖} := by
    intro z hz
    have hz0 : z ≠ 0 := by intro h0; simp [h0] at hz; linarith
    have hr : ContinuousWithinAt (rayLoop l) {w : ℂ | 1 / 2 ≤ ‖w‖} z :=
      (rayLoop_smooth l hz0).continuousAt.continuousWithinAt
    refine hr.congr (fun w hw => collarFun_eq_rayLoop l u0 hw) (collarFun_eq_rayLoop l u0 hz)
  have hunion : {z : ℂ | ‖z‖ ≤ 1 / 2} ∪ {z : ℂ | 1 / 2 ≤ ‖z‖} = univ := by
    ext z; simp [le_total]
  have hcl1 : IsClosed {z : ℂ | ‖z‖ ≤ 1 / 2} := isClosed_le continuous_norm continuous_const
  have hcl2 : IsClosed {z : ℂ | 1 / 2 ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
  exact continuous_of_two_closed hcl1 hcl2 hunion hc1 hc2

private theorem collarFun_smooth {M : GW.ClosedSymplectic E X} {x : X} (l : NullLoop M x)
    (u0 : Cap l.loop) {z : ℂ} (hz : 1 / 2 < ‖z‖) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (collarFun l u0) z := by
  haveI := M.symp.manifold
  have hz0 : z ≠ 0 := by intro h0; simp [h0] at hz; linarith
  refine (rayLoop_smooth l hz0).congr_of_eventuallyEq ?_
  have hopen : IsOpen {w : ℂ | 1 / 2 < ‖w‖} := isOpen_lt continuous_const continuous_norm
  filter_upwards [hopen.mem_nhds hz] with w hw
  exact collarFun_eq_rayLoop l u0 hw.le

private def collarCap {M : GW.ClosedSymplectic E X} {x : X} (l : NullLoop M x)
    (u0 : Cap l.loop) : Cap l.loop :=
  ⟨⟨fun z => collarFun l u0 z.1, (collarFun_continuous l u0).comp continuous_subtype_val⟩,
   fun z => by
     change collarFun l u0 z.1 = l.loop z
     rw [collarFun_eq_rayLoop l u0 (by rw [z.2]; norm_num), rayLoop_eq_loop]⟩

private theorem collarCap_homotopicRel {M : GW.ClosedSymplectic E X} {x : X} (l : NullLoop M x)
    (u0 : Cap l.loop) :
    ContinuousMap.HomotopicRel u0.val (collarCap l u0).val (Set.range boundaryPoint) := by
  haveI := M.symp.manifold
  let r : unitInterval → ℝ := fun t => 1 - (t : ℝ) / 2
  have hr_pos : ∀ t : unitInterval, 1 / 2 ≤ r t := fun t => by
    dsimp only [r]; linarith [t.2.2]
  have hr_cont : Continuous r :=
    continuous_const.sub (continuous_subtype_val.div_const 2)
  let Hfun : unitInterval × CappingDisk → X := fun p =>
    if h : ‖p.2.1‖ ≤ r p.1 then
      u0.val ⟨((r p.1)⁻¹ : ℝ) • p.2.1, by
        have hpos : 0 < r p.1 := lt_of_lt_of_le (by norm_num) (hr_pos p.1)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
        exact (inv_mul_le_iff₀ hpos).mpr (by linarith)⟩
    else rayLoop l p.2.1
  have hH_ge : ∀ p : unitInterval × CappingDisk, r p.1 ≤ ‖p.2.1‖ → Hfun p = rayLoop l p.2.1 := by
    intro p hp
    by_cases hle : ‖p.2.1‖ ≤ r p.1
    · have heq : ‖p.2.1‖ = r p.1 := le_antisymm hle hp
      have hpos : 0 < r p.1 := lt_of_lt_of_le (by norm_num) (hr_pos p.1)
      have hne : p.2.1 ≠ 0 := by intro h0; simp [h0] at heq; linarith
      have hn1 : ‖((r p.1)⁻¹ : ℝ) • p.2.1‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), heq, inv_mul_cancel₀ hpos.ne']
      have hpt : (⟨((r p.1)⁻¹ : ℝ) • p.2.1, hn1.le⟩ : CappingDisk) =
          boundaryPoint ⟨((r p.1)⁻¹ : ℝ) • p.2.1, hn1⟩ := rfl
      simp only [Hfun, dif_pos hle, hpt, u0.property, rayLoop, dif_neg hne]
      congr 1; ext; simp [unitDir, heq]
    · simp only [Hfun, dif_neg hle]
  have hH_cont : Continuous Hfun := by
    set S1 : Set (unitInterval × CappingDisk) := {p | ‖p.2.1‖ ≤ r p.1}
    set S2 : Set (unitInterval × CappingDisk) := {p | r p.1 ≤ ‖p.2.1‖}
    have hcl1 : IsClosed S1 :=
      isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
        (hr_cont.comp continuous_fst)
    have hcl2 : IsClosed S2 :=
      isClosed_le (hr_cont.comp continuous_fst)
        (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
    have hc1 : ContinuousOn Hfun S1 := by
      rw [continuousOn_iff_continuous_restrict]
      have hm : Continuous fun q : S1 =>
          u0.val ⟨((r q.1.1)⁻¹ : ℝ) • q.1.2.1, by
            have hpos : 0 < r q.1.1 := lt_of_lt_of_le (by norm_num) (hr_pos q.1.1)
            have hq2 : ‖q.1.2.1‖ ≤ r q.1.1 := q.2
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
            exact (inv_mul_le_iff₀ hpos).mpr (by linarith)⟩ := by
        refine u0.val.continuous.comp (Continuous.subtype_mk ?_ _)
        refine Continuous.smul ?_ (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
        exact (hr_cont.comp (continuous_fst.comp continuous_subtype_val)).inv₀ fun q =>
          (lt_of_lt_of_le (by norm_num) (hr_pos q.1.1)).ne'
      exact hm.congr fun q => by
        have hq : ‖q.1.2.1‖ ≤ r q.1.1 := q.2
        simp only [Set.restrict_apply, Hfun, dif_pos hq]
    have hc2 : ContinuousOn Hfun S2 := by
      intro p hp
      have hpos : 0 < r p.1 := lt_of_lt_of_le (by norm_num) (hr_pos p.1)
      have hne : p.2.1 ≠ 0 := by
        intro h0
        have hp' : r p.1 ≤ ‖p.2.1‖ := hp
        rw [h0, norm_zero] at hp'
        linarith
      have hproj : Continuous (fun q : unitInterval × CappingDisk => q.2.1) :=
        continuous_subtype_val.comp continuous_snd
      have hr' : ContinuousAt (fun q : unitInterval × CappingDisk => rayLoop l q.2.1) p :=
        ContinuousAt.comp (g := rayLoop l) (f := fun q : unitInterval × CappingDisk => q.2.1)
          (rayLoop_smooth l hne).continuousAt hproj.continuousAt
      exact hr'.continuousWithinAt.congr (fun q hq => hH_ge q hq) (hH_ge p hp)
    have hunion : S1 ∪ S2 = univ := by ext p; simp [S1, S2, le_total]
    exact continuous_of_two_closed hcl1 hcl2 hunion hc1 hc2
  refine ⟨{
    toFun := Hfun
    continuous_toFun := hH_cont
    map_zero_left := fun z => by
      have hr0 : r 0 = 1 := by simp [r]
      have hle : ‖z.1‖ ≤ r 0 := by rw [hr0]; exact z.2
      simp only [Hfun, dif_pos hle, hr0, inv_one, one_smul]
    map_one_left := fun z => by
      have hr1 : r 1 = 1 / 2 := by simp [r]; norm_num
      change Hfun (1, z) = collarFun l u0 z.1
      by_cases hle : ‖z.1‖ ≤ 1 / 2
      · have hle' : ‖z.1‖ ≤ r 1 := by rw [hr1]; exact hle
        simp only [Hfun, dif_pos hle', collarFun, dif_pos hle, hr1]
        congr 1; ext; norm_num
      · have hle' : ¬ ‖z.1‖ ≤ r 1 := by rw [hr1]; exact hle
        simp only [Hfun, dif_neg hle', collarFun, dif_neg hle]
    prop' := fun t _ ⟨z, hz⟩ => by
      subst hz
      have hge : r t ≤ ‖(boundaryPoint z).1‖ := by
        change r t ≤ ‖z.1‖
        rw [z.2]
        dsimp only [r]
        linarith [t.2.1]
      change Hfun (t, boundaryPoint z) = u0.val (boundaryPoint z)
      rw [hH_ge (t, boundaryPoint z) hge]
      change rayLoop l z.1 = u0.val (boundaryPoint z)
      rw [rayLoop_eq_loop, u0.property]
  }⟩

end Collar

/-! ### Step 2: Euclidean convolution mollification on `ℂ → E` -/

section Mollify

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private def mollifyE (ε : ℝ) (hε : 0 < ε) (F : ℂ → E) : ℂ → E :=
  let b : ContDiffBump (0 : ℂ) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  (b.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F

private theorem mollifyE_smooth (ε : ℝ) (hε : 0 < ε) {F : ℂ → E} (hF : Continuous F) :
    ContDiff ℝ ∞ (mollifyE ε hε F) := by
  let b : ContDiffBump (0 : ℂ) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  exact b.hasCompactSupport_normed.contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) b.contDiff_normed hF.locallyIntegrable

private theorem mollifyE_approx (ε : ℝ) (hε : 0 < ε) {F : ℂ → E} (hF : Continuous F)
    {z : ℂ} {δ : ℝ} (_hδ : 0 ≤ δ) (hosc : ∀ w, ‖w‖ ≤ ε → ‖F (z - w) - F z‖ ≤ δ) :
    ‖mollifyE ε hε F z - F z‖ ≤ δ := by
  let b : ContDiffBump (0 : ℂ) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  have h1 : ∫ w, b.normed volume w • F z = F z := by
    rw [integral_smul_const, b.integral_normed, one_smul]
  have hint1 : Integrable (fun w => b.normed volume w • F (z - w)) volume := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact b.continuous_normed.smul (hF.comp (continuous_const.sub continuous_id))
    · exact b.hasCompactSupport_normed.smul_right
  have hint2 : Integrable (fun w => b.normed volume w • F z) volume := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact b.continuous_normed.smul continuous_const
    · exact b.hasCompactSupport_normed.smul_right
  have hint_diff : Integrable (fun w => b.normed volume w • (F (z - w) - F z)) volume := by
    refine (hint1.sub hint2).congr (Eventually.of_forall fun w => ?_)
    exact (smul_sub _ _ _).symm
  have hsub : mollifyE ε hε F z - F z = ∫ w, b.normed volume w • (F (z - w) - F z) := by
    calc mollifyE ε hε F z - F z
        = (∫ w, b.normed volume w • F (z - w)) - ∫ w, b.normed volume w • F z := by
          rw [h1]; rfl
      _ = ∫ w, (b.normed volume w • F (z - w) - b.normed volume w • F z) :=
          (integral_sub hint1 hint2).symm
      _ = ∫ w, b.normed volume w • (F (z - w) - F z) := by
          refine integral_congr_ae (Eventually.of_forall fun w => (smul_sub _ _ _).symm)
  rw [hsub]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hint3 : Integrable (fun w => b.normed volume w * δ) volume :=
    (b.integrable_normed).mul_const δ
  have hle : ∀ w, ‖b.normed volume w • (F (z - w) - F z)‖ ≤ b.normed volume w * δ := by
    intro w
    rw [norm_smul, Real.norm_of_nonneg (b.nonneg_normed w)]
    by_cases hw : ‖w‖ ≤ ε
    · exact mul_le_mul_of_nonneg_left (hosc w hw) (b.nonneg_normed w)
    · have h0 : b.normed volume w = 0 := by
        have hgt : b.rOut ≤ dist w 0 := by
          simpa [b, dist_zero_right] using (not_le.mp hw).le
        simp [ContDiffBump.normed_def, b.zero_of_le_dist hgt]
      simp [h0]
  refine (integral_mono hint_diff.norm hint3 hle).trans ?_
  rw [integral_mul_right, b.integral_normed, one_mul]

end Mollify

/-! ### Step 3: Single-chart local smoothing step and finite induction -/

section ChartSmooth

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- Single chart smoothing step on `ball z0 r` while keeping `f` unchanged outside `ball z0 (2 * r)`,
preserving smoothness on `W`, staying `η`-close in `X`, and giving a homotopy rel `∂D²`. -/
private theorem smooth_on_ball {f : ℂ → X} (hf : Continuous f)
    {W : Set ℂ} (_hWo : IsOpen W) (hfW : ∀ z ∈ W, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f z)
    {z0 : ℂ} {r : ℝ} (hr : 0 < r) (hsub78 : closedBall z0 (2 * r) ⊆ ball (0 : ℂ) (7 / 8))
    {p : X} {rp : ℝ} (hrp : 0 < rp)
    (hchart_sub : closedBall (chartAt E p p) rp ⊆ (chartAt E p).target)
    (himg : ∀ z ∈ closedBall z0 (2 * r),
      f z ∈ (chartAt E p).source ∧ chartAt E p (f z) ∈ ball (chartAt E p p) (rp / 2))
    {η : ℝ} (hη : 0 < η) :
    ∃ (f' : ℂ → X) (hf' : Continuous f'),
      (∀ z ∈ W ∪ ball z0 r, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f' z) ∧
      (∀ z, z ∉ ball z0 (2 * r) → f' z = f z) ∧
      (∀ z, dist (f' z) (f z) < η) ∧
      ContinuousMap.HomotopicRel
        (⟨fun z : CappingDisk => f z.1, hf.comp continuous_subtype_val⟩ : C(CappingDisk, X))
        (⟨fun z : CappingDisk => f' z.1, hf'.comp continuous_subtype_val⟩ : C(CappingDisk, X))
        (Set.range boundaryPoint) := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  set ψ := chartAt E p
  set c0 := ψ p
  have hB_sub : ball c0 (rp / 2) ⊆ closedBall c0 rp :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  -- Margin inside `ball c0 (rp / 2)` for the compact image `ψ (f '' closedBall z0 (3/2 * r))`
  have hψf_cont : ContinuousOn (fun z => ψ (f z)) (closedBall z0 (2 * r)) :=
    ψ.continuousOn.comp hf.continuousOn fun z hz => (himg z hz).1
  have hcomp32 : IsCompact (closedBall z0 (3 / 2 * r)) := isCompact_closedBall z0 (3 / 2 * r)
  have hsub32 : closedBall z0 (3 / 2 * r) ⊆ closedBall z0 (2 * r) :=
    closedBall_subset_closedBall (by linarith)
  have hK_comp : IsCompact ((fun z => ψ (f z)) '' closedBall z0 (3 / 2 * r)) :=
    hcomp32.image_of_continuousOn (hψf_cont.mono hsub32)
  have hK_sub : (fun z => ψ (f z)) '' closedBall z0 (3 / 2 * r) ⊆ ball c0 (rp / 2) := by
    rintro _ ⟨z, hz, rfl⟩
    exact (himg z (hsub32 hz)).2
  obtain ⟨d1, hd1_pos, hd1_sub⟩ :=
    hK_comp.exists_thickening_subset_open isOpen_ball hK_sub
  -- Uniform continuity of `ψ.symm` on `closedBall c0 rp`
  have hsymm_uc := (isCompact_closedBall c0 rp).uniformContinuousOn_of_continuous
    (ψ.continuousOn_symm.mono hchart_sub)
  obtain ⟨d2, hd2_pos, hd2_uc⟩ := Metric.uniformContinuousOn_iff.1 hsymm_uc η hη
  set d := min (d1 / 2) (d2 / 2)
  have hd_pos : 0 < d := lt_min (half_pos hd1_pos) (half_pos hd2_pos)
  -- Cut off `ψ ∘ f` smoothly to a global continuous function `F_ext : ℂ → E`
  let cut : ContDiffBump z0 := ⟨7 / 4 * r, 15 / 8 * r, by linarith, by linarith⟩
  set Fext : ℂ → E := fun z => if z ∈ closedBall z0 (2 * r) then cut z • ψ (f z) else 0
  have hFext_cont : Continuous Fext := by
    have hc1 : ContinuousOn Fext (closedBall z0 (2 * r)) := by
      refine (cut.continuous.continuousOn.smul hψf_cont).congr fun z hz => ?_
      simp only [Fext, if_pos hz]
    have hc2 : ContinuousOn Fext (ball z0 (2 * r))ᶜ := by
      refine (continuousOn_const (c := (0 : E))).congr fun z hz => ?_
      have hcut0 : cut z = 0 := by
        refine cut.zero_of_le_dist ?_
        have hge : 2 * r ≤ dist z z0 := not_lt.mp (by simpa [Metric.mem_ball] using hz)
        show 15 / 8 * r ≤ dist z z0
        linarith
      by_cases hmem : z ∈ closedBall z0 (2 * r)
      · simp only [Fext, if_pos hmem, hcut0, zero_smul]
      · simp only [Fext, if_neg hmem]
    have hunion : closedBall z0 (2 * r) ∪ (ball z0 (2 * r))ᶜ = univ := by
      ext z
      simp only [mem_union, mem_closedBall, mem_compl_iff, mem_ball, mem_univ, iff_true]
      by_cases h : dist z z0 ≤ 2 * r
      · exact Or.inl h
      · exact Or.inr (not_lt.mpr (le_of_lt (not_le.mp h)))
    exact continuous_of_two_closed Metric.isClosed_ball
      (isOpen_ball : IsOpen (ball z0 (2 * r))).isClosed_compl hunion hc1 hc2
  have hFext_eq : ∀ z ∈ closedBall z0 (7 / 4 * r), Fext z = ψ (f z) := by
    intro z hz
    have hmem : z ∈ closedBall z0 (2 * r) := closedBall_subset_closedBall (by linarith) hz
    have h1 : cut z = 1 := cut.one_of_mem_closedBall hz
    simp only [Fext, if_pos hmem, h1, one_smul]
  -- Choose mollification radius `ε < r / 4` using uniform continuity of `Fext` on `closedBall z0 (7/4 * r)`
  have hFext_uc := (isCompact_closedBall z0 (7 / 4 * r)).uniformContinuousOn_of_continuous
    hFext_cont.continuousOn
  obtain ⟨δm, hδm_pos, hδm_uc⟩ := Metric.uniformContinuousOn_iff.1 hFext_uc d hd_pos
  set ε := min (δm / 2) (r / 8)
  have hε_pos : 0 < ε := lt_min (half_pos hδm_pos) (by linarith)
  set Fmol : ℂ → E := mollifyE ε hε_pos Fext
  have hFmol_sm : ContDiff ℝ ∞ Fmol := mollifyE_smooth ε hε_pos hFext_cont
  have hFmol_close : ∀ z ∈ closedBall z0 (3 / 2 * r), ‖Fmol z - ψ (f z)‖ ≤ d := by
    intro z hz
    have hz74 : z ∈ closedBall z0 (7 / 4 * r) := closedBall_subset_closedBall (by linarith) hz
    rw [← hFext_eq z hz74]
    refine mollifyE_approx ε hε_pos hFext_cont hd_pos.le fun w hw => ?_
    have hzw74 : z - w ∈ closedBall z0 (7 / 4 * r) := by
      have hz' : dist z z0 ≤ 3 / 2 * r := Metric.mem_closedBall.mp hz
      have h1 : dist (z - w) z ≤ r / 8 := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact hw.trans (min_le_right _ _)
      exact Metric.mem_closedBall.mpr (by linarith [dist_triangle (z - w) z z0])
    have hdist : dist (z - w) z < δm := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
      have h1 : ε ≤ δm / 2 := min_le_left _ _
      linarith
    have := hδm_uc (z - w) hzw74 z hz74 hdist
    rw [dist_eq_norm] at this
    exact this.le
  -- Smooth cutoff bump `φ` equal to 1 on `closedBall z0 r` and 0 outside `ball z0 (3/2 * r)`
  let φ : ContDiffBump z0 := ⟨r, 3 / 2 * r, hr, by linarith⟩
  have hφ_le1 : ∀ z, φ z ≤ 1 := fun z => φ.le_one
  have hφ_nonneg : ∀ z, 0 ≤ φ z := fun z => φ.nonneg
  -- Define homotopy `G(t, z) = (1 - t * φ z) • ψ (f z) + (t * φ z) • Fmol z` inside `ball z0 (2*r)`
  let G : ℝ → ℂ → E := fun t z => (1 - t * φ z) • ψ (f z) + (t * φ z) • Fmol z
  have hG_mem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ closedBall z0 (2 * r), G t z ∈ ball c0 (rp / 2) := by
    intro t ht z hz
    by_cases hz32 : z ∈ closedBall z0 (3 / 2 * r)
    · have hF_ball : Fmol z ∈ ball c0 (rp / 2) := by
        refine hd1_sub (Metric.mem_thickening_iff.mpr ⟨ψ (f z), ⟨z, hz32, rfl⟩, ?_⟩)
        rw [dist_eq_norm]
        have h1 := hFmol_close z hz32
        have h2 : d ≤ d1 / 2 := min_le_left _ _
        linarith
      have htφ0 : 0 ≤ t * φ z := mul_nonneg ht.1 (hφ_nonneg z)
      have htφ1 : t * φ z ≤ 1 := mul_le_one₀ ht.2 (hφ_nonneg z) (hφ_le1 z)
      exact (convex_ball c0 (rp / 2)) (himg z hz).2 hF_ball (by linarith) htφ0 (by ring)
    · have hφ0 : φ z = 0 := φ.zero_of_le_dist (not_le.mp (by simpa [Metric.mem_closedBall] using hz32)).le
      have hGeq : G t z = ψ (f z) := by simp [G, hφ0]
      rw [hGeq]
      exact (himg z hz).2
  have hG_close : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ closedBall z0 (2 * r), dist (G t z) (ψ (f z)) < d2 := by
    intro t ht z hz
    by_cases hz32 : z ∈ closedBall z0 (3 / 2 * r)
    · have hdiff : G t z - ψ (f z) = (t * φ z) • (Fmol z - ψ (f z)) := by
        dsimp only [G]; module
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (mul_nonneg ht.1 (hφ_nonneg z))]
      have htφ1 : t * φ z ≤ 1 := mul_le_one₀ ht.2 (hφ_nonneg z) (hφ_le1 z)
      have h1 := hFmol_close z hz32
      have h2 : d ≤ d2 / 2 := min_le_right _ _
      have h3 : (t * φ z) * ‖Fmol z - ψ (f z)‖ ≤ 1 * d :=
        mul_le_mul htφ1 h1 (norm_nonneg _) zero_le_one
      linarith
    · have hφ0 : φ z = 0 := φ.zero_of_le_dist (not_le.mp (by simpa [Metric.mem_closedBall] using hz32)).le
      have hGeq : G t z = ψ (f z) := by simp [G, hφ0]
      rw [hGeq, dist_self]
      exact hd2_pos
  -- Define homotopy `Hfun : unitInterval × ℂ → X`
  let Hfun : unitInterval × ℂ → X := fun q =>
    if q.2 ∈ closedBall z0 (2 * r) then ψ.symm (G q.1.1 q.2) else f q.2
  have hH_out : ∀ q : unitInterval × ℂ, q.2 ∉ closedBall z0 (3 / 2 * r) → Hfun q = f q.2 := by
    intro q hq
    by_cases hmem : q.2 ∈ closedBall z0 (2 * r)
    · have hφ0 : φ q.2 = 0 :=
        φ.zero_of_le_dist (not_le.mp (by simpa [Metric.mem_closedBall] using hq)).le
      have hGeq : G q.1.1 q.2 = ψ (f q.2) := by simp [G, hφ0]
      simp only [Hfun, if_pos hmem, hGeq, ψ.left_inv (himg q.2 hmem).1]
    · simp only [Hfun, if_neg hmem]
  have hH_cont : Continuous Hfun := by
    set S1 : Set (unitInterval × ℂ) := univ ×ˢ closedBall z0 (2 * r)
    set S2 : Set (unitInterval × ℂ) := univ ×ˢ (ball z0 (7 / 4 * r))ᶜ
    have hcl1 : IsClosed S1 := isClosed_univ.prod Metric.isClosed_ball
    have hcl2 : IsClosed S2 := isClosed_univ.prod (isOpen_ball : IsOpen (ball z0 (7 / 4 * r))).isClosed_compl
    have hunion : S1 ∪ S2 = univ := by
      ext ⟨t, z⟩
      simp only [S1, S2, mem_union, mem_prod, mem_univ, true_and, mem_closedBall, mem_compl_iff,
        mem_ball, iff_true]
      by_cases h : dist z z0 ≤ 2 * r
      · exact Or.inl h
      · exact Or.inr (by linarith)
    have hG_cont : ContinuousOn (fun q : unitInterval × ℂ => G q.1.1 q.2) S1 := by
      have h1 : ContinuousOn (fun q : unitInterval × ℂ => ψ (f q.2)) S1 :=
        hψf_cont.comp continuousOn_snd fun q hq => hq.2
      have htφ : Continuous fun q : unitInterval × ℂ => (q.1 : ℝ) * φ q.2 :=
        (continuous_subtype_val.comp continuous_fst).mul (φ.continuous.comp continuous_snd)
      exact ((continuous_const.sub htφ).continuousOn.smul h1).add
        (htφ.continuousOn.smul (hFmol_sm.continuous.comp continuous_snd).continuousOn)
    have hc1 : ContinuousOn Hfun S1 := by
      have hsym : ContinuousOn (fun q : unitInterval × ℂ => ψ.symm (G q.1.1 q.2)) S1 :=
        (ψ.continuousOn_symm.mono hchart_sub).comp hG_cont fun q hq =>
          hB_sub (hG_mem q.1.1 q.1.2 q.2 hq.2)
      exact hsym.congr fun q hq => by simp only [Hfun, if_pos hq.2]
    have hc2 : ContinuousOn Hfun S2 := by
      refine (hf.comp continuous_snd).continuousOn.congr fun q hq => ?_
      refine hH_out q fun h32 => hq.2 ?_
      exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp h32) (by linarith))
    exact continuous_of_two_closed hcl1 hcl2 hunion hc1 hc2
  set f' : ℂ → X := fun z => Hfun (1, z)
  have hf'_cont : Continuous f' := hH_cont.comp (continuous_const.prod_mk continuous_id)
  refine ⟨f', hf'_cont, ?_, ?_, ?_, ?_⟩
  · -- Smoothness on `W ∪ ball z0 r`
    intro z hz
    rcases hz with hzW | hzB
    · by_cases hz32 : z ∈ ball z0 (7 / 4 * r)
      · have hz2 : z ∈ ball z0 (2 * r) := ball_subset_ball (by linarith) hz32
        have hψf_sm : ContDiffAt ℝ ∞ (fun w => ψ (f w)) z := by
          have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) p) (f z) :=
            contMDiffAt_extChartAt' (himg z (ball_subset_closedBall hz2)).1
          exact (h1.comp z (hfW z hzW)).contDiffAt
        have hG1_sm : ContDiffAt ℝ ∞ (G 1) z := by
          dsimp only [G]
          simp only [one_mul]
          exact ((contDiffAt_const.sub φ.contDiff.contDiffAt).smul hψf_sm).add
            (φ.contDiff.contDiffAt.smul hFmol_sm.contDiffAt)
        have htar : G 1 z ∈ (extChartAt 𝓘(ℝ, E) p).target := by
          simp only [extChartAt_target, modelWithCornersSelf_coe_symm, preimage_id_eq,
            modelWithCornersSelf_coe, range_id, inter_univ]
          exact hchart_sub (hB_sub (hG_mem 1 (right_mem_Icc.mpr zero_le_one) z
            (ball_subset_closedBall hz2)))
        have hsym_sm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ.symm (G 1 z) :=
          (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) p).contMDiffAt
            ((isOpen_extChartAt_target p).mem_nhds htar)
        refine (hsym_sm.comp z hG1_sm.contMDiffAt).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ball.mem_nhds hz2] with w hw
        simp only [f', Hfun, if_pos (ball_subset_closedBall hw)]
        rfl
      · refine (hfW z hzW).congr_of_eventuallyEq ?_
        have hopen : IsOpen (closedBall z0 (3 / 2 * r))ᶜ := (Metric.isClosed_ball : IsClosed (closedBall z0 (3 / 2 * r))).isOpen_compl
        have hzout : z ∈ (closedBall z0 (3 / 2 * r))ᶜ := fun hc =>
          hz32 (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hc) (by linarith)))
        filter_upwards [hopen.mem_nhds hzout] with w hw
        exact hH_out (1, w) hw
    · -- `z ∈ ball z0 r`: here `φ = 1` on a neighborhood of `z`, so `f' = ψ.symm ∘ Fmol`
      have hz2 : z ∈ ball z0 (2 * r) := ball_subset_ball (by linarith) hzB
      have hG1_eq : ∀ w ∈ ball z0 r, G 1 w = Fmol w := fun w hw => by
        have h1 : φ w = 1 := φ.one_of_mem_closedBall (ball_subset_closedBall hw)
        simp [G, h1]
      have htar : Fmol z ∈ (extChartAt 𝓘(ℝ, E) p).target := by
        simp only [extChartAt_target, modelWithCornersSelf_coe_symm, preimage_id_eq,
          modelWithCornersSelf_coe, range_id, inter_univ]
        rw [← hG1_eq z hzB]
        exact hchart_sub (hB_sub (hG_mem 1 (right_mem_Icc.mpr zero_le_one) z
          (ball_subset_closedBall hz2)))
      have hsym_sm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ.symm (Fmol z) :=
        (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) p).contMDiffAt
          ((isOpen_extChartAt_target p).mem_nhds htar)
      refine (hsym_sm.comp z hFmol_sm.contDiffAt.contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hzB] with w hw
      have hw2 : w ∈ closedBall z0 (2 * r) := ball_subset_closedBall (ball_subset_ball (by linarith) hw)
      simp only [f', Hfun, if_pos hw2, Set.Icc.coe_one, hG1_eq w hw]
      rfl
  · -- Unchanged outside `ball z0 (2 * r)`
    intro z hz
    refine hH_out (1, z) fun hc => hz ?_
    exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hc) (by linarith))
  · -- `dist (f' z) (f z) < η`
    intro z
    by_cases hz : z ∈ closedBall z0 (2 * r)
    · have h1 : f' z = ψ.symm (G 1 z) := by simp only [f', Hfun, if_pos hz, Set.Icc.coe_one]
      have h2 : f z = ψ.symm (ψ (f z)) := (ψ.left_inv (himg z hz).1).symm
      rw [h1, h2]
      exact hd2_uc (G 1 z) (hB_sub (hG_mem 1 (right_mem_Icc.mpr zero_le_one) z hz))
        (ψ (f z)) (hB_sub (himg z hz).2) (hG_close 1 (right_mem_Icc.mpr zero_le_one) z hz)
    · have h1 : f' z = f z := by simp only [f', Hfun, if_neg hz]
      rw [h1, dist_self]
      exact hη
  · -- Homotopy rel `∂D²`
    refine ⟨{
      toFun := fun q => Hfun (q.1, q.2.1)
      continuous_toFun := hH_cont.comp (continuous_fst.prod_mk
        (continuous_subtype_val.comp continuous_snd))
      map_zero_left := fun z => by
        by_cases hz : z.1 ∈ closedBall z0 (2 * r)
        · have hG0 : G 0 z.1 = ψ (f z.1) := by simp [G]
          simp only [Hfun, if_pos hz, Set.Icc.coe_zero, hG0, ψ.left_inv (himg z.1 hz).1]
          rfl
        · simp only [Hfun, if_neg hz]
          rfl
      map_one_left := fun _ => rfl
      prop' := fun t _ ⟨z, hz⟩ => by
        subst hz
        refine hH_out (t, (boundaryPoint z).1) fun hc => ?_
        have hlt : dist z.1 0 < 7 / 8 :=
          Metric.mem_ball.mp (hsub78 (closedBall_subset_closedBall (by linarith) hc))
        rw [dist_zero_right, z.2] at hlt
        norm_num at hlt
    }⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
private theorem exists_uniform_chart_margin (gX : Mesh.Good E X) {f : ℂ → X} (hf : Continuous f)
    (L : List (ℂ × ℝ × X))
    (himg : ∀ c ∈ L, ∀ z ∈ closedBall c.1 (2 * c.2.1),
      f z ∈ (chartAt E c.2.2).source ∧
      chartAt E c.2.2 (f z) ∈ ball (chartAt E c.2.2 c.2.2) (gX.r c.2.2 / 2)) :
    ∃ η > 0, ∀ c ∈ L, ∀ z ∈ closedBall c.1 (2 * c.2.1),
      ∀ y : X, dist y (f z) < η →
        y ∈ (chartAt E c.2.2).source ∧
        chartAt E c.2.2 y ∈ ball (chartAt E c.2.2 c.2.2) (gX.r c.2.2 / 2) := by
  induction L with
  | nil => exact ⟨1, one_pos, fun _ hc => absurd hc (List.not_mem_nil _)⟩
  | cons a as ih =>
    set U : Set X := (chartAt E a.2.2).source ∩
      chartAt E a.2.2 ⁻¹' ball (chartAt E a.2.2 a.2.2) (gX.r a.2.2 / 2)
    have hUo : IsOpen U := (chartAt E a.2.2).isOpen_inter_preimage isOpen_ball
    have hKc : IsCompact (f '' closedBall a.1 (2 * a.2.1)) :=
      (isCompact_closedBall _ _).image hf
    have hKsub : f '' closedBall a.1 (2 * a.2.1) ⊆ U := by
      rintro _ ⟨z, hz, rfl⟩
      exact himg a (List.mem_cons_self _ _) z hz
    obtain ⟨η1, hη1, hthick⟩ := hKc.exists_thickening_subset_open hUo hKsub
    obtain ⟨η2, hη2, H2⟩ := ih fun c hc => himg c (List.mem_cons_of_mem _ hc)
    refine ⟨min η1 η2, lt_min hη1 hη2, fun c hc z hz y hy => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hmem
    · exact hthick (Metric.mem_thickening_iff.mpr
        ⟨f z, ⟨z, hz, rfl⟩, lt_of_lt_of_le hy (min_le_left _ _)⟩)
    · exact H2 c hmem z hz y (lt_of_lt_of_le hy (min_le_right _ _))

/-- Finite list induction applying `smooth_on_ball` over a finite chart cover of
`closedBall (0 : ℂ) (3 / 4)`. -/
private theorem smooth_over_list (gX : Mesh.Good E X)
    (L : List (ℂ × ℝ × X)) :
    ∀ (f : ℂ → X) (hf : Continuous f) (W : Set ℂ) (_hWo : IsOpen W)
      (_hfW : ∀ z ∈ W, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f z)
      (_hL_pos : ∀ c ∈ L, 0 < c.2.1)
      (_hL_78 : ∀ c ∈ L, closedBall c.1 (2 * c.2.1) ⊆ ball (0 : ℂ) (7 / 8))
      (_hL_img : ∀ c ∈ L, ∀ z ∈ closedBall c.1 (2 * c.2.1),
        f z ∈ (chartAt E c.2.2).source ∧
        chartAt E c.2.2 (f z) ∈ ball (chartAt E c.2.2 c.2.2) (gX.r c.2.2 / 2))
      (_hL_sub : ∀ c ∈ L, closedBall (chartAt E c.2.2 c.2.2) (gX.r c.2.2) ⊆ (chartAt E c.2.2).target),
    ∃ (f' : ℂ → X) (hf' : Continuous f'),
      (∀ z ∈ W ∪ ⋃ c ∈ L, ball c.1 c.2.1, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f' z) ∧
      (∀ z, 7 / 8 ≤ ‖z‖ → f' z = f z) ∧
      ContinuousMap.HomotopicRel
        (⟨fun z : CappingDisk => f z.1, hf.comp continuous_subtype_val⟩ : C(CappingDisk, X))
        (⟨fun z : CappingDisk => f' z.1, hf'.comp continuous_subtype_val⟩ : C(CappingDisk, X))
        (Set.range boundaryPoint) := by
  induction L with
  | nil =>
    intro f hf W _ hfW _ _ _ _
    refine ⟨f, hf, ?_, fun _ _ => rfl, ContinuousMap.HomotopicRel.refl _⟩
    intro z hz
    simp only [mem_union, List.not_mem_nil, iUnion_false, iUnion_empty, union_empty] at hz
    exact hfW z hz
  | cons hd tl ih =>
    intro f hf W hWo hfW hpos h78 himg hsub
    obtain ⟨η, hη, hmargin⟩ := exists_uniform_chart_margin gX hf tl
      (fun c hc => himg c (List.mem_cons_of_mem _ hc))
    obtain ⟨f1, hf1, hsm1, hout1, hclose1, hhom1⟩ :=
      smooth_on_ball hf hWo hfW (hpos hd (List.mem_cons_self _ _))
        (h78 hd (List.mem_cons_self _ _)) (gX.rpos hd.2.2)
        (hsub hd (List.mem_cons_self _ _))
        (himg hd (List.mem_cons_self _ _)) hη
    obtain ⟨f2, hf2, hsm2, hout2, hhom2⟩ :=
      ih f1 hf1 (W ∪ ball hd.1 hd.2.1) (hWo.union isOpen_ball) hsm1
        (fun c hc => hpos c (List.mem_cons_of_mem _ hc))
        (fun c hc => h78 c (List.mem_cons_of_mem _ hc))
        (fun c hc z hz => hmargin c hc z hz (f1 z) (hclose1 z))
        (fun c hc => hsub c (List.mem_cons_of_mem _ hc))
    refine ⟨f2, hf2, ?_, ?_, hhom1.trans hhom2⟩
    · intro z hz
      refine hsm2 z ?_
      simp only [mem_union, mem_iUnion, List.mem_cons] at hz ⊢
      rcases hz with hW | ⟨c, rfl | htl, hzc⟩
      · exact Or.inl (Or.inl hW)
      · exact Or.inl (Or.inr hzc)
      · exact Or.inr ⟨c, htl, hzc⟩
    · intro z hz
      rw [hout2 z hz, hout1 z]
      intro hc
      have hlt : dist z 0 < 7 / 8 :=
        Metric.mem_ball.mp (h78 hd (List.mem_cons_self _ _) (ball_subset_closedBall hc))
      rw [dist_zero_right] at hlt
      linarith

end ChartSmooth

/-! ### Main smooth approximation theorem for caps -/

section Main

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X]

/-- Every continuous cap `u₀ : Cap l.loop` of a smooth loop `l : NullLoop M x` is homotopic
rel `∂D²` to a smooth cap `SmoothDisk M u f`. -/
theorem exists_smoothDisk_homotopic (M : GW.ClosedSymplectic E X) {x : X}
    (l : NullLoop M x) (u0 : Cap l.loop) :
    ∃ (u : Cap l.loop) (f : ℂ → X),
      SmoothDisk M u f ∧
      ContinuousMap.HomotopicRel u0.val u.val (Set.range boundaryPoint) := by
  haveI := M.symp.manifold
  haveI := M.hausdorff
  haveI := M.compact
  haveI : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E X
  letI : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨gX, _⟩ := Mesh.exists_good E X 1 one_pos
  set f0 : ℂ → X := collarFun l u0
  have hf0_cont : Continuous f0 := collarFun_continuous l u0
  set W0 : Set ℂ := {z : ℂ | 1 / 2 < ‖z‖}
  have hW0_open : IsOpen W0 := isOpen_lt continuous_const continuous_norm
  have hf0_W0 : ∀ z ∈ W0, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f0 z := fun z hz =>
    collarFun_smooth l u0 hz
  -- Build a finite cover of `closedBall (0 : ℂ) (3 / 4)` by balls whose doubles map into single charts
  have hloc : ∀ z ∈ closedBall (0 : ℂ) (3 / 4),
      ∃ r > 0, closedBall z (2 * r) ⊆ ball (0 : ℂ) (7 / 8) ∧
        ∀ w ∈ closedBall z (2 * r),
          f0 w ∈ (chartAt E (gX.idx (f0 z))).source ∧
          chartAt E (gX.idx (f0 z)) (f0 w) ∈
            ball (chartAt E (gX.idx (f0 z)) (gX.idx (f0 z))) (gX.r (gX.idx (f0 z)) / 2) := by
    intro z hz
    have hcont : ContinuousAt f0 z := hf0_cont.continuousAt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont gX.ℓ gX.ℓpos
    set r := min (δ / 3) (1 / 32 : ℝ)
    have hr : 0 < r := lt_min (by positivity) (by norm_num)
    refine ⟨r, hr, ?_, ?_⟩
    · intro w hw
      have hw' : dist w z ≤ 2 * r := Metric.mem_closedBall.mp hw
      have hz' : dist z 0 ≤ 3 / 4 := Metric.mem_closedBall.mp hz
      have hr1 : r ≤ 1 / 32 := min_le_right _ _
      exact Metric.mem_ball.mpr (by linarith [dist_triangle w z 0])
    · intro w hw
      have hw' : dist w z ≤ 2 * r := Metric.mem_closedBall.mp hw
      have hr1 : r ≤ δ / 3 := min_le_left _ _
      have hdist : dist (f0 w) (f0 z) < gX.ℓ := hball (by linarith)
      exact gX.near (f0 z) (f0 w) hdist
  choose rad hrad_pos hrad_78 hrad_img using fun z : closedBall (0 : ℂ) (3 / 4) => hloc z.1 z.2
  have hcov : closedBall (0 : ℂ) (3 / 4) ⊆ ⋃ z : closedBall (0 : ℂ) (3 / 4), ball z.1 (rad z) := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hrad_pos ⟨z, hz⟩)⟩
  obtain ⟨S, hS⟩ := (isCompact_closedBall (0 : ℂ) (3 / 4)).elim_finite_subcover
    (fun z : closedBall (0 : ℂ) (3 / 4) => ball z.1 (rad z)) (fun _ => isOpen_ball) hcov
  set L : List (ℂ × ℝ × X) := S.toList.map fun z => (z.1, rad z, gX.idx (f0 z.1))
  have hL_pos : ∀ c ∈ L, 0 < c.2.1 := by
    intro c hc
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hc
    exact hrad_pos z
  have hL_78 : ∀ c ∈ L, closedBall c.1 (2 * c.2.1) ⊆ ball (0 : ℂ) (7 / 8) := by
    intro c hc
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hc
    exact hrad_78 z
  have hL_img : ∀ c ∈ L, ∀ w ∈ closedBall c.1 (2 * c.2.1),
      f0 w ∈ (chartAt E c.2.2).source ∧
      chartAt E c.2.2 (f0 w) ∈ ball (chartAt E c.2.2 c.2.2) (gX.r c.2.2 / 2) := by
    intro c hc
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hc
    exact hrad_img z
  have hL_sub : ∀ c ∈ L, closedBall (chartAt E c.2.2 c.2.2) (gX.r c.2.2) ⊆ (chartAt E c.2.2).target := by
    intro c hc
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hc
    exact gX.sub (f0 z.1)
  obtain ⟨f, hf_cont, hf_sm, hf_78, hhom_f⟩ :=
    smooth_over_list gX L f0 hf0_cont W0 hW0_open hf0_W0 hL_pos hL_78 hL_img hL_sub
  have hf_all_sm : ∀ z : ℂ, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f z := by
    intro z
    refine hf_sm z ?_
    by_cases hz : ‖z‖ ≤ 3 / 4
    · right
      have hmem : z ∈ closedBall (0 : ℂ) (3 / 4) := by simpa [Metric.mem_closedBall] using hz
      obtain ⟨w, hwS, hzw⟩ := mem_iUnion₂.mp (hS hmem)
      exact mem_iUnion₂.mpr ⟨(w.1, rad w, gX.idx (f0 w.1)),
        List.mem_map.mpr ⟨w, Finset.mem_toList.mpr hwS, rfl⟩, hzw⟩
    · left
      change 1 / 2 < ‖z‖
      linarith
  set u : Cap l.loop :=
    ⟨⟨fun z : CappingDisk => f z.1, hf_cont.comp continuous_subtype_val⟩,
     fun z => by
       change f z.1 = l.loop z
       rw [hf_78 z.1 (by rw [z.2]; norm_num)]
       exact (collarCap l u0).property z⟩
  refine ⟨u, f, ⟨fun _ => rfl, fun z => hf_all_sm z.1⟩, ?_⟩
  exact (collarCap_homotopicRel l u0).trans hhom_f

/-- Every continuous cap `u₀ : Cap l.loop` shares its `capClass` with a smooth cap `SmoothDisk M u f`. -/
theorem exists_smoothDisk_sameCap (D : DiskChain) (M : GW.ClosedSymplectic E X) {x : X}
    (l : NullLoop M x) (u0 : Cap l.loop) :
    ∃ (u : Cap l.loop) (f : ℂ → X), SmoothDisk M u f ∧ capClass D u = capClass D u0 := by
  obtain ⟨u, f, hsm, hhom⟩ := exists_smoothDisk_homotopic M l u0
  exact ⟨u, f, hsm, (capClass_eq_of_homotopicRel D hhom).symm⟩

end Main

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.SmoothApprox
end

