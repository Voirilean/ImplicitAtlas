import Mathlib
import ImplicitAtlas.Specs.Full.GW.AtlasFredholmWeightedModelParts
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.DiscSmoothHelpers
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover.Transition

/-!
# Charts on the normalization `g.D.Riem p`

Constructs the three chart families on `g.D.Riem p` for any `p ∈ g.D.Ω`:
1. Core disk charts (`Fin g.c.m`), targeting `disk 2` with `symm = g.c.patch p i`.
2. Node disk charts (`NodeEnd g p`), targeting `disk 1` via removable singularity extension
   of `g.c.cyl p j b ∘ endToDisc⁻¹`.
3. Neck annulus charts (`{j : Fin g.D.N // p.1 j ≠ 0}`), targeting `{z | ‖p.1 j‖ < ‖z‖ < 1}`
   via `g.c.cyl p j true ∘ endToDisc⁻¹`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open Set Metric Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

/-- Linear isometry identifying `PlaneCoord` with `ℂ`. -/
def planeToC : PlaneCoord ≃L[ℝ] ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => ⟨y 0, y 1⟩
      invFun := fun z => !₂[z.re, z.im]
      map_add' := fun x y => by apply Complex.ext <;> simp
      map_smul' := fun c x => by apply Complex.ext <;> simp
      left_inv := fun y => by ext i; fin_cases i <;> simp
      right_inv := fun z => by apply Complex.ext <;> simp }

lemma norm_planeToC (y : PlaneCoord) : ‖planeToC y‖ = ‖y‖ := by
  have h1 : ‖planeToC y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := by
    rw [Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply]
    simp [planeToC, sq]
  have h2 : ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (planeToC y), norm_nonneg y]

lemma norm_planeToC_symm (z : ℂ) : ‖planeToC.symm z‖ = ‖z‖ := by
  rw [← norm_planeToC, planeToC.apply_symm_apply]

lemma planeToC_endToDisc (y : PlaneCoord) : planeToC (endToDisc y) = disc y := rfl

lemma planeToC_planeDir_zero : planeToC (planeDir 0) = 1 := by
  apply Complex.ext <;> simp [planeToC, planeDir, EuclideanSpace.single_apply]

lemma planeToC_planeDir_one : planeToC (planeDir 1) = Complex.I := by
  apply Complex.ext <;> simp [planeToC, planeDir, EuclideanSpace.single_apply]

lemma planeToC_mem_ball_iff {r : ℝ} {y : PlaneCoord} :
    planeToC y ∈ Metric.ball (0 : ℂ) r ↔ y ∈ disk r := by
  simp [disk, Metric.mem_ball, dist_zero_right, ← Complex.norm_eq_abs, norm_planeToC]

lemma planeToC_symm_mem_disk_iff {r : ℝ} {z : ℂ} :
    planeToC.symm z ∈ disk r ↔ z ∈ Metric.ball (0 : ℂ) r := by
  simp [disk, Metric.mem_ball, dist_zero_right, norm_planeToC_symm]

lemma disc_eq_planeToC_endToDisc (y : PlaneCoord) : disc y = planeToC (endToDisc y) := rfl

lemma endToDisc_plane_log_arg {z : ℂ} (hz : z ≠ 0) :
    endToDisc (plane (-Real.log ‖z‖) (-Complex.arg z / (2 * Real.pi))) = planeToC.symm z := by
  apply planeToC.injective
  rw [planeToC_endToDisc, planeToC.apply_symm_apply]
  exact disc_plane_log_arg hz

/-- Local smooth open-map consequence: if `f : PlaneCoord → g.D.Riem p` is smooth on an open set `U`
and has bijective differential at every point of `U`, then `f '' U` is open. -/
lemma isOpen_image_of_contMDiffOn_bijective {I : Context} {g : G I} {p : g.D.P}
    {f : PlaneCoord → g.D.Riem p} {U : Set PlaneCoord}
    (hU : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ f U)
    (hbij : ∀ z ∈ U, Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) f z)) :
    IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨z₀, hz₀, rfl⟩
  let e := chartAt ℂ (f z₀)
  have hrep := Fibres.Cover.chart_rep_smooth_bij (g := g) hU hz₀ hf (hbij z₀ hz₀)
  obtain ⟨pe, hz₀pe, hpe_eq, _⟩ := Fibres.Cover.local_diffeo_plane_complex hrep.1 hrep.2
  let O : Set PlaneCoord := U ∩ f ⁻¹' e.source ∩ pe.source
  have hO_open : IsOpen O :=
    (hf.continuousOn.isOpen_inter_preimage hU e.open_source).inter pe.open_source
  have hz₀O : z₀ ∈ O := ⟨⟨hz₀, mem_chart_source ℂ (f z₀)⟩, hz₀pe⟩
  let V : Set ℂ := pe.target ∩ pe.symm ⁻¹' O
  have hV_open : IsOpen V := pe.symm.continuousOn.isOpen_inter_preimage pe.open_target hO_open
  have hfz₀V : e (f z₀) ∈ V := by
    have h1 : pe z₀ = e (f z₀) := hpe_eq z₀ hz₀pe
    rw [← h1]
    exact ⟨pe.map_source hz₀pe, by rw [mem_preimage, pe.left_inv hz₀pe]; exact hz₀O⟩
  let W : Set (g.D.Riem p) := e.source ∩ e ⁻¹' V
  have hW_open : IsOpen W := e.continuousOn.isOpen_inter_preimage e.open_source hV_open
  have hfz₀W : f z₀ ∈ W := ⟨mem_chart_source ℂ (f z₀), hfz₀V⟩
  refine mem_of_superset (hW_open.mem_nhds hfz₀W) ?_
  intro y hy
  have hey_tgt : e y ∈ pe.target := hy.2.1
  have hsymm_O : pe.symm (e y) ∈ O := hy.2.2
  refine ⟨pe.symm (e y), hsymm_O.1.1, ?_⟩
  have he_eq : e (f (pe.symm (e y))) = e y := by
    change (e ∘ f) (pe.symm (e y)) = e y
    rw [← hpe_eq (pe.symm (e y)) hsymm_O.2, pe.right_inv hey_tgt]
  exact e.injOn hsymm_O.1.2 hy.1 he_eq

/-- If `f` is smooth at `z₀` and `h` is smooth at `f z₀` with `h (f z) = z` near `z₀`,
then `mfderiv f z₀` is bijective. -/
lemma bijective_mfderiv_of_leftInv {I : Context} {g : G I} {p : g.D.P}
    {f : PlaneCoord → g.D.Riem p} {h : g.D.Riem p → PlaneCoord} {z₀ : PlaneCoord}
    (hf : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ f z₀)
    (hh : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ h (f z₀))
    (hinv : ∀ᶠ z in 𝓝 z₀, h (f z) = z) :
    Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) f z₀) := by
  have hcomp : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) (h ∘ f) z₀ =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) h (f z₀)).comp
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) f z₀) :=
    mfderiv_comp z₀ (hh.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  have hid : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) (h ∘ f) z₀ =
      ContinuousLinearMap.id ℝ PlaneCoord := by
    have h1 : (h ∘ f) =ᶠ[𝓝 z₀] id := hinv
    rw [h1.mfderiv_eq, mfderiv_id]
    rfl
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) f z₀) := by
    intro u v huv
    have := congrArg (fun L => L u) (hid.symm.trans hcomp)
    have := congrArg (fun L => L v) (hid.symm.trans hcomp)
    have hu : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) h (f z₀))
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) f z₀ u) = u := by
      simpa using (congrArg (fun L => L u) (hid.symm.trans hcomp)).symm
    have hv : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) h (f z₀))
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) f z₀ v) = v := by
      simpa using (congrArg (fun L => L v) (hid.symm.trans hcomp)).symm
    rw [← hu, ← hv, huv]
  have hfin : Module.finrank ℝ PlaneCoord = Module.finrank ℝ ℂ := by
    simp [PlaneCoord]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- Removable singularity of `g.c.cyl p j b` on the unit disc `ball (0 : ℂ) 1` for any `p ∈ g.D.Ω`
with `p.1 j = 0`. -/
theorem cyl_disc_extend_at {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (ha : p.1 j = 0) (b : Bool) :
    ∃ φ₀ : ℂ → g.D.Riem p,
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ₀ (Metric.ball (0 : ℂ) 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        let L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ₀ z
        ∀ v : ℂ, L (Complex.I * v) = Complex.I * L v) ∧
      (g.D.norm p).ν (φ₀ 0) = g.c.pair p j 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        (g.D.norm p).ν (φ₀ z) = g.c.pair p j (if b then (z, 0) else (0, z))) ∧
      (∀ y : PlaneCoord, 0 < y 1 → g.c.cyl p j b y = φ₀ (disc y)) := by
  have hbase_inv : LeftInvOn g.D.inv g.D.base g.D.Ω :=
    hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcore := hg.2.1.2 p hp
  have hnode := hg.2.2.1.2 p hp
  have hcyl_smooth := (hnode.2.2 j).2.2.2 b |>.1
  have hcyl_prop := (hnode.2.2 j).2.2.2 b |>.2
  let φ : ℂ → g.D.Riem p := fun z =>
    g.c.cyl p j b (plane (-Real.log ‖z‖) (-Complex.arg z / (2 * Real.pi)))
  have hwide_of_pos : ∀ {y : PlaneCoord}, 0 < y 1 → y ∈ wide (p.1 j) := fun hy =>
    ⟨by linarith, Or.inl ha⟩
  have hcyl_eq_φ : ∀ {y : PlaneCoord}, 0 < y 1 → g.c.cyl p j b y = φ (disc y) := by
    intro y hy
    have hyw : y ∈ wide (p.1 j) := hwide_of_pos hy
    have hdy_ne : disc y ≠ 0 := by rw [← norm_pos_iff, norm_disc]; exact Real.exp_pos _
    let y' : PlaneCoord := plane (-Real.log ‖disc y‖) (-Complex.arg (disc y) / (2 * Real.pi))
    have hy'1 : y' 1 = y 1 := by
      dsimp only [y']; rw [plane_apply_one, norm_disc, Real.log_exp, neg_neg]
    have hy'w : y' ∈ wide (p.1 j) := by
      rw [wide, mem_setOf_eq, hy'1]; exact ⟨by linarith, Or.inl ha⟩
    have hdisc_y' : disc y' = disc y := disc_plane_log_arg hdy_ne
    have hbox_eq : box (p.1 j) b y' = box (p.1 j) b y := by simp [box, hdisc_y']
    have hend1 := (hcyl_prop y hyw).1
    have hend2 := (hcyl_prop y' hy'w).1
    have hreg := (hcyl_prop y hyw).2.1
    refine (g.D.norm p).unique_lift _ _ hreg ?_
    change g.c.endPt p j b y = g.c.endPt p j b y'
    rw [hend1, hend2, hbox_eq]
  have hνφ : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0},
      (g.D.norm p).ν (φ z) = g.c.pair p j (if b then (z, 0) else (0, z)) := by
    intro z ⟨hz1, hz0⟩
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hnorm_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz1
    let y : PlaneCoord := plane (-Real.log ‖z‖) (-Complex.arg z / (2 * Real.pi))
    have hy1 : 0 < y 1 := by
      dsimp only [y]; rw [plane_apply_one]; linarith [Real.log_neg hnorm_pos hnorm_lt]
    have h1 := (hcyl_prop y (hwide_of_pos hy1)).1
    have hdisc_y : disc y = z := disc_plane_log_arg hz0
    have hbox : box (p.1 j) b y = if b then (z, 0) else (0, z) := by
      simp only [box, ha, hdisc_y, zero_div]
    change g.c.endPt p j b y = _
    rw [h1, hbox]
  have hφ_local : ∀ z₀ ∈ Metric.ball (0 : ℂ) 1 \ {0},
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ z₀ ∧
      let L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z₀
      ∀ v : ℂ, L (Complex.I * v) = Complex.I * L v := by
    intro z₀ ⟨hz₀1, hz₀0⟩
    have hnorm_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀0
    have hnorm_lt : ‖z₀‖ < 1 := by simpa [Metric.mem_ball] using hz₀1
    let y₀ : PlaneCoord := plane (-Real.log ‖z₀‖) (-Complex.arg z₀ / (2 * Real.pi))
    have hy₀1 : 0 < y₀ 1 := by
      dsimp only [y₀]; rw [plane_apply_one]; linarith [Real.log_neg hnorm_pos hnorm_lt]
    have hdisc_y₀ : disc y₀ = z₀ := disc_plane_log_arg hz₀0
    let divz : ℂ → ℂ := fun w => w / z₀
    let ψ : ℂ → PlaneCoord := fun w => y₀ + discLogInvCLM (Complex.log (divz w))
    have hψ_at : ψ z₀ = y₀ := by simp [ψ, divz, div_self hz₀0]
    have hlog_slit : divz z₀ ∈ Complex.slitPlane := by
      change z₀ / z₀ ∈ Complex.slitPlane; rw [div_self hz₀0]; exact Complex.one_mem_slitPlane
    have hlog_smooth : ContDiffAt ℝ ∞ (Complex.log ∘ divz) z₀ := by
      have hdiv : ContDiffAt ℂ ∞ divz z₀ := contDiffAt_id.div_const z₀
      have hlog_diff : DifferentiableOn ℂ Complex.log Complex.slitPlane := fun w hw =>
        (Complex.hasDerivAt_log hw).differentiableAt.differentiableWithinAt
      have hlog : ContDiffAt ℂ ∞ Complex.log (divz z₀) :=
        (hlog_diff.contDiffOn Complex.isOpen_slitPlane).contDiffAt
          (Complex.isOpen_slitPlane.mem_nhds hlog_slit)
      exact (hlog.comp z₀ hdiv).restrict_scalars ℝ
    have hψ_smooth : ContDiffAt ℝ ∞ ψ z₀ :=
      contDiffAt_const.add (discLogInvCLM.contDiff.contDiffAt.comp z₀ hlog_smooth)
    have hopen_wide : IsOpen (wide (p.1 j)) := by
      have : wide (p.1 j) = {y : PlaneCoord | -(1 : ℝ) / 4 < y 1} := by ext y; simp [wide, ha]
      rw [this]
      exact isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
    have hopen_pos : IsOpen {y : PlaneCoord | (0 : ℝ) < y 1} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
    have hφ_eq_near : φ =ᶠ[𝓝 z₀] (fun w => g.c.cyl p j b (ψ w)) := by
      have h1 : ∀ᶠ w in 𝓝 z₀, 0 < (ψ w) 1 :=
        hψ_smooth.continuousAt.eventually (hopen_pos.mem_nhds (by rwa [hψ_at]))
      have h2 : ∀ᶠ w in 𝓝 z₀, w ≠ 0 := isOpen_ne.mem_nhds hz₀0
      filter_upwards [h1, h2] with w hw1 hw0
      have hdw : disc (ψ w) = w := by
        rw [disc_eq_exp, map_add, discLogCLM_comp_inv, Complex.exp_add, ← disc_eq_exp,
          hdisc_y₀, Complex.exp_log (div_ne_zero hw0 hz₀0), mul_div_cancel₀ _ hz₀0]
      conv_lhs => rw [← hdw]
      exact (hcyl_eq_φ hw1).symm
    have hcomp_smooth : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w => g.c.cyl p j b (ψ w)) z₀ :=
      (hcyl_smooth.contMDiffAt (hopen_wide.mem_nhds (by rw [hψ_at]; exact hwide_of_pos hy₀1))).comp
        z₀ hψ_smooth.contMDiffAt
    refine ⟨hcomp_smooth.congr_of_eventuallyEq hφ_eq_near, fun v => ?_⟩
    have hmf_eq : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z₀ =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g.c.cyl p j b ∘ ψ) z₀ := hφ_eq_near.mfderiv_eq
    have hmd_cyl : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) (ψ z₀) :=
      (hcyl_smooth.contMDiffAt (hopen_wide.mem_nhds (by rw [hψ_at]; exact hwide_of_pos hy₀1))).mdifferentiableAt (by simp)
    have hmd_ψ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ψ z₀ :=
      hψ_smooth.contMDiffAt.mdifferentiableAt (by simp)
    have hchain := mfderiv_comp z₀ hmd_cyl hmd_ψ
    have hlog_deriv : HasDerivAt (Complex.log ∘ divz) (z₀⁻¹) z₀ := by
      have h1 : HasDerivAt divz (1 / z₀) z₀ := (hasDerivAt_id z₀).div_const z₀
      simpa [divz, div_self hz₀0] using (Complex.hasDerivAt_log hlog_slit).comp z₀ h1
    have hψ_fderiv : HasFDerivAt ψ
        (discLogInvCLM.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) z₀⁻¹).restrictScalars ℝ)) z₀ := by
      have h1 := hlog_deriv.hasFDerivAt.restrictScalars ℝ
      exact ((hasFDerivAt_const y₀ z₀).add (discLogInvCLM.hasFDerivAt.comp z₀ h1)).congr_fderiv
        (by ext u; simp)
    have hmd_ψ_eq : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ψ z₀ =
        discLogInvCLM.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) z₀⁻¹).restrictScalars ℝ) := by
      rw [mfderiv_eq_fderiv, hψ_fderiv.fderiv]
    let D : PlaneCoord →L[ℝ] ℂ := mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) y₀
    have hcr : D (planeDir 0) = (2 * Real.pi) • (Complex.I * D (planeDir 1)) :=
      (hcyl_prop y₀ (hwide_of_pos hy₀1)).2.2.2.1
    have hD_inv_I : ∀ u : ℂ, D (discLogInvCLM (Complex.I * u)) = Complex.I * D (discLogInvCLM u) := by
      intro u
      have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
      have hpiC : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi
      have h1 : discLogInvCLM (Complex.I * u) = (-(u.re / (2 * Real.pi))) • planeDir 0 + u.im • planeDir 1 := by
        simp [discLogInvCLM, div_eq_mul_inv]; ring_nf
      have h2 : discLogInvCLM u = (-(u.im / (2 * Real.pi))) • planeDir 0 + (-u.re) • planeDir 1 := by
        simp [discLogInvCLM, div_eq_mul_inv]; ring_nf
      rw [h1, h2, map_add, map_smul, map_smul, map_add, map_smul, map_smul, hcr]
      simp only [Complex.real_smul, mul_add]
      push_cast; field_simp [hpiC]; ring_nf; rw [Complex.I_sq]; ring
    have heval : ∀ u : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z₀ u = D (discLogInvCLM (u * z₀⁻¹)) := by
      intro u; rw [hmf_eq, hchain]; dsimp only [ContinuousLinearMap.comp_apply]; rw [hmd_ψ_eq, hψ_at]; rfl
    exact (heval (Complex.I * v)).trans (by rw [mul_assoc, hD_inv_I, ← heval v]; rfl)
  have hφ_cont : ContinuousOn φ (Metric.ball (0 : ℂ) 1 \ {0}) := fun z hz =>
    (hφ_local z hz).1.continuousAt.continuousWithinAt
  let q₀ : g.D.C p := g.c.pair p j 0
  have hq₀_sing : q₀.val ∉ g.D.reg := (hnode.1 q₀).mpr ⟨j, ha, rfl⟩
  obtain ⟨z₁, z₂, hz₁₂, hlifts⟩ := (g.D.norm p).two_lifts q₀ hq₀_sing
  have hsep_pt : ∀ x : g.D.Riem p, x ≠ z₁ → x ≠ z₂ →
      ∃ V : Set (g.D.Riem p), IsOpen V ∧ x ∈ V ∧
        ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) r \ {0}, φ z ∉ V := by
    intro x hx1 hx2
    have hx_ne : (g.D.norm p).ν x ≠ q₀ := fun h => by
      rcases (hlifts x).mp h with rfl | rfl <;> contradiction
    by_cases hx_j : (g.D.norm p).ν x ∈ g.c.pair p j '' ann (p.1 j) 2
    · rcases hx_j with ⟨w, hw_ann, hw_eq⟩
      have hw_ne : w ≠ 0 := fun h => hx_ne (by rw [← hw_eq, h])
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      let O : Set (g.D.Riem p) := (g.D.norm p).ν ⁻¹' (g.c.pair p j '' ann (p.1 j) 2)
      have hO_open : IsOpen O := (hnode.2.2 j).2.1.preimage (g.D.norm p).continuous
      have hxO : x ∈ O := ⟨w, hw_ann, hw_eq⟩
      let F : g.D.Riem p → ℂ × ℂ := fun y => g.c.xy j ((g.D.norm p).ν y).val
      have hF_cont : ContinuousOn F O := by
        have hxy_cont := (hg.2.2.1.1 j).1.continuousOn
        refine hxy_cont.comp (continuous_subtype_val.comp (g.D.norm p).continuous).continuousOn ?_
        rintro y ⟨u, hu, huy⟩
        exact ⟨p, hp, u, hu, congrArg Subtype.val huy⟩
      have hFx : F x = w := by
        simp only [F, ← hw_eq]
        exact (hnode.2.2 j).2.2.1 w hw_ann
      have hV_open : IsOpen (O ∩ F ⁻¹' {u : ℂ × ℂ | ‖w‖ / 2 < ‖u‖}) :=
        hF_cont.isOpen_inter_preimage hO_open (isOpen_lt continuous_const continuous_norm)
      refine ⟨O ∩ F ⁻¹' {u : ℂ × ℂ | ‖w‖ / 2 < ‖u‖}, hV_open,
        ⟨hxO, by rw [mem_preimage, mem_setOf_eq, hFx]; linarith⟩, min (‖w‖ / 2) (1 / 2),
        lt_min (half_pos hw_pos) (by norm_num),
        (min_le_right _ _).trans_lt (by norm_num), fun z ⟨hzr, hz0⟩ ⟨_, hFz⟩ => ?_⟩
      have hz1 : z ∈ Metric.ball (0 : ℂ) 1 \ {0} :=
        ⟨Metric.ball_subset_ball ((min_le_right _ _).trans (by norm_num)) hzr, hz0⟩
      have hz_lt : ‖z‖ < ‖w‖ / 2 := (by simpa [Metric.mem_ball] using hzr : ‖z‖ < _).trans_le (min_le_left _ _)
      have hwz : (if b then (z, (0 : ℂ)) else ((0 : ℂ), z)) ∈ ann (p.1 j) 2 := by
        have hz2 : ‖z‖ < 2 := by linarith [show ‖z‖ < 1 by simpa [Metric.mem_ball] using hz1.1]
        rw [ha]; cases b <;> simp [ann, ← Complex.norm_eq_abs, hz2]
      have hFφ : F (φ z) = if b then (z, 0) else (0, z) := by
        simp only [F, hνφ z hz1]; exact (hnode.2.2 j).2.2.1 _ hwz
      have hnormF : ‖F (φ z)‖ = ‖z‖ := by rw [hFφ]; cases b <;> simp [Prod.norm_def]
      linarith [show ‖w‖ / 2 < ‖F (φ z)‖ from hFz]
    · by_cases hx_mid : (g.D.norm p).ν x ∈ g.c.middle p (Real.exp (-1 / 4))
      · rcases hx_mid with ⟨l, w, hw, hwl⟩
        have hw2 : w ∈ ann (p.1 l) 2 :=
          ⟨hw.1, hw.2.1.trans (by linarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) / 4 ≤ 0)]),
           hw.2.2.trans (by linarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) / 4 ≤ 0)])⟩
        have hlj : l ≠ j := fun h => by subst h; exact hx_j ⟨w, hw2, hwl⟩
        let V : Set (g.D.Riem p) := (g.D.norm p).ν ⁻¹' (g.c.pair p l '' ann (p.1 l) 2)
        have hV_open : IsOpen V := (hnode.2.2 l).2.1.preimage (g.D.norm p).continuous
        refine ⟨V, hV_open, ⟨w, hw2, hwl⟩, 1 / 2, by norm_num, by norm_num, fun z ⟨hzr, hz0⟩ hφV => ?_⟩
        have hz1 : z ∈ Metric.ball (0 : ℂ) 1 \ {0} :=
          ⟨Metric.ball_subset_ball (by norm_num) hzr, hz0⟩
        have hwz : (if b then (z, (0 : ℂ)) else ((0 : ℂ), z)) ∈ ann (p.1 j) 2 := by
          have hz2 : ‖z‖ < 2 := by linarith [show ‖z‖ < 1 by simpa [Metric.mem_ball] using hz1.1]
          rw [ha]; cases b <;> simp [ann, ← Complex.norm_eq_abs, hz2]
        exact Set.disjoint_left.mp (hnode.2.1 l j hlj) hφV ⟨_, hwz, (hνφ z hz1).symm⟩
      · obtain ⟨i, u, hu1, hui⟩ := hcore.2.1 hx_mid
        let U_d := g.c.fromDisk i '' (g.D.Ω ×ˢ disk 2)
        let V : Set (g.D.Riem p) := (fun y => ((g.D.norm p).ν y).val) ⁻¹' U_d
        have hV_open : IsOpen V := (hg.2.1.1 i).1.preimage (continuous_subtype_val.comp (g.D.norm p).continuous)
        have hxV : x ∈ V :=
          ⟨(p, u), ⟨hp, Metric.ball_subset_ball (by norm_num) hu1⟩, congrArg Subtype.val hui⟩
        refine ⟨V, hV_open, hxV, Real.exp (-1), Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num),
          fun z ⟨hzr, hz0⟩ hφV => ?_⟩
        have hz1 : z ∈ Metric.ball (0 : ℂ) 1 \ {0} :=
          ⟨Metric.ball_subset_ball (Real.exp_le_one_iff.mpr (by norm_num)) hzr, hz0⟩
        rcases hφV with ⟨⟨p', w⟩, ⟨hp'Ω, hw2⟩, hval⟩
        dsimp only at hp'Ω hw2
        have hbase_eq : g.D.base p' = g.D.base p := by
          have h1 : g.D.S.P.F.proj (g.c.pos p' i w).val = g.D.base p' := (g.c.pos p' i w).property
          have h2 : g.D.S.P.F.proj ((g.D.norm p).ν (φ z)).val = g.D.base p := ((g.D.norm p).ν (φ z)).property
          rw [← h1, ← h2]; exact congrArg g.D.S.P.F.proj hval
        have hp_eq : p' = p := by rw [← hbase_inv hp'Ω, ← hbase_inv hp, hbase_eq]
        subst p'
        have hφ_disk : (g.D.norm p).ν (φ z) ∈ g.c.disks p 2 := ⟨i, w, hw2, Subtype.ext hval⟩
        have hz_exp : ‖z‖ < Real.exp (-1) := by simpa [Metric.mem_ball] using hzr
        have hφ_mid : (g.D.norm p).ν (φ z) ∈ g.c.middle p (Real.exp (-1)) :=
          ⟨j, if b then (z, 0) else (0, z),
            by rw [ha]; cases b <;> simp [ann, ← Complex.norm_eq_abs, hz_exp, Real.exp_pos], (hνφ z hz1).symm⟩
        exact Set.disjoint_left.mp hcore.2.2.1 hφ_disk hφ_mid
  have hclosed_img : ∀ W : Set (g.D.Riem p), IsOpen W → z₁ ∈ W → z₂ ∈ W →
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) r \ {0}, φ z ∈ W := by
    intro W hW hz₁W hz₂W
    have hKcpt : IsCompact (Wᶜ : Set (g.D.Riem p)) := hW.isClosed_compl.isCompact
    choose V hV_open hxV r hr_pos hr_lt hdisj_r using fun x (hx : x ∈ Wᶜ) =>
      hsep_pt x (fun h => hx (h ▸ hz₁W)) (fun h => hx (h ▸ hz₂W))
    obtain ⟨t, ht_cov⟩ := hKcpt.elim_finite_subcover (fun x : ↥(Wᶜ) => V x.1 x.2)
      (fun x => hV_open x.1 x.2) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxV x hx⟩)
    let S : Finset ℝ := insert (1 / 2 : ℝ) (t.image fun x => r x.1 x.2)
    let R : ℝ := S.inf' (Finset.insert_nonempty _ _) id
    have hR_pos : 0 < R := (Finset.lt_inf'_iff _).mpr fun s hs => by
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · norm_num
      · rcases Finset.mem_image.mp hs' with ⟨x, _, rfl⟩; exact hr_pos x.1 x.2
    have hR_le_half : R ≤ 1 / 2 := Finset.inf'_le id (Finset.mem_insert_self _ _)
    refine ⟨R, hR_pos, by linarith, fun z ⟨hzR, hz0⟩ => ?_⟩
    by_contra hnotW
    rcases mem_iUnion₂.mp (ht_cov hnotW) with ⟨x, hxt, hxVx⟩
    have hR_le_rx : R ≤ r x.1 x.2 := Finset.inf'_le id
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hxt))
    exact hdisj_r x.1 x.2 z ⟨Metric.ball_subset_ball hR_le_rx hzR, hz0⟩ hxVx
  obtain ⟨U₁, U₂, hU₁, hU₂, hz₁U₁, hz₂U₂, hdisj⟩ := t2_separation hz₁₂
  obtain ⟨r₀, hr₀_pos, hr₀_lt, hr₀_mem⟩ := hclosed_img (U₁ ∪ U₂) (hU₁.union hU₂)
    (Or.inl hz₁U₁) (Or.inr hz₂U₂)
  have hconn : IsConnected (φ '' (Metric.ball (0 : ℂ) r₀ \ {0})) :=
    (isConnected_punctured_ball hr₀_pos).image φ
      (hφ_cont.mono (Set.diff_subset_diff_left (Metric.ball_subset_ball hr₀_lt.le)))
  have hsub_union : φ '' (Metric.ball (0 : ℂ) r₀ \ {0}) ⊆ U₁ ∪ U₂ := by
    rintro _ ⟨z, hz, rfl⟩; exact hr₀_mem z hz
  have hchoice : (∀ z ∈ Metric.ball (0 : ℂ) r₀ \ {0}, φ z ∈ U₁) ∨
      (∀ z ∈ Metric.ball (0 : ℂ) r₀ \ {0}, φ z ∈ U₂) := by
    rcases hconn.isPreconnected.subset_or_subset hU₁ hU₂ hdisj hsub_union with h1 | h2
    · exact Or.inl fun z hz => h1 ⟨z, hz, rfl⟩
    · exact Or.inr fun z hz => h2 ⟨z, hz, rfl⟩
  have hlimit : ∃ p₀ : g.D.Riem p, (g.D.norm p).ν p₀ = q₀ ∧
      Tendsto φ (𝓝[≠] (0 : ℂ)) (𝓝 p₀) := by
    rcases hchoice with h1 | h2
    · refine ⟨z₁, (hlifts z₁).mpr (Or.inl rfl), tendsto_nhds.mpr fun V hV hz₁V => ?_⟩
      obtain ⟨r', hr'_pos, _, hr'_mem⟩ := hclosed_img (V ∪ U₂) (hV.union hU₂)
        (Or.inl hz₁V) (Or.inr hz₂U₂)
      refine eventually_nhdsWithin_iff.mpr ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_min hr₀_pos hr'_pos)] with z hz hz0
      rcases hr'_mem z ⟨Metric.ball_subset_ball (min_le_right _ _) hz, hz0⟩ with hv | hu2
      · exact hv
      · exact absurd hu2 (Set.disjoint_left.mp hdisj
          (h1 z ⟨Metric.ball_subset_ball (min_le_left _ _) hz, hz0⟩))
    · refine ⟨z₂, (hlifts z₂).mpr (Or.inr rfl), tendsto_nhds.mpr fun V hV hz₂V => ?_⟩
      obtain ⟨r', hr'_pos, _, hr'_mem⟩ := hclosed_img (U₁ ∪ V) (hU₁.union hV)
        (Or.inl hz₁U₁) (Or.inr hz₂V)
      refine eventually_nhdsWithin_iff.mpr ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_min hr₀_pos hr'_pos)] with z hz hz0
      rcases hr'_mem z ⟨Metric.ball_subset_ball (min_le_right _ _) hz, hz0⟩ with hu1 | hv
      · exact absurd hu1 (Set.disjoint_right.mp hdisj
          (h2 z ⟨Metric.ball_subset_ball (min_le_left _ _) hz, hz0⟩))
      · exact hv
  obtain ⟨p₀, hνp₀, hφ_tendsto⟩ := hlimit
  let φ₀ : ℂ → g.D.Riem p := Function.update φ 0 p₀
  have hφ₀0 : φ₀ 0 = p₀ := by simp [φ₀]
  have hφ₀_cont0 : ContinuousAt φ₀ 0 := by
    rw [ContinuousAt, hφ₀0]
    refine tendsto_nhds.mpr fun s hs hs0 => ?_
    have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), φ z ∈ s := hφ_tendsto (hs.mem_nhds hs0)
    filter_upwards [eventually_nhdsWithin_iff.mp h1] with z hz
    by_cases h : z = 0
    · subst h; simpa [φ₀] using hs0
    · simpa [φ₀, h] using hz h
  let e := chartAt ℂ p₀
  obtain ⟨r₁', hr₁'_pos, hr₁'_mem⟩ := Metric.eventually_nhds_iff.mp
    (hφ₀_cont0 (e.open_source.mem_nhds (by rw [hφ₀0]; exact mem_chart_source ℂ p₀)))
  let r₁ : ℝ := min r₁' (1 / 2)
  have hr₁_pos : 0 < r₁ := lt_min hr₁'_pos (by norm_num)
  have hr₁_lt : r₁ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hφ₀_src : ∀ z ∈ Metric.ball (0 : ℂ) r₁, φ₀ z ∈ e.source := fun z hz =>
    hr₁'_mem ((Metric.mem_ball.mp hz).trans_le (min_le_left _ _))
  let ψ : ℂ → ℂ := e ∘ φ₀
  have hψ_cont0 : ContinuousAt ψ 0 :=
    (e.continuousAt (by rw [hφ₀0]; exact mem_chart_source ℂ p₀)).comp hφ₀_cont0
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) r₁ \ {0}) := by
    intro z ⟨hzr₁, hz0⟩
    have hz0' : z ≠ 0 := hz0
    have hloc := hφ_local z ⟨Metric.ball_subset_ball hr₁_lt.le hzr₁, hz0⟩
    let ez := chartAt ℂ (φ z)
    have hφz_ez : φ z ∈ ez.source := mem_chart_source ℂ (φ z)
    have hφz_e : φ z ∈ e.source := by
      have h := hφ₀_src z hzr₁; dsimp only [φ₀] at h; rwa [Function.update_of_ne hz0'] at h
    have hψ_eq : ψ =ᶠ[𝓝 z] fun w => (e ∘ ez.symm) (ez (φ w)) := by
      filter_upwards [isOpen_ne.mem_nhds hz0',
        hloc.1.continuousAt (ez.open_source.mem_nhds hφz_ez)] with w hw0 hw_ez
      simp only [ψ, Function.comp_apply, φ₀, Function.update_of_ne hw0, ez.left_inv hw_ez]
    have hchart_fderiv : HasFDerivAt (ez ∘ φ) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z) z := by
      have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z := hloc.1.mdifferentiableAt (by simp)
      simpa [writtenInExtChartAt, extChartAt, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, range_id, hasFDerivWithinAt_univ, Function.comp_def, ez]
        using hmd.hasMFDerivAt.2
    have hcomp1 : DifferentiableAt ℂ (ez ∘ φ) z :=
      differentiableAt_complex_of_real_fderiv hchart_fderiv hloc.2
    have htrans_raw :=
      ((contDiffGroupoid ω 𝓘(ℂ, ℂ)).compatible (chart_mem_atlas ℂ (φ z)) (chart_mem_atlas ℂ p₀)).1
    have htrans : ContDiffOn ℂ ω (e ∘ ez.symm) (ez.symm.trans e).source := by
      simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Function.comp_def, ez, e] using htrans_raw
    have htrans_mem : ez (φ z) ∈ (ez.symm.trans e).source :=
      ⟨ez.map_source hφz_ez, by change ez.symm (ez (φ z)) ∈ e.source; rw [ez.left_inv hφz_ez]; exact hφz_e⟩
    have hcomp2 : DifferentiableAt ℂ (e ∘ ez.symm) (ez (φ z)) :=
      (htrans.differentiableOn (by simp)).differentiableAt ((ez.symm.trans e).open_source.mem_nhds htrans_mem)
    exact ((hcomp2.comp z hcomp1).congr_of_eventuallyEq hψ_eq).differentiableWithinAt
  have hψ_holo : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) r₁) :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (Metric.ball_mem_nhds (0 : ℂ) hr₁_pos)).mp
      ⟨hψ_diff, hψ_cont0⟩
  have hψ_smooth : ContDiffOn ℝ ∞ ψ (Metric.ball (0 : ℂ) r₁) :=
    (hψ_holo.contDiffOn Metric.isOpen_ball).restrict_scalars ℝ
  have hφ₀_smooth_r₁ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ₀ (Metric.ball (0 : ℂ) r₁) :=
    (contMDiffOn_chart_symm.comp hψ_smooth.contMDiffOn fun z hz => e.map_source (hφ₀_src z hz)).congr
      fun z hz => (e.left_inv (hφ₀_src z hz)).symm
  have hφ₀_smooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ₀ (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      exact (hφ₀_smooth_r₁.contMDiffAt (Metric.ball_mem_nhds 0 hr₁_pos)).contMDiffWithinAt
    · have hloc := (hφ_local z ⟨hz, hz0⟩).1
      have heq : φ₀ =ᶠ[𝓝 z] φ := by
        filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
        exact Function.update_of_ne hw _ _
      exact (hloc.congr_of_eventuallyEq heq).contMDiffWithinAt
  have hφ₀_holo : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      let L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ₀ z
      ∀ v : ℂ, L (Complex.I * v) = Complex.I * L v := by
    intro z hz
    intro L v
    dsimp only [L]
    by_cases hz0 : z = 0
    · subst hz0
      have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ₀ 0 :=
        (hφ₀_smooth_r₁.contMDiffAt (Metric.ball_mem_nhds 0 hr₁_pos)).mdifferentiableAt (by simp)
      have hmf : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ₀ 0 = fderiv ℝ ψ 0 := by
        rw [hmd.mfderiv]
        simp [ψ, e, hφ₀0, extChartAt, fderivWithin_univ, Function.comp_def]
      have hψ_at : DifferentiableAt ℂ ψ 0 :=
        hψ_holo.differentiableAt (Metric.ball_mem_nhds 0 hr₁_pos)
      have hfd := hψ_at.hasFDerivAt.restrictScalars ℝ |>.fderiv
      show (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ₀ 0 (Complex.I * v)) =
        Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ₀ 0 v)
      rw [hmf, hfd]
      change (fderiv ℂ ψ 0) (Complex.I • v) = Complex.I • (fderiv ℂ ψ 0) v
      exact (fderiv ℂ ψ 0).map_smul Complex.I v
    · have heq : φ₀ =ᶠ[𝓝 z] φ := by
        filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
        exact Function.update_of_ne hw _ _
      show (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ₀ z (Complex.I * v)) =
        Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ₀ z v)
      rw [heq.mfderiv_eq]
      exact (hφ_local z ⟨hz, hz0⟩).2 v
  refine ⟨φ₀, hφ₀_smooth, hφ₀_holo, ?_, ?_, ?_⟩
  · dsimp only [φ₀]; rw [Function.update_self]; exact hνp₀
  · intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      dsimp only [φ₀]; rw [Function.update_self, hνp₀]; cases b <;> rfl
    · dsimp only [φ₀]; rw [Function.update_of_ne hz0]
      exact hνφ z ⟨hz, hz0⟩
  · intro y hy
    have hdy0 : disc y ≠ 0 := by rw [← norm_pos_iff, norm_disc]; exact Real.exp_pos _
    rw [hcyl_eq_φ hy]; dsimp only [φ₀]; rw [Function.update_of_ne hdy0]

/-! ### Core disk charts -/

/-- Core disk chart `.inl i` on `g.D.Riem p` with target `disk 2` and `symm = g.c.patch p i`. -/
def coreDiskChart {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (i : Fin g.c.m) : PartialEquiv (g.D.Riem p) PlaneCoord where
  toFun x := (g.c.coord i ((g.D.norm p).ν x).val).2
  invFun z := g.c.patch p i z
  source := g.c.patch p i '' disk 2
  target := disk 2
  map_source' := by
    rintro _ ⟨z, hz, rfl⟩
    have hleft := (hg.2.1.1 i).2.1 (show (p, z) ∈ g.D.Ω ×ˢ disk 2 from ⟨hp, hz⟩)
    change (g.c.coord i (g.c.fromDisk i (p, z))).2 ∈ disk 2
    rw [hleft]; exact hz
  map_target' := fun z hz => ⟨z, hz, rfl⟩
  left_inv' := by
    rintro _ ⟨z, hz, rfl⟩
    have hleft := (hg.2.1.1 i).2.1 (show (p, z) ∈ g.D.Ω ×ˢ disk 2 from ⟨hp, hz⟩)
    change g.c.patch p i (g.c.coord i (g.c.fromDisk i (p, z))).2 = g.c.patch p i z
    rw [hleft]
  right_inv' := by
    intro z hz
    have hleft := (hg.2.1.1 i).2.1 (show (p, z) ∈ g.D.Ω ×ˢ disk 2 from ⟨hp, hz⟩)
    change (g.c.coord i (g.c.fromDisk i (p, z))).2 = z
    rw [hleft]

lemma coreDiskChart_isOpen_source {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (i : Fin g.c.m) :
    IsOpen (coreDiskChart hg hp i).source := by
  have hbase_inv : LeftInvOn g.D.inv g.D.base g.D.Ω :=
    hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcore := hg.2.1.2 p hp
  have hEq : (coreDiskChart hg hp i).source =
      (fun x : g.D.Riem p => ((g.D.norm p).ν x).val) ⁻¹'
        (g.c.fromDisk i '' (g.D.Ω ×ˢ disk 2)) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(p, z), ⟨hp, hz⟩, rfl⟩
    · rintro ⟨⟨p', z⟩, ⟨hp', hz⟩, hval⟩
      dsimp only at hp' hz
      have hbase_eq : g.D.base p' = g.D.base p := by
        have h1 : g.D.S.P.F.proj (g.c.pos p' i z).val = g.D.base p' := (g.c.pos p' i z).property
        have h2 : g.D.S.P.F.proj ((g.D.norm p).ν x).val = g.D.base p := ((g.D.norm p).ν x).property
        rw [← h1, ← h2]; exact congrArg g.D.S.P.F.proj hval
      have hp_eq : p' = p := by rw [← hbase_inv hp', ← hbase_inv hp, hbase_eq]
      subst p'
      have hreg : (g.c.pos p i z).val ∈ g.D.reg := ((hcore.2.2.2.1 i).2 z hz).1
      exact ⟨z, hz, (g.D.norm p).unique_lift _ _ hreg (Subtype.ext hval)⟩
  rw [hEq]
  exact (hg.2.1.1 i).1.preimage (continuous_subtype_val.comp (g.D.norm p).continuous)

lemma coreDiskChart_contMDiffOn_toFun {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (i : Fin g.c.m) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞
      (coreDiskChart hg hp i) (coreDiskChart hg hp i).source := by
  letI := g.D.S.P.geom.total
  have h1 := (hg.2.1.1 i).2.2.2
  have h2 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, DM.TotalModel I.g (I.n + g.D.S.stab.ℓ)) ∞
      (fun x : g.D.Riem p => ((g.D.norm p).ν x).val) (coreDiskChart hg hp i).source :=
    (g.D.norm p).smooth.contMDiffOn
  have hcomp : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, g.D.P × PlaneCoord) ∞
      (fun x : g.D.Riem p => g.c.coord i ((g.D.norm p).ν x).val)
      (coreDiskChart hg hp i).source := by
    refine h1.comp h2 ?_
    rintro x ⟨z, hz, rfl⟩
    exact ⟨(p, z), ⟨hp, hz⟩, rfl⟩
  exact contDiff_snd.contMDiff.comp_contMDiffOn hcomp

lemma coreDiskChart_contMDiffOn_symm {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (i : Fin g.c.m) :
    ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞
      (coreDiskChart hg hp i).symm (coreDiskChart hg hp i).target :=
  ((hg.2.1.2 p hp).2.2.2.1 i).1

/-! ### Node disk charts -/

/-- The chosen holomorphic disc map `PlaneCoord → g.D.Riem p` at a node end `e : NodeEnd g p`. -/
def nodeDiscMap {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (e : NodeEnd g p) : PlaneCoord → g.D.Riem p :=
  fun z => (cyl_disc_extend_at hg hp e.1.1 e.2 e.1.2).choose (planeToC z)

lemma nodeDiscMap_contMDiffOn {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (e : NodeEnd g p) :
    ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (nodeDiscMap hg hp e) (disk 1) := by
  have hspec := (cyl_disc_extend_at hg hp e.1.1 e.2 e.1.2).choose_spec
  exact hspec.1.comp planeToC.contDiff.contMDiff.contMDiffOn fun z hz => planeToC_mem_ball_iff.mpr hz

lemma nodeDiscMap_nu {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (e : NodeEnd g p) {z : PlaneCoord} (hz : z ∈ disk 1) :
    (g.D.norm p).ν (nodeDiscMap hg hp e z) =
      g.c.pair p e.1.1 (if e.1.2 then (planeToC z, 0) else (0, planeToC z)) :=
  (cyl_disc_extend_at hg hp e.1.1 e.2 e.1.2).choose_spec.2.2.2.1 (planeToC z)
    (planeToC_mem_ball_iff.mpr hz)

lemma nodeDiscMap_zero_nu {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (e : NodeEnd g p) :
    (g.D.norm p).ν (nodeDiscMap hg hp e 0) = g.c.pair p e.1.1 0 := by
  simpa [nodeDiscMap] using (cyl_disc_extend_at hg hp e.1.1 e.2 e.1.2).choose_spec.2.2.1

lemma nodeDiscMap_endToDisc {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (e : NodeEnd g p) {y : PlaneCoord} (hy : 0 < y 1) :
    nodeDiscMap hg hp e (endToDisc y) = g.c.cyl p e.1.1 e.1.2 y :=
  ((cyl_disc_extend_at hg hp e.1.1 e.2 e.1.2).choose_spec.2.2.2.2 y hy).symm

lemma nodeDiscMap_holo {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (e : NodeEnd g p) {z : PlaneCoord} (hz : z ∈ disk 1) :
    g.deriv p (nodeDiscMap hg hp e) z (planeDir 1) =
      Complex.I * g.deriv p (nodeDiscMap hg hp e) z (planeDir 0) := by
  have hspec := (cyl_disc_extend_at hg hp e.1.1 e.2 e.1.2).choose_spec
  let φ₀ := (cyl_disc_extend_at hg hp e.1.1 e.2 e.1.2).choose
  have hmd1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ₀ (planeToC z) :=
    (hspec.1.contMDiffAt (Metric.isOpen_ball.mem_nhds (planeToC_mem_ball_iff.mpr hz))).mdifferentiableAt (by simp)
  have hmd2 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (planeToC : PlaneCoord → ℂ) z :=
    planeToC.contDiff.contMDiff.mdifferentiable le_top z
  have hchain := mfderiv_comp z hmd1 hmd2
  have hptc : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (planeToC : PlaneCoord → ℂ) z =
      (planeToC : PlaneCoord →L[ℝ] ℂ) := by
    rw [mfderiv_eq_fderiv]
    exact planeToC.toContinuousLinearMap.fderiv
  let L₁ : PlaneCoord →L[ℝ] ℂ := mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (φ₀ ∘ planeToC) z
  let L₂ : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ₀ (planeToC z)
  have hL : L₁ = L₂.comp (planeToC : PlaneCoord →L[ℝ] ℂ) := by
    change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (φ₀ ∘ planeToC) z =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ₀ (planeToC z)).comp (planeToC : PlaneCoord →L[ℝ] ℂ)
    rw [hchain, hptc]
  change L₁ (planeDir 1) = Complex.I * L₁ (planeDir 0)
  rw [hL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change L₂ (planeToC (planeDir 1)) = Complex.I * L₂ (planeToC (planeDir 0))
  rw [planeToC_planeDir_one, planeToC_planeDir_zero]
  simpa [L₂] using hspec.2.1 (planeToC z) (planeToC_mem_ball_iff.mpr hz) 1

/-- Node disk chart `.inr (.inl e)` on `g.D.Riem p` with target `disk 1` and `symm = nodeDiscMap hg hp e`. -/
def nodeDiscChart {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (e : NodeEnd g p) : PartialEquiv (g.D.Riem p) PlaneCoord where
  toFun x :=
    let w := g.c.xy e.1.1 ((g.D.norm p).ν x).val
    planeToC.symm (if e.1.2 then w.1 else w.2)
  invFun z := nodeDiscMap hg hp e z
  source := nodeDiscMap hg hp e '' disk 1
  target := disk 1
  map_source' := by
    rintro _ ⟨z, hz, rfl⟩
    have hnode := hg.2.2.1.2 p hp
    have hxy := (hnode.2.2 e.1.1).2.2.1
    have hw_ann : (if e.1.2 then (planeToC z, (0 : ℂ)) else ((0 : ℂ), planeToC z)) ∈ ann (p.1 e.1.1) 2 := by
      have hz2 : ‖planeToC z‖ < 2 := by
        rw [norm_planeToC]; linarith [show ‖z‖ < 1 by simpa [disk, Metric.mem_ball] using hz]
      rw [e.2]; cases e.1.2 <;> simp [ann, ← Complex.norm_eq_abs, hz2]
    dsimp only
    rw [nodeDiscMap_nu hg hp e hz, hxy _ hw_ann]
    cases e.1.2 <;> simpa [planeToC.symm_apply_apply] using hz
  map_target' := fun z hz => ⟨z, hz, rfl⟩
  left_inv' := by
    rintro _ ⟨z, hz, rfl⟩
    have hnode := hg.2.2.1.2 p hp
    have hxy := (hnode.2.2 e.1.1).2.2.1
    have hw_ann : (if e.1.2 then (planeToC z, (0 : ℂ)) else ((0 : ℂ), planeToC z)) ∈ ann (p.1 e.1.1) 2 := by
      have hz2 : ‖planeToC z‖ < 2 := by
        rw [norm_planeToC]; linarith [show ‖z‖ < 1 by simpa [disk, Metric.mem_ball] using hz]
      rw [e.2]; cases e.1.2 <;> simp [ann, ← Complex.norm_eq_abs, hz2]
    dsimp only
    rw [nodeDiscMap_nu hg hp e hz, hxy _ hw_ann]
    cases e.1.2 <;> simp [planeToC.symm_apply_apply]
  right_inv' := by
    intro z hz
    have hnode := hg.2.2.1.2 p hp
    have hxy := (hnode.2.2 e.1.1).2.2.1
    have hw_ann : (if e.1.2 then (planeToC z, (0 : ℂ)) else ((0 : ℂ), planeToC z)) ∈ ann (p.1 e.1.1) 2 := by
      have hz2 : ‖planeToC z‖ < 2 := by
        rw [norm_planeToC]; linarith [show ‖z‖ < 1 by simpa [disk, Metric.mem_ball] using hz]
      rw [e.2]; cases e.1.2 <;> simp [ann, ← Complex.norm_eq_abs, hz2]
    dsimp only
    rw [nodeDiscMap_nu hg hp e hz, hxy _ hw_ann]
    cases e.1.2 <;> simp [planeToC.symm_apply_apply]

lemma nodeDiscChart_contMDiffOn_toFun {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (e : NodeEnd g p) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞
      (nodeDiscChart hg hp e) (nodeDiscChart hg hp e).source := by
  letI := g.D.S.P.geom.total
  have hxy_sm := (hg.2.2.1.1 e.1.1).1
  have hν_sm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, DM.TotalModel I.g (I.n + g.D.S.stab.ℓ)) ∞
      (fun x : g.D.Riem p => ((g.D.norm p).ν x).val) (nodeDiscChart hg hp e).source :=
    (g.D.norm p).smooth.contMDiffOn
  have hcomp : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun x : g.D.Riem p => g.c.xy e.1.1 ((g.D.norm p).ν x).val)
      (nodeDiscChart hg hp e).source := by
    refine hxy_sm.comp hν_sm ?_
    rintro _ ⟨z, hz, rfl⟩
    have hw_ann : (if e.1.2 then (planeToC z, (0 : ℂ)) else ((0 : ℂ), planeToC z)) ∈ ann (p.1 e.1.1) 2 := by
      have hz2 : ‖planeToC z‖ < 2 := by
        rw [norm_planeToC]; linarith [show ‖z‖ < 1 by simpa [disk, Metric.mem_ball] using hz]
      rw [e.2]; cases e.1.2 <;> simp [ann, ← Complex.norm_eq_abs, hz2]
    exact ⟨p, hp, _, hw_ann, congrArg Subtype.val (nodeDiscMap_nu hg hp e hz).symm⟩
  cases hb : e.1.2
  · have hproj : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, PlaneCoord) ∞ (fun w : ℂ × ℂ => planeToC.symm w.2) :=
      planeToC.symm.contDiff.contMDiff.comp contDiff_snd.contMDiff
    simpa [nodeDiscChart, hb] using hproj.comp_contMDiffOn hcomp
  · have hproj : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, PlaneCoord) ∞ (fun w : ℂ × ℂ => planeToC.symm w.1) :=
      planeToC.symm.contDiff.contMDiff.comp contDiff_fst.contMDiff
    simpa [nodeDiscChart, hb] using hproj.comp_contMDiffOn hcomp

lemma nodeDiscChart_toFun_contMDiffAt {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (e : NodeEnd g p) {z : PlaneCoord} (hz : z ∈ disk 1) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞
      (nodeDiscChart hg hp e) (nodeDiscMap hg hp e z) := by
  letI := g.D.S.P.geom.total
  have hnode := hg.2.2.1.2 p hp
  have hxy_sm := (hg.2.2.1.1 e.1.1).1
  let O : Set (g.D.Riem p) := (g.D.norm p).ν ⁻¹' (g.c.pair p e.1.1 '' ann (p.1 e.1.1) 2)
  have hO_open : IsOpen O := (hnode.2.2 e.1.1).2.1.preimage (g.D.norm p).continuous
  have hw_ann : (if e.1.2 then (planeToC z, (0 : ℂ)) else ((0 : ℂ), planeToC z)) ∈ ann (p.1 e.1.1) 2 := by
    have hz2 : ‖planeToC z‖ < 2 := by
      rw [norm_planeToC]; linarith [show ‖z‖ < 1 by simpa [disk, Metric.mem_ball] using hz]
    rw [e.2]; cases e.1.2 <;> simp [ann, ← Complex.norm_eq_abs, hz2]
  have hmem : nodeDiscMap hg hp e z ∈ O := ⟨_, hw_ann, (nodeDiscMap_nu hg hp e hz).symm⟩
  have hν_sm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, DM.TotalModel I.g (I.n + g.D.S.stab.ℓ)) ∞
      (fun x : g.D.Riem p => ((g.D.norm p).ν x).val) O :=
    (g.D.norm p).smooth.contMDiffOn
  have hcomp : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun x : g.D.Riem p => g.c.xy e.1.1 ((g.D.norm p).ν x).val) O := by
    refine hxy_sm.comp hν_sm ?_
    rintro x ⟨w, hw, hwx⟩
    exact ⟨p, hp, w, hw, congrArg Subtype.val hwx⟩
  have hon : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (nodeDiscChart hg hp e) O := by
    cases hb : e.1.2
    · have hproj : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, PlaneCoord) ∞ (fun w : ℂ × ℂ => planeToC.symm w.2) :=
        planeToC.symm.contDiff.contMDiff.comp contDiff_snd.contMDiff
      simpa [nodeDiscChart, hb] using hproj.comp_contMDiffOn hcomp
    · have hproj : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, PlaneCoord) ∞ (fun w : ℂ × ℂ => planeToC.symm w.1) :=
        planeToC.symm.contDiff.contMDiff.comp contDiff_fst.contMDiff
      simpa [nodeDiscChart, hb] using hproj.comp_contMDiffOn hcomp
  exact hon.contMDiffAt (hO_open.mem_nhds hmem)

lemma nodeDiscMap_bijective_mfderiv {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (e : NodeEnd g p) {z : PlaneCoord} (hz : z ∈ disk 1) :
    Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (nodeDiscMap hg hp e) z) := by
  refine bijective_mfderiv_of_leftInv
    ((nodeDiscMap_contMDiffOn hg hp e).contMDiffAt (Metric.isOpen_ball.mem_nhds hz))
    (nodeDiscChart_toFun_contMDiffAt hg hp e hz) ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
  exact (nodeDiscChart hg hp e).right_inv hw

lemma nodeDiscChart_isOpen_source {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (e : NodeEnd g p) :
    IsOpen (nodeDiscChart hg hp e).source :=
  isOpen_image_of_contMDiffOn_bijective Metric.isOpen_ball
    (nodeDiscMap_contMDiffOn hg hp e)
    (fun z hz => nodeDiscMap_bijective_mfderiv hg hp e hz)

/-- The two branches `true` and `false` at a node `p.1 j = 0` have distinct centers on `g.D.Riem p`. -/
lemma nodeDiscMap_zero_ne {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (ha : p.1 j = 0) :
    nodeDiscMap hg hp ⟨(j, true), ha⟩ 0 ≠ nodeDiscMap hg hp ⟨(j, false), ha⟩ 0 := by
  intro heq
  let eT : NodeEnd g p := ⟨(j, true), ha⟩
  let eF : NodeEnd g p := ⟨(j, false), ha⟩
  have hopen : IsOpen (nodeDiscChart hg hp eT).source := nodeDiscChart_isOpen_source hg hp eT
  have hmem0 : nodeDiscMap hg hp eF 0 ∈ (nodeDiscChart hg hp eT).source := by
    rw [← heq]; exact ⟨0, Metric.mem_ball_self zero_lt_one, rfl⟩
  have hcont : ContinuousAt (nodeDiscMap hg hp eF) 0 :=
    ((nodeDiscMap_contMDiffOn hg hp eF).contMDiffAt (Metric.ball_mem_nhds 0 zero_lt_one)).continuousAt
  obtain ⟨r, hr_pos, hr_mem⟩ := Metric.eventually_nhds_iff.mp (hcont (hopen.mem_nhds hmem0))
  let t : ℝ := min (r / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hr_pos) (by norm_num)
  have ht_lt_r : t < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have ht_lt_1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let z : PlaneCoord := t • planeDir 0
  have hz_norm : ‖z‖ = t := by
    simp [z, norm_smul, planeDir, Real.norm_of_nonneg ht_pos.le]
  have hz_r : dist z 0 < r := by simpa [dist_zero_right, hz_norm] using ht_lt_r
  have hz_1 : z ∈ disk 1 := by simpa [disk, Metric.mem_ball, dist_zero_right, hz_norm] using ht_lt_1
  obtain ⟨w, hw1, hweq⟩ := hr_mem hz_r
  have hnode := hg.2.2.1.2 p hp
  have hxy := (hnode.2.2 j).2.2.1
  have hw_ann : (planeToC w, (0 : ℂ)) ∈ ann (p.1 j) 2 := by
    have hw2 : ‖planeToC w‖ < 2 := by
      rw [norm_planeToC]; linarith [show ‖w‖ < 1 by simpa [disk, Metric.mem_ball] using hw1]
    rw [ha]; simp [ann, ← Complex.norm_eq_abs, hw2]
  have hz_ann : ((0 : ℂ), planeToC z) ∈ ann (p.1 j) 2 := by
    have hz2 : ‖planeToC z‖ < 2 := by rw [norm_planeToC, hz_norm]; linarith
    rw [ha]; simp [ann, ← Complex.norm_eq_abs, hz2]
  have h1 : g.c.xy j ((g.D.norm p).ν (nodeDiscMap hg hp eT w)).val = (planeToC w, 0) := by
    rw [nodeDiscMap_nu hg hp eT hw1]; exact hxy _ hw_ann
  have h2 : g.c.xy j ((g.D.norm p).ν (nodeDiscMap hg hp eF z)).val = (0, planeToC z) := by
    rw [nodeDiscMap_nu hg hp eF hz_1]; exact hxy _ hz_ann
  have h3 : (planeToC w, (0 : ℂ)) = (0, planeToC z) := by rw [← h1, hweq, h2]
  have h4 : planeToC z = 0 := (Prod.mk.inj h3).2.symm
  have h5 : ‖planeToC z‖ = 0 := by rw [h4, norm_zero]
  rw [norm_planeToC, hz_norm] at h5
  linarith

/-! ### Neck annulus charts -/

/-- Target annulus for an active neck `p.1 j ≠ 0`. -/
def neckTarget {I : Context} (g : G I) (p : g.D.P) (j : {j : Fin g.D.N // p.1 j ≠ 0}) :
    Set PlaneCoord :=
  {z | ‖p.1 j.1‖ < ‖z‖ ∧ ‖z‖ < 1}

lemma isOpen_neckTarget {I : Context} (g : G I) (p : g.D.P) (j : {j : Fin g.D.N // p.1 j ≠ 0}) :
    IsOpen (neckTarget g p j) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- Neck annulus map `PlaneCoord → g.D.Riem p` for `p.1 j ≠ 0`. -/
def neckAnnulusMap {I : Context} (g : G I) (p : g.D.P) (j : {j : Fin g.D.N // p.1 j ≠ 0}) :
    PlaneCoord → g.D.Riem p :=
  fun z => g.c.cyl p j.1 true
    (plane (-Real.log ‖planeToC z‖) (-Complex.arg (planeToC z) / (2 * Real.pi)))

lemma neckAnnulusMap_wide {I : Context} {g : G I} {p : g.D.P}
    {j : {j : Fin g.D.N // p.1 j ≠ 0}} {z : PlaneCoord} (hz : z ∈ neckTarget g p j) :
    plane (-Real.log ‖planeToC z‖) (-Complex.arg (planeToC z) / (2 * Real.pi)) ∈ wide (p.1 j.1) := by
  have ha_pos : 0 < ‖p.1 j.1‖ := norm_pos_iff.mpr j.2
  have hz_pos : 0 < ‖planeToC z‖ := by rw [norm_planeToC]; linarith [hz.1]
  have hz_lt1 : ‖planeToC z‖ < 1 := by rw [norm_planeToC]; exact hz.2
  have hgt : ‖p.1 j.1‖ < ‖planeToC z‖ := by rw [norm_planeToC]; exact hz.1
  have hlog_neg : Real.log ‖planeToC z‖ < 0 := Real.log_neg hz_pos hz_lt1
  have hlog_gt : Real.log ‖p.1 j.1‖ < Real.log ‖planeToC z‖ := Real.log_lt_log ha_pos hgt
  refine ⟨?_, Or.inr ?_⟩
  · rw [plane_apply_one]; linarith
  · rw [plane_apply_one, length]; linarith

lemma neckAnnulusMap_nu {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : {j : Fin g.D.N // p.1 j ≠ 0}) {z : PlaneCoord} (hz : z ∈ neckTarget g p j) :
    (g.D.norm p).ν (neckAnnulusMap g p j z) =
      g.c.pair p j.1 (planeToC z, p.1 j.1 / planeToC z) := by
  have hnode := hg.2.2.1.2 p hp
  have hcyl := (hnode.2.2 j.1).2.2.2 true |>.2
  have hyw := neckAnnulusMap_wide hz
  have hz_ne : planeToC z ≠ 0 := by
    intro h0
    have := hz.1
    rw [← norm_planeToC, h0, norm_zero] at this
    linarith [norm_nonneg (p.1 j.1)]
  have h1 := (hcyl _ hyw).1
  change g.c.endPt p j.1 true _ = _
  rw [h1]
  simp only [box, ↓reduceIte, disc_plane_log_arg hz_ne]

lemma neckAnnulusMap_endToDisc {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : {j : Fin g.D.N // p.1 j ≠ 0}) {y : PlaneCoord} (hy0 : 0 < y 1)
    (hy1 : y 1 < 6 * length (p.1 j.1)) :
    neckAnnulusMap g p j (endToDisc y) = g.c.cyl p j.1 true y := by
  have hnode := hg.2.2.1.2 p hp
  have hcyl := (hnode.2.2 j.1).2.2.2 true |>.2
  have hyw : y ∈ wide (p.1 j.1) := ⟨by linarith, Or.inr (by linarith)⟩
  have hdy_ne : disc y ≠ 0 := by rw [← norm_pos_iff, norm_disc]; exact Real.exp_pos _
  let y' : PlaneCoord := plane (-Real.log ‖disc y‖) (-Complex.arg (disc y) / (2 * Real.pi))
  have hy'1 : y' 1 = y 1 := by
    dsimp only [y']; rw [plane_apply_one, norm_disc, Real.log_exp, neg_neg]
  have hy'w : y' ∈ wide (p.1 j.1) := ⟨by rw [hy'1]; linarith, Or.inr (by rw [hy'1]; linarith)⟩
  have hdisc_y' : disc y' = disc y := disc_plane_log_arg hdy_ne
  have hbox_eq : box (p.1 j.1) true y' = box (p.1 j.1) true y := by simp [box, hdisc_y']
  have hreg := (hcyl y' hy'w).2.1
  have hEq : g.c.cyl p j.1 true y' = g.c.cyl p j.1 true y := by
    refine (g.D.norm p).unique_lift _ _ hreg ?_
    change g.c.endPt p j.1 true y' = g.c.endPt p j.1 true y
    rw [(hcyl y' hy'w).1, (hcyl y hyw).1, hbox_eq]
  simpa [neckAnnulusMap, planeToC_endToDisc, y'] using hEq

lemma neckAnnulusMap_contMDiffOn {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : {j : Fin g.D.N // p.1 j ≠ 0}) :
    ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (neckAnnulusMap g p j) (neckTarget g p j) := by
  intro z₀ hz₀
  have hnode := hg.2.2.1.2 p hp
  have hcyl_smooth := (hnode.2.2 j.1).2.2.2 true |>.1
  let w₀ : ℂ := planeToC z₀
  have ha_pos : 0 < ‖p.1 j.1‖ := norm_pos_iff.mpr j.2
  have hw₀_pos : 0 < ‖w₀‖ := by rw [show ‖w₀‖ = ‖z₀‖ from norm_planeToC z₀]; linarith [hz₀.1]
  have hw₀_ne : w₀ ≠ 0 := norm_pos_iff.mp hw₀_pos
  have hw₀_lt1 : ‖w₀‖ < 1 := by rw [show ‖w₀‖ = ‖z₀‖ from norm_planeToC z₀]; exact hz₀.2
  have hw₀_gt : ‖p.1 j.1‖ < ‖w₀‖ := by rw [show ‖w₀‖ = ‖z₀‖ from norm_planeToC z₀]; exact hz₀.1
  let y₀ : PlaneCoord := plane (-Real.log ‖w₀‖) (-Complex.arg w₀ / (2 * Real.pi))
  have hy₀_pos : 0 < y₀ 1 := by
    dsimp only [y₀]; rw [plane_apply_one]; linarith [Real.log_neg hw₀_pos hw₀_lt1]
  have hy₀_lt : y₀ 1 < 6 * length (p.1 j.1) := by
    dsimp only [y₀]; rw [plane_apply_one, length]; linarith [Real.log_lt_log ha_pos hw₀_gt]
  have hdisc_y₀ : disc y₀ = w₀ := disc_plane_log_arg hw₀_ne
  let divz : PlaneCoord → ℂ := fun z => planeToC z / w₀
  let ψ : PlaneCoord → PlaneCoord := fun z => y₀ + discLogInvCLM (Complex.log (divz z))
  have hψ_at : ψ z₀ = y₀ := by simp [ψ, divz, w₀, div_self hw₀_ne]
  have hlog_slit : divz z₀ ∈ Complex.slitPlane := by
    change w₀ / w₀ ∈ Complex.slitPlane; rw [div_self hw₀_ne]; exact Complex.one_mem_slitPlane
  have hlog_smooth : ContDiffAt ℝ ∞ (Complex.log ∘ divz) z₀ := by
    have hdiv : ContDiffAt ℝ ∞ divz z₀ :=
      (planeToC.contDiff.contDiffAt).div_const w₀
    have hlog_diff : DifferentiableOn ℂ Complex.log Complex.slitPlane := fun w hw =>
      (Complex.hasDerivAt_log hw).differentiableAt.differentiableWithinAt
    have hlog : ContDiffAt ℝ ∞ Complex.log (divz z₀) :=
      ((hlog_diff.contDiffOn Complex.isOpen_slitPlane).contDiffAt
        (Complex.isOpen_slitPlane.mem_nhds hlog_slit)).restrict_scalars ℝ
    exact hlog.comp z₀ hdiv
  have hψ_smooth : ContDiffAt ℝ ∞ ψ z₀ :=
    contDiffAt_const.add (discLogInvCLM.contDiff.contDiffAt.comp z₀ hlog_smooth)
  have hopen_wide : IsOpen (wide (p.1 j.1)) := by
    have : wide (p.1 j.1) = {y : PlaneCoord | -(1 : ℝ) / 4 < y 1 ∧ y 1 < 6 * length (p.1 j.1) + 1 / 4} := by
      ext y; simp [wide, j.2]
    rw [this]
    exact (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const)
  have hopen_band : IsOpen {y : PlaneCoord | (0 : ℝ) < y 1 ∧ y 1 < 6 * length (p.1 j.1)} :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const)
  have heq_near : neckAnnulusMap g p j =ᶠ[𝓝 z₀] (fun z => g.c.cyl p j.1 true (ψ z)) := by
    have h1 : ∀ᶠ z in 𝓝 z₀, 0 < (ψ z) 1 ∧ (ψ z) 1 < 6 * length (p.1 j.1) :=
      hψ_smooth.continuousAt.eventually (hopen_band.mem_nhds (by rw [hψ_at]; exact ⟨hy₀_pos, hy₀_lt⟩))
    have h2 : ∀ᶠ z in 𝓝 z₀, planeToC z ≠ 0 :=
      planeToC.continuous.continuousAt.eventually (isOpen_ne.mem_nhds hw₀_ne)
    filter_upwards [h1, h2] with z ⟨hz1, hz2⟩ hzne
    have hdw : disc (ψ z) = planeToC z := by
      rw [disc_eq_exp, map_add, discLogCLM_comp_inv, Complex.exp_add, ← disc_eq_exp,
        hdisc_y₀, Complex.exp_log (div_ne_zero hzne hw₀_ne), mul_div_cancel₀ _ hw₀_ne]
    have hed : endToDisc (ψ z) = z := by
      apply planeToC.injective; rw [planeToC_endToDisc, hdw]
    conv_lhs => rw [← hed]
    exact neckAnnulusMap_endToDisc hg hp j hz1 hz2
  have hcomp : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (fun z => g.c.cyl p j.1 true (ψ z)) z₀ :=
    (hcyl_smooth.contMDiffAt (hopen_wide.mem_nhds (by rw [hψ_at]; exact neckAnnulusMap_wide hz₀))).comp
      z₀ hψ_smooth.contMDiffAt
  exact (hcomp.congr_of_eventuallyEq heq_near).contMDiffWithinAt

/-- Neck annulus chart `.inr (.inr j)` on `g.D.Riem p` for `p.1 j ≠ 0`. -/
def neckAnnulusChart {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : {j : Fin g.D.N // p.1 j ≠ 0}) : PartialEquiv (g.D.Riem p) PlaneCoord where
  toFun x := planeToC.symm (g.c.xy j.1 ((g.D.norm p).ν x).val).1
  invFun z := neckAnnulusMap g p j z
  source := neckAnnulusMap g p j '' neckTarget g p j
  target := neckTarget g p j
  map_source' := by
    rintro _ ⟨z, hz, rfl⟩
    have hnode := hg.2.2.1.2 p hp
    have hxy := (hnode.2.2 j.1).2.2.1
    have hw_ann : (planeToC z, p.1 j.1 / planeToC z) ∈ ann (p.1 j.1) 2 := by
      have hz_pos : 0 < ‖planeToC z‖ := by rw [norm_planeToC]; linarith [hz.1, norm_nonneg (p.1 j.1)]
      have hz_ne : planeToC z ≠ 0 := norm_pos_iff.mp hz_pos
      have h1 : ‖planeToC z‖ < 1 := by rw [norm_planeToC]; exact hz.2
      have h2 : ‖p.1 j.1 / planeToC z‖ < 1 := by
        rw [norm_div, div_lt_one hz_pos, norm_planeToC]; exact hz.1
      exact ⟨mul_div_cancel₀ _ hz_ne, by linarith, by linarith⟩
    dsimp only
    rw [neckAnnulusMap_nu hg hp j hz, hxy _ hw_ann, planeToC.symm_apply_apply]
    exact hz
  map_target' := fun z hz => ⟨z, hz, rfl⟩
  left_inv' := by
    rintro _ ⟨z, hz, rfl⟩
    have hnode := hg.2.2.1.2 p hp
    have hxy := (hnode.2.2 j.1).2.2.1
    have hw_ann : (planeToC z, p.1 j.1 / planeToC z) ∈ ann (p.1 j.1) 2 := by
      have hz_pos : 0 < ‖planeToC z‖ := by rw [norm_planeToC]; linarith [hz.1, norm_nonneg (p.1 j.1)]
      have hz_ne : planeToC z ≠ 0 := norm_pos_iff.mp hz_pos
      have h1 : ‖planeToC z‖ < 1 := by rw [norm_planeToC]; exact hz.2
      have h2 : ‖p.1 j.1 / planeToC z‖ < 1 := by
        rw [norm_div, div_lt_one hz_pos, norm_planeToC]; exact hz.1
      exact ⟨mul_div_cancel₀ _ hz_ne, by linarith, by linarith⟩
    dsimp only
    rw [neckAnnulusMap_nu hg hp j hz, hxy _ hw_ann, planeToC.symm_apply_apply]
  right_inv' := by
    intro z hz
    have hnode := hg.2.2.1.2 p hp
    have hxy := (hnode.2.2 j.1).2.2.1
    have hw_ann : (planeToC z, p.1 j.1 / planeToC z) ∈ ann (p.1 j.1) 2 := by
      have hz_pos : 0 < ‖planeToC z‖ := by rw [norm_planeToC]; linarith [hz.1, norm_nonneg (p.1 j.1)]
      have hz_ne : planeToC z ≠ 0 := norm_pos_iff.mp hz_pos
      have h1 : ‖planeToC z‖ < 1 := by rw [norm_planeToC]; exact hz.2
      have h2 : ‖p.1 j.1 / planeToC z‖ < 1 := by
        rw [norm_div, div_lt_one hz_pos, norm_planeToC]; exact hz.1
      exact ⟨mul_div_cancel₀ _ hz_ne, by linarith, by linarith⟩
    dsimp only
    rw [neckAnnulusMap_nu hg hp j hz, hxy _ hw_ann, planeToC.symm_apply_apply]

lemma neckAnnulusChart_toFun_contMDiffAt {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (j : {j : Fin g.D.N // p.1 j ≠ 0}) {z : PlaneCoord}
    (hz : z ∈ neckTarget g p j) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞
      (neckAnnulusChart hg hp j) (neckAnnulusMap g p j z) := by
  letI := g.D.S.P.geom.total
  have hnode := hg.2.2.1.2 p hp
  have hxy_sm := (hg.2.2.1.1 j.1).1
  let O : Set (g.D.Riem p) := (g.D.norm p).ν ⁻¹' (g.c.pair p j.1 '' ann (p.1 j.1) 2)
  have hO_open : IsOpen O := (hnode.2.2 j.1).2.1.preimage (g.D.norm p).continuous
  have hw_ann : (planeToC z, p.1 j.1 / planeToC z) ∈ ann (p.1 j.1) 2 := by
    have hz_pos : 0 < ‖planeToC z‖ := by rw [norm_planeToC]; linarith [hz.1, norm_nonneg (p.1 j.1)]
    have hz_ne : planeToC z ≠ 0 := norm_pos_iff.mp hz_pos
    have h1 : ‖planeToC z‖ < 1 := by rw [norm_planeToC]; exact hz.2
    have h2 : ‖p.1 j.1 / planeToC z‖ < 1 := by
      rw [norm_div, div_lt_one hz_pos, norm_planeToC]; exact hz.1
    exact ⟨mul_div_cancel₀ _ hz_ne, by linarith, by linarith⟩
  have hmem : neckAnnulusMap g p j z ∈ O := ⟨_, hw_ann, (neckAnnulusMap_nu hg hp j hz).symm⟩
  have hν_sm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, DM.TotalModel I.g (I.n + g.D.S.stab.ℓ)) ∞
      (fun x : g.D.Riem p => ((g.D.norm p).ν x).val) O :=
    (g.D.norm p).smooth.contMDiffOn
  have hcomp : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun x : g.D.Riem p => g.c.xy j.1 ((g.D.norm p).ν x).val) O := by
    refine hxy_sm.comp hν_sm ?_
    rintro x ⟨w, hw, hwx⟩
    exact ⟨p, hp, w, hw, congrArg Subtype.val hwx⟩
  have hproj : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, PlaneCoord) ∞ (fun w : ℂ × ℂ => planeToC.symm w.1) :=
    planeToC.symm.contDiff.contMDiff.comp contDiff_fst.contMDiff
  exact (hproj.comp_contMDiffOn hcomp).contMDiffAt (hO_open.mem_nhds hmem)

lemma neckAnnulusMap_bijective_mfderiv {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (j : {j : Fin g.D.N // p.1 j ≠ 0}) {z : PlaneCoord}
    (hz : z ∈ neckTarget g p j) :
    Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (neckAnnulusMap g p j) z) := by
  refine bijective_mfderiv_of_leftInv
    ((neckAnnulusMap_contMDiffOn hg hp j).contMDiffAt ((isOpen_neckTarget g p j).mem_nhds hz))
    (neckAnnulusChart_toFun_contMDiffAt hg hp j hz) ?_
  filter_upwards [(isOpen_neckTarget g p j).mem_nhds hz] with w hw
  exact (neckAnnulusChart hg hp j).right_inv hw

lemma neckAnnulusChart_isOpen_source {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (j : {j : Fin g.D.N // p.1 j ≠ 0}) :
    IsOpen (neckAnnulusChart hg hp j).source :=
  isOpen_image_of_contMDiffOn_bijective (isOpen_neckTarget g p j)
    (neckAnnulusMap_contMDiffOn hg hp j)
    (fun z hz => neckAnnulusMap_bijective_mfderiv hg hp j hz)

lemma neckAnnulusChart_contMDiffOn_toFun {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (j : {j : Fin g.D.N // p.1 j ≠ 0}) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞
      (neckAnnulusChart hg hp j) (neckAnnulusChart hg hp j).source := by
  rintro _ ⟨z, hz, rfl⟩
  exact (neckAnnulusChart_toFun_contMDiffAt hg hp j hz).contMDiffWithinAt

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
