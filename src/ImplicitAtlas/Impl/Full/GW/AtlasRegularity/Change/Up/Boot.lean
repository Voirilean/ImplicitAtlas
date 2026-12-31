import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.FullLinear
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.YIncl
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Lifting.Weak
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models.Local
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevSectionsBanach.Algebra
import ImplicitAtlas.Impl.Full.GW.VerticalModel.Analysis

/-!
# Elliptic bootstrap and upward surjectivity transfer

Given a `(k, p)` model `M` with surjective chart `f` and a higher-order `(k₀, 2)` model `M₀`
with chart `f₀` (`max (k + 2) 6 ≤ k₀`), lifts any `y₀ : M₀.Y` to `y : M.Y`, finds `(v, e)`
with `fderiv f.F f.center (v, e) = y`, bootstraps `M₀.H.source (M.ξ v)` to `W^{k₀, 2}` on
every core of `M₀.H` via interior elliptic regularity and smooth chart-change gluing, and
verifies `fderiv f₀.F f₀.center (v₀, e₀) = y₀`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal Topology
open Filter Set MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.EL

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up

section Bootstrap

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

private theorem isSobolevExponent_two : IsSobolevExponent (2 : ℝ≥0∞) :=
  ⟨by norm_num, by norm_num⟩

private theorem elliptic_boot_core {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : ChartFirstOrder ι) (U' : Set PlaneCoord) (hU'_open : IsOpen U')
    (hD_U' : D.SmoothEllipticOn U') (k₀ : ℕ) (hk₀ : 1 ≤ k₀)
    (u_src η_rhs : PlaneCoord → ι → ℝ)
    (hu_c1 : ∀ j, ContDiffOn ℝ 1 (fun x => u_src x j) U')
    (hcl_eq : ∀ x ∈ U', η_rhs x = D.applySmooth u_src x)
    (hη_loc : IsChartSobolevLocVec U' (k₀ - 1) 2 η_rhs) :
    IsChartSobolevLocVec U' k₀ 2 u_src := by
  have hu_cont : ContinuousOn u_src U' :=
    continuousOn_pi.mpr fun j => (hu_c1 j).continuousOn
  have hae_eq : η_rhs =ᵐ[volume.restrict U'] D.applySmooth u_src :=
    (ae_restrict_mem hU'_open.measurableSet).mono hcl_eq
  have hweak : D.WeakEquation U' u_src η_rhs :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Lifting.weak_of_classical
      hU'_open D hD_U' (r := u_src) (s := u_src) (η := η_rhs) hu_c1 Filter.EventuallyEq.rfl hae_eq
  exact ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.chartInteriorRegularity
    D U' hU'_open hD_U' k₀ hk₀ u_src η_rhs hweak (Or.inr hu_cont) hη_loc

/-- Glue local `W^{k₀, 2}` membership on every core `H.core i'` into global `H.sobolev k₀ 2`
membership for `H.source ξ` via smooth chart change and compact cover locality. -/
theorem source_sobolev_of_loc (H : Cover a) (k₀ : ℕ) (ξ : Directions a)
    (hcont : ∀ i j, ContinuousOn (H.source ξ i j) (H.core i))
    (hloc : ∀ i' : Fin H.count,
      IsChartSobolevLocVec (H.core i') k₀ 2 (fun x j => H.source ξ i' j x)) :
    H.sobolev k₀ 2 (H.source ξ) := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, ℂ) 1 a.domain.curve.N := IsManifold.of_le (n := ∞) (mod_cast le_top)
  haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  have hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (a.u ∘ a.domain.curve.ν) := a.smooth
  have htwo : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  intro i j
  refine ⟨?_, hcont i j⟩
  rw [htwo]
  refine ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models.isChartSobolev_of_compact_local
    (H.isOpen i) (H.compact i).1 fun y₀ hy₀ => ?_
  set z₀ := (H.coord i).symm y₀
  obtain ⟨i', hz₀_src, hy₀'_core⟩ := H.covers z₀
  let c_i := chartAt V (H.center i)
  let c_i' := chartAt V (H.center i')
  let Ω : Set PlaneCoord :=
    (H.coord i).target ∩
    (H.coord i).symm ⁻¹' ((H.coord i').source ∩ (H.coord i') ⁻¹' H.core i' ∩
      (a.u ∘ a.domain.curve.ν) ⁻¹' (c_i.source ∩ c_i'.source))
  have hΩ_open : IsOpen Ω :=
    (H.coord i).continuousOn_symm.isOpen_inter_preimage (H.coord i).open_target
      (((H.coord i').isOpen_inter_preimage (H.isOpen i')).inter
        ((c_i.open_source.inter c_i'.open_source).preimage hu.continuous))
  have hy₀Ω : y₀ ∈ Ω := by
    refine ⟨(H.compact i).2 hy₀, ⟨⟨hz₀_src, hy₀'_core⟩, H.fits i y₀ hy₀, ?_⟩⟩
    have hfit' := H.fits i' (H.coord i' z₀) (subset_closure hy₀'_core)
    rwa [(H.coord i').left_inv hz₀_src] at hfit'
  let Φ : PlaneCoord → PlaneCoord := fun x => H.coord i' ((H.coord i).symm x)
  let Ψ : PlaneCoord → PlaneCoord := fun x' => H.coord i ((H.coord i').symm x')
  have hΦ_maps : MapsTo Φ Ω (H.core i') := fun _ hx => hx.2.1.2
  have hΦ_cd : ∀ r : ℕ, ContDiffOn ℝ r Φ Ω := fun r =>
    (contMDiffOn_iff_contDiffOn.mp <|
      (H.smooth i').comp ((H.inv i).mono fun _ hx => hx.1) fun _ hx => hx.2.1.1).of_le
      (by simpa using (WithTop.coe_le_coe.mpr (le_top : (r : ℕ∞) ≤ ⊤)))
  have hΦ_img : Φ '' Ω = (H.coord i').target ∩ (H.coord i').symm ⁻¹'
      ((H.coord i).source ∩ (H.coord i) ⁻¹' Ω) := by
    ext x'
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(H.coord i').map_source hx.2.1.1, ?_, ?_⟩
      · change (H.coord i').symm (Φ x) ∈ (H.coord i).source
        dsimp only [Φ]; rw [(H.coord i').left_inv hx.2.1.1]
        exact (H.coord i).map_target hx.1
      · change (H.coord i) ((H.coord i').symm (Φ x)) ∈ Ω
        dsimp only [Φ]; rw [(H.coord i').left_inv hx.2.1.1, (H.coord i).right_inv hx.1]
        exact hx
    · rintro ⟨hx't, hx's, hx'Ω⟩
      refine ⟨Ψ x', hx'Ω, ?_⟩
      dsimp only [Φ, Ψ]
      rw [(H.coord i).left_inv hx's, (H.coord i').right_inv hx't]
  have hΦ_open_img : IsOpen (Φ '' Ω) := by
    rw [hΦ_img]
    exact (H.coord i').continuousOn_symm.isOpen_inter_preimage (H.coord i').open_target
      ((H.coord i).isOpen_inter_preimage hΩ_open)
  have hΨ_cd : ∀ r : ℕ, ContDiffOn ℝ r Ψ (Φ '' Ω) := fun r => by
    rw [hΦ_img]
    exact (contMDiffOn_iff_contDiffOn.mp <|
      (H.smooth i).comp ((H.inv i').mono fun _ hx => hx.1) fun _ hx => hx.2.1).of_le
      (by simpa using (WithTop.coe_le_coe.mpr (le_top : (r : ℕ∞) ≤ ⊤)))
  have hΦ_inv : ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.HasSmoothChartInverse Ω Φ := by
    refine ⟨hΦ_open_img, Ψ, hΨ_cd, fun x hx => ?_⟩
    dsimp only [Φ, Ψ]
    rw [(H.coord i').left_inv hx.2.1.1, (H.coord i).right_inv hx.1]
  obtain ⟨r_ball, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ_open y₀ hy₀Ω
  let W_ball : Set PlaneCoord := Metric.ball y₀ (r_ball / 2)
  have hW_open : IsOpen W_ball := Metric.isOpen_ball
  have hy₀W : y₀ ∈ W_ball := Metric.mem_ball_self (by linarith)
  have hW_rc : IsChartRelCompact W_ball Ω := by
    have hcl : closure W_ball ⊆ Metric.closedBall y₀ (r_ball / 2) :=
      Metric.closure_ball_subset_closedBall
    have hcb : Metric.closedBall y₀ (r_ball / 2) ⊆ Metric.ball y₀ r_ball :=
      Metric.closedBall_subset_ball (by linarith)
    exact ⟨(isCompact_closedBall y₀ (r_ball / 2)).of_isClosed_subset isClosed_closure hcl,
      hcl.trans (hcb.trans hr_sub)⟩
  -- Pull back `H.source ξ i'` along `Φ` from `V' ⋐ H.core i'` to `W_ball`.
  obtain ⟨_, _, V', hV'_open, hV'_rc, _, hpull⟩ :=
    ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.chartCalculus.2.1
      (Fin H.dim) Ω (H.core i') hΩ_open (H.isOpen i') Φ hΦ_cd hΦ_maps hΦ_inv
      k₀ 2 isSobolevExponent_two W_ball hW_open hW_rc
  have hsrc_V' : IsChartSobolevVec V' k₀ 2 (fun x' j' => H.source ξ i' j' x') :=
    fun j' => hloc i' j' V' hV'_open hV'_rc
  have hsrc_pull : IsChartSobolevVec W_ball k₀ 2 (fun x j' => H.source ξ i' j' (Φ x)) :=
    (hpull (fun x' j' => H.source ξ i' j' x') hsrc_V').1
  -- Smooth target-chart transition matrix `Mat` on `Ω`.
  let transX : V → V := fun q => c_i (c_i'.symm q)
  let domX : Set V := c_i'.target ∩ c_i'.symm ⁻¹' c_i.source
  have hdomX_open : IsOpen domX :=
    c_i'.continuousOn_symm.isOpen_inter_preimage c_i'.open_target c_i.open_source
  have htransX_cd : ContDiffOn ℝ ∞ transX domX := contMDiffOn_iff_contDiffOn.mp <|
    (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := H.center i)).comp
      ((contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := H.center i')).mono
        Set.inter_subset_left) (fun _ h => h.2)
  let ψX : PlaneCoord → V := fun x => c_i' (a.u (a.domain.curve.ν ((H.coord i).symm x)))
  have hψX_maps : MapsTo ψX Ω domX := fun x hx =>
    ⟨c_i'.map_source hx.2.2.2, by
      change c_i'.symm (c_i' (a.u (a.domain.curve.ν ((H.coord i).symm x)))) ∈ c_i.source
      have hmem : a.u (a.domain.curve.ν ((H.coord i).symm x)) ∈ c_i'.source := hx.2.2.2
      rw [c_i'.left_inv hmem]
      exact hx.2.2.1⟩
  have hψX_cd : ContDiffOn ℝ ∞ ψX Ω := contMDiffOn_iff_contDiffOn.mp <|
    (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := H.center i')).comp
      (hu.comp_contMDiffOn ((H.inv i).mono fun _ hx => hx.1)) (fun _ hx => hx.2.2.2)
  let Mat : PlaneCoord → Matrix (Fin H.dim) (Fin H.dim) ℝ := fun x r s =>
    H.frame (fderiv ℝ transX (ψX x) (H.frame.symm (Pi.single s (1 : ℝ)))) r
  have hMat_cd : ∀ r_ord : ℕ, ContDiffOn ℝ r_ord (fun x r s => Mat x r s) Ω := fun r_ord => by
    have hinf : ContDiffOn ℝ ∞ (fun x r s => Mat x r s) Ω := by
      rw [contDiffOn_pi]; intro r; rw [contDiffOn_pi]; intro s
      have hfd : ContDiffOn ℝ ∞ (fderiv ℝ transX) domX :=
        htransX_cd.fderiv_of_isOpen hdomX_open (by simp)
      have hcomp : ContDiffOn ℝ ∞ (fun x => fderiv ℝ transX (ψX x)
          (H.frame.symm (Pi.single s (1 : ℝ)))) Ω :=
        (hfd.comp hψX_cd hψX_maps).clm_apply contDiffOn_const
      exact ((ContinuousLinearMap.proj (R := ℝ) r).comp H.frame.toContinuousLinearMap).contDiff.comp_contDiffOn hcomp
    exact hinf.of_le (by simpa using (WithTop.coe_le_coe.mpr (le_top : (r_ord : ℕ∞) ≤ ⊤)))
  obtain ⟨_, _, hmul⟩ :=
    ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.chartCalculus.2.2.1
      (Fin H.dim) Ω hΩ_open Mat hMat_cd k₀ 2 isSobolevExponent_two W_ball hW_open hW_rc
  have hmul_sob : IsChartSobolevVec W_ball k₀ 2
      (fun x => (Mat x).mulVec (fun j' => H.source ξ i' j' (Φ x))) :=
    (hmul _ hsrc_pull).1
  -- On `W_ball ⊆ Ω`, `(Mat x).mulVec (H.source ξ i' · (Φ x)) j = H.source ξ i j x`.
  have hmul_eq : EqOn (fun x => (Mat x).mulVec (fun j' => H.source ξ i' j' (Φ x)) j)
      (H.source ξ i j) W_ball := by
    intro x hxW
    have hxΩ : x ∈ Ω := hW_rc.2 (subset_closure hxW)
    set zx := (H.coord i).symm x
    have hΦ_inv_x : (H.coord i').symm (Φ x) = zx := (H.coord i').left_inv hxΩ.2.1.1
    set px := a.u (a.domain.curve.ν zx)
    have hpx_c : px ∈ c_i.source := hxΩ.2.2.1
    have hpx_c' : px ∈ c_i'.source := hxΩ.2.2.2
    have hev_c : c_i =ᶠ[𝓝 px] transX ∘ c_i' :=
      Filter.eventually_of_mem (c_i'.open_source.mem_nhds hpx_c') fun q hq => by
        change c_i q = c_i (c_i'.symm (c_i' q)); rw [c_i'.left_inv hq]
    have hd1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) transX (ψX x) :=
      (contMDiffOn_iff_contDiffOn.mpr htransX_cd).mdifferentiableOn (mod_cast le_top)
        |>.mdifferentiableAt (hdomX_open.mem_nhds (hψX_maps hxΩ))
    have hd2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c_i' px :=
      (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := H.center i')).mdifferentiableOn
        (mod_cast le_top) |>.mdifferentiableAt (c_i'.open_source.mem_nhds hpx_c')
    have hcomp_c : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c_i px =
        (fderiv ℝ transX (ψX x)).comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c_i' px) := by
      have h : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (transX ∘ c_i') px =
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) transX (ψX x)).comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c_i' px) :=
        mfderiv_comp px hd1 hd2
      rw [hev_c.mfderiv_eq, h, mfderiv_eq_fderiv]
    set w : V := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c_i' px (ξ (a.domain.curve.ν zx))
    have hw_exp : w = ∑ s : Fin H.dim, H.frame w s • H.frame.symm (Pi.single s (1 : ℝ)) := by
      have h1 : H.frame w = ∑ s : Fin H.dim, H.frame w s • (Pi.single s (1 : ℝ) : Fin H.dim → ℝ) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      calc w = H.frame.symm (H.frame w) := (H.frame.symm_apply_apply w).symm
        _ = H.frame.symm (∑ s : Fin H.dim, H.frame w s • (Pi.single s (1 : ℝ) : Fin H.dim → ℝ)) := by
            conv_lhs => rw [h1]
        _ = _ := by rw [map_sum]; exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _
    have hsrc_i : H.source ξ i j x = H.frame (fderiv ℝ transX (ψX x) w) j := by
      dsimp only [Cover.source, Cover.components, zx, px, w]
      rw [hcomp_c]; rfl
    rw [hsrc_i]
    conv_rhs => rw [hw_exp]
    rw [map_sum, map_sum, Finset.sum_apply]
    simp only [Matrix.mulVec, dotProduct, Mat]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [_root_.map_smul, _root_.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    congr 1
    dsimp only [Cover.source, Cover.components, w, px, zx]
    rw [hΦ_inv_x]
  have hae : (fun x => (Mat x).mulVec (fun j' => H.source ξ i' j' (Φ x)) j)
      =ᵐ[volume.restrict W_ball] H.source ξ i j :=
    ae_restrict_of_forall_mem hW_open.measurableSet hmul_eq
  exact ⟨W_ball, hW_open, hy₀W,
    (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.chartCalculus.1
      W_ball hW_open k₀ 2 isSobolevExponent_two _ _ hae (hmul_sob j)).1⟩

set_option maxHeartbeats 800000 in
/-- Main theorem for `XT3_GW_REG_CHANGE_UP`: upward transfer of surjectivity from a `(k, p)`
model to a `(k₀, 2)` model whenever `max (k + 2) 6 ≤ k₀`. -/
theorem change_up {Idx : Type} [DecidableEq Idx]
    (data : Idx → ThickeningDatum g n atlas J)
    (hC : AtlasRegularityStages.Construction data β)
    (A : Finset Idx) (a : StableThickened J β (FinFam data A))
    (k : ℕ) (p : ℝ) (k₀ : ℕ) (hk : max (k + 2) 6 ≤ k₀)
    (M : Model a.val k p) (M₀ : Model a.val k₀ 2)
    (f : Chart M) (f₀ : Chart M₀)
    (hf : Function.Surjective (fderiv ℝ f.F f.center)) :
    Function.Surjective (fderiv ℝ f₀.F f₀.center) := by
  have hk₀_ge6 : 6 ≤ k₀ := le_trans (le_max_right _ _) hk
  obtain ⟨k₁, M₁, b₁, _, hb₁_φ⟩ := exists_smooth_lift_chart data hC A a (k₀ + 2)
  have hall_op : ∀ i' : Fin M₀.H.count,
      ∃ (B_pert : PlaneCoord → Matrix (Fin M₀.H.dim) (Fin M₀.H.dim) ℝ)
        (η_pert : (∀ c : a.val.domain.curve.C, TangentSpace 𝓘(ℝ, V) (a.val.u c)) →
          (∀ j : ↑A, (FinFam data A j).E) → PlaneCoord → Fin M₀.H.dim → ℝ),
        (fullOp M₀.H i' B_pert).SmoothEllipticOn (chartDomain M₀.H i') ∧
        (∀ ξ_sec e_sec, ContDiffOn ℝ k₀ (η_pert ξ_sec e_sec) (chartDomain M₀.H i')) ∧
        (∀ {k' : ℕ} {p' : ℝ} (M' : Model a.val k' p') (f' : Chart M') (v' : M'.U) (e' : M'.E)
          {y : PlaneCoord} (hy : y ∈ chartDomain M₀.H i'),
          (fun j => M₀.H.target (M'.η (fderiv ℝ f'.F f'.center (v', e'))) 0 i' j y) =
            (fullOp M₀.H i' B_pert).applySmooth (fun x j => M₀.H.source (M'.ξ v') i' j x) y +
            η_pert (M'.ξ v') (M'.coeff e') y) := fun i' => by
    have h := target_deriv_eq_fullOp M₁ b₁ M₀.H i' (k₀ + 2) (by omega) hb₁_φ
    simpa [Nat.add_sub_cancel] using h
  choose B_pert η_pert hD_ell hη_cd hderiv_eq using hall_op
  intro y₀
  obtain ⟨y, hy_eq⟩ := target_inclusion hk M M₀ y₀
  obtain ⟨⟨v, e⟩, hve⟩ := hf y
  have hη_ve : M.η (fderiv ℝ f.F f.center (v, e)) = M₀.η y₀ := by rw [hve, hy_eq]
  have htwo : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  -- Elliptic bootstrap on every core `M₀.H.core i'`.
  have hloc : ∀ i' : Fin M₀.H.count,
      IsChartSobolevLocVec (M₀.H.core i') k₀ 2 (fun x j => M₀.H.source (M.ξ v) i' j x) := by
    intro i'
    have hU'_open : IsOpen (M₀.H.core i') := M₀.H.isOpen i'
    have hU'_sub : M₀.H.core i' ⊆ chartDomain M₀.H i' := core_subset_chartDomain M₀.H i'
    have hD_U' : (fullOp M₀.H i' (B_pert i')).SmoothEllipticOn (M₀.H.core i') :=
      ⟨fun l r s m => ((hD_ell i').1 l r s m).mono hU'_sub,
        fun r s m => ((hD_ell i').2.1 r s m).mono hU'_sub,
        fun x hx => (hD_ell i').2.2 x (hU'_sub hx)⟩
    have hu_c1 : ∀ j, ContDiffOn ℝ 1 (fun x => M₀.H.source (M.ξ v) i' j x) (M₀.H.core i') :=
      fun j => (source_contDiffOn_cover M M₀.H v i' j).mono hU'_sub
    have hcl_eq : ∀ x ∈ M₀.H.core i',
        (fun j => M₀.H.target (M₀.η y₀) 0 i' j x - η_pert i' (M.ξ v) (M.coeff e) x j) =
        (fullOp M₀.H i' (B_pert i')).applySmooth (fun x j => M₀.H.source (M.ξ v) i' j x) x := by
      intro x hx
      have h1 := hderiv_eq i' M f v e (hU'_sub hx)
      rw [hη_ve] at h1
      ext j
      have hj := congrFun h1 j
      dsimp only [Pi.add_apply] at hj ⊢
      linarith
    have hη_loc : IsChartSobolevLocVec (M₀.H.core i') (k₀ - 1) 2
        (fun x j => M₀.H.target (M₀.η y₀) 0 i' j x - η_pert i' (M.ξ v) (M.coeff e) x j) := by
      intro j W_sub hW_open hW_rc
      have h1_U' : IsChartSobolev (M₀.H.core i') (k₀ - 1) 2 (M₀.H.target (M₀.η y₀) 0 i' j) := by
        have hmem := (((M₀.target (M₀.η y₀)).mp ⟨y₀, rfl⟩).2 0 i' j).1
        rwa [htwo] at hmem
      have h1_W : IsChartSobolev W_sub (k₀ - 1) 2 (M₀.H.target (M₀.η y₀) 0 i' j) := by
        have hvec := ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.isChartSobolevVec_restrict
          (M₀.H.core i') W_sub hW_open (subset_closure.trans hW_rc.2) (k₀ - 1) 2
          (f := fun x (_ : Unit) => M₀.H.target (M₀.η y₀) 0 i' j x) (fun _ => h1_U')
        exact hvec ()
      have h2_cd : ContDiffOn ℝ (k₀ - 1 : ℕ)
          (fun x => η_pert i' (M.ξ v) (M.coeff e) x j) (chartDomain M₀.H i') :=
        ((contDiffOn_pi.mp (hη_cd i' (M.ξ v) (M.coeff e)) j).of_le
          (by exact_mod_cast (Nat.sub_le k₀ 1)))
      have h2_W : IsChartSobolev W_sub (k₀ - 1) 2
          (fun x => η_pert i' (M.ξ v) (M.coeff e) x j) :=
        isChartSobolev_of_contDiffOn hW_open (isOpen_chartDomain M₀.H i') hW_rc.1
          (hW_rc.2.trans hU'_sub) h2_cd
      exact ImplicitAtlas.Full.GW.Vertical.Impl.isChartSobolev_sub
        hW_open isSobolevExponent_two h1_W h2_W
    exact elliptic_boot_core (fullOp M₀.H i' (B_pert i')) (M₀.H.core i') hU'_open hD_U'
      k₀ (by omega) (fun x j => M₀.H.source (M.ξ v) i' j x)
      (fun x j => M₀.H.target (M₀.η y₀) 0 i' j x - η_pert i' (M.ξ v) (M.coeff e) x j)
      hu_c1 hcl_eq hη_loc
  have hcont_src : ∀ i j, ContinuousOn (M₀.H.source (M.ξ v) i j) (M₀.H.core i) := fun i j =>
    ((source_contDiffOn_cover M M₀.H v i j).mono (core_subset_chartDomain M₀.H i)).continuousOn
  have hsob_src : M₀.H.sobolev k₀ 2 (M₀.H.source (M.ξ v)) :=
    source_sobolev_of_loc M₀.H k₀ (M.ξ v) hcont_src hloc
  obtain ⟨v₀, hv₀⟩ : M.ξ v ∈ Set.range M₀.ξ := (M₀.source (M.ξ v)).mpr hsob_src
  let e₀ : M₀.E := M₀.coeff.symm (M.coeff e)
  refine ⟨(v₀, e₀), ?_⟩
  have he₀ : M₀.coeff e₀ = M.coeff e := LinearEquiv.apply_symm_apply _ _
  have hform_lhs : Form a.val (M₀.η (fderiv ℝ f₀.F f₀.center (v₀, e₀))) :=
    ((M₀.target _).mp ⟨_, rfl⟩).1
  have hform_rhs : Form a.val (M₀.η y₀) := ((M₀.target _).mp ⟨y₀, rfl⟩).1
  have hη_eq : M₀.η (fderiv ℝ f₀.F f₀.center (v₀, e₀)) = M₀.η y₀ := by
    refine form_eq_of_target_zero M₀.H hform_lhs hform_rhs fun i' j x hx => ?_
    have h0 := congrFun (hderiv_eq i' M₀ f₀ v₀ e₀ (core_subset_chartDomain M₀.H i' hx)) j
    have h1 := congrFun (hderiv_eq i' M f v e (core_subset_chartDomain M₀.H i' hx)) j
    rw [hv₀, he₀] at h0
    rw [hη_ve] at h1
    exact h0.trans h1.symm
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [M₀.tnorm, map_sub, hη_eq, sub_self]
  simpa only [map_zero, norm_zero] using (M₀.tnorm 0).symm

end Bootstrap

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up
