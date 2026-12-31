import Mathlib
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.PlaneDbar
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.Mollifier
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.MeanValue
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.MollifierUniform
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.DistBasic
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.DistDeriv
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.DistIntegral

/-!
# Weyl's Lemma for `∂̄` on open subsets of `PlaneCoord`
-/

noncomputable section
open MeasureTheory Filter Metric Set ImplicitAtlas.Full.EL
open scoped Topology ContDiff BigOperators Pointwise Convolution

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison

private lemma fderiv_radMoll_sub_eq_neg {ε : ℝ} (x₀ y v : PlaneCoord) :
    fderiv ℝ (fun u => (radMoll ε u : ℂ)) (x₀ - y) v =
      -fderiv ℝ (fun w => (radMoll ε (x₀ - w) : ℂ)) y v := by
  let ρ : PlaneCoord → ℂ := fun z => (radMoll ε z : ℂ)
  have hρ : DifferentiableAt ℝ ρ (x₀ - y) :=
    (Complex.ofRealCLM.contDiff.comp (radMoll_contDiff ε)).differentiable (by simp) _
  have h2 : HasFDerivAt (fun w => ρ (x₀ - w)) (-fderiv ℝ ρ (x₀ - y)) y := by
    have h := hρ.hasFDerivAt.comp y ((hasFDerivAt_const x₀ y).sub (hasFDerivAt_id y))
    simpa only [zero_sub, ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id] using h
  rw [h2.fderiv, ContinuousLinearMap.neg_apply, neg_neg]

private lemma dist_moll_holomorphic_at {Ω : Set PlaneCoord} (T : DistributionOn Ω)
    (hdbar : ∀ φ : PlaneCoord → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      T.toFun (dbarScalar φ) = 0)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {x₀ : PlaneCoord}
    (hball : closedBall x₀ (ε + δ) ⊆ Ω) :
    DifferentiableAt ℂ
      (fun z => T.toFun (fun y => (radMoll ε (planeToC.symm z - y) : ℂ))) (planeToC x₀) := by
  have hfd := hasFDerivAt_dist_moll T hε hδ hball
  refine differentiableAt_of_dbarScalar_eq_zero hfd.differentiableAt ?_
  rw [dbarScalar, hfd.fderiv]
  let ψ : PlaneCoord → ℂ := fun w => (radMoll ε (x₀ - w) : ℂ)
  have hψ : ContDiff ℝ ∞ ψ :=
    (Complex.ofRealCLM.contDiff.comp (radMoll_contDiff ε)).comp (contDiff_const.sub contDiff_id)
  have hψ_supp : tsupport ψ ⊆ closedBall x₀ ε := tsupport_radMoll_sub hε x₀
  have hballε : closedBall x₀ ε ⊆ Ω := (closedBall_subset_closedBall (by linarith)).trans hball
  have hψ_cs : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ ε)
      ((subset_tsupport ψ).trans hψ_supp)
  have hder_props : ∀ v : PlaneCoord,
      ContDiff ℝ ∞ (fun y => fderiv ℝ ψ y v) ∧
      HasCompactSupport (fun y => fderiv ℝ ψ y v) ∧
      tsupport (fun y => fderiv ℝ ψ y v) ⊆ Ω := by
    intro v
    have hcd : ContDiff ℝ ∞ (fun y => fderiv ℝ ψ y v) :=
      (ContinuousLinearMap.apply ℝ ℂ v).contDiff.comp (hψ.fderiv_right (by simp))
    have hts : tsupport (fun y => fderiv ℝ ψ y v) ⊆ closedBall x₀ ε :=
      closure_minimal (fun y hy => hψ_supp ((tsupport_fderiv_subset ℝ)
        (subset_tsupport _ fun h0 => hy (by simp [h0])))) (isCompact_closedBall x₀ ε).isClosed
    exact ⟨hcd, HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ ε)
      ((subset_tsupport _).trans hts), hts.trans hballε⟩
  have h0 := hder_props (planeDir 0)
  have h1 := hder_props (planeDir 1)
  have hneg0 : (fun y => fderiv ℝ (fun u => (radMoll ε u : ℂ)) (x₀ - y) (planeDir 0)) =
      fun y => (-1 : ℂ) * fderiv ℝ ψ y (planeDir 0) := by
    funext y; rw [fderiv_radMoll_sub_eq_neg]; ring
  have hneg1 : (fun y => fderiv ℝ (fun u => (radMoll ε u : ℂ)) (x₀ - y) (planeDir 1)) =
      fun y => (-1 : ℂ) * fderiv ℝ ψ y (planeDir 1) := by
    funext y; rw [fderiv_radMoll_sub_eq_neg]; ring
  simp only [LinearMap.coe_toContinuousLinearMap', distMollLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hneg0, hneg1, T.map_smul (-1) _ h0.1 h0.2.1 h0.2.2, T.map_smul (-1) _ h1.1 h1.2.1 h1.2.2]
  have hI1 : ContDiff ℝ ∞ (fun y => Complex.I * fderiv ℝ ψ y (planeDir 1)) :=
    contDiff_const.mul h1.1
  have hI1s : HasCompactSupport (fun y => Complex.I * fderiv ℝ ψ y (planeDir 1)) := h1.2.1.mul_left
  have hI1Ω : tsupport (fun y => Complex.I * fderiv ℝ ψ y (planeDir 1)) ⊆ Ω :=
    tsupport_mul_subset_right.trans h1.2.2
  have hsum_cd : ContDiff ℝ ∞ (fun y => fderiv ℝ ψ y (planeDir 0) +
      Complex.I * fderiv ℝ ψ y (planeDir 1)) := h0.1.add hI1
  have hsum_cs : HasCompactSupport (fun y => fderiv ℝ ψ y (planeDir 0) +
      Complex.I * fderiv ℝ ψ y (planeDir 1)) := h0.2.1.add hI1s
  have hsum_Ω : tsupport (fun y => fderiv ℝ ψ y (planeDir 0) +
      Complex.I * fderiv ℝ ψ y (planeDir 1)) ⊆ Ω :=
    (tsupport_add (f := fun y => fderiv ℝ ψ y (planeDir 0))
      (g := fun y => Complex.I * fderiv ℝ ψ y (planeDir 1))).trans (union_subset h0.2.2 hI1Ω)
  have hdbar_eq : T.toFun (dbarScalar ψ) =
      (1 / 2 : ℂ) * (T.toFun (fun y => fderiv ℝ ψ y (planeDir 0)) +
        Complex.I * T.toFun (fun y => fderiv ℝ ψ y (planeDir 1))) := by
    unfold dbarScalar
    rw [T.map_smul (1 / 2 : ℂ) _ hsum_cd hsum_cs hsum_Ω,
      T.map_add _ _ h0.1 h0.2.1 h0.2.2 hI1 hI1s hI1Ω,
      T.map_smul Complex.I _ h1.1 h1.2.1 h1.2.2]
  have hzero : T.toFun (dbarScalar ψ) = 0 := hdbar ψ hψ hψ_cs (hψ_supp.trans hballε)
  rw [hdbar_eq] at hzero
  linear_combination -hzero

private lemma dist_moll_eq_of_radii {Ω : Set PlaneCoord} (hΩ : IsOpen Ω) (T : DistributionOn Ω)
    (hdbar : ∀ φ : PlaneCoord → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      T.toFun (dbarScalar φ) = 0)
    {ε₁ ε₂ δ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hδ : 0 < δ) {x₀ : PlaneCoord}
    (hball : closedBall x₀ (ε₁ + ε₂ + δ) ⊆ Ω) :
    T.toFun (fun y => (radMoll ε₁ (x₀ - y) : ℂ)) =
      T.toFun (fun y => (radMoll ε₂ (x₀ - y) : ℂ)) := by
  have heval : ∀ (a b : ℝ), 0 < a → 0 < b → closedBall x₀ (a + b + δ) ⊆ Ω →
      T.toFun (fun y => ∫ z : PlaneCoord, (radMoll b (x₀ - z) : ℂ) * (radMoll a (z - y) : ℂ)) =
        T.toFun (fun y => (radMoll a (x₀ - y) : ℂ)) := by
    intro a b ha hb hba
    let g : PlaneCoord → ℂ := fun z => (radMoll b (x₀ - z) : ℂ)
    have hg_cont : Continuous g :=
      Complex.continuous_ofReal.comp ((radMoll_contDiff b).continuous.comp
        (continuous_const.sub continuous_id))
    have hg_cs : HasCompactSupport g :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ b)
        ((subset_tsupport g).trans (tsupport_radMoll_sub hb x₀))
    have hgΩ : ∀ z ∈ tsupport g, closedBall z a ⊆ Ω := by
      intro z hz w hw
      have hzx : dist z x₀ ≤ b := by simpa [mem_closedBall] using tsupport_radMoll_sub hb x₀ hz
      have hwz : dist w z ≤ a := by simpa [mem_closedBall] using hw
      exact hba (by rw [mem_closedBall]; linarith [dist_triangle w z x₀])
    rw [dist_integral_comm hΩ T ha hg_cont hg_cs hgΩ]
    let U : Set PlaneCoord := ball x₀ (b + δ / 2)
    have hU : IsOpen U := isOpen_ball
    have hballU : closedBall x₀ b ⊆ U := closedBall_subset_ball (by linarith)
    have hhol : DifferentiableOn ℂ
        ((fun x => T.toFun (fun y => (radMoll a (x - y) : ℂ))) ∘ planeToC.symm) (planeToC '' U) := by
      rintro w ⟨x, hx, rfl⟩
      have hballx : closedBall x (a + δ / 2) ⊆ Ω := by
        intro u hu
        have hxx : dist x x₀ < b + δ / 2 := by simpa [U, mem_ball] using hx
        have hux : dist u x ≤ a + δ / 2 := by simpa [mem_closedBall] using hu
        exact hba (by rw [mem_closedBall]; linarith [dist_triangle u x x₀])
      exact (dist_moll_holomorphic_at T hdbar ha (by positivity) hballx).differentiableWithinAt
    exact holomorphic_mean_value hU hb hballU hhol
  have hsymm : (fun y => ∫ z : PlaneCoord, (radMoll ε₂ (x₀ - z) : ℂ) * (radMoll ε₁ (z - y) : ℂ)) =
      fun y => ∫ z : PlaneCoord, (radMoll ε₁ (x₀ - z) : ℂ) * (radMoll ε₂ (z - y) : ℂ) := by
    funext y
    rw [← integral_sub_left_eq_self (fun z => (radMoll ε₂ (x₀ - z) : ℂ) * (radMoll ε₁ (z - y) : ℂ))
      volume (x₀ + y)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    have h1 : x₀ - (x₀ + y - z) = z - y := by abel
    have h2 : (x₀ + y - z) - y = x₀ - z := by abel
    rw [h1, h2, mul_comm]
  have hL := heval ε₁ ε₂ hε₁ hε₂ hball
  have hR := heval ε₂ ε₁ hε₂ hε₁ (by rwa [add_comm ε₂ ε₁])
  rw [← hL, hsymm, hR]

set_option maxHeartbeats 400000 in
/-- **Weyl's Lemma for `∂̄`**: any distribution `T` on an open set `Ω ⊆ PlaneCoord` solving
`∂̄ T = 0` in the sense of distributions is represented by a holomorphic function `H` on `Ω`. -/
theorem weyl_dbar {Ω : Set PlaneCoord} (hΩ : IsOpen Ω) (T : DistributionOn Ω)
    (hdbar : ∀ φ : PlaneCoord → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      T.toFun (dbarScalar φ) = 0) :
    ∃ H : PlaneCoord → ℂ,
      (∀ x ∈ Ω, DifferentiableAt ℂ (fun z => H (planeToC.symm z)) (planeToC x)) ∧
      ContinuousOn H Ω ∧
      (∀ φ : PlaneCoord → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        T.toFun φ = ∫ x : PlaneCoord, H x * φ x) := by
  classical
  have hrad : ∀ x ∈ Ω, ∃ r > 0, closedBall x (3 * r) ⊆ Ω := fun x hx => by
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
    exact ⟨R / 4, by positivity, (closedBall_subset_ball (by linarith)).trans hball⟩
  let rOf : PlaneCoord → ℝ := fun x => if hx : x ∈ Ω then (hrad x hx).choose else 1
  have hrOf_pos : ∀ x ∈ Ω, 0 < rOf x := fun x hx => by
    simp only [rOf, dif_pos hx]; exact (hrad x hx).choose_spec.1
  have hrOf_ball : ∀ x ∈ Ω, closedBall x (3 * rOf x) ⊆ Ω := fun x hx => by
    simp only [rOf, dif_pos hx]; exact (hrad x hx).choose_spec.2
  let H : PlaneCoord → ℂ := fun x =>
    if x ∈ Ω then T.toFun (fun y => (radMoll (rOf x) (x - y) : ℂ)) else 0
  have hH_eq : ∀ {x : PlaneCoord} {ε δ : ℝ}, 0 < ε → 0 < δ → closedBall x (ε + δ) ⊆ Ω →
      H x = T.toFun (fun y => (radMoll ε (x - y) : ℂ)) := by
    intro x ε δ hε hδ hball
    have hx : x ∈ Ω := hball (mem_closedBall_self (by positivity))
    simp only [H, if_pos hx]
    let e3 : ℝ := min (rOf x / 2) (δ / 2)
    have he3 : 0 < e3 := lt_min (by linarith [hrOf_pos x hx]) (by positivity)
    have hb1 : closedBall x (rOf x + e3 + rOf x / 2) ⊆ Ω :=
      (closedBall_subset_closedBall (by linarith [min_le_left (rOf x / 2) (δ / 2)])).trans
        (hrOf_ball x hx)
    have hb2 : closedBall x (ε + e3 + δ / 2) ⊆ Ω :=
      (closedBall_subset_closedBall (by linarith [min_le_right (rOf x / 2) (δ / 2)])).trans hball
    exact (dist_moll_eq_of_radii hΩ T hdbar (hrOf_pos x hx) he3 (by linarith [hrOf_pos x hx]) hb1).trans
      (dist_moll_eq_of_radii hΩ T hdbar hε he3 (by positivity) hb2).symm
  have hH_hol : ∀ x ∈ Ω, DifferentiableAt ℂ (fun z => H (planeToC.symm z)) (planeToC x) := by
    intro x hx
    let ε := rOf x
    have hε : 0 < ε := hrOf_pos x hx
    have hball : closedBall x (ε + 2 * ε) ⊆ Ω := by
      have : ε + 2 * ε = 3 * ε := by ring
      rw [this]; exact hrOf_ball x hx
    have hhol := dist_moll_holomorphic_at T hdbar hε (by positivity : 0 < 2 * ε) hball
    refine hhol.congr_of_eventuallyEq ?_
    have hmem : planeToC '' ball x ε ∈ 𝓝 (planeToC x) :=
      (planeToC.toHomeomorph.isOpenMap _ isOpen_ball).mem_nhds ⟨x, mem_ball_self hε, rfl⟩
    filter_upwards [hmem] with z hz
    rcases hz with ⟨u, hu, rfl⟩
    rw [planeToC.symm_apply_apply]
    have hbu : closedBall u (ε + ε) ⊆ Ω := fun w hw => hball (by
      rw [mem_closedBall] at hw ⊢; rw [mem_ball] at hu; linarith [dist_triangle w u x])
    exact hH_eq hε hε hbu
  have hH_cont : ContinuousOn H Ω := by
    intro x hx
    have hc : ContinuousAt (fun z => H (planeToC.symm z)) (planeToC x) :=
      (hH_hol x hx).continuousAt
    have hcomp : ContinuousAt H x := by
      have h := hc.comp planeToC.continuous.continuousAt
      have heq : (fun z => H (planeToC.symm z)) ∘ planeToC = H := by
        funext u; rw [Function.comp_apply, planeToC.symm_apply_apply]
      rwa [heq] at h
    exact hcomp.continuousWithinAt
  refine ⟨H, hH_hol, hH_cont, fun φ hφ hφs hφΩ => ?_⟩
  obtain ⟨δ, hδ, hthick⟩ := hφs.exists_thickening_subset_open hΩ hφΩ
  let K : Set PlaneCoord := tsupport φ + closedBall 0 (δ / 2)
  have hK_comp : IsCompact K := IsCompact.add hφs (isCompact_closedBall (0 : PlaneCoord) (δ / 2))
  have hK_sub : K ⊆ Ω := by
    rintro y ⟨x, hx, z, hz, rfl⟩
    apply hthick; rw [mem_thickening_iff]
    refine ⟨x, hx, ?_⟩
    simpa [dist_eq_norm, mem_closedBall_zero_iff] using lt_of_le_of_lt hz (by linarith : δ / 2 < δ)
  obtain ⟨C, hC, hTbd⟩ := T.bound K hK_comp hK_sub
  refine eq_of_forall_dist_le fun τ hτ => ?_
  rw [dist_eq_norm]
  let η : ℝ := τ / (C * (T.order + 1 : ℝ) + 1)
  have hη : 0 < η := by positivity
  obtain ⟨ε₀, hε₀, hmoll⟩ := mollify_iteratedFDeriv_uniform hφ hφs T.order hη
  let ε : ℝ := min (ε₀ / 2) (δ / 4)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_lt : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_δ : ε ≤ δ / 4 := min_le_right _ _
  let φε : PlaneCoord → ℂ := fun y => ∫ x : PlaneCoord, φ x * (radMoll ε (x - y) : ℂ)
  have hball_x : ∀ x ∈ tsupport φ, closedBall x (ε + δ / 4) ⊆ Ω := by
    intro x hx w hw
    apply hthick; rw [mem_thickening_iff]
    exact ⟨x, hx, lt_of_le_of_lt (by simpa [mem_closedBall] using hw) (by linarith)⟩
  have hT_φε : T.toFun φε = ∫ x : PlaneCoord, H x * φ x := by
    rw [dist_integral_comm hΩ T hε hφ.continuous hφs
      (fun x hx => (closedBall_subset_closedBall (by linarith)).trans (hball_x x hx))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    by_cases hx : x ∈ tsupport φ
    · rw [← hH_eq hε (by positivity : 0 < δ / 4) (hball_x x hx), mul_comm]
    · simp [image_eq_zero_of_nmem_tsupport hx]
  have hφε_cd : ContDiff ℝ ∞ φε := by
    let ρ : PlaneCoord → ℂ := fun z => (radMoll ε z : ℂ)
    have hρ : ContDiff ℝ ∞ ρ := Complex.ofRealCLM.contDiff.comp (radMoll_contDiff ε)
    have hρs : HasCompactSupport ρ := (radMoll_hasCompactSupport hε).comp_left Complex.ofReal_zero
    have hconv : φε = φ ⋆[ContinuousLinearMap.lsmul ℝ ℂ, volume] ρ := by
      funext y; rw [MeasureTheory.convolution_def]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, ρ]
      rw [← radMoll_symm ε (x - y), neg_sub]
    rw [hconv]
    exact hρs.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℂ) hφ.continuous.locallyIntegrable hρ
  have hφε_supp : tsupport φε ⊆ K := by
    refine closure_minimal (fun y hy => ?_) hK_comp.isClosed
    by_contra hyK; apply hy
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    change φ x * (radMoll ε (x - y) : ℂ) = 0
    by_cases hx : x ∈ tsupport φ
    · have hgt : ε < ‖x - y‖ := by
        by_contra hle; push_neg at hle
        have hmem_ball : y - x ∈ closedBall (0 : PlaneCoord) (δ / 2) := by
          rw [mem_closedBall_zero_iff, norm_sub_rev]; linarith
        exact hyK (Set.mem_add.mpr ⟨x, hx, y - x, hmem_ball, add_sub_cancel x y⟩)
      have h0 : radMoll ε (x - y) = 0 := by
        by_contra hne
        have := radMoll_tsupport hε (subset_tsupport _ hne)
        simp only [mem_closedBall_zero_iff] at this; linarith
      rw [h0]; simp only [Complex.ofReal_zero, mul_zero]
    · rw [image_eq_zero_of_nmem_tsupport hx]; simp only [zero_mul]
  have hφ_K : tsupport φ ⊆ K := by
    intro x hx
    have h0 : (0 : PlaneCoord) ∈ closedBall (0 : PlaneCoord) (δ / 2) :=
      mem_closedBall_self (half_pos hδ).le
    exact Set.mem_add.mpr ⟨x, hx, 0, h0, add_zero x⟩
  have hφε_cs : HasCompactSupport φε :=
    HasCompactSupport.of_support_subset_isCompact hK_comp ((subset_tsupport φε).trans hφε_supp)
  have hsub_supp : tsupport (fun y => φε y - φ y) ⊆ K :=
    (tsupport_sub_subset φε φ).trans (union_subset hφε_supp hφ_K)
  have hsub_cs : HasCompactSupport (fun y => φε y - φ y) :=
    HasCompactSupport.of_support_subset_isCompact hK_comp ((subset_tsupport _).trans hsub_supp)
  rw [← hT_φε, norm_sub_rev,
    ← T.map_sub hφε_cd hφε_cs (hφε_supp.trans hK_sub) hφ hφs hφΩ]
  have hbd := T.norm_le_of_uniform hC (hTbd _ (hφε_cd.sub hφ) hsub_cs hsub_supp) fun j hj y => by
    have hiter : iteratedFDeriv ℝ j (fun u => φε u - φ u) y =
        iteratedFDeriv ℝ j φε y - iteratedFDeriv ℝ j φ y :=
      iteratedFDeriv_sub_apply' (hφε_cd.of_le (WithTop.coe_le_coe.mpr le_top))
        (hφ.of_le (WithTop.coe_le_coe.mpr le_top))
    rw [hiter]
    exact hmoll ε hε hε_lt j hj y
  calc ‖T.toFun (fun y => φε y - φ y)‖
      ≤ C * (T.order + 1 : ℝ) * η := hbd
    _ ≤ (C * (T.order + 1 : ℝ) + 1) * η :=
        mul_le_mul_of_nonneg_right (by linarith) hη.le
    _ = τ := mul_div_cancel₀ τ (by positivity)

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison
end
