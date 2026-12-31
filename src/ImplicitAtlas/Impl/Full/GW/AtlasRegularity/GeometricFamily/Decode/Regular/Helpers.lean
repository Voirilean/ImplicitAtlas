import ImplicitAtlas.Specs.Full.GW.AtlasFamilyDecode

/-!
# Local diffeomorphism and annulus-strip helpers for `AtlasFamilyDecode.Regular`
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasFamily
open Set Metric Topology Filter AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular

set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

section LocalDiffeo

/-- Pulling back `C¹` regularity along a smooth local diffeomorphism `h : ℝ² → S` on a
`NormalizingSurface`. -/
theorem contMDiffAt_of_local_diffeo {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X]
    {S : NormalizingSurface} {f : S.carrier → X} {h : PlaneCoord → S.carrier}
    {U : Set PlaneCoord} {z₀ : PlaneCoord}
    (hU : IsOpen U) (hz₀ : z₀ ∈ U)
    (hh : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ h U)
    (hbij : Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) h z₀))
    (hfh : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, V) 1 (f ∘ h) z₀) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) 1 f (h z₀) := by
  let φ := extChartAt 𝓘(ℝ, ℂ) (h z₀)
  let F : PlaneCoord → ℂ := fun y => φ (h y)
  have hhh : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ h z₀ :=
    hh.contMDiffAt (hU.mem_nhds hz₀)
  have hφ_at : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ (h z₀) :=
    contMDiffAt_extChartAt (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := h z₀)
  have hF_cd : ContDiffAt ℝ ∞ F z₀ :=
    contMDiffAt_iff_contDiffAt.1 (hφ_at.comp z₀ hhh)
  have hF_strict : HasStrictFDerivAt F (fderiv ℝ F z₀) z₀ :=
    hF_cd.hasStrictFDerivAt (by simp)
  have hφ_bij : Function.Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (h z₀)) := by
    have hψ_at : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm (φ (h z₀)) :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (h z₀)).contMDiffAt
        ((isOpen_extChartAt_target (h z₀)).mem_nhds (mem_extChartAt_target (h z₀)))
    have hdφ := hφ_at.mdifferentiableAt (by simp)
    have hdψ := hψ_at.mdifferentiableAt (by simp)
    have h1 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ (h z₀))).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (h z₀)) = ContinuousLinearMap.id ℝ ℂ := by
      rw [← mfderiv_comp (h z₀) hdψ hdφ]
      have hev : (φ.symm ∘ φ) =ᶠ[𝓝 (h z₀)] id := by
        filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, ℂ)) (h z₀)).mem_nhds
          (mem_extChartAt_source (I := 𝓘(ℝ, ℂ)) (h z₀))] with z hz
        exact φ.left_inv hz
      rw [hev.mfderiv_eq, mfderiv_id]
      rfl
    have h2 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (h z₀)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ (h z₀))) = ContinuousLinearMap.id ℝ ℂ := by
      have hlr : φ.symm (φ (h z₀)) = h z₀ := φ.left_inv (mem_extChartAt_source (h z₀))
      have hdφ' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (φ.symm (φ (h z₀))) := by
        simpa [hlr] using hdφ
      have hcomp := mfderiv_comp (φ (h z₀)) hdφ' hdψ
      rw [hlr] at hcomp
      rw [← hcomp]
      have hev : (φ ∘ φ.symm) =ᶠ[𝓝 (φ (h z₀))] id := by
        filter_upwards [(isOpen_extChartAt_target (h z₀)).mem_nhds (mem_extChartAt_target (h z₀))]
          with w hw
        exact φ.right_inv hw
      rw [hev.mfderiv_eq, mfderiv_id]
      rfl
    refine ⟨fun a b hab => ?_, fun b => ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ (h z₀)) b, ?_⟩⟩
    · have := congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ (h z₀))) hab
      simpa using DFunLike.congr_fun h1 a |>.symm.trans (this.trans (DFunLike.congr_fun h1 b))
    · exact DFunLike.congr_fun h2 b
  have hF_bij : Function.Bijective (fderiv ℝ F z₀) := by
    have hcomp := mfderiv_comp z₀ (hφ_at.mdifferentiableAt (by simp))
      (hhh.mdifferentiableAt (by simp))
    have heq : fderiv ℝ F z₀ = mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (φ ∘ h) z₀ :=
      (mfderiv_eq_fderiv (f := F) (x := z₀)).symm
    rw [heq, hcomp]
    exact hφ_bij.comp hbij
  let L : PlaneCoord ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (fderiv ℝ F z₀).toLinearMap hF_bij).toContinuousLinearEquiv
  have hF_L : HasStrictFDerivAt F (L : PlaneCoord →L[ℝ] ℂ) z₀ := hF_strict
  have hF_fd : HasFDerivAt F (L : PlaneCoord →L[ℝ] ℂ) z₀ := hF_L.hasFDerivAt
  let inv : ℂ → PlaneCoord := hF_cd.localInverse hF_fd (by simp)
  have hinv_cd : ContDiffAt ℝ ∞ inv (F z₀) :=
    hF_cd.to_localInverse hF_fd (by simp)
  have hinv_val : inv (F z₀) = z₀ := hF_cd.localInverse_apply_image hF_fd (by simp)
  have hinv_right : ∀ᶠ w in 𝓝 (F z₀), F (inv w) = w :=
    (hF_cd.hasStrictFDerivAt' hF_fd (by simp)).eventually_right_inverse
  have hinv_cont : ContinuousAt inv (F z₀) := hinv_cd.continuousAt
  have hφ_cont : ContinuousAt φ (h z₀) := hφ_at.continuousAt
  have hh_cont : ContinuousAt h z₀ := hhh.continuousAt
  have hmem_src : ∀ᶠ z in 𝓝 (h z₀), h (inv (φ z)) ∈ φ.source := by
    have hh_cont' : ContinuousAt h (inv (φ (h z₀))) := by
      simpa [F, hinv_val] using hh_cont
    have hc : ContinuousAt (fun z => h (inv (φ z))) (h z₀) :=
      (hh_cont'.comp hinv_cont).comp hφ_cont
    exact hc.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := 𝓘(ℝ, ℂ)) (h z₀)).mem_nhds (by simp [F, hinv_val]))
  have hev_eq : ∀ᶠ z in 𝓝 (h z₀), h (inv (φ z)) = z := by
    filter_upwards [hφ_cont.preimage_mem_nhds hinv_right,
      (isOpen_extChartAt_source (I := 𝓘(ℝ, ℂ)) (h z₀)).mem_nhds
        (mem_extChartAt_source (I := 𝓘(ℝ, ℂ)) (h z₀)),
      hmem_src] with z hright hz_src hsrc
    exact φ.injOn hsrc hz_src hright
  have hcomp_md : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) 1 ((f ∘ h) ∘ (inv ∘ φ)) (h z₀) := by
    have hinv_md : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) 1 inv (φ (h z₀)) :=
      (contMDiffAt_iff_contDiffAt.2 hinv_cd).of_le (by simp)
    have hφ_md : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 φ (h z₀) := hφ_at.of_le (by simp)
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) 1 (inv ∘ φ) (h z₀) :=
      hinv_md.comp (h z₀) hφ_md
    have h2 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, V) 1 (f ∘ h) ((inv ∘ φ) (h z₀)) := by
      simpa [F, hinv_val] using hfh
    exact h2.comp (h z₀) h1
  exact hcomp_md.congr_of_eventuallyEq (hev_eq.mono fun z hz => by simp [hz])

end LocalDiffeo

section AnnulusHelper

theorem disc_eq_of_ne_zero {w : ℂ} (hw : w ≠ 0) :
    ∃ y : PlaneCoord, y 1 = -Real.log ‖w‖ ∧ disc y = w := by
  let s : ℝ := -Real.log ‖w‖
  let t : ℝ := -Complex.arg w / (2 * Real.pi)
  refine ⟨plane s t, rfl, ?_⟩
  have h1 : Real.exp (-s) = ‖w‖ := by
    simp only [s, neg_neg]
    exact Real.exp_log (norm_pos_iff.2 hw)
  have h2 : 2 * Real.pi * t = -Complex.arg w := by
    simp only [t]
    field_simp [Real.pi_ne_zero]
    ring
  apply Complex.ext
  · change Real.exp (-s) * Real.cos (2 * Real.pi * t) = w.re
    rw [h1, h2, Real.cos_neg, Complex.norm_eq_abs]
    exact Complex.abs_mul_cos_arg w
  · change -(Real.exp (-s) * Real.sin (2 * Real.pi * t)) = w.im
    rw [h1, h2, Real.sin_neg, mul_neg, neg_neg, Complex.norm_eq_abs]
    exact Complex.abs_mul_sin_arg w

/-- Every nonzero point in `ann a (exp (-1/4))` lies in the open interior strip of a
`bubbleEnd` (when `a = 0`) or `bubbleNeck (length a)` (when `a ≠ 0`, on side `true`). -/
theorem ann_mem_box_strip {a : ℂ} {ζ : ℂ × ℂ} (hζ : ζ ∈ ann a (Real.exp (-1 / 4)))
    (hne : ζ ≠ 0) :
    ∃ (b : Bool) (y : PlaneCoord),
      (a = 0 ∨ b = true) ∧ 0 < y 1 ∧ (a = 0 ∨ y 1 < 6 * length a) ∧
      y ∈ wide a ∧ ζ = box a b y := by
  rcases hζ with ⟨hmul, h1, h2⟩
  by_cases hz1 : ζ.1 ≠ 0
  · obtain ⟨y, hy1, hdisc⟩ := disc_eq_of_ne_zero hz1
    have hlog1 : Real.log ‖ζ.1‖ < -1 / 4 := by
      have := Real.log_lt_log (norm_pos_iff.2 hz1) h1
      rwa [Real.log_exp] at this
    have hy_pos : 0 < y 1 := by linarith
    have hy_up : a = 0 ∨ y 1 < 6 * length a := by
      by_cases ha : a = 0
      · exact Or.inl ha
      · right
        have hlt1 : ‖ζ.2‖ < 1 := h2.trans (Real.exp_lt_one_iff.2 (by norm_num))
        have hna : ‖a‖ < ‖ζ.1‖ := by
          rw [← hmul, norm_mul]
          exact mul_lt_of_lt_one_right (norm_pos_iff.2 hz1) hlt1
        have hloga : Real.log ‖a‖ < Real.log ‖ζ.1‖ :=
          Real.log_lt_log (norm_pos_iff.2 ha) hna
        have hlen : 6 * length a = -Real.log ‖a‖ := by unfold length; ring
        linarith
    have hwide : y ∈ wide a := ⟨by linarith, hy_up.imp_right fun h => by linarith⟩
    refine ⟨true, y, Or.inr rfl, hy_pos, hy_up, hwide, ?_⟩
    apply Prod.ext
    · simp only [box, ↓reduceIte, hdisc]
    · simp only [box, ↓reduceIte, hdisc]
      rw [← hmul, mul_div_cancel_left₀ _ hz1]
  · push_neg at hz1
    have ha : a = 0 := by rw [← hmul, hz1, zero_mul]
    have hz2 : ζ.2 ≠ 0 := fun h => hne (Prod.ext hz1 h)
    obtain ⟨y, hy1, hdisc⟩ := disc_eq_of_ne_zero hz2
    have hlog2 : Real.log ‖ζ.2‖ < -1 / 4 := by
      have := Real.log_lt_log (norm_pos_iff.2 hz2) h2
      rwa [Real.log_exp] at this
    have hy_pos : 0 < y 1 := by linarith
    refine ⟨false, y, Or.inl ha, hy_pos, Or.inl ha, ⟨by linarith, Or.inl ha⟩, ?_⟩
    apply Prod.ext
    · simp only [box, Bool.false_eq_true, ↓reduceIte, ha, zero_div, hz1]
    · simp only [box, Bool.false_eq_true, ↓reduceIte, hdisc]

end AnnulusHelper

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular
