import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.NeckBoxHelpers
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.SectionTransfer
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Norm.Basic

/-!
# Axial shift operators, norm-choice matching, uniform axis cutoffs, and pullback Banach norms

Provides the `L`-independent analytic infrastructure for `GluedSplit.lean` and `RightInv.lean`:
1. `floerTailNorm_reflect_shift_le`: weighted `W^{k,2,δ}` tail bound for reflected shifts
   `y ↦ f !₂[y 0, 2 * L - y 1]` supported on `y 1 ≤ B_supp < B`, scaling by
   `Real.exp (2 * δ * (B - L))`.
2. `exists_normChoice_with_tubes`, `exists_normChoice_patch_bound`, and
   `alongNorm_eq_tail_of_supp_pos / neg` (`targetNorm_eq_tail_of_supp_pos / neg`).
3. Uniform axial-cutoff multiplication `exists_axis_mul_src` / `exists_axis_mul_tgt` with
   universal operator norm bound `axisMultConst m M` independent of translation.
4. `SplitBanach`: pullback Banach space along a split injection `s : E →L[ℝ] F` (`g ∘ s = id`).
5. `FixedGluingConstants`: fixed `L`-independent matched norm choices and constants for
   `(m₁, m₂, S_q)`, plus exact axial shift operators `sq_shift_src / sq_shift_tgt` on
   `S_q.g.W` / `S_q.g.Y` with sharp `e^{±δ L}` and `e^{2 δ (B - L)}` estimates and
   uniform tail transfers between `(m₁, Ws xt1)` and `(m₂, Ws xt2)`.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
  (measurableSet_endPeriod')
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Norm
open scoped Manifold ContDiff ENNReal

/-! ### 1. Reflected shift tail estimate -/

section ReflectShiftTail

private theorem reflectAxis_eq_affine (c : ℝ) :
    reflectAxis c = fun y => FloerEndMap.Tube.refl1 y + c • planeDir 1 := by
  ext y i
  fin_cases i
  · change y 0 = FloerEndMap.Tube.refl1 y 0 + c * (planeDir 1) 0
    simp [FloerEndMap.Tube.refl1_zero, planeDir]
  · change c - y 1 = FloerEndMap.Tube.refl1 y 1 + c * (planeDir 1) 1
    simp [FloerEndMap.Tube.refl1_one, planeDir]; ring

private theorem reflectAxis_coord0 (c : ℝ) (y : PlaneCoord) : (reflectAxis c y) 0 = y 0 := rfl

private theorem reflectAxis_coord1 (c : ℝ) (y : PlaneCoord) : (reflectAxis c y) 1 = c - y 1 := rfl

private theorem reflectAxis_measPres (c : ℝ) :
    MeasurePreserving (reflectAxis c) volume volume := by
  rw [reflectAxis_eq_affine]
  exact FloerEndMap.Tube.affine_mp FloerEndMap.Tube.refl1 (c • planeDir 1)

private theorem reflectAxis_emb (c : ℝ) : MeasurableEmbedding (reflectAxis c) := by
  rw [reflectAxis_eq_affine]
  exact FloerEndMap.Tube.affine_emb FloerEndMap.Tube.refl1 (c • planeDir 1)

private theorem reflectAxis_invol (c : ℝ) (y : PlaneCoord) :
    reflectAxis c (reflectAxis c y) = y := by
  ext i; fin_cases i <;> simp [reflectAxis]

private theorem chartWeakDeriv_glue_open_axis {N B_supp B : ℝ} (_hNB : N < B_supp) (hBB : B_supp < B)
    (d : Fin 2) {f g : PlaneCoord → ℝ}
    (h1 : chartWeakDeriv {y : PlaneCoord | N < y 1 ∧ y 1 < B} (planeDir d) f g)
    (hf0 : ∀ y : PlaneCoord, B_supp ≤ y 1 → f y = 0)
    (hg0 : ∀ y : PlaneCoord, B_supp ≤ y 1 → g y = 0) :
    chartWeakDeriv (endStrip N) (planeDir d) f g := by
  let U₁ : Set PlaneCoord := {y : PlaneCoord | N < y 1 ∧ y 1 < B}
  let U₂ : Set PlaneCoord := {y : PlaneCoord | B_supp < y 1}
  have hU₁_open : IsOpen U₁ :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const)
  have hU₂_open : IsOpen U₂ := isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have hloc_of : ∀ {hfun : PlaneCoord → ℝ},
      LocallyIntegrableOn hfun U₁ volume → (∀ y, B_supp ≤ y 1 → hfun y = 0) →
      LocallyIntegrableOn hfun (endStrip N) volume := fun {hfun} hh h0 y hy => by
    by_cases hlt : y 1 < B
    · obtain ⟨s, hs, hint⟩ := hh y ⟨hy, hlt⟩
      have hs_eq : 𝓝[U₁] y = 𝓝[endStrip N] y := by
        rw [nhdsWithin_eq_nhds.2 (hU₁_open.mem_nhds ⟨hy, hlt⟩),
          nhdsWithin_eq_nhds.2 ((isOpen_endStrip' N).mem_nhds hy)]
      rw [hs_eq] at hs
      exact ⟨s, hs, hint⟩
    · have hgt : B_supp < y 1 := by linarith [not_lt.1 hlt]
      refine ⟨U₂, nhdsWithin_le_nhds (hU₂_open.mem_nhds hgt), ?_⟩
      exact integrableOn_zero.congr_fun (fun z hz => (h0 z (show B_supp < z 1 from hz).le).symm)
        hU₂_open.measurableSet
  refine ⟨hloc_of h1.1 hf0, hloc_of h1.2.1 hg0, fun φ hφ => ?_⟩
  let B_mid : ℝ := (B_supp + B) / 2
  have hBm1 : B_supp < B_mid := by dsimp [B_mid]; linarith
  have hBm2 : B_mid < B := by dsimp [B_mid]; linarith
  let χ : ℝ → ℝ := fun s => 1 - stepCutoff B_supp B_mid s
  have hχ_cd : ContDiff ℝ ∞ χ := contDiff_const.sub (stepCutoff_contDiff B_supp B_mid)
  let φ₁ : PlaneCoord → ℝ := fun y => χ (y 1) * φ y
  have hφ₁_cd : ∀ m : ℕ, ContDiff ℝ m φ₁ := fun m =>
    ((hχ_cd.comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff).of_le
      (by exact_mod_cast le_top)).mul (hφ.1 m)
  have hφ₁_sub_φ : tsupport φ₁ ⊆ tsupport φ :=
    closure_mono fun y hy => Function.mem_support.2 (right_ne_zero_of_mul (Function.mem_support.1 hy))
  have hφ₁_supp : tsupport φ₁ ⊆ U₁ := by
    have hclosed : IsClosed {y : PlaneCoord | y 1 ≤ B_mid} :=
      isClosed_le (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const
    have hle : tsupport φ₁ ⊆ {y : PlaneCoord | y 1 ≤ B_mid} :=
      closure_minimal (fun y hy => by
        by_contra hgt
        have hge : B_mid ≤ y 1 := le_of_not_ge hgt
        have hχ0 : χ (y 1) = 0 := by simp [χ, stepCutoff_eq_one hBm1 hge]
        exact Function.mem_support.1 hy (by simp [φ₁, hχ0])) hclosed
    intro y hy
    exact ⟨hφ.2.2 (hφ₁_sub_φ hy), lt_of_le_of_lt (hle hy) hBm2⟩
  have hφ₁_test : IsChartTestFunction U₁ φ₁ :=
    ⟨hφ₁_cd, hφ.2.1.of_isClosed_subset isClosed_closure hφ₁_sub_φ, hφ₁_supp⟩
  have hstep := h1.2.2 φ₁ hφ₁_test
  have hχ_one_below : ∀ y : PlaneCoord, y 1 < B_supp →
      φ₁ y = φ y ∧ fderiv ℝ φ₁ y (planeDir d) = fderiv ℝ φ y (planeDir d) := fun y hy => by
    have hopen : IsOpen {z : PlaneCoord | z 1 < B_supp} :=
      isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const
    have hev : φ₁ =ᶠ[𝓝 y] φ := Filter.mem_of_superset (hopen.mem_nhds hy) fun z hz => by
      have hχ1 : χ (z 1) = 1 := by simp [χ, stepCutoff_eq_zero hBm1 (show z 1 < B_supp from hz).le]
      simp [φ₁, hχ1]
    exact ⟨hev.eq_of_nhds, by rw [hev.fderiv_eq]⟩
  have hU₁_sub : U₁ ⊆ endStrip N := fun _ hy => hy.1
  have hg_eq : ∫ y in endStrip N, g y * φ y = ∫ y in U₁, g y * φ₁ y := by
    have h1eq : ∫ y in endStrip N, g y * φ y = ∫ y in U₁, g y * φ y := by
      rw [← integral_indicator (isOpen_endStrip' N).measurableSet,
        ← integral_indicator hU₁_open.measurableSet]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      by_cases hyU : y ∈ U₁
      · rw [indicator_of_mem hyU, indicator_of_mem (hU₁_sub hyU)]
      · rw [indicator_of_not_mem hyU]
        by_cases hyE : y ∈ endStrip N
        · rw [indicator_of_mem hyE]
          have hge : B ≤ y 1 := not_lt.1 fun hlt => hyU ⟨hyE, hlt⟩
          rw [hg0 y (by linarith), zero_mul]
        · rw [indicator_of_not_mem hyE]
    rw [h1eq]
    refine setIntegral_congr_fun hU₁_open.measurableSet fun y _ => ?_
    by_cases hlt : y 1 < B_supp
    · rw [(hχ_one_below y hlt).1]
    · rw [hg0 y (not_lt.1 hlt), zero_mul, zero_mul]
  have hf_eq : ∫ y in endStrip N, f y * fderiv ℝ φ y (planeDir d) =
      ∫ y in U₁, f y * fderiv ℝ φ₁ y (planeDir d) := by
    have h1eq : ∫ y in endStrip N, f y * fderiv ℝ φ y (planeDir d) =
        ∫ y in U₁, f y * fderiv ℝ φ y (planeDir d) := by
      rw [← integral_indicator (isOpen_endStrip' N).measurableSet,
        ← integral_indicator hU₁_open.measurableSet]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      by_cases hyU : y ∈ U₁
      · rw [indicator_of_mem hyU, indicator_of_mem (hU₁_sub hyU)]
      · rw [indicator_of_not_mem hyU]
        by_cases hyE : y ∈ endStrip N
        · rw [indicator_of_mem hyE]
          have hge : B ≤ y 1 := not_lt.1 fun hlt => hyU ⟨hyE, hlt⟩
          rw [hf0 y (by linarith), zero_mul]
        · rw [indicator_of_not_mem hyE]
    rw [h1eq]
    refine setIntegral_congr_fun hU₁_open.measurableSet fun y _ => ?_
    by_cases hlt : y 1 < B_supp
    · rw [(hχ_one_below y hlt).2]
    · rw [hf0 y (not_lt.1 hlt), zero_mul, zero_mul]
  rw [hg_eq, hf_eq, hstep]

private theorem chartWeakDerivWord_congr_right {U : Set PlaneCoord} (hU : IsOpen U) :
    ∀ (w : List PlaneCoord) {f g g' : PlaneCoord → ℝ},
      g =ᵐ[volume.restrict U] g' → chartWeakDerivWord U w f g → chartWeakDerivWord U w f g'
  | [], _, _, _, hg, h => h.trans hg
  | _ :: _, _, _, _, hg, ⟨f', hw, hd⟩ =>
      ⟨f', hw, FloerThickening.Bridge.weak_congr hU hd EventuallyEq.rfl hg⟩

private theorem chartWeakDerivWord_glue_open_axis {N B_supp B : ℝ} (hNB : N < B_supp) (hBB : B_supp < B)
    (w : List (Fin 2)) {f g : PlaneCoord → ℝ}
    (h1 : chartWeakDerivWord {y : PlaneCoord | N < y 1 ∧ y 1 < B} (w.map planeDir) f g)
    (hf0 : ∀ y : PlaneCoord, B_supp ≤ y 1 → f y = 0)
    (hg0 : ∀ y : PlaneCoord, B_supp ≤ y 1 → g y = 0) :
    chartWeakDerivWord (endStrip N) (w.map planeDir) f g := by
  let U₁ : Set PlaneCoord := {y : PlaneCoord | N < y 1 ∧ y 1 < B}
  let U_ov : Set PlaneCoord := {y : PlaneCoord | B_supp < y 1 ∧ y 1 < B}
  have hU₁_open : IsOpen U₁ :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const)
  have hU_ov_open : IsOpen U_ov :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const)
  have hU_ov_sub : U_ov ⊆ U₁ := fun y hy => ⟨hNB.trans hy.1, hy.2⟩
  have hword_zero : ∀ (u : List (Fin 2)) (hfun : PlaneCoord → ℝ),
      chartWeakDerivWord U₁ (u.map planeDir) f hfun →
      hfun =ᵐ[volume.restrict U_ov] 0 := by
    intro u
    induction u with
    | nil =>
      intro hfun h
      change f =ᵐ[volume.restrict U₁] hfun at h
      have h' : f =ᵐ[volume.restrict U_ov] hfun := ae_restrict_of_ae_restrict_of_subset hU_ov_sub h
      filter_upwards [h', ae_restrict_mem hU_ov_open.measurableSet] with y hy hyo
      rw [← hy, hf0 y hyo.1.le]; rfl
    | cons d u ih =>
      intro hfun ⟨f', hu, hd⟩
      have hf'_zero : f' =ᵐ[volume.restrict U_ov] 0 := ih f' hu
      have hd_ov : chartWeakDeriv U_ov (planeDir d) f' hfun :=
        FloerThickening.Bridge.weak_restrict hU_ov_sub hd
      have hd_zero : chartWeakDeriv U_ov (planeDir d) 0 hfun :=
        FloerThickening.Bridge.weak_congr hU_ov_open hd_ov hf'_zero EventuallyEq.rfl
      exact FloerThickening.Bridge.weak_unique hU_ov_open hd_zero
        ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun _ _ => by simp⟩
  induction w generalizing g with
  | nil =>
    have h1' : ∀ᵐ y : PlaneCoord, y ∈ U₁ → f y = g y := by
      have h1a : ∀ᵐ y ∂volume.restrict U₁, f y = g y := h1
      rwa [ae_restrict_iff' hU₁_open.measurableSet] at h1a
    change ∀ᵐ y ∂volume.restrict (endStrip N), f y = g y
    rw [ae_restrict_iff' (isOpen_endStrip' N).measurableSet]
    filter_upwards [h1'] with y hy hyN
    by_cases hlt : y 1 < B
    · exact hy ⟨hyN, hlt⟩
    · rw [hf0 y (by linarith [not_lt.1 hlt]), hg0 y (by linarith [not_lt.1 hlt])]
  | cons d w ih =>
    obtain ⟨f', hw, hd⟩ := h1
    let f'₀ : PlaneCoord → ℝ := fun y => if y 1 < B_supp then f' y else 0
    have hf'_ae : f' =ᵐ[volume.restrict U₁] f'₀ := by
      have hzero : ∀ᵐ y ∂volume.restrict U_ov, f' y = 0 := hword_zero w f' hw
      have hnull : volume {y : PlaneCoord | y 1 = B_supp} = 0 := by
        let S : Submodule ℝ PlaneCoord := LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap
        have hSne : S ≠ ⊤ := fun htop => by
          have h1 : (planeDir 1 : PlaneCoord) 1 = 0 := by
            have hm : (planeDir 1 : PlaneCoord) ∈ S := by rw [htop]; trivial
            exact hm
          simp [planeDir] at h1
        have heq : {y : PlaneCoord | y 1 = B_supp} = (fun y => y + -(B_supp • planeDir 1)) ⁻¹' (S : Set PlaneCoord) := by
          ext y; change y 1 = B_supp ↔ (y + -(B_supp • planeDir 1)) 1 = 0
          have : (y + -(B_supp • planeDir 1) : PlaneCoord) 1 = y 1 - B_supp := by simp [planeDir, sub_eq_add_neg]
          rw [this, sub_eq_zero]
        rw [heq, measure_preimage_add_right]
        exact Measure.addHaar_submodule volume S hSne
      have hzero' : ∀ᵐ y : PlaneCoord, y ∈ U_ov → f' y = 0 := by
        rwa [ae_restrict_iff' hU_ov_open.measurableSet] at hzero
      have hne_ae : ∀ᵐ y : PlaneCoord, y 1 ≠ B_supp :=
        compl_mem_ae_iff.2 hnull
      change ∀ᵐ y ∂volume.restrict U₁, f' y = f'₀ y
      rw [ae_restrict_iff' hU₁_open.measurableSet]
      filter_upwards [hzero', hne_ae] with y hy0 hne hyU
      dsimp only [f'₀]
      by_cases hlt : y 1 < B_supp
      · rw [if_pos hlt]
      · rw [if_neg hlt]
        have hgt : B_supp < y 1 := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne)
        exact hy0 ⟨hgt, hyU.2⟩
    have hw' : chartWeakDerivWord U₁ (w.map planeDir) f f'₀ :=
      chartWeakDerivWord_congr_right hU₁_open (w.map planeDir) hf'_ae hw
    have hd' : chartWeakDeriv U₁ (planeDir d) f'₀ g :=
      FloerThickening.Bridge.weak_congr hU₁_open hd hf'_ae EventuallyEq.rfl
    have hf'₀_zero : ∀ y : PlaneCoord, B_supp ≤ y 1 → f'₀ y = 0 := fun y hy => by
      dsimp only [f'₀]; rw [if_neg (not_lt.2 hy)]
    refine ⟨f'₀, ih hw' hf'₀_zero, chartWeakDeriv_glue_open_axis hNB hBB d hd' hf'₀_zero hg0⟩

/-- Reflected axial shift bound: for `g y := f (reflectAxis (2 * L) y) = f !₂[y 0, 2 * L - y 1]`
supported on `y 1 ≤ B_supp` (with `N < B_supp < B` and `N + B < 2 * L`),
`floerTailNorm k δ N g ≤ Real.exp (2 * δ * (B - L)) * floerTailNorm k δ N f`. -/
theorem floerTailNorm_reflect_shift_le {n k : ℕ} {δ N B_supp B L : ℝ}
    (hδ : 0 < δ) (hNB : N < B_supp) (hBB : B_supp < B) (hBL : N + B < 2 * L)
    {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail k δ N f)
    (hsupp : ∀ y : PlaneCoord, B_supp ≤ y 1 → f (reflectAxis (2 * L) y) = 0) :
    IsFloerTail k δ N (fun y => f (reflectAxis (2 * L) y)) ∧
    floerTailNorm k δ N (fun y => f (reflectAxis (2 * L) y)) ≤
      Real.exp (2 * δ * (B - L)) * floerTailNorm k δ N f := by
  let U₁ : Set PlaneCoord := {y : PlaneCoord | N < y 1 ∧ y 1 < B}
  have hU₁_open : IsOpen U₁ :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const)
  have hRU₁_sub : reflectAxis (2 * L) '' U₁ ⊆ endStrip N := by
    rintro x ⟨y, hy, rfl⟩
    change N < (reflectAxis (2 * L) y) 1
    rw [reflectAxis_coord1]; linarith [hy.2]
  have hRU₁_open : IsOpen (reflectAxis (2 * L) '' U₁) := by
    have hpre : reflectAxis (2 * L) ⁻¹' U₁ = reflectAxis (2 * L) '' U₁ := by
      ext z; constructor
      · intro hz; exact ⟨reflectAxis (2 * L) z, hz, reflectAxis_invol (2 * L) z⟩
      · rintro ⟨y, hy, rfl⟩; simpa only [mem_preimage, reflectAxis_invol] using hy
    rw [← hpre]; exact hU₁_open.preimage (reflectAxis_continuous (2 * L))
  have hR_emb : MeasurableEmbedding (reflectAxis (2 * L)) := reflectAxis_emb (2 * L)
  refine floerTailNorm_le_of_forall_jet (Real.exp_nonneg _) hf fun G hG _ => ?_
  have hjet_one : ∀ (i : Fin n) (ab : ℕ × ℕ), ab ∈ chartMultiIndices k →
      ∃ τ : ℝ, τ ^ 2 = 1 ∧
        chartWeakDerivMulti (endStrip N) ab (fun y => f (reflectAxis (2 * L) y) i)
          (fun y => if y 1 < B_supp then τ * G i ab (reflectAxis (2 * L) y) else 0) := by
    intro i ab hab
    have hres := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_restrict
      hRU₁_open (isOpen_endStrip' N) hRU₁_sub _ _ _ (hG i ab hab).1
    obtain ⟨τ, hτ_sq, hsign⟩ := FloerEndMap.Tube.word_sign (T := FloerEndMap.Tube.refl1)
      (chartDirectionWord ab) (FloerEndMap.Tube.refl1_dir ab) (G i ab) hres
    have haff := FloerEndMap.Tube.word_affine hRU₁_open FloerEndMap.Tube.refl1
      ((2 * L) • planeDir 1) (chartDirectionWord ab) (fun y => f y i) (fun y => τ * G i ab y) hsign
    have hpre_eq : (fun y => FloerEndMap.Tube.refl1 y + (2 * L) • planeDir 1) ⁻¹' (reflectAxis (2 * L) '' U₁) = U₁ := by
      rw [← reflectAxis_eq_affine]
      ext y; exact ⟨fun ⟨z, hz, hzy⟩ => by
        have := congrArg (reflectAxis (2 * L)) hzy; simp only [reflectAxis_invol] at this; rwa [← this],
        fun hy => ⟨y, hy, rfl⟩⟩
    have hpt : ∀ y, FloerEndMap.Tube.refl1 y + (2 * L) • planeDir 1 = reflectAxis (2 * L) y :=
      fun y => (congrFun (reflectAxis_eq_affine (2 * L)) y).symm
    rw [hpre_eq] at haff
    simp only [hpt] at haff
    let w : List (Fin 2) := List.replicate ab.1 (0 : Fin 2) ++ List.replicate ab.2 (1 : Fin 2)
    have hw_map : w.map planeDir = chartDirectionWord ab := by
      simp [w, chartDirectionWord, List.map_append, List.map_replicate]
    have haff_w : chartWeakDerivWord U₁ (w.map planeDir)
        (fun y => f (reflectAxis (2 * L) y) i) (fun y => τ * G i ab (reflectAxis (2 * L) y)) := by
      rw [hw_map]; exact haff
    let U_ov : Set PlaneCoord := {y : PlaneCoord | B_supp < y 1 ∧ y 1 < B}
    have hU_ov_open : IsOpen U_ov :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const)
    have hU_ov_sub : U_ov ⊆ U₁ := fun y hy => ⟨hNB.trans hy.1, hy.2⟩
    have hzero_ov : (fun y => τ * G i ab (reflectAxis (2 * L) y)) =ᵐ[volume.restrict U_ov] 0 := by
      have haux : ∀ (u : List (Fin 2)) (hfun : PlaneCoord → ℝ),
          chartWeakDerivWord U₁ (u.map planeDir) (fun y => f (reflectAxis (2 * L) y) i) hfun →
          hfun =ᵐ[volume.restrict U_ov] 0 := by
        intro u
        induction u with
        | nil =>
          intro hfun h
          have h' := ae_restrict_of_ae_restrict_of_subset hU_ov_sub h
          filter_upwards [h', ae_restrict_mem hU_ov_open.measurableSet] with y hy hyo
          rw [← hy, congrFun (hsupp y hyo.1.le) i]; rfl
        | cons d u ih =>
          intro hfun ⟨f', hu, hd⟩
          have hf'0 : f' =ᵐ[volume.restrict U_ov] 0 := ih f' hu
          have hd_ov := FloerThickening.Bridge.weak_restrict hU_ov_sub hd
          have hd_z := FloerThickening.Bridge.weak_congr hU_ov_open hd_ov hf'0 EventuallyEq.rfl
          exact FloerThickening.Bridge.weak_unique hU_ov_open hd_z
            ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun _ _ => by simp⟩
      exact haux w _ haff_w
    have hae_G' : (fun y => τ * G i ab (reflectAxis (2 * L) y)) =ᵐ[volume.restrict U₁]
        (fun y => if y 1 < B_supp then τ * G i ab (reflectAxis (2 * L) y) else 0) := by
      have hnull : volume {y : PlaneCoord | y 1 = B_supp} = 0 := by
        let S : Submodule ℝ PlaneCoord := LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap
        have hSne : S ≠ ⊤ := fun htop => by
          have h1 : (planeDir 1 : PlaneCoord) 1 = 0 := by
            have hm : (planeDir 1 : PlaneCoord) ∈ S := by rw [htop]; trivial
            exact hm
          simp [planeDir] at h1
        have heq : {y : PlaneCoord | y 1 = B_supp} = (fun y => y + -(B_supp • planeDir 1)) ⁻¹' (S : Set PlaneCoord) := by
          ext y; change y 1 = B_supp ↔ (y + -(B_supp • planeDir 1)) 1 = 0
          have : (y + -(B_supp • planeDir 1) : PlaneCoord) 1 = y 1 - B_supp := by simp [planeDir, sub_eq_add_neg]
          rw [this, sub_eq_zero]
        rw [heq, measure_preimage_add_right]
        exact Measure.addHaar_submodule volume S hSne
      have hzero' : ∀ᵐ y : PlaneCoord, y ∈ U_ov → τ * G i ab (reflectAxis (2 * L) y) = 0 := by
        have hz : ∀ᵐ y ∂volume.restrict U_ov, τ * G i ab (reflectAxis (2 * L) y) = 0 := hzero_ov
        rwa [ae_restrict_iff' hU_ov_open.measurableSet] at hz
      change ∀ᵐ y ∂volume.restrict U₁, _
      rw [ae_restrict_iff' hU₁_open.measurableSet]
      filter_upwards [hzero', compl_mem_ae_iff.2 hnull] with y hy0 hne hyU
      by_cases hlt : y 1 < B_supp
      · rw [if_pos hlt]
      · rw [if_neg hlt]; exact hy0 ⟨lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne), hyU.2⟩
    have hrefl_G' : chartWeakDerivWord U₁ (w.map planeDir) (fun y => f (reflectAxis (2 * L) y) i)
        (fun y => if y 1 < B_supp then τ * G i ab (reflectAxis (2 * L) y) else 0) :=
      chartWeakDerivWord_congr_right hU₁_open (w.map planeDir) hae_G' haff_w
    have hgl := chartWeakDerivWord_glue_open_axis hNB hBB w hrefl_G'
      (fun y hy => by rw [hsupp y hy]; rfl)
      (fun y hy => by rw [if_neg (not_lt.2 hy)])
    rw [hw_map] at hgl
    exact ⟨τ, hτ_sq, hgl⟩
  let τfn : Fin n → ℕ × ℕ → ℝ := fun i ab =>
    if hab : ab ∈ chartMultiIndices k then Classical.choose (hjet_one i ab hab) else 1
  have hτ_sq : ∀ i ab, (τfn i ab) ^ 2 = 1 := fun i ab => by
    dsimp only [τfn]; split_ifs with hab
    · exact (Classical.choose_spec (hjet_one i ab hab)).1
    · norm_num
  let G' : Fin n → ℕ × ℕ → PlaneCoord → ℝ := fun i ab y =>
    if y 1 < B_supp then τfn i ab * G i ab (reflectAxis (2 * L) y) else 0
  have hG'_jet : FloerTailJet k N (fun y => f (reflectAxis (2 * L) y)) G' := by
    intro i ab hab
    refine ⟨?_, ?_, ?_⟩
    · have h1 := (Classical.choose_spec (hjet_one i ab hab)).2
      simpa only [G', τfn, dif_pos hab] using h1
    · intro y
      dsimp only [G']
      have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
      have h2 : reflectAxis (2 * L) (y + planeDir 0) = reflectAxis (2 * L) y + planeDir 0 := by
        ext j; fin_cases j <;> simp [reflectAxis, planeDir]
      rw [h1, h2, (hG i ab hab).2.1]
    · have hmeas_lt : MeasurableSet {y : PlaneCoord | y 1 < B_supp} :=
        (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const).measurableSet
      let S_lt : Set PlaneCoord := endStrip N ∩ {y : PlaneCoord | y 1 < B_supp}
      have hpre : reflectAxis (2 * L) ⁻¹' (reflectAxis (2 * L) '' S_lt) = S_lt := by
        ext y; exact ⟨fun ⟨z, hz, hzy⟩ => by
          have := congrArg (reflectAxis (2 * L)) hzy
          simp only [reflectAxis_invol] at this; rwa [← this], fun hy => ⟨y, hy, rfl⟩⟩
      have hmp_end : MeasurePreserving (reflectAxis (2 * L))
          (volume.restrict S_lt) (volume.restrict (reflectAxis (2 * L) '' S_lt)) := by
        simpa only [hpre] using (reflectAxis_measPres (2 * L)).restrict_preimage_emb hR_emb (reflectAxis (2 * L) '' S_lt)
      have him_sub : reflectAxis (2 * L) '' S_lt ⊆ endStrip N := by
        rintro x ⟨y, ⟨_, hyB⟩, rfl⟩
        have hyB' : y 1 < B_supp := hyB
        change N < (reflectAxis (2 * L) y) 1
        rw [reflectAxis_coord1]; linarith
      have hG_comp : AEStronglyMeasurable (fun y => G i ab (reflectAxis (2 * L) y))
          (volume.restrict S_lt) :=
        ((hG i ab hab).2.2.mono_measure (Measure.restrict_mono him_sub le_rfl)).comp_quasiMeasurePreserving
          hmp_end.quasiMeasurePreserving
      have hind_eq : G' i ab = Set.indicator {y : PlaneCoord | y 1 < B_supp}
          (fun y => τfn i ab * G i ab (reflectAxis (2 * L) y)) := by
        ext y; by_cases h : y 1 < B_supp <;> simp [G', Set.indicator, h]
      rw [hind_eq, aestronglyMeasurable_indicator_iff hmeas_lt, Measure.restrict_restrict hmeas_lt, Set.inter_comm]
      exact hG_comp.const_mul _
  refine ⟨G', hG'_jet, ?_⟩
  unfold floerTailJetPow
  rw [← Real.exp_nat_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ab _ => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  let S_in : Set PlaneCoord := endPeriod N ∩ {y : PlaneCoord | y 1 < B_supp}
  have hS_meas : MeasurableSet S_in :=
    (measurableSet_endPeriod' N).inter
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const).measurableSet
  have hlim_in : ∫⁻ y in endPeriod N, ENNReal.ofReal ((G' i ab y) ^ 2 * Real.exp (2 * δ * y 1)) =
      ∫⁻ y in S_in, ENNReal.ofReal ((G i ab (reflectAxis (2 * L) y)) ^ 2 * Real.exp (2 * δ * y 1)) := by
    rw [← lintegral_indicator (measurableSet_endPeriod' N), ← lintegral_indicator hS_meas]
    refine lintegral_congr fun y => ?_
    by_cases hyS : y ∈ S_in
    · rw [indicator_of_mem hyS, indicator_of_mem hyS.1]
      dsimp only [G']
      have hyS2 : y 1 < B_supp := hyS.2
      rw [if_pos hyS2, mul_pow, hτ_sq i ab, one_mul]
    · rw [indicator_of_not_mem hyS]
      by_cases hyP : y ∈ endPeriod N
      · rw [indicator_of_mem hyP]
        have hge : B_supp ≤ y 1 := not_lt.1 fun hlt => hyS ⟨hyP, hlt⟩
        dsimp only [G']
        rw [if_neg (not_lt.2 hge), zero_pow (by norm_num : 2 ≠ 0), zero_mul, ENNReal.ofReal_zero]
      · rw [indicator_of_not_mem hyP]
  rw [hlim_in]
  have hpoint : ∫⁻ y in S_in, ENNReal.ofReal ((G i ab (reflectAxis (2 * L) y)) ^ 2 * Real.exp (2 * δ * y 1)) ≤
      ∫⁻ y in S_in, ENNReal.ofReal (Real.exp ((2 : ℕ) * (2 * δ * (B - L)))) *
        ENNReal.ofReal ((G i ab (reflectAxis (2 * L) y)) ^ 2 * Real.exp (2 * δ * (reflectAxis (2 * L) y) 1)) := by
    refine setLIntegral_mono' hS_meas fun y hy => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : Real.exp (2 * δ * y 1) ≤
        Real.exp ((2 : ℕ) * (2 * δ * (B - L))) * Real.exp (2 * δ * (reflectAxis (2 * L) y) 1) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      rw [reflectAxis_coord1]
      simp only [Nat.cast_ofNat]
      have hyB : y 1 < B := hy.2.trans hBB
      nlinarith
    have hsq : 0 ≤ (G i ab (reflectAxis (2 * L) y)) ^ 2 := sq_nonneg _
    nlinarith
  refine hpoint.trans ?_
  have hmp_S : MeasurePreserving (reflectAxis (2 * L)) (volume.restrict S_in)
      (volume.restrict (reflectAxis (2 * L) '' S_in)) := by
    have hpre : reflectAxis (2 * L) ⁻¹' (reflectAxis (2 * L) '' S_in) = S_in := by
      ext y; exact ⟨fun ⟨z, hz, hzy⟩ => by
        have := congrArg (reflectAxis (2 * L)) hzy
        simp only [reflectAxis_invol] at this; rwa [← this], fun hy => ⟨y, hy, rfl⟩⟩
    simpa only [hpre] using (reflectAxis_measPres (2 * L)).restrict_preimage_emb hR_emb (reflectAxis (2 * L) '' S_in)
  have him_per : reflectAxis (2 * L) '' S_in ⊆ endPeriod N := by
    rintro x ⟨y, ⟨⟨hy0, hy1, _⟩, hyB⟩, rfl⟩
    have hyB' : y 1 < B_supp := hyB
    refine ⟨?_, ?_, ?_⟩
    · rw [reflectAxis_coord0]; exact hy0
    · rw [reflectAxis_coord0]; exact hy1
    · change N ≤ (reflectAxis (2 * L) y) 1
      rw [reflectAxis_coord1]; linarith
  rw [hmp_S.lintegral_comp_emb hR_emb
    (fun z => ENNReal.ofReal (Real.exp ((2 : ℕ) * (2 * δ * (B - L)))) *
      ENNReal.ofReal ((G i ab z) ^ 2 * Real.exp (2 * δ * z 1)))]
  exact lintegral_mono_set him_per

end ReflectShiftTail

/-! ### 2. Norm-choice matching, patch bounds, and uniform axial multiplication -/

section NormChoiceAndAxisMul

variable {T : FloerTarget}

/-- Every `FloerCylinderInput` admits a `FloerNormChoice` with prescribed end tubes `A`. -/
theorem exists_normChoice_with_tubes (X : FloerCylinderInput)
    (A : ∀ b : Bool, FloerTube (floerOrbitAt X.p X.q b)) :
    ∃ c : FloerNormChoice X, c.tube = A := by
  classical
  obtain ⟨N, hin, hN⟩ := ((eventually_all.2 fun b =>
    FloerEndMap.eventually_inTube X.map b (A b)).and (eventually_ge_atTop (0 : ℝ))).exists
  have hr : ∀ y : PlaneCoord, ∃ r > 0, Metric.closedBall y r ⊆
      X.liftMap ⁻¹' (extChartAt X.target.I (X.liftMap y)).source := fun y =>
    Metric.nhds_basis_closedBall.mem_iff.1
      (((isOpen_extChartAt_source (I := X.target.I) (X.liftMap y)).preimage
        (continuous_liftMap X)).mem_nhds (mem_extChartAt_source (I := X.target.I) _))
  choose r hr0 hrs using hr
  obtain ⟨t, -, ht⟩ := (isCompact_core N hN).elim_nhds_subcover
    (fun y => Metric.ball y (r y)) (fun y _ => Metric.ball_mem_nhds y (hr0 y))
  let c0 : FloerNormChoice X := Classical.choice (floerNormChoice_nonempty X)
  have h0cov : (0 : PlaneCoord) ∈ ⋃ j : Fin c0.m, (c0.patch j).region :=
    c0.covers (show (0 : PlaneCoord) ∈ {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ c0.cut} from
      ⟨le_rfl, zero_le_one, by simp [c0.zero_le_cut]⟩)
  let j0 : Fin c0.m := Classical.choose (mem_iUnion.1 h0cov)
  let P : PlaneCoord → FloerPatch X := fun y =>
    { base := X.liftMap y
      dim := (c0.patch j0).dim
      frame := (c0.patch j0).frame
      region := Metric.ball y (r y)
      isOpen_region := Metric.isOpen_ball
      isCompact_closure := (isCompact_closedBall y (r y)).of_isClosed_subset isClosed_closure
        Metric.closure_ball_subset_closedBall
      inPatch := fun z hz => hrs y (Metric.closure_ball_subset_closedBall hz) }
  refine ⟨{ cut := N
            zero_le_cut := hN
            tube := A
            inTube := hin
            m := t.card
            patch := fun j => P (t.equivFin.symm j).1
            covers := fun y hy => ?_ }, rfl⟩
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (ht hy)
  refine mem_iUnion.2 ⟨t.equivFin ⟨z, hz⟩, ?_⟩
  change y ∈ Metric.ball (t.equivFin.symm (t.equivFin ⟨z, hz⟩)).1
    (r (t.equivFin.symm (t.equivFin ⟨z, hz⟩)).1)
  rw [Equiv.symm_apply_apply]
  exact hyz

/-- Every `FloerNormChoice` has a finite axial bound `M ≥ c.cut` strictly containing all patches. -/
theorem exists_normChoice_patch_bound {X : FloerCylinderInput} (c : FloerNormChoice X) :
    ∃ M : ℝ, c.cut ≤ M ∧ ∀ (j : Fin c.m) (y : PlaneCoord), y ∈ (c.patch j).region → |y 1| < M := by
  have hbd : ∀ j : Fin c.m, ∃ Mj : ℝ, ∀ y ∈ (c.patch j).region, |y 1| ≤ Mj := fun j => by
    have hc : Continuous (fun y : PlaneCoord => |y 1|) :=
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.abs
    obtain ⟨Mj, hMj⟩ := (c.patch j).isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨Mj, fun y hy => ?_⟩
    have h1 := hMj y (subset_closure hy)
    simpa only [Real.norm_eq_abs, abs_abs] using h1
  choose Mj hMj using hbd
  let M : ℝ := max c.cut (∑ j : Fin c.m, max (Mj j) 0) + 1
  refine ⟨M, by dsimp [M]; linarith [le_max_left c.cut (∑ j : Fin c.m, max (Mj j) 0)], fun j y hy => ?_⟩
  have h1 : |y 1| ≤ max (Mj j) 0 := (hMj j y hy).trans (le_max_left _ _)
  have h2 : max (Mj j) 0 ≤ ∑ l : Fin c.m, max (Mj l) 0 :=
    Finset.single_le_sum (fun l _ => le_max_right (Mj l) 0) (Finset.mem_univ j)
  have h3 : ∑ l : Fin c.m, max (Mj l) 0 ≤ max c.cut (∑ l : Fin c.m, max (Mj l) 0) := le_max_right _ _
  dsimp [M]; linarith

private theorem chartSobolevNormVec_eq_zero_of_zero {ι : Type*} [Fintype ι]
    {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} {f : PlaneCoord → ι → ℝ}
    (hf : ∀ y ∈ U, f y = 0) : chartSobolevNormVec U k 2 f = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have hzero : HasChartWeakJet U k 2 (fun y => f y i) (fun _ _ => 0) := by
    intro ab _
    refine ⟨?_, Memℒp.zero⟩
    have hae : (fun y => f y i) =ᵐ[volume.restrict U] (fun _ => (0 : ℝ)) := by
      filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
      rw [hf y hy]; rfl
    refine (chartWeakDerivWord_congr _ _ hae _).2 ?_
    change chartWeakDerivWord U (chartDirectionWord ab) (fun _ => 0) (fun _ => 0)
    induction (chartDirectionWord ab) with
    | nil => exact EventuallyEq.rfl
    | cons _ _ ih =>
      exact ⟨fun _ => 0, ih,
        fun _ _ => ⟨U, self_mem_nhdsWithin, integrableOn_zero⟩,
        fun _ _ => ⟨U, self_mem_nhdsWithin, integrableOn_zero⟩,
        fun _ _ => by simp⟩
  have hle : chartSobolevENorm U k 2 (fun y => f y i) ≤ 0 := by
    unfold chartSobolevENorm chartSobolevNormPow
    have hinf : (⨅ (G : ℕ × ℕ → PlaneCoord → ℝ) (_ : HasChartWeakJet U k 2 (fun y => f y i) G),
        chartJetNormPow U k 2 G) ≤ chartJetNormPow U k 2 (fun _ _ => 0) :=
      iInf₂_le (fun _ _ => 0) hzero
    have hjp : chartJetNormPow U k 2 (fun _ _ => 0) = 0 := by
      unfold chartJetNormPow
      refine Finset.sum_eq_zero fun _ _ => ?_
      simp only [nnnorm_zero, ENNReal.coe_zero,
        ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal), lintegral_zero]
    rw [hjp] at hinf
    have h0 : (⨅ (G : ℕ × ℕ → PlaneCoord → ℝ) (_ : HasChartWeakJet U k 2 (fun y => f y i) G),
        chartJetNormPow U k 2 G) = 0 := le_antisymm hinf (zero_le _)
    rw [h0, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / (2 : ℝ≥0∞).toReal)]
  have heq0 : chartSobolevENorm U k 2 (fun y => f y i) = 0 := le_antisymm hle (zero_le _)
  show (chartSobolevENorm U k 2 (fun y => f y i)).toReal = 0
  rw [heq0, ENNReal.zero_toReal]

private theorem floerTailNorm_eq_zero_of_zero {n k : ℕ} {δ N : ℝ} {f : PlaneCoord → Fin n → ℝ}
    (hf : ∀ y : PlaneCoord, N < y 1 → f y = 0) : floerTailNorm k δ N f = 0 := by
  let G0 : Fin n → ℕ × ℕ → PlaneCoord → ℝ := fun _ _ _ => 0
  have hjet : FloerTailJet k N f G0 := by
    intro i ab _
    refine ⟨?_, fun _ => rfl, aestronglyMeasurable_const⟩
    have hae : (fun y => f y i) =ᵐ[volume.restrict (endStrip N)] (fun _ => (0 : ℝ)) := by
      filter_upwards [ae_restrict_mem (isOpen_endStrip' N).measurableSet] with y hy
      rw [hf y hy]; rfl
    refine (chartWeakDerivWord_congr _ _ hae _).2 ?_
    change chartWeakDerivWord (endStrip N) (chartDirectionWord ab) (fun _ => 0) (fun _ => 0)
    induction (chartDirectionWord ab) with
    | nil => exact EventuallyEq.rfl
    | cons _ _ ih =>
      exact ⟨fun _ => 0, ih,
        fun _ _ => ⟨endStrip N, self_mem_nhdsWithin, integrableOn_zero⟩,
        fun _ _ => ⟨endStrip N, self_mem_nhdsWithin, integrableOn_zero⟩,
        fun _ _ => by simp⟩
  have hpow0 : floerTailJetPow k δ N G0 = 0 := by
    unfold floerTailJetPow
    simp only [G0, zero_pow (by norm_num : 2 ≠ 0), zero_mul, ENNReal.ofReal_zero,
      lintegral_zero, Finset.sum_const_zero]
  have hle : floerTailNorm k δ N f ≤ 0 := by
    have h1 := floerTailNorm_le_of_jetPow_le (C := 0) (le_rfl) hjet
      (by rw [hpow0]; simp only [sq, mul_zero, ENNReal.ofReal_zero, le_rfl])
    exact h1
  exact le_antisymm hle floerTailNorm_nonneg

/-- If `f` vanishes for `y 1 ≤ M` where `M ≥ c.cut` exceeds all patches of `c`,
then `c.alongNorm m δ f = floerTailNorm m δ c.cut (X.tubeExpr true (c.tube true) f)`. -/
theorem alongNorm_eq_tail_of_supp_pos {X : FloerCylinderInput} (c : FloerNormChoice X)
    {M : ℝ} (hMc : c.cut ≤ M) (hMp : ∀ j y, y ∈ (c.patch j).region → |y 1| < M)
    {m : ℕ} {δ : ℝ} {f : FloerAlong X} (hf : ∀ y : PlaneCoord, y 1 ≤ M → f y = 0) :
    c.alongNorm m δ f = floerTailNorm m δ c.cut (X.tubeExpr true (c.tube true) f) := by
  unfold FloerNormChoice.alongNorm
  have hp : (∑ j : Fin c.m, chartSobolevNormVec (c.patch j).region m 2 ((c.patch j).expr f)) = 0 :=
    Finset.sum_eq_zero fun j _ => chartSobolevNormVec_eq_zero_of_zero (c.patch j).isOpen_region fun y hy => by
      have h1 : y 1 ≤ M := (le_abs_self (y 1)).trans (hMp j y hy).le
      simp only [FloerPatch.expr, hf y h1, map_zero]
  have hf_neg : floerTailNorm m δ c.cut (X.tubeExpr false (c.tube false) f) = 0 :=
    floerTailNorm_eq_zero_of_zero fun y hy => by
      have hr : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
      have h1 : (reflectAt false y) 1 ≤ M := by
        have hlt : c.cut < y 1 := hy
        have h0 : 0 ≤ c.cut := c.zero_le_cut
        rw [hr]; linarith
      simp only [FloerCylinderInput.tubeExpr, hf _ h1, map_zero]
  rw [hp, zero_add, Fintype.sum_bool, hf_neg, add_zero]

/-- If `f` vanishes for `-M ≤ y 1` where `M ≥ c.cut` exceeds all patches of `c`,
then `c.alongNorm m δ f = floerTailNorm m δ c.cut (X.tubeExpr false (c.tube false) f)`. -/
theorem alongNorm_eq_tail_of_supp_neg {X : FloerCylinderInput} (c : FloerNormChoice X)
    {M : ℝ} (hMc : c.cut ≤ M) (hMp : ∀ j y, y ∈ (c.patch j).region → |y 1| < M)
    {m : ℕ} {δ : ℝ} {f : FloerAlong X} (hf : ∀ y : PlaneCoord, -M ≤ y 1 → f y = 0) :
    c.alongNorm m δ f = floerTailNorm m δ c.cut (X.tubeExpr false (c.tube false) f) := by
  unfold FloerNormChoice.alongNorm
  have hp : (∑ j : Fin c.m, chartSobolevNormVec (c.patch j).region m 2 ((c.patch j).expr f)) = 0 :=
    Finset.sum_eq_zero fun j _ => chartSobolevNormVec_eq_zero_of_zero (c.patch j).isOpen_region fun y hy => by
      have h1 : -M ≤ y 1 := by linarith [(abs_lt.1 (hMp j y hy)).1]
      simp only [FloerPatch.expr, hf y h1, map_zero]
  have hf_pos : floerTailNorm m δ c.cut (X.tubeExpr true (c.tube true) f) = 0 :=
    floerTailNorm_eq_zero_of_zero fun y hy => by
      have h1 : -M ≤ (reflectAt true y) 1 := by
        have hlt : c.cut < y 1 := hy
        have h0 : 0 ≤ c.cut := c.zero_le_cut
        change -M ≤ y 1; linarith
      simp only [FloerCylinderInput.tubeExpr, hf _ h1, map_zero]
  rw [hp, zero_add, Fintype.sum_bool, hf_pos, zero_add]

private theorem eLpNorm_two_rpow_two {μ : Measure PlaneCoord} (f : PlaneCoord → ℝ) :
    eLpNorm f 2 μ ^ (2 : ℝ) = ∫⁻ x, (‖f x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  rfl

private theorem chartJetNormPow_eq_sum_eLpNorm {U : Set PlaneCoord} {k : ℕ}
    (G : ℕ × ℕ → PlaneCoord → ℝ) :
    chartJetNormPow U k 2 G = ∑ ab ∈ chartMultiIndices k, eLpNorm (G ab) 2 (volume.restrict U) ^ (2 : ℝ) := by
  unfold chartJetNormPow
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simp only [h2]
  exact Finset.sum_congr rfl fun ab _ => (eLpNorm_two_rpow_two (G ab)).symm

/-- Uniform smooth 1D axial multiplication bound on any open set `U` with universal constant
`axisMultConst k M` (independent of `U` and translations of `ψ`). -/
theorem chartSobolev_smul_axis_le_const {U : Set PlaneCoord} (hU : IsOpen U)
    {k : ℕ} {M : ℝ} (hM : 0 ≤ M) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_bd : ∀ j ≤ k, ∀ s : ℝ, |iteratedDeriv j ψ s| ≤ M)
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f) :
    IsChartSobolev U k 2 (fun y => ψ (y 1) * f y) ∧
    chartSobolevNorm U k 2 (fun y => ψ (y 1) * f y) ≤ axisMultConst k M * chartSobolevNorm U k 2 f := by
  let C : ℝ := axisMultConst k M
  have hC0 : 0 ≤ C := axisMultConst_nonneg k hM
  have hjet_mul : ∀ {G : ℕ × ℕ → PlaneCoord → ℝ}, HasChartWeakJet U k 2 f G →
      let G' : ℕ × ℕ → PlaneCoord → ℝ := fun ab y =>
        ∑ j ∈ Finset.range (ab.2 + 1),
          (Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1) * G (ab.1, ab.2 - j) y
      HasChartWeakJet U k 2 (fun y => ψ (y 1) * f y) G' ∧
      chartJetNormPow U k 2 G' ≤ ENNReal.ofReal (C ^ 2) * chartJetNormPow U k 2 G := by
    intro G hG
    let G' : ℕ × ℕ → PlaneCoord → ℝ := fun ab y =>
      ∑ j ∈ Finset.range (ab.2 + 1),
        (Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1) * G (ab.1, ab.2 - j) y
    have hmem_term : ∀ (ab : ℕ × ℕ), ab ∈ chartMultiIndices k →
        ∀ j ∈ Finset.range (ab.2 + 1),
          Memℒp (fun y => (Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1) * G (ab.1, ab.2 - j) y)
            2 (volume.restrict U) ∧
          eLpNorm (fun y => (Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1) * G (ab.1, ab.2 - j) y)
            2 (volume.restrict U) ≤
            ENNReal.ofReal ((2 ^ k : ℝ) * M) * eLpNorm (G (ab.1, ab.2 - j)) 2 (volume.restrict U) := by
      intro ab hab j hj
      have hab_le : ab.1 + ab.2 ≤ k := (Finset.mem_filter.1 hab).2
      have hj_le : j ≤ ab.2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have hcd : (ab.1, ab.2 - j) ∈ chartMultiIndices k := by
        simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
      have hch : (Nat.choose ab.2 j : ℝ) ≤ (2 ^ k : ℝ) := by
        have h1 : Nat.choose ab.2 j ≤ 2 ^ ab.2 :=
          calc ab.2.choose j
              ≤ ∑ i ∈ Finset.range (ab.2 + 1), ab.2.choose i :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
            _ = 2 ^ ab.2 := Nat.sum_range_choose ab.2
        have h2 : 2 ^ ab.2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast h1.trans h2
      have hc_meas : AEStronglyMeasurable
          (fun y : PlaneCoord => (Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1))
          (volume.restrict U) :=
        (continuous_const.mul ((contDiff_iteratedDeriv_axis hψ j).continuous.comp
          (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)).aestronglyMeasurable
      have hc_bd : ∀ y : PlaneCoord, ‖(Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1)‖ ≤ (2 ^ k : ℝ) * M := fun y => by
        rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs]
        exact mul_le_mul hch (hψ_bd j (by omega) (y 1)) (abs_nonneg _) (by positivity)
      have hle_norm : eLpNorm (fun y => (Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1) * G (ab.1, ab.2 - j) y)
          2 (volume.restrict U) ≤
          ENNReal.ofReal ((2 ^ k : ℝ) * M) * eLpNorm (G (ab.1, ab.2 - j)) 2 (volume.restrict U) := by
        have h1 : eLpNorm (fun y => (Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1) * G (ab.1, ab.2 - j) y)
            2 (volume.restrict U) ≤
            eLpNorm (((2 ^ k : ℝ) * M) • G (ab.1, ab.2 - j)) 2 (volume.restrict U) :=
          eLpNorm_mono_ae (Filter.Eventually.of_forall fun y => by
            simp only [Pi.smul_apply, smul_eq_mul]
            rw [norm_mul ((Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1)),
              norm_mul ((2 ^ k : ℝ) * M),
              Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 ^ k : ℝ) * M)]
            exact mul_le_mul_of_nonneg_right (hc_bd y) (norm_nonneg _))
        refine h1.trans_eq ?_
        rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (by positivity)]
      refine ⟨⟨hc_meas.mul (hG (ab.1, ab.2 - j) hcd).2.aestronglyMeasurable,
        lt_of_le_of_lt hle_norm (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hG (ab.1, ab.2 - j) hcd).2.eLpNorm_lt_top)⟩,
        hle_norm⟩
    have hG'_sum : ∀ ab, G' ab = ∑ j ∈ Finset.range (ab.2 + 1),
        (fun y => (Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1) * G (ab.1, ab.2 - j) y) := fun ab => by
      ext y; simp [G', Finset.sum_apply]
    have hjet' : HasChartWeakJet U k 2 (fun y => ψ (y 1) * f y) G' := by
      intro ab hab
      have hab_le : ab.1 + ab.2 ≤ k := (Finset.mem_filter.1 hab).2
      refine ⟨chartWeakDerivMulti_mul_axis hU hψ (fun cd hcd => (hG cd hcd).1) ab.1 ab.2 hab_le, ?_⟩
      exact memℒp_finset_sum _ fun j hj => (hmem_term ab hab j hj).1
    refine ⟨hjet', ?_⟩
    -- Bound `chartJetNormPow U k 2 G' ≤ ENNReal.ofReal (C ^ 2) * chartJetNormPow U k 2 G`.
    have hstep_ab : ∀ ab ∈ chartMultiIndices k,
        eLpNorm (G' ab) 2 (volume.restrict U) ^ (2 : ℝ) ≤
          ENNReal.ofReal ((((k + 1 : ℕ) : ℝ) * (2 ^ k : ℝ) * M) ^ 2) * chartJetNormPow U k 2 G := by
      intro ab hab
      have hab_le : ab.1 + ab.2 ≤ k := (Finset.mem_filter.1 hab).2
      have htri : eLpNorm (G' ab) 2 (volume.restrict U) ≤
          ∑ j ∈ Finset.range (ab.2 + 1),
            eLpNorm (fun y => (Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1) * G (ab.1, ab.2 - j) y)
              2 (volume.restrict U) := by
        rw [hG'_sum ab]
        exact eLpNorm_sum_le (fun j hj => (hmem_term ab hab j hj).1.aestronglyMeasurable) (by norm_num)
      have hsum_le : eLpNorm (G' ab) 2 (volume.restrict U) ≤
          ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * (2 ^ k : ℝ) * M) *
            (chartJetNormPow U k 2 G) ^ (1 / 2 : ℝ) := by
        refine htri.trans ?_
        have heach : ∀ j ∈ Finset.range (ab.2 + 1),
            eLpNorm (fun y => (Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1) * G (ab.1, ab.2 - j) y)
              2 (volume.restrict U) ≤
              ENNReal.ofReal ((2 ^ k : ℝ) * M) * (chartJetNormPow U k 2 G) ^ (1 / 2 : ℝ) := by
          intro j hj
          have hj_le : j ≤ ab.2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          have hcd : (ab.1, ab.2 - j) ∈ chartMultiIndices k := by
            simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
          refine (hmem_term ab hab j hj).2.trans (mul_le_mul_left' ?_ _)
          have hsq : eLpNorm (G (ab.1, ab.2 - j)) 2 (volume.restrict U) ^ (2 : ℝ) ≤ chartJetNormPow U k 2 G := by
            rw [chartJetNormPow_eq_sum_eLpNorm]
            exact Finset.single_le_sum (f := fun cd => eLpNorm (G cd) 2 (volume.restrict U) ^ (2 : ℝ))
              (fun _ _ => zero_le _) hcd
          have hpow := ENNReal.rpow_le_rpow hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [← ENNReal.rpow_mul] at hpow
          simpa only [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] using hpow
        calc ∑ j ∈ Finset.range (ab.2 + 1),
              eLpNorm (fun y => (Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1) * G (ab.1, ab.2 - j) y)
                2 (volume.restrict U)
            ≤ ∑ _j ∈ Finset.range (ab.2 + 1),
                ENNReal.ofReal ((2 ^ k : ℝ) * M) * (chartJetNormPow U k 2 G) ^ (1 / 2 : ℝ) :=
              Finset.sum_le_sum heach
          _ = ((ab.2 + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal ((2 ^ k : ℝ) * M) * (chartJetNormPow U k 2 G) ^ (1 / 2 : ℝ)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ((k + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal ((2 ^ k : ℝ) * M) * (chartJetNormPow U k 2 G) ^ (1 / 2 : ℝ)) := by
              refine mul_le_mul_right' ?_ _
              exact_mod_cast (by omega : ab.2 + 1 ≤ k + 1)
          _ = ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * (2 ^ k : ℝ) * M) * (chartJetNormPow U k 2 G) ^ (1 / 2 : ℝ) := by
              rw [← mul_assoc, mul_assoc ((k + 1 : ℕ) : ℝ),
                ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      have hrp := ENNReal.rpow_le_rpow hsum_le (by norm_num : (0 : ℝ) ≤ 2)
      have hsq_ofReal : ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * (2 ^ k : ℝ) * M) ^ (2 : ℝ) =
          ENNReal.ofReal ((((k + 1 : ℕ) : ℝ) * (2 ^ k : ℝ) * M) ^ 2) := by
        rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity)]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
        hsq_ofReal] at hrp
      exact hrp
    rw [chartJetNormPow_eq_sum_eLpNorm G']
    calc ∑ ab ∈ chartMultiIndices k, eLpNorm (G' ab) 2 (volume.restrict U) ^ (2 : ℝ)
        ≤ ∑ _ab ∈ chartMultiIndices k,
            ENNReal.ofReal ((((k + 1 : ℕ) : ℝ) * (2 ^ k : ℝ) * M) ^ 2) * chartJetNormPow U k 2 G :=
          Finset.sum_le_sum hstep_ab
      _ = ((chartMultiIndices k).card : ℝ≥0∞) *
            (ENNReal.ofReal ((((k + 1 : ℕ) : ℝ) * (2 ^ k : ℝ) * M) ^ 2) * chartJetNormPow U k 2 G) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal (C ^ 2) * chartJetNormPow U k 2 G := by
          rw [← mul_assoc]
          refine mul_le_mul_right' ?_ _
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [C, axisMultConst]
          have hcard : (1 : ℝ) ≤ ((chartMultiIndices k).card : ℝ) := by
            have h00 : (0, 0) ∈ chartMultiIndices k := by
              simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
            exact_mod_cast Finset.card_pos.2 ⟨(0, 0), h00⟩
          have hsq : 0 ≤ (((k + 1 : ℕ) : ℝ) * (2 ^ k : ℝ) * M) ^ 2 := sq_nonneg _
          nlinarith
  obtain ⟨G₀, hG₀⟩ := hf
  refine ⟨⟨_, (hjet_mul hG₀).1⟩, ?_⟩
  have henorm : chartSobolevENorm U k 2 (fun y => ψ (y 1) * f y) ≤
      ENNReal.ofReal C * chartSobolevENorm U k 2 f := by
    unfold chartSobolevENorm chartSobolevNormPow
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2]
    have hinf_le : (⨅ (G' : ℕ × ℕ → PlaneCoord → ℝ) (_ : HasChartWeakJet U k 2 (fun y => ψ (y 1) * f y) G'),
        chartJetNormPow U k 2 G') ≤
        ENNReal.ofReal (C ^ 2) * ⨅ (G : ℕ × ℕ → PlaneCoord → ℝ) (_ : HasChartWeakJet U k 2 f G),
          chartJetNormPow U k 2 G := by
      by_cases hCzero : C = 0
      · have h0 : ENNReal.ofReal (C ^ 2) = 0 := by rw [hCzero]; simp
        have hle0 : (⨅ (G' : ℕ × ℕ → PlaneCoord → ℝ) (_ : HasChartWeakJet U k 2 (fun y => ψ (y 1) * f y) G'),
            chartJetNormPow U k 2 G') ≤ ENNReal.ofReal (C ^ 2) * chartJetNormPow U k 2 G₀ :=
          (iInf₂_le _ (hjet_mul hG₀).1).trans (hjet_mul hG₀).2
        rw [h0, zero_mul] at hle0 ⊢
        exact hle0
      · have hCpos : 0 < C ^ 2 := sq_pos_of_ne_zero hCzero
        have hCne : ENNReal.ofReal (C ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 hCpos).ne'
        rw [ENNReal.mul_iInf (fun h => absurd h ENNReal.ofReal_ne_top)]
        refine le_iInf fun G => ?_
        by_cases hG : HasChartWeakJet U k 2 f G
        · rw [iInf_pos hG]
          exact (iInf₂_le _ (hjet_mul hG).1).trans (hjet_mul hG).2
        · rw [iInf_neg hG, ENNReal.mul_top hCne]
          exact le_top
    have hrp := ENNReal.rpow_le_rpow hinf_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hCpow : ENNReal.ofReal (C ^ 2) ^ (1 / 2 : ℝ) = ENNReal.ofReal C := by
      rw [ENNReal.ofReal_pow hC0, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), hCpow] at hrp
    exact hrp
  have hfin : chartSobolevENorm U k 2 f ≠ ⊤ := by
    unfold chartSobolevENorm chartSobolevNormPow
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2]
    have hle : (⨅ (G : ℕ × ℕ → PlaneCoord → ℝ) (_ : HasChartWeakJet U k 2 f G),
        chartJetNormPow U k 2 G) ≤ chartJetNormPow U k 2 G₀ := iInf₂_le G₀ hG₀
    have hlt : chartJetNormPow U k 2 G₀ < ⊤ := by
      rw [chartJetNormPow_eq_sum_eLpNorm]
      refine ENNReal.sum_lt_top.2 fun ab hab => ?_
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hG₀ ab hab).2.eLpNorm_lt_top.ne
    exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (lt_of_le_of_lt hle hlt).ne).ne
  show (chartSobolevENorm U k 2 (fun y => ψ (y 1) * f y)).toReal ≤
    C * (chartSobolevENorm U k 2 f).toReal
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) henorm
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0] at hto

/-- Uniform bound on `c.alongNorm m δ (fun y => ψ (y 1) • f y)` with universal constant
`axisMultConst m M`. -/
theorem alongNorm_smul_axis_le {x : FloerOperatorDatum} (c : FloerNormChoice x.raw)
    {m : ℕ} (hm4 : 4 ≤ m) (hmk : m ≤ x.raw.k)
    {M : ℝ} (hM : 0 ≤ M) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_bd : ∀ j ≤ m, ∀ s : ℝ, |iteratedDeriv j ψ s| ≤ M)
    {f : FloerAlong x.raw} (hf : f ∈ (alongCarrier c m hm4 hmk).sub) :
    c.alongNorm m x.raw.δ (fun y => ψ (y 1) • f y) ≤ axisMultConst m M * c.alongNorm m x.raw.δ f := by
  unfold FloerNormChoice.alongNorm
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun j _ => ?_) (Finset.sum_le_sum fun b _ => ?_)
  · unfold chartSobolevNormVec
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : (fun y => (c.patch j).expr (fun z => ψ (z 1) • f z) y i) =
        fun y => ψ (y 1) * (c.patch j).expr f y i := by
      ext y; simp [FloerPatch.expr]
    rw [h1]
    have hsob : IsChartSobolev (c.patch j).region m 2 (fun y => (c.patch j).expr f y i) :=
      hf.2.1 (c.patch j) i
    exact (chartSobolev_smul_axis_le_const (c.patch j).isOpen_region hM hψ hψ_bd hsob).2
  · cases b with
    | true =>
      have h1 : x.raw.tubeExpr true (c.tube true) (fun z => ψ (z 1) • f z) =
          fun y => ψ (y 1) • x.raw.tubeExpr true (c.tube true) f y := by
        ext y i; simp only [FloerCylinderInput.tubeExpr, reflectAt, _root_.map_smul]; rfl
      rw [h1]
      exact (floerTailNorm_smul_axis_le hM hψ hψ_bd (hf.2.2 true)).2
    | false =>
      have h1 : x.raw.tubeExpr false (c.tube false) (fun z => ψ (z 1) • f z) =
          fun y => ψ (-(y 1)) • x.raw.tubeExpr false (c.tube false) f y := by
        ext y i
        have hr : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
        simp only [FloerCylinderInput.tubeExpr, hr, _root_.map_smul]
      rw [h1]
      have hψneg : ContDiff ℝ ∞ (fun s => ψ (-s)) := hψ.comp contDiff_neg
      have hψneg_bd : ∀ j ≤ m, ∀ s : ℝ, |iteratedDeriv j (fun t => ψ (-t)) s| ≤ M := by
        have hneg_iter : ∀ j : ℕ, ∀ s : ℝ,
            iteratedDeriv j (fun t => ψ (-t)) s = (-1 : ℝ) ^ j * iteratedDeriv j ψ (-s) := by
          intro j
          induction j with
          | zero => intro s; simp
          | succ j ih =>
            intro s
            rw [iteratedDeriv_succ, show iteratedDeriv j (fun t => ψ (-t)) =
                fun t => (-1 : ℝ) ^ j * iteratedDeriv j ψ (-t) from funext ih]
            have hd : HasDerivAt (fun t => (-1 : ℝ) ^ j * iteratedDeriv j ψ (-t))
                ((-1 : ℝ) ^ j * (deriv (iteratedDeriv j ψ) (-s) * (-1 : ℝ))) s :=
              (((contDiff_iteratedDeriv_axis hψ j).differentiable (by norm_num) (-s)).hasDerivAt.comp s
                (hasDerivAt_id s).neg).const_mul _
            rw [hd.deriv, iteratedDeriv_succ, pow_succ]
            ring
        intro j hj s
        rw [hneg_iter j s, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact hψ_bd j hj (-s)
      exact (floerTailNorm_smul_axis_le hM hψneg hψneg_bd (hf.2.2 false)).2

/-- Uniform axial-cutoff CLM on any `FloerSourceModel` with norm `≤ axisMultConst x.raw.k M`. -/
theorem exists_axis_mul_src {x : FloerOperatorDatum} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (m : FloerSourceModel x W)
    {M : ℝ} (hM : 0 ≤ M) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {R cPos cNeg : ℝ} (hpos : ∀ s, R ≤ s → ψ s = cPos) (hneg : ∀ s, s ≤ -R → ψ s = cNeg)
    (hψ_bd : ∀ j ≤ x.raw.k, ∀ s : ℝ, |iteratedDeriv j ψ s| ≤ M) :
    ∃ Op : W →L[ℝ] W, ‖Op‖ ≤ axisMultConst x.raw.k M ∧
      ∀ (w : W) (ξ : PlaneCoord → x.raw.target.E), m.rel w ξ →
        m.rel (Op w) (fun y => ψ (y 1) • ξ y) := by
  let Llin : FloerAlong x.raw →ₗ[ℝ] FloerAlong x.raw :=
    { toFun := fun ξ y => ψ (y 1) • ξ y
      map_add' := fun _ _ => by ext y; simp only [Pi.add_apply, smul_add]
      map_smul' := fun r _ => by ext y; simp only [Pi.smul_apply, RingHom.id_apply]; rw [smul_comm] }
  have hmem : ∀ ξ ∈ (sourceSpace m.choice).sub, Llin ξ ∈ (sourceSpace m.choice).sub := fun ξ hξ =>
    alongSet_smul_axis_const_ends m.choice (four_le_order x) le_rfl hψ hpos hneg hξ
  obtain ⟨Op, hOp_rep⟩ := exists_clm_of_carrier_map
    (FloerLinearization.Continuity.Trivialization.source_controlled m.choice)
    (FloerLinearization.Continuity.Trivialization.source_controlled m.choice)
    m.isRealization m.isRealization
    (fun f hf h0 => sourceSpace_ae_zero_of_nrm_zero m.choice hf h0) Llin hmem
    (fun ξ _ hae => hae.mono fun y hy => by simp [Llin, hy])
    (fun f _ hl => hl.mono fun y hy => by
      have hc : Continuous (fun v : x.raw.target.E => ψ (y 1) • v) := continuous_const.smul continuous_id
      have h1 := (hc.continuousAt.tendsto).comp hy
      rwa [smul_zero] at h1)
  refine ⟨Op, ?_, hOp_rep⟩
  refine Op.opNorm_le_bound (axisMultConst_nonneg x.raw.k hM) fun w => ?_
  obtain ⟨ξ, hξ⟩ := m.isRealization.exists_rep w
  rw [m.isRealization.norm_rep (Op w) _ (hOp_rep w ξ hξ), m.isRealization.norm_rep w ξ hξ]
  exact alongNorm_smul_axis_le m.choice (four_le_order x) le_rfl hM hψ hψ_bd
    (m.isRealization.rep_mem w ξ hξ)

/-- Uniform axial-cutoff CLM on any `FloerTargetModel` with norm `≤ axisMultConst (x.raw.k - 1) M`. -/
theorem exists_axis_mul_tgt {x : FloerOperatorDatum} {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (m : FloerTargetModel x Y)
    {M : ℝ} (hM : 0 ≤ M) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {R cPos cNeg : ℝ} (hpos : ∀ s, R ≤ s → ψ s = cPos) (hneg : ∀ s, s ≤ -R → ψ s = cNeg)
    (hψ_bd : ∀ j ≤ x.raw.k - 1, ∀ s : ℝ, |iteratedDeriv j ψ s| ≤ M) :
    ∃ Op : Y →L[ℝ] Y, ‖Op‖ ≤ axisMultConst (x.raw.k - 1) M ∧
      ∀ (w : Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] x.raw.target.E)), m.rel w η →
        m.rel (Op w) (fun y => ψ (y 1) • η y) := by
  let Llin : FloerForms x.raw →ₗ[ℝ] FloerForms x.raw :=
    { toFun := fun η y => ψ (y 1) • η y
      map_add' := fun _ _ => by ext y v; simp only [Pi.add_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_add]
      map_smul' := fun r _ => by ext y v; simp only [Pi.smul_apply, RingHom.id_apply, ContinuousLinearMap.smul_apply]; rw [smul_comm] }
  have hmem : ∀ η ∈ (targetSpace m.choice).sub, Llin η ∈ (targetSpace m.choice).sub := fun η hη => by
    obtain ⟨hper, hanti, hcomp⟩ := (mem_targetCarrier_iff (x := x)).1 hη
    refine (mem_targetCarrier_iff (x := x)).2 ⟨?_, ?_, fun d => ?_⟩
    · filter_upwards [hper] with y hy
      have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
      simp only [Llin, LinearMap.coe_mk, AddHom.coe_mk, h1, hy]
    · filter_upwards [hanti] with y hy v
      simp only [Llin, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.smul_apply, hy v,
        _root_.map_smul, smul_neg]
    · exact alongSet_smul_axis_const_ends m.choice (four_le_pred_order x) (Nat.sub_le _ _)
        hψ hpos hneg (hcomp d)
  obtain ⟨Op, hOp_rep⟩ := exists_clm_of_carrier_map
    (FloerLinearization.Continuity.Trivialization.target_controlled m.choice)
    (FloerLinearization.Continuity.Trivialization.target_controlled m.choice)
    m.isRealization m.isRealization
    (fun f hf h0 => targetSpace_ae_zero_of_nrm_zero m.choice hf h0) Llin hmem
    (fun η _ hae => hae.mono fun y hy => by simp [Llin, hy])
    (fun f _ hl => hl.mono fun y hy => by
      have hc : Continuous (fun L : PlaneCoord →L[ℝ] x.raw.target.E => ψ (y 1) • L) :=
        continuous_const.smul continuous_id
      have h1 := (hc.continuousAt.tendsto).comp hy
      rwa [smul_zero] at h1)
  refine ⟨Op, ?_, hOp_rep⟩
  refine Op.opNorm_le_bound (axisMultConst_nonneg (x.raw.k - 1) hM) fun w => ?_
  obtain ⟨η, hη⟩ := m.isRealization.exists_rep w
  rw [m.isRealization.norm_rep (Op w) _ (hOp_rep w η hη), m.isRealization.norm_rep w η hη]
  show m.choice.targetNorm (Llin η) ≤ axisMultConst (x.raw.k - 1) M * m.choice.targetNorm η
  unfold FloerNormChoice.targetNorm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  exact alongNorm_smul_axis_le m.choice (four_le_pred_order x) (Nat.sub_le _ _) hM hψ hψ_bd
    ((mem_targetCarrier_iff.1 (m.isRealization.rep_mem w η hη)).2.2 d)

end NormChoiceAndAxisMul

/-! ### 3. Pullback Banach space along a split injection -/

section SplitBanach

/-- Type wrapper equipping `E` with the pullback norm `‖⟨x⟩‖ := ‖s x‖` along a split
injection `s : E →L[ℝ] F` (`g.comp s = id`). -/
structure SplitBanach {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : E →L[ℝ] F) (g : F →L[ℝ] E) (h : g.comp s = ContinuousLinearMap.id ℝ E) where
  val : E

namespace SplitBanach

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : E →L[ℝ] F} {g : F →L[ℝ] E} {h : g.comp s = ContinuousLinearMap.id ℝ E}

private theorem gs_eq (h : g.comp s = ContinuousLinearMap.id ℝ E) (x : E) : g (s x) = x := by
  have := congrArg (fun L => L x) h
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using this

instance : NormedAddCommGroup (SplitBanach s g h) where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul n a := ⟨n • a.val⟩
  add_assoc a b c := by cases a; cases b; cases c; exact congrArg SplitBanach.mk (add_assoc _ _ _)
  zero_add a := by cases a; exact congrArg SplitBanach.mk (zero_add _)
  add_zero a := by cases a; exact congrArg SplitBanach.mk (add_zero _)
  neg_add_cancel a := by cases a; exact congrArg SplitBanach.mk (neg_add_cancel _)
  add_comm a b := by cases a; cases b; exact congrArg SplitBanach.mk (add_comm _ _)
  sub_eq_add_neg a b := by cases a; cases b; exact congrArg SplitBanach.mk (sub_eq_add_neg _ _)
  nsmul_zero a := by cases a; exact congrArg SplitBanach.mk (zero_nsmul _)
  nsmul_succ n a := by cases a; exact congrArg SplitBanach.mk (succ_nsmul _ _)
  zsmul_zero' a := by cases a; exact congrArg SplitBanach.mk (zero_zsmul _)
  zsmul_succ' n a := by cases a; exact congrArg SplitBanach.mk (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' n a := by cases a; exact congrArg SplitBanach.mk (SubNegMonoid.zsmul_neg' _ _)
  norm a := ‖s a.val‖
  dist a b := ‖s (a.val - b.val)‖
  dist_self a := by
    show ‖s (a.val - a.val)‖ = 0
    rw [sub_self, map_zero, norm_zero]
  dist_comm a b := by
    show ‖s (a.val - b.val)‖ = ‖s (b.val - a.val)‖
    rw [← neg_sub b.val a.val, map_neg, norm_neg]
  dist_triangle a b c := by
    show ‖s (a.val - c.val)‖ ≤ ‖s (a.val - b.val)‖ + ‖s (b.val - c.val)‖
    have hsplit : a.val - c.val = (a.val - b.val) + (b.val - c.val) := by abel
    rw [hsplit, map_add]
    exact norm_add_le _ _
  eq_of_dist_eq_zero {a b} h0 := by
    have hs0 : s (a.val - b.val) = 0 := norm_eq_zero.1 h0
    have hab : a.val - b.val = 0 := by
      rw [← gs_eq h (a.val - b.val), hs0, map_zero]
    cases a; cases b
    exact congrArg SplitBanach.mk (sub_eq_zero.1 hab)
  dist_eq _ _ := rfl

instance : Module ℝ (SplitBanach s g h) where
  smul r a := ⟨r • a.val⟩
  one_smul a := by cases a; exact congrArg SplitBanach.mk (one_smul _ _)
  mul_smul r t a := by cases a; exact congrArg SplitBanach.mk (mul_smul _ _ _)
  smul_zero r := congrArg SplitBanach.mk (smul_zero r)
  smul_add r a b := by cases a; cases b; exact congrArg SplitBanach.mk (smul_add r _ _)
  add_smul r t a := by cases a; exact congrArg SplitBanach.mk (add_smul r t _)
  zero_smul a := by cases a; exact congrArg SplitBanach.mk (zero_smul ℝ _)

instance : NormedSpace ℝ (SplitBanach s g h) where
  norm_smul_le r a := by
    show ‖s (r • a.val)‖ ≤ ‖r‖ * ‖s a.val‖
    rw [_root_.map_smul, norm_smul]

/-- Canonical continuous linear equivalence `E ≃L[ℝ] SplitBanach s g h` with `‖equiv x‖ = ‖s x‖`. -/
def equiv : E ≃L[ℝ] SplitBanach s g h :=
  LinearEquiv.toContinuousLinearEquivOfBounds
    ({ toFun := SplitBanach.mk
       invFun := SplitBanach.val
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : E ≃ₗ[ℝ] SplitBanach s g h)
    ‖s‖ ‖g‖
    (fun x => s.le_opNorm x)
    (fun a => by
      have h1 := g.le_opNorm (s a.val)
      rwa [gs_eq h] at h1)

theorem norm_equiv (x : E) : ‖(equiv (s := s) (g := g) (h := h)) x‖ = ‖s x‖ := rfl

theorem norm_val_le (a : SplitBanach s g h) : ‖a.val‖ ≤ ‖g‖ * ‖a‖ := by
  have h1 := g.le_opNorm (s a.val)
  rwa [gs_eq h] at h1

instance [CompleteSpace E] : CompleteSpace (SplitBanach s g h) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hv : CauchySeq (fun n => (u n).val) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    have hgpos : 0 < ‖g‖ + 1 := by positivity
    obtain ⟨N, hN⟩ := hu (ε / (‖g‖ + 1)) (div_pos hε hgpos)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hmn : dist (u m) (u n) < ε / (‖g‖ + 1) := hN m hm n hn
    have hstep : ‖(u m).val - (u n).val‖ ≤ ‖g‖ * dist (u m) (u n) := by
      have h1 := norm_val_le (s := s) (g := g) (h := h) (u m - u n)
      simpa only [dist_eq_norm] using h1
    rw [dist_eq_norm]
    calc ‖(u m).val - (u n).val‖
        ≤ ‖g‖ * dist (u m) (u n) := hstep
      _ ≤ (‖g‖ + 1) * dist (u m) (u n) := by nlinarith [dist_nonneg (x := u m) (y := u n)]
      _ < (‖g‖ + 1) * (ε / (‖g‖ + 1)) := by exact mul_lt_mul_of_pos_left hmn hgpos
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hgpos)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hv
  refine ⟨⟨x⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hx ⊢
  intro ε hε
  have hspos : 0 < ‖s‖ + 1 := by positivity
  obtain ⟨N, hN⟩ := hx (ε / (‖s‖ + 1)) (div_pos hε hspos)
  refine ⟨N, fun n hn => ?_⟩
  have hn' : dist (u n).val x < ε / (‖s‖ + 1) := hN n hn
  have hstep : dist (u n) ⟨x⟩ ≤ ‖s‖ * dist (u n).val x := by
    rw [dist_eq_norm, dist_eq_norm]
    exact s.le_opNorm _
  calc dist (u n) ⟨x⟩
      ≤ ‖s‖ * dist (u n).val x := hstep
    _ ≤ (‖s‖ + 1) * dist (u n).val x := by nlinarith [dist_nonneg (x := (u n).val) (y := x)]
    _ < (‖s‖ + 1) * (ε / (‖s‖ + 1)) := by exact mul_lt_mul_of_pos_left hn' hspos
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hspos)

end SplitBanach

end SplitBanach

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

end
