import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Ends
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.DiscSmoothHelpers
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel.Transport

/-!
# Annulus Sobolev Pullback from Cylindrical Strips

Transfers `IsChartSobolevVec` from an open cylindrical strip `{y | a < y 1 ∧ y 1 < b}`
to an open concentric annulus `{z | exp (-s₂) < ‖z‖ ∧ ‖z‖ < exp (-s₁)}` (`a < s₁ < s₂ < b`)
via the two slit-plane logarithm charts and `Cokernel.transport`.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open MeasureTheory Set Topology Filter
open scoped ContDiff

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcMem

lemma endExpArg_discLogInvCLM (w : ℂ) : endExpArg (discLogInvCLM w) = w := by
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  apply Complex.ext
  · rw [endExpArg_re]
    simp only [discLogInvCLM, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
      Complex.imCLM_apply, Complex.reCLM_apply, PiLp.add_apply, PiLp.smul_apply,
      planeDir, EuclideanSpace.single_apply, smul_eq_mul]
    simp
  · rw [endExpArg_im]
    simp only [discLogInvCLM, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
      Complex.imCLM_apply, Complex.reCLM_apply, PiLp.add_apply, PiLp.smul_apply,
      planeDir, EuclideanSpace.single_apply, smul_eq_mul]
    simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, Fin.zero_eq_one_iff, OfNat.zero_ne_ofNat,
      mul_zero, add_zero, mul_one]
    field_simp [hpi]

lemma discLogInvCLM_endExpArg (y : PlaneCoord) : discLogInvCLM (endExpArg y) = y := by
  exact endExpArg_bijective.1 (endExpArg_discLogInvCLM (endExpArg y))

lemma endExpArg_planeDir_zero :
    endExpArg (planeDir 0) = -(2 * Real.pi : ℂ) * Complex.I := by
  apply Complex.ext
  · rw [endExpArg_re]
    simp [planeDir, EuclideanSpace.single_apply]
  · rw [endExpArg_im]
    simp [planeDir, EuclideanSpace.single_apply]

lemma exp_mem_slitPlane_of_abs_im_lt_pi {w : ℂ} (hlo : -Real.pi < w.im) (hhi : w.im < Real.pi) :
    Complex.exp w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hsin : Real.sin w.im = 0
  · left
    rw [Complex.exp_re]
    have h0 : w.im = 0 := by
      rcases Real.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
      have hk0 : k = 0 := by
        have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
        have hlt1 : (-1 : ℝ) < k := by nlinarith
        have hlt2 : (k : ℝ) < 1 := by nlinarith
        have h1 : (-1 : ℤ) < k := by exact_mod_cast hlt1
        have h2 : k < (1 : ℤ) := by exact_mod_cast hlt2
        omega
      subst hk0; simp at hk; exact hk.symm
    rw [h0, Real.cos_zero, mul_one]
    exact Real.exp_pos _
  · right
    rw [Complex.exp_im]
    exact mul_ne_zero (Real.exp_pos _).ne' hsin

lemma mem_slitPlane_or_neg {w : ℂ} (hw : w ≠ 0) :
    w ∈ Complex.slitPlane ∨ -w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, Complex.mem_slitPlane_iff]
  by_cases him : w.im = 0
  · have hre : w.re ≠ 0 := fun h => hw (Complex.ext h him)
    rcases lt_or_gt_of_ne hre with hlt | hgt
    · right; left; simp [hlt]
    · left; left; exact hgt
  · left; right; exact him

/-- Pullback of `IsChartSobolevVec` from a bounded open cylindrical rectangle
`{-1 < y 0 < 1 ∧ a < y 1 < b}` to a strictly smaller open annulus
`{z | exp (-s₂) < ‖z‖ ∧ ‖z‖ < exp (-s₁)}` via `endToDisc`. -/
theorem isChartSobolevVec_annulus_of_rect {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {a b s₁ s₂ : ℝ} (ha : a < s₁) (hs : s₁ < s₂) (hb : s₂ < b)
    {f g : PlaneCoord → ι → ℝ}
    (hf : IsChartSobolevVec {y : PlaneCoord | -1 < y 0 ∧ y 0 < 1 ∧ a < y 1 ∧ y 1 < b} k 2 f)
    (hfg : ∀ y : PlaneCoord, a < y 1 → y 1 < b → g (endToDisc y) = f y) :
    IsChartSobolevVec {z : PlaneCoord | Real.exp (-s₂) < ‖z‖ ∧ ‖z‖ < Real.exp (-s₁)} k 2 g := by
  let U : Set PlaneCoord := {z : PlaneCoord | Real.exp (-s₂) < ‖z‖ ∧ ‖z‖ < Real.exp (-s₁)}
  let V' : Set PlaneCoord := {y : PlaneCoord | -1 < y 0 ∧ y 0 < 1 ∧ a < y 1 ∧ y 1 < b}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hU_comp : IsCompact (closure U) := by
    have hsub : U ⊆ Metric.closedBall (0 : PlaneCoord) (Real.exp (-s₁)) := fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_lt hz.2
    exact (isCompact_closedBall (0 : PlaneCoord) (Real.exp (-s₁))).of_isClosed_subset
      isClosed_closure (closure_minimal hsub (isCompact_closedBall (0 : PlaneCoord) (Real.exp (-s₁))).isClosed)
  have hV'_open : IsOpen V' := by
    have h0 : Continuous (fun y : PlaneCoord => y 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
    have h1 : Continuous (fun y : PlaneCoord => y 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
    exact (isOpen_lt continuous_const h0).inter
      ((isOpen_lt h0 continuous_const).inter
        ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)))
  let Ω : Bool → Set PlaneCoord := fun j =>
    {z : PlaneCoord | Real.exp (-b) < ‖z‖ ∧ ‖z‖ < Real.exp (-a) ∧
      (if j then planeToC z else -planeToC z) ∈ Complex.slitPlane}
  have hΩ_open : ∀ j, IsOpen (Ω j) := fun j => by
    have h1 : IsOpen {z : PlaneCoord | Real.exp (-b) < ‖z‖} :=
      isOpen_lt continuous_const continuous_norm
    have h2 : IsOpen {z : PlaneCoord | ‖z‖ < Real.exp (-a)} :=
      isOpen_lt continuous_norm continuous_const
    have h3 : IsOpen {z : PlaneCoord | (if j then planeToC z else -planeToC z) ∈ Complex.slitPlane} := by
      cases j
      · exact Complex.isOpen_slitPlane.preimage planeToC.continuous.neg
      · exact Complex.isOpen_slitPlane.preimage planeToC.continuous
    exact h1.inter (h2.inter h3)
  have hcov : closure U ⊆ ⋃ j : Bool, Ω j := by
    intro z hz
    have hcl : Real.exp (-s₂) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp (-s₁) := by
      have hsub : U ⊆ {w : PlaneCoord | Real.exp (-s₂) ≤ ‖w‖ ∧ ‖w‖ ≤ Real.exp (-s₁)} :=
        fun w hw => ⟨le_of_lt hw.1, le_of_lt hw.2⟩
      have hclosed : IsClosed {w : PlaneCoord | Real.exp (-s₂) ≤ ‖w‖ ∧ ‖w‖ ≤ Real.exp (-s₁)} :=
        (isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)
      exact closure_minimal hsub hclosed hz
    have hlo : Real.exp (-b) < ‖z‖ :=
      lt_of_lt_of_le (Real.exp_lt_exp.mpr (by linarith)) hcl.1
    have hhi : ‖z‖ < Real.exp (-a) :=
      lt_of_le_of_lt hcl.2 (Real.exp_lt_exp.mpr (by linarith))
    have hne : planeToC z ≠ 0 := by
      intro h0
      have hnz : ‖z‖ = 0 := by rw [← norm_planeToC, h0, norm_zero]
      linarith [Real.exp_pos (-b)]
    rcases mem_slitPlane_or_neg hne with hpos | hneg
    · exact Set.mem_iUnion.mpr ⟨true, hlo, hhi, hpos⟩
    · exact Set.mem_iUnion.mpr ⟨false, hlo, hhi, hneg⟩
  let Φ : Bool → PlaneCoord → PlaneCoord := fun j z =>
    if j then discLogInvCLM (Complex.log (planeToC z))
    else discLogInvCLM (Complex.log (-planeToC z)) + (1 / 2 : ℝ) • planeDir 0
  have hΦ_sm : ∀ j (r : ℕ), ContDiffOn ℝ r (Φ j) (Ω j) := fun j r => by
    have hinf : ContDiffOn ℝ ∞ (Φ j) (Ω j) := by
      cases j
      · intro z hz
        have hslit : -planeToC z ∈ Complex.slitPlane := hz.2.2
        have hlog : ContDiffAt ℝ ∞ Complex.log (-planeToC z) :=
          (Complex.contDiffAt_log hslit).restrict_scalars ℝ
        have hneg : ContDiffAt ℝ ∞ (fun w : PlaneCoord => -planeToC w) z :=
          planeToC.contDiff.contDiffAt.neg
        have hlog' : ContDiffAt ℝ ∞ (fun w => Complex.log (-planeToC w)) z :=
          ContDiffAt.comp (g := Complex.log) z hlog hneg
        have h1 : ContDiffAt ℝ ∞ (fun w => discLogInvCLM (Complex.log (-planeToC w))) z :=
          discLogInvCLM.contDiff.contDiffAt.comp z hlog'
        exact (h1.add contDiffAt_const).contDiffWithinAt
      · intro z hz
        have hslit : planeToC z ∈ Complex.slitPlane := hz.2.2
        have hlog : ContDiffAt ℝ ∞ Complex.log (planeToC z) :=
          (Complex.contDiffAt_log hslit).restrict_scalars ℝ
        have hlog' : ContDiffAt ℝ ∞ (fun w => Complex.log (planeToC w)) z :=
          ContDiffAt.comp (g := Complex.log) z hlog planeToC.contDiff.contDiffAt
        have h1 : ContDiffAt ℝ ∞ (fun w => discLogInvCLM (Complex.log (planeToC w))) z :=
          discLogInvCLM.contDiff.contDiffAt.comp z hlog'
        exact h1.contDiffWithinAt
    exact hinf.of_le (by exact_mod_cast le_top)
  have hend_Φ : ∀ j, ∀ z ∈ Ω j, endToDisc (Φ j z) = z := fun j z hz => by
    have hne : planeToC z ≠ 0 := by
      intro h0
      have hnz : ‖z‖ = 0 := by rw [← norm_planeToC, h0, norm_zero]
      linarith [Real.exp_pos (-b), hz.1]
    apply planeToC.injective
    rw [planeToC_endToDisc_eq_exp]
    cases j
    · simp only [Φ, Bool.false_eq_true, ↓reduceIte, map_add, ContinuousLinearMap.map_smul,
        endExpArg_discLogInvCLM, endExpArg_planeDir_zero, Complex.exp_add]
      rw [Complex.exp_log (neg_ne_zero.mpr hne)]
      have hexp_half : Complex.exp ((1 / 2 : ℝ) • (-(2 * Real.pi : ℂ) * Complex.I)) = -1 := by
        have harg : (1 / 2 : ℝ) • (-(2 * Real.pi : ℂ) * Complex.I) = -(Real.pi * Complex.I) := by
          simp only [Complex.real_smul]
          push_cast; ring
        rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]
        norm_num
      rw [hexp_half]; ring
    · simp only [Φ, ↓reduceIte, endExpArg_discLogInvCLM]
      exact Complex.exp_log hne
  have hm : ∀ j, MapsTo (Φ j) (Ω j) V' := fun j z hz => by
    have hnorm : Real.exp (- (Φ j z) 1) = ‖z‖ := by
      rw [← norm_endToDisc, hend_Φ j z hz]
    have h1 : Real.exp (-b) < Real.exp (-(Φ j z) 1) := by rw [hnorm]; exact hz.1
    have h2 : Real.exp (-(Φ j z) 1) < Real.exp (-a) := by rw [hnorm]; exact hz.2.1
    have h1' : a < (Φ j z) 1 := by linarith [Real.exp_lt_exp.mp h2]
    have h2' : (Φ j z) 1 < b := by linarith [Real.exp_lt_exp.mp h1]
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have h0_bounds : -1 < (Φ j z) 0 ∧ (Φ j z) 0 < 1 := by
      cases j
      · have h0 : (Φ false z) 0 = -(planeToC (-z)).arg / (2 * Real.pi) + 1 / 2 := by
          simp only [Φ, Bool.false_eq_true, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply,
            discLogInvCLM, ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
            ContinuousLinearMap.smul_apply, Complex.imCLM_apply, Complex.reCLM_apply,
            planeDir, EuclideanSpace.single_apply, Fin.zero_eta, Fin.mk_one,
            Fin.zero_eq_one_iff, OfNat.zero_ne_ofNat, smul_eq_mul, mul_zero, add_zero, mul_one,
            Complex.log_im, map_neg]
          norm_num; ring
        have harg_gt : -Real.pi < (planeToC (-z)).arg := Complex.neg_pi_lt_arg (planeToC (-z))
        have harg_le : (planeToC (-z)).arg ≤ Real.pi := Complex.arg_le_pi (planeToC (-z))
        rw [h0]
        constructor
        · have : -(planeToC (-z)).arg / (2 * Real.pi) ≥ -(1 / 2 : ℝ) := by
            rw [ge_iff_le, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]; linarith
          linarith
        · have : -(planeToC (-z)).arg / (2 * Real.pi) < 1 / 2 := by
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]; linarith
          linarith
      · have h0 : (Φ true z) 0 = -(planeToC z).arg / (2 * Real.pi) := by
          simp only [Φ, ↓reduceIte, discLogInvCLM, ContinuousLinearMap.add_apply,
            ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
            Complex.imCLM_apply, Complex.reCLM_apply, PiLp.add_apply, PiLp.smul_apply,
            planeDir, EuclideanSpace.single_apply, Fin.zero_eta, Fin.mk_one,
            Fin.zero_eq_one_iff, OfNat.zero_ne_ofNat, smul_eq_mul, mul_zero, add_zero, mul_one,
            Complex.log_im]
          norm_num; ring
        have harg_gt : -Real.pi < (planeToC z).arg := Complex.neg_pi_lt_arg (planeToC z)
        have harg_le : (planeToC z).arg ≤ Real.pi := Complex.arg_le_pi (planeToC z)
        rw [h0]
        constructor
        · rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]; linarith
        · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]; linarith
    exact ⟨h0_bounds.1, h0_bounds.2, h1', h2'⟩
  have hopen_true : IsOpen (Φ true '' Ω true) := by
    have heq : Φ true '' Ω true =
        {y : PlaneCoord | -(1 / 2 : ℝ) < y 0 ∧ y 0 < 1 / 2 ∧ a < y 1 ∧ y 1 < b} := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hmemV : Φ true z ∈ V' := hm true hz
        refine ⟨?_, ?_, hmemV.2.2.1, hmemV.2.2.2⟩
        · have harg_lt : (planeToC z).arg < Real.pi := by
            have hle := Complex.arg_le_pi (planeToC z)
            refine lt_of_le_of_ne hle fun hpi => ?_
            have hslit : planeToC z ∈ Complex.slitPlane := hz.2.2
            rw [Complex.mem_slitPlane_iff] at hslit
            have h1 := Complex.arg_eq_pi_iff.mp hpi
            rcases hslit with hre | him
            · linarith [h1.1]
            · exact him h1.2
          have h0 : (Φ true z) 0 = -(planeToC z).arg / (2 * Real.pi) := by
            simp only [Φ, ↓reduceIte, discLogInvCLM, ContinuousLinearMap.add_apply,
              ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
              Complex.imCLM_apply, Complex.reCLM_apply, PiLp.add_apply, PiLp.smul_apply,
              planeDir, EuclideanSpace.single_apply, Fin.zero_eta, Fin.mk_one,
              Fin.zero_eq_one_iff, OfNat.zero_ne_ofNat, smul_eq_mul, mul_zero, add_zero, mul_one,
              Complex.log_im]
            norm_num; ring
          rw [h0]
          have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
          rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
          linarith
        · have harg_gt : -Real.pi < (planeToC z).arg := Complex.neg_pi_lt_arg (planeToC z)
          have h0 : (Φ true z) 0 = -(planeToC z).arg / (2 * Real.pi) := by
            simp only [Φ, ↓reduceIte, discLogInvCLM, ContinuousLinearMap.add_apply,
              ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
              Complex.imCLM_apply, Complex.reCLM_apply, PiLp.add_apply, PiLp.smul_apply,
              planeDir, EuclideanSpace.single_apply, Fin.zero_eta, Fin.mk_one,
              Fin.zero_eq_one_iff, OfNat.zero_ne_ofNat, smul_eq_mul, mul_zero, add_zero, mul_one,
              Complex.log_im]
            norm_num; ring
          rw [h0]
          have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
          linarith
      · rintro ⟨hy0lo, hy0hi, hy1lo, hy1hi⟩
        refine ⟨endToDisc y, ?_, ?_⟩
        · refine ⟨?_, ?_, ?_⟩
          · rw [norm_endToDisc]; exact Real.exp_lt_exp.mpr (by linarith)
          · rw [norm_endToDisc]; exact Real.exp_lt_exp.mpr (by linarith)
          · rw [planeToC_endToDisc_eq_exp]
            refine exp_mem_slitPlane_of_abs_im_lt_pi ?_ ?_
            · rw [endExpArg_im]; nlinarith [Real.pi_pos]
            · rw [endExpArg_im]; nlinarith [Real.pi_pos]
        · simp only [Φ, ↓reduceIte, planeToC_endToDisc_eq_exp]
          rw [Complex.log_exp (by rw [endExpArg_im]; nlinarith [Real.pi_pos])
            (by rw [endExpArg_im]; nlinarith [Real.pi_pos])]
          exact discLogInvCLM_endExpArg y
    rw [heq]
    have hp0 : Continuous (fun y : PlaneCoord => y 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
    have hp1 : Continuous (fun y : PlaneCoord => y 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
    exact (isOpen_lt continuous_const hp0).inter
      ((isOpen_lt hp0 continuous_const).inter
        ((isOpen_lt continuous_const hp1).inter (isOpen_lt hp1 continuous_const)))
  have htr := ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel.transport
    (κ := Bool) (ι := ι) k U hU_open hU_comp Ω hΩ_open hcov Φ hΦ_sm (fun j => by
      refine ⟨?_, endToDisc, fun r => endToDisc_contDiff.contDiffOn.of_le (by exact_mod_cast le_top), hend_Φ j⟩
      cases j
      · have himg : Φ false '' Ω false =
            (fun y : PlaneCoord => y + (1 / 2 : ℝ) • planeDir 0) '' (Φ true '' Ω true) := by
          ext y
          constructor
          · rintro ⟨z, hz, rfl⟩
            refine ⟨Φ true (-z), ⟨-z, ?_, rfl⟩, ?_⟩
            · refine ⟨by simpa using hz.1, by simpa using hz.2.1, ?_⟩
              simpa [map_neg] using hz.2.2
            · simp [Φ, map_neg]
          · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩
            refine ⟨-z, ?_, ?_⟩
            · refine ⟨by simpa using hz.1, by simpa using hz.2.1, ?_⟩
              simpa [map_neg] using hz.2.2
            · simp [Φ, map_neg]
        rw [himg]
        exact (Homeomorph.addRight ((1 / 2 : ℝ) • planeDir 0)).isOpenMap _ hopen_true
      · exact hopen_true)
    (fun _ => V') (fun _ => hV'_open) hm (fun _ _ => (1 : Matrix ι ι ℝ))
    (fun _ _ => contDiffOn_const)
  rcases htr with ⟨_, _, htr_apply⟩
  refine (htr_apply (fun _ => f) (fun _ => hf) g (fun j => ?_)).1
  refine (ae_restrict_iff' (hΩ_open j).measurableSet).mpr (Filter.Eventually.of_forall fun z hz => ?_)
  simp only [Matrix.one_mulVec]
  have hmem : Φ j z ∈ V' := hm j hz
  rw [← hfg (Φ j z) hmem.2.2.1 hmem.2.2.2, hend_Φ j z hz]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcMem
