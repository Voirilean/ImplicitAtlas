import ImplicitAtlas.Specs.Full.EL.FloerSectionModels
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.Map
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.SobolevHelpers
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck.ShiftL2
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Seminorm.Basic

/-!
# Uniform weighted Sobolev tail estimates for `XT3_FA2_HOFER_GLUE_INDEP_TUBE_CTRL_ANAL`

Provides uniform-in-shift estimates on `floerTailNorm k δ N`:
1. `floerTailNorm_shift_le`: axial shift `y ↦ f (y + !₂[0, -s₀])` scales `floerTailNorm` by
   `Real.exp (δ * s₀)`.
2. `floerTailNorm_extend_left`: if `f` vanishes on `y 1 < M + ε` (`ε > 0`, `N ≤ M`), then
   `floerTailNorm k δ N f ≤ floerTailNorm k δ M f`.
3. `floerTailNorm_smul_axis_le`: multiplying a tail by a smooth 1D axial function `φ(y 1)` with
   `∀ j ≤ k, |iteratedDeriv j φ s| ≤ M_φ` multiplies `floerTailNorm k δ N` by a constant depending
   only on `k` and `M_φ` (independent of `N`, `δ`, and shifts of `φ`).
4. `floerTailNorm_reflect_shift_le`: axial reflection-shift `y ↦ f !₂[y 0, 2 * L - y 1]`
   supported on `y 1 < B` scales `floerTailNorm` by `Real.exp (2 * δ * (B - L))`.
5. `floerTailNorm_tendsto_zero`: for any fixed `IsFloerTail k δ N f`, `floerTailNorm k δ R f → 0`
   as `R → ∞`, and likewise for shifted cutoffs `floerCut (y 1 - R) • f` and compactly supported
   windows `ψ (y 1 - L) • f`.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
  (measurableSet_endPeriod')
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped ENNReal ContDiff

/-! ### 1. Basic `floerTailNorm` helpers -/

section BasicTail

theorem floerTailNorm_nonneg {n k : ℕ} {δ N : ℝ} {f : PlaneCoord → Fin n → ℝ} :
    0 ≤ floerTailNorm k δ N f :=
  ENNReal.toReal_nonneg

theorem floerTailNorm_le_of_jetPow_le {n k : ℕ} {δ N : ℝ} {f : PlaneCoord → Fin n → ℝ}
    {C : ℝ} (hC : 0 ≤ C) {G : Fin n → ℕ × ℕ → PlaneCoord → ℝ}
    (hG : FloerTailJet k N f G) (hpow : floerTailJetPow k δ N G ≤ ENNReal.ofReal (C ^ 2)) :
    floerTailNorm k δ N f ≤ C := by
  unfold floerTailNorm
  have h1 : (⨅ G', ⨅ (_ : FloerTailJet k N f G'), floerTailJetPow k δ N G') ≤
      ENNReal.ofReal (C ^ 2) :=
    (iInf₂_le G hG).trans hpow
  have h2 : (⨅ G', ⨅ (_ : FloerTailJet k N f G'), floerTailJetPow k δ N G') ^ (1 / (2 : ℝ)) ≤
      (ENNReal.ofReal (C ^ 2)) ^ (1 / (2 : ℝ)) :=
    ENNReal.rpow_le_rpow h1 (by norm_num)
  have h3 : (ENNReal.ofReal (C ^ 2)) ^ (1 / (2 : ℝ)) = ENNReal.ofReal C := by
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg C) (by norm_num),
      show (C ^ 2 : ℝ) ^ (1 / (2 : ℝ)) = Real.sqrt (C ^ 2) by rw [Real.sqrt_eq_rpow],
      Real.sqrt_sq hC]
  rw [h3] at h2
  have h4 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
  rwa [ENNReal.toReal_ofReal hC] at h4

theorem exists_jet_close_floerTailNorm {n k : ℕ} {δ N : ℝ} {f : PlaneCoord → Fin n → ℝ}
    (hf : IsFloerTail k δ N f) {ε : ℝ} (hε : 0 < ε) :
    ∃ G, FloerTailJet k N f G ∧
      floerTailJetPow k δ N G ≤ ENNReal.ofReal ((floerTailNorm k δ N f + ε) ^ 2) := by
  set I := ⨅ G', ⨅ (_ : FloerTailJet k N f G'), floerTailJetPow k δ N G' with hI
  obtain ⟨G₀, hG₀, hlt₀⟩ := hf
  have hI_lt : I < ⊤ := lt_of_le_of_lt (iInf₂_le G₀ hG₀) hlt₀
  have hI_eq : I = ENNReal.ofReal ((floerTailNorm k δ N f) ^ 2) := by
    unfold floerTailNorm
    rw [← hI]
    have hrt : I ^ (1 / (2 : ℝ)) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hI_lt.ne
    rw [show (I ^ (1 / (2 : ℝ))).toReal ^ 2 = (I ^ (1 / (2 : ℝ))).toReal ^ (2 : ℝ) by norm_cast,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
      ENNReal.ofReal_toReal hrt, ← ENNReal.rpow_mul]
    norm_num
  have hstrict : I < ENNReal.ofReal ((floerTailNorm k δ N f + ε) ^ 2) := by
    rw [hI_eq]
    have hnn := floerTailNorm_nonneg (n := n) (k := k) (δ := δ) (N := N) (f := f)
    refine (ENNReal.ofReal_lt_ofReal_iff (by nlinarith)).2 ?_
    nlinarith
  have hnot : ¬ ∀ G, ∀ _ : FloerTailJet k N f G,
      ENNReal.ofReal ((floerTailNorm k δ N f + ε) ^ 2) ≤ floerTailJetPow k δ N G := by
    intro hall
    have hle : ENNReal.ofReal ((floerTailNorm k δ N f + ε) ^ 2) ≤ I := le_iInf₂ hall
    exact not_lt_of_ge hle hstrict
  push_neg at hnot
  obtain ⟨G, hG, hGlt⟩ := hnot
  exact ⟨G, hG, hGlt.le⟩

theorem floerTailNorm_le_of_forall_jet {n₁ n₂ k : ℕ} {δ N₁ N₂ C : ℝ} (hC : 0 ≤ C)
    {f₁ : PlaneCoord → Fin n₁ → ℝ} {f₂ : PlaneCoord → Fin n₂ → ℝ}
    (hf₁ : IsFloerTail k δ N₁ f₁)
    (hmap : ∀ G₁, FloerTailJet k N₁ f₁ G₁ → floerTailJetPow k δ N₁ G₁ < ⊤ →
      ∃ G₂, FloerTailJet k N₂ f₂ G₂ ∧
        floerTailJetPow k δ N₂ G₂ ≤ ENNReal.ofReal (C ^ 2) * floerTailJetPow k δ N₁ G₁) :
    IsFloerTail k δ N₂ f₂ ∧ floerTailNorm k δ N₂ f₂ ≤ C * floerTailNorm k δ N₁ f₁ := by
  have ⟨G₀, hG₀, hlt₀⟩ := hf₁
  obtain ⟨G₂₀, hG₂₀, hle₂₀⟩ := hmap G₀ hG₀ hlt₀
  have hf₂ : IsFloerTail k δ N₂ f₂ :=
    ⟨G₂₀, hG₂₀, lt_of_le_of_lt hle₂₀ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt₀)⟩
  refine ⟨hf₂, le_of_forall_pos_le_add fun ε hε => ?_⟩
  by_cases hC0 : C = 0
  · subst hC0
    simp only [zero_mul, zero_add]
    have hpow0 : floerTailJetPow k δ N₂ G₂₀ ≤ ENNReal.ofReal (0 ^ 2) := by
      simpa using hle₂₀
    exact (floerTailNorm_le_of_jetPow_le le_rfl hG₂₀ hpow0).trans hε.le
  · have hCp : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    obtain ⟨G₁, hG₁, hle₁⟩ := exists_jet_close_floerTailNorm hf₁ (div_pos hε hCp)
    have hlt₁ : floerTailJetPow k δ N₁ G₁ < ⊤ := lt_of_le_of_lt hle₁ ENNReal.ofReal_lt_top
    obtain ⟨G₂, hG₂, hle₂⟩ := hmap G₁ hG₁ hlt₁
    have hbound : floerTailJetPow k δ N₂ G₂ ≤
        ENNReal.ofReal ((C * floerTailNorm k δ N₁ f₁ + ε) ^ 2) := by
      refine hle₂.trans ((mul_le_mul_left' hle₁ _).trans_eq ?_)
      rw [← ENNReal.ofReal_mul (sq_nonneg C)]
      congr 1
      field_simp [hCp.ne']
      ring
    have hnn := floerTailNorm_nonneg (n := n₁) (k := k) (δ := δ) (N := N₁) (f := f₁)
    exact floerTailNorm_le_of_jetPow_le (by nlinarith) hG₂ hbound

end BasicTail

/-! ### 2. Axial shift estimate for `floerTailNorm` -/

section AxialShift

theorem isOpen_endStrip' (N : ℝ) : IsOpen (endStrip N) :=
  isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous

private theorem measurePreserving_add_restrict' (U : Set PlaneCoord) (v : PlaneCoord) :
    MeasurePreserving (fun y : PlaneCoord => y + v) (volume.restrict U)
      (volume.restrict ((fun y : PlaneCoord => y + v) '' U)) := by
  have hmp : MeasurePreserving (fun y : PlaneCoord => y + v) volume volume :=
    measurePreserving_add_right volume v
  have hme : MeasurableEmbedding (fun y : PlaneCoord => y + v) :=
    (Homeomorph.addRight v).measurableEmbedding
  have hpre : (fun y : PlaneCoord => y + v) ⁻¹' ((fun y : PlaneCoord => y + v) '' U) = U :=
    Set.preimage_image_eq U (add_left_injective v)
  have hres := hmp.restrict_preimage_emb hme ((fun y : PlaneCoord => y + v) '' U)
  rwa [hpre] at hres

/-- Axial shift `y ↦ f (y + !₂[0, -s₀])` scales `floerTailNorm` by `Real.exp (δ * s₀)` whenever
`N + s₀ ≤ M` (works for both `s₀ ≥ 0` and `s₀ ≤ 0`). -/
theorem floerTailNorm_shift_le {n k : ℕ} {δ N M s₀ : ℝ}
    (hNM : N + s₀ ≤ M) {f : PlaneCoord → Fin n → ℝ}
    (hf : IsFloerTail k δ N f) :
    IsFloerTail k δ M (fun y => f (y + !₂[0, -s₀])) ∧
    floerTailNorm k δ M (fun y => f (y + !₂[0, -s₀])) ≤
      Real.exp (δ * s₀) * floerTailNorm k δ N f := by
  let v : PlaneCoord := !₂[0, -s₀]
  have him : (fun y : PlaneCoord => y + v) '' endStrip M = endStrip (M - s₀) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hv1 : v 1 = -s₀ := by simp [v]
      have h1 : (y + v) 1 = y 1 - s₀ := by simp [hv1]; ring
      change M - s₀ < (y + v) 1
      rw [h1]; linarith [show M < y 1 from hy]
    · intro hx
      refine ⟨x - v, ?_, sub_add_cancel x v⟩
      have hv1 : v 1 = -s₀ := by simp [v]
      have h1 : (x - v) 1 = x 1 + s₀ := by simp [hv1]
      change M < (x - v) 1
      rw [h1]; linarith [show M - s₀ < x 1 from hx]
  have hsub_strip : endStrip (M - s₀) ⊆ endStrip N := fun x hx => by
    change N < x 1; linarith [show M - s₀ < x 1 from hx]
  have hmp : MeasurePreserving (fun y : PlaneCoord => y + v) volume volume :=
    measurePreserving_add_right volume v
  have hme : MeasurableEmbedding (fun y : PlaneCoord => y + v) :=
    (Homeomorph.addRight v).measurableEmbedding
  have hres_strip : MeasurePreserving (fun y : PlaneCoord => y + v) (volume.restrict (endStrip M))
      (volume.restrict (endStrip (M - s₀))) := by
    rw [← him]; exact measurePreserving_add_restrict' (endStrip M) v
  have hpre_per : (fun y : PlaneCoord => y + v) ⁻¹' endPeriod (M - s₀) = endPeriod M := by
    ext y
    have hv0 : v 0 = 0 := by simp [v]
    have hv1 : v 1 = -s₀ := by simp [v]
    simp only [Set.mem_preimage, endPeriod, Set.mem_setOf_eq, PiLp.add_apply, hv0, hv1, add_zero]
    constructor
    · rintro ⟨h0, h1, h2⟩; exact ⟨h0, h1, by linarith⟩
    · rintro ⟨h0, h1, h2⟩; exact ⟨h0, h1, by linarith⟩
  have hsub_per : endPeriod (M - s₀) ⊆ endPeriod N := fun x hx =>
    ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩
  refine floerTailNorm_le_of_forall_jet (Real.exp_pos _).le hf fun G hG _ => ?_
  refine ⟨fun i ab y => G i ab (y + v), fun i ab hab => ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · have hw_sub : chartWeakDerivMulti (endStrip (M - s₀)) ab (fun y => f y i) (G i ab) :=
        ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_restrict
          (isOpen_endStrip' (M - s₀)) (isOpen_endStrip' N) hsub_strip _ _ _ (hG i ab hab).1
      rw [← him] at hw_sub
      exact chartWeakDerivWord_comp_add_right _ hw_sub
    · intro y
      dsimp only
      have hcomm : y + planeDir 0 + v = (y + v) + planeDir 0 := by abel
      rw [hcomm]
      exact (hG i ab hab).2.1 (y + v)
    · exact ((hG i ab hab).2.2.mono_measure (Measure.restrict_mono hsub_strip le_rfl)).comp_quasiMeasurePreserving
        hres_strip.quasiMeasurePreserving
  · unfold floerTailJetPow
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ab _ => ?_
    have hfactor : ∀ y : PlaneCoord,
        ENNReal.ofReal ((G i ab (y + v)) ^ 2 * Real.exp (2 * δ * y 1)) =
          ENNReal.ofReal (Real.exp (δ * s₀) ^ 2) *
            ENNReal.ofReal ((G i ab (y + v)) ^ 2 * Real.exp (2 * δ * (y + v) 1)) := fun y => by
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      have hv1 : v 1 = -s₀ := by simp [v]
      have h1 : (y + v) 1 = y 1 - s₀ := by simp [hv1]; ring
      rw [h1, ← Real.exp_nat_mul]
      have hexp : Real.exp ((2 : ℕ) * (δ * s₀)) * Real.exp (2 * δ * (y 1 - s₀)) =
          Real.exp (2 * δ * y 1) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      nlinarith
    simp_rw [hfactor]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_left' ?_ _
    have hch := hmp.setLIntegral_comp_preimage_emb hme
      (fun z => ENNReal.ofReal ((G i ab z) ^ 2 * Real.exp (2 * δ * z 1))) (endPeriod (M - s₀))
    rw [hpre_per] at hch
    rw [hch]
    exact lintegral_mono_set hsub_per

end AxialShift

/-! ### 3. Extension of a tail vanishing on `y 1 < M + ε` -/

section ExtendLeft

/-- Smooth 1D cutoff `0` for `s ≤ a` and `1` for `s ≥ b` (with `a < b`). -/
def stepCutoff (a b s : ℝ) : ℝ :=
  Real.smoothTransition ((s - a) / (b - a))

theorem stepCutoff_contDiff (a b : ℝ) : ContDiff ℝ ∞ (stepCutoff a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (b - a))

theorem stepCutoff_eq_zero {a b s : ℝ} (hab : a < b) (hs : s ≤ a) : stepCutoff a b s = 0 := by
  unfold stepCutoff
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem stepCutoff_eq_one {a b s : ℝ} (hab : a < b) (hs : b ≤ s) : stepCutoff a b s = 1 := by
  unfold stepCutoff
  exact Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

private theorem word_zero_of_vanish {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) :
    ∀ (w : List PlaneCoord) {f g : PlaneCoord → ℝ},
      chartWeakDerivWord U w f g →
      (∀ y ∈ V, f y = 0) →
      g =ᵐ[volume.restrict V] 0
  | [], f, g, h, hf => by
    have hV_ae : f =ᵐ[volume.restrict V] g := ae_mono (Measure.restrict_mono hVU le_rfl) h
    filter_upwards [hV_ae, ae_restrict_mem hV.measurableSet] with y hy hyV
    rw [← hy, hf y hyV]; rfl
  | d :: w, _, g, ⟨m, hw, hd⟩, hf => by
    have hm0 : m =ᵐ[volume.restrict V] 0 := word_zero_of_vanish hU hV hVU w hw hf
    have hd_res : chartWeakDeriv V d m g := by
      refine ⟨hd.1.mono_set hVU, hd.2.1.mono_set hVU, fun φ hφ => ?_⟩
      have h1 := hd.2.2 φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hVU⟩
      have hL : (∫ x in V, m x * fderiv ℝ φ x d) = ∫ x in U, m x * fderiv ℝ φ x d := by
        rw [← integral_indicator hV.measurableSet, ← integral_indicator hU.measurableSet]
        congr 1; ext x
        by_cases hxV : x ∈ V
        · simp [Set.indicator_of_mem hxV, Set.indicator_of_mem (hVU hxV)]
        · have hxts : x ∉ tsupport φ := fun hmem => hxV (hφ.2.2 hmem)
          have h0 : fderiv ℝ φ x = 0 := by by_contra hne; exact hxts (support_fderiv_subset ℝ hne)
          rw [Set.indicator_of_not_mem hxV]
          exact (Set.indicator_apply_eq_zero.2 fun _ => by simp [h0]).symm
      have hR : (∫ x in V, g x * φ x) = ∫ x in U, g x * φ x := by
        rw [← integral_indicator hV.measurableSet, ← integral_indicator hU.measurableSet]
        congr 1; ext x
        by_cases hxV : x ∈ V
        · simp [Set.indicator_of_mem hxV, Set.indicator_of_mem (hVU hxV)]
        · have hxts : x ∉ tsupport φ := fun hmem => hxV (hφ.2.2 hmem)
          rw [Set.indicator_of_not_mem hxV]
          exact (Set.indicator_apply_eq_zero.2 fun _ => by simp [image_eq_zero_of_nmem_tsupport hxts]).symm
      rw [hL, hR]; exact h1
    have hd0 : chartWeakDeriv V d 0 0 :=
      ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun φ _ => by simp⟩
    have hd_zero_m : chartWeakDeriv V d 0 g :=
      FloerThickening.Bridge.weak_congr hV hd_res hm0 EventuallyEq.rfl
    exact FloerThickening.Bridge.weak_unique hV hd_zero_m hd0

private theorem chartWeakDeriv_extend_left {N M ε : ℝ} (hNM : N ≤ M) (hε : 0 < ε)
    {d : PlaneCoord} {f g : PlaneCoord → ℝ}
    (hfg : chartWeakDeriv (endStrip M) d f g)
    (hf0 : f =ᵐ[volume.restrict {y : PlaneCoord | M < y 1 ∧ y 1 < M + ε}] 0)
    (hg0 : g =ᵐ[volume.restrict {y : PlaneCoord | M < y 1 ∧ y 1 < M + ε}] 0) :
    chartWeakDeriv (endStrip N) d (fun y => if M < y 1 then f y else 0)
      (fun y => if M < y 1 then g y else 0) := by
  let fExt : PlaneCoord → ℝ := fun y => if M < y 1 then f y else 0
  let gExt : PlaneCoord → ℝ := fun y => if M < y 1 then g y else 0
  let V : Set PlaneCoord := {y : PlaneCoord | M < y 1 ∧ y 1 < M + ε}
  let W : Set PlaneCoord := {y : PlaneCoord | y 1 < M + ε}
  have hO_N : IsOpen (endStrip N) := isOpen_endStrip' N
  have hO_M : IsOpen (endStrip M) := isOpen_endStrip' M
  have hO_W : IsOpen W :=
    isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const
  have hsub_MN : endStrip M ⊆ endStrip N := fun y hy => lt_of_le_of_lt hNM hy
  have hO_V : IsOpen V := hO_M.inter hO_W
  have hExt_zero_W : ∀ {h : PlaneCoord → ℝ},
      h =ᵐ[volume.restrict V] 0 → (fun y => if M < y 1 then h y else 0) =ᵐ[volume.restrict W] 0 := by
    intro h hh
    have h1 : ∀ᵐ y ∂volume, y ∈ V → h y = 0 := by
      have hh' : ∀ᵐ y ∂volume.restrict V, h y = 0 := hh
      rwa [ae_restrict_iff' hO_V.measurableSet] at hh'
    change ∀ᵐ y ∂volume.restrict W, (if M < y 1 then h y else 0) = 0
    rw [ae_restrict_iff' hO_W.measurableSet]
    filter_upwards [h1] with y hy hyW
    by_cases hM : M < y 1
    · simp only [if_pos hM]; exact hy ⟨hM, hyW⟩
    · simp only [if_neg hM]
  have hfExt_W : fExt =ᵐ[volume.restrict W] 0 := hExt_zero_W hf0
  have hgExt_W : gExt =ᵐ[volume.restrict W] 0 := hExt_zero_W hg0
  have hloc_ext : ∀ {h : PlaneCoord → ℝ},
      LocallyIntegrableOn h (endStrip M) volume →
      (fun y => if M < y 1 then h y else 0) =ᵐ[volume.restrict W] 0 →
      LocallyIntegrableOn (fun y => if M < y 1 then h y else 0) (endStrip N) volume := by
    intro h hloc hW0 x _
    by_cases hxM : M < x 1
    · obtain ⟨s, hs, hint⟩ := hloc x hxM
      rw [nhdsWithin_eq_nhds.2 (hO_M.mem_nhds hxM)] at hs
      obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 hs
      obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.1 hO_M x hxM
      let r : ℝ := min r₁ r₂
      have hr : 0 < r := lt_min hr₁ hr₂
      refine ⟨Metric.ball x r, nhdsWithin_le_nhds (Metric.ball_mem_nhds x hr), ?_⟩
      have hsub_s : Metric.ball x r ⊆ s := (Metric.ball_subset_ball (min_le_left _ _)).trans hball₁
      have hsub_M : Metric.ball x r ⊆ endStrip M :=
        (Metric.ball_subset_ball (min_le_right _ _)).trans hball₂
      refine (hint.mono_set hsub_s).congr_fun (fun y hy => ?_) isOpen_ball.measurableSet
      exact (if_pos (hsub_M hy)).symm
    · have hxW : x ∈ W := by change x 1 < M + ε; linarith
      refine ⟨W, nhdsWithin_le_nhds (hO_W.mem_nhds hxW), ?_⟩
      exact (integrableOn_zero (μ := volume) (s := W)).congr hW0.symm
  have hloc_f : LocallyIntegrableOn fExt (endStrip N) volume := hloc_ext hfg.1 hfExt_W
  have hloc_g : LocallyIntegrableOn gExt (endStrip N) volume := hloc_ext hfg.2.1 hgExt_W
  refine ⟨hloc_f, hloc_g, fun φ hφ => ?_⟩
  let χ : PlaneCoord → ℝ := fun y => stepCutoff (M + ε / 3) (M + 2 * ε / 3) (y 1)
  have hχ_sm : ContDiff ℝ ∞ χ :=
    (stepCutoff_contDiff _ _).comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
  let φ₁ : PlaneCoord → ℝ := fun y => (1 - χ y) * φ y
  let φ₂ : PlaneCoord → ℝ := fun y => χ y * φ y
  have hφ_split : ∀ y, φ y = φ₁ y + φ₂ y := fun y => by dsimp only [φ₁, φ₂]; ring
  have hφ₁_sm : ∀ m : ℕ, ContDiff ℝ m φ₁ := fun m =>
    (contDiff_const.sub (hχ_sm.of_le (by exact_mod_cast le_top))).mul (hφ.1 m)
  have hφ₂_sm : ∀ m : ℕ, ContDiff ℝ m φ₂ := fun m =>
    (hχ_sm.of_le (by exact_mod_cast le_top)).mul (hφ.1 m)
  have hts₁ : tsupport φ₁ ⊆ tsupport φ :=
    closure_minimal (fun y hy => subset_closure fun h0 => hy (by simp [φ₁, h0])) isClosed_closure
  have hts₂ : tsupport φ₂ ⊆ tsupport φ :=
    closure_minimal (fun y hy => subset_closure fun h0 => hy (by simp [φ₂, h0])) isClosed_closure
  have hts₁_W : tsupport φ₁ ⊆ W := by
    have hsub : Function.support φ₁ ⊆ {y : PlaneCoord | y 1 ≤ M + 2 * ε / 3} := by
      intro y hy
      by_contra hgt
      simp only [Set.mem_setOf_eq, not_le] at hgt
      apply hy
      dsimp only [φ₁, χ]
      rw [stepCutoff_eq_one (by linarith) hgt.le, sub_self, zero_mul]
    have hcl : IsClosed {y : PlaneCoord | y 1 ≤ M + 2 * ε / 3} :=
      isClosed_le (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const
    exact (closure_minimal hsub hcl).trans fun y hy => by
      change y 1 < M + ε; linarith [show y 1 ≤ M + 2 * ε / 3 from hy]
  have hts₂_M : tsupport φ₂ ⊆ endStrip M := by
    have hsub : Function.support φ₂ ⊆ {y : PlaneCoord | M + ε / 3 ≤ y 1} := by
      intro y hy
      by_contra hlt
      simp only [Set.mem_setOf_eq, not_le] at hlt
      apply hy
      dsimp only [φ₂, χ]
      rw [stepCutoff_eq_zero (by linarith) hlt.le, zero_mul]
    have hcl : IsClosed {y : PlaneCoord | M + ε / 3 ≤ y 1} :=
      isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
    exact (closure_minimal hsub hcl).trans fun y hy => by
      change M < y 1; linarith [show M + ε / 3 ≤ y 1 from hy]
  have hφ₂_test : IsChartTestFunction (endStrip M) φ₂ :=
    ⟨hφ₂_sm, hφ.2.1.of_isClosed_subset isClosed_closure hts₂, hts₂_M⟩
  have hfd_split : ∀ y, fderiv ℝ φ y d = fderiv ℝ φ₁ y d + fderiv ℝ φ₂ y d := fun y => by
    have h1 := ((hφ₁_sm 1).differentiable le_rfl y).hasFDerivAt
    have h2 := ((hφ₂_sm 1).differentiable le_rfl y).hasFDerivAt
    have hsum : φ = fun z => φ₁ z + φ₂ z := funext hφ_split
    rw [hsum, (h1.add h2).fderiv, ContinuousLinearMap.add_apply]
  have hzero_outside : ∀ {ψ : PlaneCoord → ℝ}, (∀ m : ℕ, ContDiff ℝ m ψ) →
      ∀ y, y ∉ tsupport ψ → ψ y = 0 ∧ fderiv ℝ ψ y d = 0 := by
    intro ψ _ y hy
    refine ⟨image_eq_zero_of_nmem_tsupport hy, ?_⟩
    have h0 : fderiv ℝ ψ y = 0 := by by_contra hne; exact hy (support_fderiv_subset ℝ hne)
    rw [h0]; rfl
  have hi1 : IntegrableOn (fun y => fExt y * fderiv ℝ φ₁ y d) (endStrip N) volume :=
    Seminorm.integrableOn_mul_test hO_N hloc_f
      (((hφ₁_sm 1).continuous_fderiv le_rfl).clm_apply continuous_const)
      (hφ.2.1.of_isClosed_subset isClosed_closure hts₁) (hts₁.trans hφ.2.2)
      (fun y hy => (hzero_outside hφ₁_sm y hy).2)
  have hi2 : IntegrableOn (fun y => fExt y * fderiv ℝ φ₂ y d) (endStrip N) volume :=
    Seminorm.integrableOn_mul_test hO_N hloc_f
      (((hφ₂_sm 1).continuous_fderiv le_rfl).clm_apply continuous_const)
      (hφ.2.1.of_isClosed_subset isClosed_closure hts₂) (hts₂.trans hφ.2.2)
      (fun y hy => (hzero_outside hφ₂_sm y hy).2)
  have hj1 : IntegrableOn (fun y => gExt y * φ₁ y) (endStrip N) volume :=
    Seminorm.integrableOn_mul_test hO_N hloc_g (hφ₁_sm 1).continuous
      (hφ.2.1.of_isClosed_subset isClosed_closure hts₁) (hts₁.trans hφ.2.2)
      (fun y hy => (hzero_outside hφ₁_sm y hy).1)
  have hj2 : IntegrableOn (fun y => gExt y * φ₂ y) (endStrip N) volume :=
    Seminorm.integrableOn_mul_test hO_N hloc_g (hφ₂_sm 1).continuous
      (hφ.2.1.of_isClosed_subset isClosed_closure hts₂) (hts₂.trans hφ.2.2)
      (fun y hy => (hzero_outside hφ₂_sm y hy).1)
  have hL_split : (∫ y in endStrip N, fExt y * fderiv ℝ φ y d) =
      (∫ y in endStrip N, fExt y * fderiv ℝ φ₁ y d) +
      (∫ y in endStrip N, fExt y * fderiv ℝ φ₂ y d) := by
    rw [← integral_add hi1 hi2]
    exact setIntegral_congr_fun hO_N.measurableSet fun y _ => by rw [hfd_split y]; ring
  have hR_split : (∫ y in endStrip N, gExt y * φ y) =
      (∫ y in endStrip N, gExt y * φ₁ y) + (∫ y in endStrip N, gExt y * φ₂ y) := by
    rw [← integral_add hj1 hj2]
    exact setIntegral_congr_fun hO_N.measurableSet fun y _ => by rw [hφ_split y]; ring
  have hpart1_L : (∫ y in endStrip N, fExt y * fderiv ℝ φ₁ y d) = 0 := by
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    have hfW_all : ∀ᵐ y ∂volume, y ∈ W → fExt y = 0 := by
      have hfW' : ∀ᵐ y ∂volume.restrict W, fExt y = 0 := hfExt_W
      rwa [ae_restrict_iff' hO_W.measurableSet] at hfW'
    filter_upwards [hfW_all] with y hy _
    by_cases hmem : y ∈ tsupport φ₁
    · rw [hy (hts₁_W hmem), zero_mul]
    · rw [(hzero_outside hφ₁_sm y hmem).2, mul_zero]
  have hpart1_R : (∫ y in endStrip N, gExt y * φ₁ y) = 0 := by
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    have hgW_all : ∀ᵐ y ∂volume, y ∈ W → gExt y = 0 := by
      have hgW' : ∀ᵐ y ∂volume.restrict W, gExt y = 0 := hgExt_W
      rwa [ae_restrict_iff' hO_W.measurableSet] at hgW'
    filter_upwards [hgW_all] with y hy _
    by_cases hmem : y ∈ tsupport φ₁
    · rw [hy (hts₁_W hmem), zero_mul]
    · rw [(hzero_outside hφ₁_sm y hmem).1, mul_zero]
  have hpart2_L : (∫ y in endStrip N, fExt y * fderiv ℝ φ₂ y d) =
      ∫ y in endStrip M, f y * fderiv ℝ φ₂ y d := by
    rw [← integral_indicator hO_N.measurableSet, ← integral_indicator hO_M.measurableSet]
    congr 1; ext y
    by_cases hyM : y ∈ endStrip M
    · have hyM' : M < y 1 := hyM
      simp only [Set.indicator_of_mem (hsub_MN hyM), Set.indicator_of_mem hyM, fExt, if_pos hyM']
    · have hnm : y ∉ tsupport φ₂ := fun hmem => hyM (hts₂_M hmem)
      rw [Set.indicator_of_not_mem hyM]
      exact Set.indicator_apply_eq_zero.2 fun _ => by rw [(hzero_outside hφ₂_sm y hnm).2, mul_zero]
  have hpart2_R : (∫ y in endStrip N, gExt y * φ₂ y) = ∫ y in endStrip M, g y * φ₂ y := by
    rw [← integral_indicator hO_N.measurableSet, ← integral_indicator hO_M.measurableSet]
    congr 1; ext y
    by_cases hyM : y ∈ endStrip M
    · have hyM' : M < y 1 := hyM
      simp only [Set.indicator_of_mem (hsub_MN hyM), Set.indicator_of_mem hyM, gExt, if_pos hyM']
    · have hnm : y ∉ tsupport φ₂ := fun hmem => hyM (hts₂_M hmem)
      rw [Set.indicator_of_not_mem hyM]
      exact Set.indicator_apply_eq_zero.2 fun _ => by rw [(hzero_outside hφ₂_sm y hnm).1, mul_zero]
  rw [hL_split, hR_split, hpart1_L, hpart1_R, zero_add, zero_add, hpart2_L, hpart2_R]
  exact hfg.2.2 φ₂ hφ₂_test

private theorem word_extend_left {N M ε : ℝ} (hNM : N ≤ M) (hε : 0 < ε) :
    ∀ (w : List PlaneCoord) {f g : PlaneCoord → ℝ},
      chartWeakDerivWord (endStrip M) w f g →
      (∀ y : PlaneCoord, y 1 < M + ε → f y = 0) →
      chartWeakDerivWord (endStrip N) w f (fun y => if M < y 1 then g y else 0)
  | [], f, g, h, hf0 => by
    have hO_N : IsOpen (endStrip N) := isOpen_endStrip' N
    have hO_M : IsOpen (endStrip M) := isOpen_endStrip' M
    have h1 : ∀ᵐ y ∂volume, y ∈ endStrip M → f y = g y := by
      have h' : ∀ᵐ y ∂volume.restrict (endStrip M), f y = g y := h
      rwa [ae_restrict_iff' hO_M.measurableSet] at h'
    change ∀ᵐ y ∂volume.restrict (endStrip N), f y = if M < y 1 then g y else 0
    rw [ae_restrict_iff' hO_N.measurableSet]
    filter_upwards [h1] with y hy _
    by_cases hM : M < y 1
    · rw [if_pos hM]; exact hy hM
    · rw [if_neg hM]; exact hf0 y (by linarith)
  | d :: w, f, g, ⟨m, hw, hd⟩, hf0 => by
    let V : Set PlaneCoord := {y : PlaneCoord | M < y 1 ∧ y 1 < M + ε}
    have hO_V : IsOpen V :=
      (isOpen_endStrip' M).inter
        (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const)
    have hsub_VM : V ⊆ endStrip M := fun y hy => hy.1
    have hm0 : m =ᵐ[volume.restrict V] 0 :=
      word_zero_of_vanish (isOpen_endStrip' M) hO_V hsub_VM w hw (fun y hy => hf0 y hy.2)
    have hg0 : g =ᵐ[volume.restrict V] 0 :=
      word_zero_of_vanish (isOpen_endStrip' M) hO_V hsub_VM (d :: w) ⟨m, hw, hd⟩
        (fun y hy => hf0 y hy.2)
    exact ⟨fun y => if M < y 1 then m y else 0,
      word_extend_left hNM hε w hw hf0,
      chartWeakDeriv_extend_left hNM hε hd hm0 hg0⟩

/-- If `f` vanishes for `y 1 < M + ε` (`ε > 0`, `N ≤ M`) and has `IsFloerTail k δ M f`,
then `IsFloerTail k δ N f` and `floerTailNorm k δ N f ≤ floerTailNorm k δ M f`. -/
theorem floerTailNorm_extend_left {n k : ℕ} {δ N M ε : ℝ} (hNM : N ≤ M) (hε : 0 < ε)
    {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail k δ M f)
    (hvanish : ∀ y : PlaneCoord, y 1 < M + ε → f y = 0) :
    IsFloerTail k δ N f ∧ floerTailNorm k δ N f ≤ floerTailNorm k δ M f := by
  have h1 := floerTailNorm_le_of_forall_jet (C := 1) zero_le_one hf fun G hG _ => by
    let Gext : Fin n → ℕ × ℕ → PlaneCoord → ℝ :=
      fun i ab y => if M < y 1 then G i ab y else 0
    have hO_M : IsOpen (endStrip M) := isOpen_endStrip' M
    have hsub_MN : endStrip M ⊆ endStrip N := fun y hy => lt_of_le_of_lt hNM hy
    refine ⟨Gext, fun i ab hab => ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · exact word_extend_left hNM hε _ (hG i ab hab).1 (fun y hy => by rw [hvanish y hy]; rfl)
      · intro y
        dsimp only [Gext]
        have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
        rw [h1]
        by_cases hM : M < y 1
        · rw [if_pos hM, if_pos hM]; exact (hG i ab hab).2.1 y
        · rw [if_neg hM, if_neg hM]
      · have hmeas_ind : AEStronglyMeasurable (Set.indicator (endStrip M) (G i ab))
            (volume.restrict (endStrip N)) := by
          rw [aestronglyMeasurable_indicator_iff hO_M.measurableSet,
            Measure.restrict_restrict hO_M.measurableSet, Set.inter_eq_left.2 hsub_MN]
          exact (hG i ab hab).2.2
        refine hmeas_ind.congr (Filter.Eventually.of_forall fun y => ?_)
        by_cases hM : M < y 1
        · simp only [Set.indicator_of_mem (show y ∈ endStrip M from hM), Gext, if_pos hM]
        · simp only [Set.indicator_of_not_mem (show y ∉ endStrip M from hM), Gext, if_neg hM]
    · simp only [one_pow, ENNReal.ofReal_one, one_mul]
      unfold floerTailJetPow
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab _ => ?_
      have hsub_per : endPeriod M ⊆ endPeriod N := fun y hy => ⟨hy.1, hy.2.1, hNM.trans hy.2.2⟩
      calc ∫⁻ y in endPeriod N, ENNReal.ofReal ((Gext i ab y) ^ 2 * Real.exp (2 * δ * y 1))
          ≤ ∫⁻ y in endPeriod N, Set.indicator (endPeriod M)
              (fun z => ENNReal.ofReal ((G i ab z) ^ 2 * Real.exp (2 * δ * z 1))) y := by
            refine lintegral_mono_ae (ae_restrict_of_forall_mem (measurableSet_endPeriod' N) fun y hy => ?_)
            by_cases hM : M < y 1
            · have hmem : y ∈ endPeriod M := ⟨hy.1, hy.2.1, hM.le⟩
              simp only [Gext, if_pos hM, Set.indicator_of_mem hmem, le_refl]
            · simp only [Gext, if_neg hM, zero_pow (by norm_num : 2 ≠ 0), zero_mul,
                ENNReal.ofReal_zero, zero_le]
        _ = ∫⁻ y in endPeriod M, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) := by
            rw [lintegral_indicator (measurableSet_endPeriod' M),
              Measure.restrict_restrict (measurableSet_endPeriod' M),
              Set.inter_eq_left.2 hsub_per]
  simpa only [one_mul] using h1

end ExtendLeft

/-! ### 4. Uniform smooth 1D axial multiplier estimate on `floerTailNorm` -/

section AxialMultiplier

private theorem weakDeriv_mul_axis {U : Set PlaneCoord} (hU : IsOpen U) (d : Fin 2)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {f g : PlaneCoord → ℝ}
    (hfg : chartWeakDeriv U (planeDir d) f g) :
    chartWeakDeriv U (planeDir d) (fun y => a (y 1) * f y)
      (fun y => a (y 1) * g y + if d = 1 then deriv a (y 1) * f y else 0) := by
  have ha_pl : ContDiff ℝ ∞ (fun y : PlaneCoord => a (y 1)) :=
    ha.comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
  have hda_cont : Continuous (fun y : PlaneCoord => deriv a (y 1)) := by
    have hfd : ContDiff ℝ ∞ (fun s : ℝ => fderiv ℝ a s 1) :=
      (ha.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const
    have hda_eq : deriv a = fun s => fderiv ℝ a s 1 := by
      funext s
      have h1 : HasDerivAt a (deriv a s) s := (ha.differentiable (by simp) s).hasDerivAt
      have h2 := congrArg (fun L => L (1 : ℝ)) h1.hasFDerivAt.fderiv
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, one_smul] at h2
      exact h2.symm
    rw [hda_eq]
    exact hfd.continuous.comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have hloc_mul : ∀ {c h : PlaneCoord → ℝ}, Continuous c → LocallyIntegrableOn h U volume →
      LocallyIntegrableOn (fun y => c y * h y) U volume := fun hc hh x hx => by
    obtain ⟨s, hs, hint⟩ := hh x hx
    rw [nhdsWithin_eq_nhds.2 (hU.mem_nhds hx)] at hs
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hs
    have hcl_sub : Metric.closedBall x (r / 2) ⊆ s :=
      (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
    have hcb_cpt : IsCompact (Metric.closedBall x (r / 2)) := isCompact_closedBall x (r / 2)
    refine ⟨Metric.closedBall x (r / 2),
      nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x (half_pos hr)), ?_⟩
    obtain ⟨C, hC⟩ := hcb_cpt.exists_bound_of_continuousOn hc.continuousOn
    exact (hint.mono_set hcl_sub).bdd_mul' hc.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_closedBall hC)
  have hloc1 : LocallyIntegrableOn (fun y => a (y 1) * f y) U volume := hloc_mul ha_pl.continuous hfg.1
  have hloc2 : LocallyIntegrableOn
      (fun y => a (y 1) * g y + if d = 1 then deriv a (y 1) * f y else 0) U volume := by
    refine (hloc_mul ha_pl.continuous hfg.2.1).add ?_
    by_cases hd : d = 1
    · simp only [if_pos hd]; exact hloc_mul hda_cont hfg.1
    · simp only [if_neg hd]; exact locallyIntegrableOn_zero
  refine ⟨hloc1, hloc2, fun φ hφ => ?_⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.1 1
  have hdφc : Continuous (fun y => fderiv ℝ φ y (planeDir d)) :=
    (hφ1.continuous_fderiv le_rfl).clm_apply continuous_const
  have haφ : IsChartTestFunction U (fun y => a (y 1) * φ y) := by
    refine ⟨fun m => (ha_pl.of_le (by exact_mod_cast le_top)).mul (hφ.1 m), ?_, ?_⟩
    · have hts : tsupport (fun y => a (y 1) * φ y) ⊆ tsupport φ :=
        closure_minimal (fun y hy => subset_closure fun h0 => hy (by simp [h0])) isClosed_closure
      exact hφ.2.1.of_isClosed_subset isClosed_closure hts
    · have hts : tsupport (fun y => a (y 1) * φ y) ⊆ tsupport φ :=
        closure_minimal (fun y hy => subset_closure fun h0 => hy (by simp [h0])) isClosed_closure
      exact hts.trans hφ.2.2
  have hstep := hfg.2.2 (fun y => a (y 1) * φ y) haφ
  have hfderiv : ∀ y : PlaneCoord, fderiv ℝ (fun z => a (z 1) * φ z) y (planeDir d) =
      a (y 1) * fderiv ℝ φ y (planeDir d) +
        (if d = 1 then deriv a (y 1) else 0) * φ y := fun y => by
    have h1 : HasFDerivAt (fun z : PlaneCoord => a (z 1))
        ((deriv a (y 1)) • (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ)) y := by
      have ha' := (ha.differentiable (by simp) (y 1)).hasDerivAt.hasFDerivAt
      have hp := (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).hasFDerivAt (x := y)
      have hcomp := ha'.comp y hp
      have heq_clm : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv a (y 1))).comp
          (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ) =
          (deriv a (y 1)) • (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ) := by
        ext v; simp [mul_comm]
      rw [heq_clm] at hcomp
      exact hcomp
    have h2 := (hφ1.differentiable le_rfl y).hasFDerivAt
    have hprod := (h1.mul h2).fderiv
    rw [hprod]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      PiLp.proj_apply]
    fin_cases d <;> (simp [planeDir]; try ring)
  have h0 : ∀ y, y ∉ tsupport φ → φ y = 0 := fun y hy => image_eq_zero_of_nmem_tsupport hy
  have hd0 : ∀ y, y ∉ tsupport φ → fderiv ℝ φ y (planeDir d) = 0 := fun y hy => by
    have : fderiv ℝ φ y = 0 := by by_contra hne; exact hy (support_fderiv_subset ℝ hne)
    rw [this]; rfl
  have hloc_da : LocallyIntegrableOn (fun y => (if d = 1 then deriv a (y 1) else 0) * f y) U volume := by
    by_cases hd : d = 1
    · simp only [if_pos hd]; exact hloc_mul hda_cont hfg.1
    · simp only [if_neg hd, zero_mul]; exact locallyIntegrableOn_zero
  have i1 := Seminorm.integrableOn_mul_test hU hloc1 hdφc hφ.2.1 hφ.2.2 hd0
  have i2 := Seminorm.integrableOn_mul_test hU hloc_da hφ1.continuous hφ.2.1 hφ.2.2 h0
  have i3 := Seminorm.integrableOn_mul_test hU (hloc_mul ha_pl.continuous hfg.2.1)
    hφ1.continuous hφ.2.1 hφ.2.2 h0
  have hlhs : (∫ y in U, f y * fderiv ℝ (fun z => a (z 1) * φ z) y (planeDir d)) =
      (∫ y in U, (a (y 1) * f y) * fderiv ℝ φ y (planeDir d)) +
      (∫ y in U, ((if d = 1 then deriv a (y 1) else 0) * f y) * φ y) := by
    rw [← integral_add i1 i2]
    exact setIntegral_congr_fun hU.measurableSet fun y _ => by rw [hfderiv y]; ring
  have hrhs : (∫ y in U, g y * (a (y 1) * φ y)) = ∫ y in U, (a (y 1) * g y) * φ y :=
    setIntegral_congr_fun hU.measurableSet fun y _ => by ring
  rw [hlhs, hrhs] at hstep
  have hadd : (∫ y in U, (a (y 1) * g y + if d = 1 then deriv a (y 1) * f y else 0) * φ y) =
      (∫ y in U, (a (y 1) * g y) * φ y) +
      (∫ y in U, ((if d = 1 then deriv a (y 1) else 0) * f y) * φ y) := by
    rw [← integral_add i3 i2]
    exact setIntegral_congr_fun hU.measurableSet fun y _ => by split_ifs <;> ring
  rw [hadd]; linarith

private theorem weakDeriv_finset_sum {ι : Type*} {U : Set PlaneCoord} (hU : IsOpen U)
    {v : PlaneCoord} (s : Finset ι) {f g : ι → PlaneCoord → ℝ}
    (h : ∀ i ∈ s, chartWeakDeriv U v (f i) (g i)) :
    chartWeakDeriv U v (fun y => ∑ i ∈ s, f i y) (fun y => ∑ i ∈ s, g i y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun φ _ => by simp⟩
  | @insert a s ha ih =>
    have ha' := h a (Finset.mem_insert_self a s)
    have hs' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hadd : chartWeakDeriv U v (fun y => f a y + ∑ i ∈ s, f i y)
        (fun y => g a y + ∑ i ∈ s, g i y) := by
      refine ⟨ha'.1.add hs'.1, ha'.2.1.add hs'.2.1, fun φ hφ => ?_⟩
      have hφ1 : ContDiff ℝ 1 φ := hφ.1 1
      have hdφc : Continuous (fun y => fderiv ℝ φ y v) :=
        (hφ1.continuous_fderiv le_rfl).clm_apply continuous_const
      have h0 : ∀ y, y ∉ tsupport φ → φ y = 0 := fun y hy => image_eq_zero_of_nmem_tsupport hy
      have hd0 : ∀ y, y ∉ tsupport φ → fderiv ℝ φ y v = 0 := fun y hy => by
        have : fderiv ℝ φ y = 0 := by by_contra hne; exact hy (support_fderiv_subset ℝ hne)
        rw [this]; rfl
      have i1 := Seminorm.integrableOn_mul_test hU ha'.1 hdφc hφ.2.1 hφ.2.2 hd0
      have i2 := Seminorm.integrableOn_mul_test hU hs'.1 hdφc hφ.2.1 hφ.2.2 hd0
      have j1 := Seminorm.integrableOn_mul_test hU ha'.2.1 hφ1.continuous hφ.2.1 hφ.2.2 h0
      have j2 := Seminorm.integrableOn_mul_test hU hs'.2.1 hφ1.continuous hφ.2.1 hφ.2.2 h0
      have e1 : (∫ y in U, (f a y + ∑ i ∈ s, f i y) * fderiv ℝ φ y v) =
          (∫ y in U, f a y * fderiv ℝ φ y v) + ∫ y in U, (∑ i ∈ s, f i y) * fderiv ℝ φ y v := by
        rw [← integral_add i1 i2]
        exact setIntegral_congr_fun hU.measurableSet fun y _ => by ring
      have e2 : (∫ y in U, (g a y + ∑ i ∈ s, g i y) * φ y) =
          (∫ y in U, g a y * φ y) + ∫ y in U, (∑ i ∈ s, g i y) * φ y := by
        rw [← integral_add j1 j2]
        exact setIntegral_congr_fun hU.measurableSet fun y _ => by ring
      rw [e1, e2, ha'.2.2 φ hφ, hs'.2.2 φ hφ]; ring
    simpa only [Finset.sum_insert ha] using hadd

private theorem weakDeriv_const_mul {U : Set PlaneCoord} {v : PlaneCoord} (c : ℝ)
    {f g : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g) :
    chartWeakDeriv U v (fun y => c * f y) (fun y => c * g y) := by
  refine ⟨fun x hx => let ⟨s, hs, hi⟩ := h.1 x hx; ⟨s, hs, hi.const_mul c⟩,
    fun x hx => let ⟨s, hs, hi⟩ := h.2.1 x hx; ⟨s, hs, hi.const_mul c⟩, fun φ hφ => ?_⟩
  have e1 : (∫ y in U, c * f y * fderiv ℝ φ y v) = c * ∫ y in U, f y * fderiv ℝ φ y v := by
    rw [← integral_mul_left]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)
  have e2 : (∫ y in U, c * g y * φ y) = c * ∫ y in U, g y * φ y := by
    rw [← integral_mul_left]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)
  rw [e1, e2, h.2.2 φ hφ]; ring

private theorem word_unique' {U : Set PlaneCoord} (hU : IsOpen U) :
    ∀ (w : List PlaneCoord) {f g₁ g₂ : PlaneCoord → ℝ},
      chartWeakDerivWord U w f g₁ → chartWeakDerivWord U w f g₂ →
      g₁ =ᵐ[volume.restrict U] g₂
  | [], _, _, _, h1, h2 => h1.symm.trans h2
  | _ :: w, _, _, _, ⟨_, hm₁, hd₁⟩, ⟨_, hm₂, hd₂⟩ =>
    FloerThickening.Bridge.weak_unique hU
      (FloerThickening.Bridge.weak_congr hU hd₁ (word_unique' hU w hm₁ hm₂) EventuallyEq.rfl) hd₂

private theorem chartWeakDeriv_of_jet_succ_snd {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : ∀ ab ∈ chartMultiIndices k, chartWeakDerivMulti U ab f (G ab))
    {q : ℕ} (hq : q + 1 ≤ k) :
    chartWeakDeriv U (planeDir 1) (G (0, q)) (G (0, q + 1)) := by
  have hm0 : (0, q) ∈ chartMultiIndices k := by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have hm1 : (0, q + 1) ∈ chartMultiIndices k := by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have h1 := hG (0, q + 1) hm1
  unfold chartWeakDerivMulti chartDirectionWord at h1
  simp only [List.replicate_zero, List.nil_append, List.replicate_succ] at h1
  obtain ⟨m, hw, hd⟩ := h1
  have h0 := hG (0, q) hm0
  unfold chartWeakDerivMulti chartDirectionWord at h0
  simp only [List.replicate_zero, List.nil_append] at h0
  exact FloerThickening.Bridge.weak_congr hU hd (word_unique' hU _ hw h0) EventuallyEq.rfl

private theorem chartWeakDeriv_of_jet_succ_fst {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : ∀ ab ∈ chartMultiIndices k, chartWeakDerivMulti U ab f (G ab))
    {p q : ℕ} (hpq : p + 1 + q ≤ k) :
    chartWeakDeriv U (planeDir 0) (G (p, q)) (G (p + 1, q)) := by
  have hm0 : (p, q) ∈ chartMultiIndices k := by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have hm1 : (p + 1, q) ∈ chartMultiIndices k := by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have h1 := hG (p + 1, q) hm1
  unfold chartWeakDerivMulti chartDirectionWord at h1
  simp only [List.replicate_succ, List.cons_append] at h1
  obtain ⟨m, hw, hd⟩ := h1
  have h0 := hG (p, q) hm0
  exact FloerThickening.Bridge.weak_congr hU hd (word_unique' hU _ hw h0) EventuallyEq.rfl

theorem contDiff_iteratedDeriv_axis {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    ∀ r : ℕ, ContDiff ℝ ∞ (iteratedDeriv r a)
  | 0 => by simpa [iteratedDeriv_zero] using ha
  | r + 1 => by
    rw [iteratedDeriv_succ]
    have hprev := contDiff_iteratedDeriv_axis ha r
    have hfd : ContDiff ℝ ∞ (fun s : ℝ => fderiv ℝ (iteratedDeriv r a) s 1) :=
      (hprev.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const
    have heq : deriv (iteratedDeriv r a) = fun s => fderiv ℝ (iteratedDeriv r a) s 1 := by
      funext s
      have h1 : HasDerivAt (iteratedDeriv r a) (deriv (iteratedDeriv r a) s) s :=
        (hprev.differentiable (by simp) s).hasDerivAt
      have h2 := congrArg (fun L => L (1 : ℝ)) h1.hasFDerivAt.fderiv
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, one_smul] at h2
      exact h2.symm
    rwa [heq]

private theorem pascal_sum_axis {a : ℝ → ℝ} (g : ℕ → ℝ) (s : ℝ) (q : ℕ) :
    (∑ j ∈ Finset.range (q + 1),
      ((Nat.choose q j : ℝ) * (iteratedDeriv j a s * g (q + 1 - j) +
        iteratedDeriv (j + 1) a s * g (q - j)))) =
    ∑ j ∈ Finset.range (q + 2),
      (Nat.choose (q + 1) j : ℝ) * iteratedDeriv j a s * g (q + 1 - j) := by
  have hsplit : (∑ j ∈ Finset.range (q + 1),
      ((Nat.choose q j : ℝ) * (iteratedDeriv j a s * g (q + 1 - j) +
        iteratedDeriv (j + 1) a s * g (q - j)))) =
      (∑ j ∈ Finset.range (q + 1), (Nat.choose q j : ℝ) * iteratedDeriv j a s * g (q + 1 - j)) +
      (∑ j ∈ Finset.range (q + 1), (Nat.choose q j : ℝ) * iteratedDeriv (j + 1) a s * g (q - j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit]
  rw [Finset.sum_range_succ' (f := fun j => (Nat.choose q j : ℝ) * iteratedDeriv j a s * g (q + 1 - j)) q]
  rw [Finset.sum_range_succ (f := fun j => (Nat.choose q j : ℝ) * iteratedDeriv (j + 1) a s * g (q - j)) q]
  rw [Finset.sum_range_succ' (f := fun j => (Nat.choose (q + 1) j : ℝ) * iteratedDeriv j a s * g (q + 1 - j)) (q + 1)]
  rw [Finset.sum_range_succ (f := fun j => (Nat.choose (q + 1) (j + 1) : ℝ) * iteratedDeriv (j + 1) a s * g (q + 1 - (j + 1))) q]
  have hmid : (∑ j ∈ Finset.range q,
      (Nat.choose q (j + 1) : ℝ) * iteratedDeriv (j + 1) a s * g (q + 1 - (j + 1))) +
      (∑ j ∈ Finset.range q,
      (Nat.choose q j : ℝ) * iteratedDeriv (j + 1) a s * g (q - j)) =
      ∑ j ∈ Finset.range q,
        (Nat.choose (q + 1) (j + 1) : ℝ) * iteratedDeriv (j + 1) a s * g (q + 1 - (j + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : q + 1 - (j + 1) = q - j := Nat.succ_sub_succ_eq_sub q j
    rw [hsub, Nat.choose_succ_succ, Nat.cast_add]
    ring
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, Nat.sub_zero]
  linarith

/-- Weak derivative of `a (y 1) * f y` for any multi-index `(p, q)` with `p + q ≤ k`. -/
theorem chartWeakDerivMulti_mul_axis {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : ∀ ab ∈ chartMultiIndices k, chartWeakDerivMulti U ab f (G ab)) :
    ∀ p q : ℕ, p + q ≤ k →
      chartWeakDerivMulti U (p, q) (fun y => a (y 1) * f y)
        (fun y => ∑ j ∈ Finset.range (q + 1),
          (Nat.choose q j : ℝ) * iteratedDeriv j a (y 1) * G (p, q - j) y) := by
  have hzero_p : ∀ q : ℕ, q ≤ k →
      chartWeakDerivMulti U (0, q) (fun y => a (y 1) * f y)
        (fun y => ∑ j ∈ Finset.range (q + 1),
          (Nat.choose q j : ℝ) * iteratedDeriv j a (y 1) * G (0, q - j) y) := by
    intro q
    induction q with
    | zero =>
      intro h0
      have hm0 : (0, 0) ∈ chartMultiIndices k := by
        simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
      have hf0 : f =ᵐ[volume.restrict U] G (0, 0) := hG (0, 0) hm0
      change (fun y => a (y 1) * f y) =ᵐ[volume.restrict U]
        fun y => ∑ j ∈ Finset.range 1, (Nat.choose 0 j : ℝ) * iteratedDeriv j a (y 1) * G (0, 0 - j) y
      filter_upwards [hf0] with y hy
      simp only [Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, one_mul,
        iteratedDeriv_zero, Nat.sub_zero]
      rw [hy]
    | succ q ih =>
      intro hq1
      have hprev := ih (by omega)
      unfold chartWeakDerivMulti chartDirectionWord
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ]
      refine ⟨fun y => ∑ j ∈ Finset.range (q + 1),
          (Nat.choose q j : ℝ) * iteratedDeriv j a (y 1) * G (0, q - j) y, hprev, ?_⟩
      have hterm : ∀ j ∈ Finset.range (q + 1),
          chartWeakDeriv U (planeDir 1)
            (fun y => (Nat.choose q j : ℝ) * (iteratedDeriv j a (y 1) * G (0, q - j) y))
            (fun y => (Nat.choose q j : ℝ) * (iteratedDeriv j a (y 1) * G (0, q - j + 1) y +
              iteratedDeriv (j + 1) a (y 1) * G (0, q - j) y)) := fun j hj => by
        have hjle : j ≤ q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have hstep := chartWeakDeriv_of_jet_succ_snd hU hG (q := q - j) (by omega)
        have hmul := weakDeriv_mul_axis hU 1 (contDiff_iteratedDeriv_axis ha j) hstep
        simp only [↓reduceIte, ← iteratedDeriv_succ] at hmul
        exact weakDeriv_const_mul (Nat.choose q j : ℝ) hmul
      have hsum := weakDeriv_finset_sum hU (Finset.range (q + 1)) hterm
      refine FloerThickening.Bridge.weak_congr hU hsum
        (Filter.Eventually.of_forall fun y => Finset.sum_congr rfl fun j _ => by ring)
        (Filter.Eventually.of_forall fun y => ?_)
      have hrew : (∑ j ∈ Finset.range (q + 1),
          (Nat.choose q j : ℝ) * (iteratedDeriv j a (y 1) * G (0, q - j + 1) y +
            iteratedDeriv (j + 1) a (y 1) * G (0, q - j) y)) =
          ∑ j ∈ Finset.range (q + 1),
            (Nat.choose q j : ℝ) * (iteratedDeriv j a (y 1) * G (0, q + 1 - j) y +
              iteratedDeriv (j + 1) a (y 1) * G (0, q - j) y) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjle : j ≤ q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        rw [show q - j + 1 = q + 1 - j by omega]
      dsimp only
      rw [hrew]
      exact pascal_sum_axis (fun m => G (0, m) y) (y 1) q
  intro p
  induction p with
  | zero => intro q hq; exact hzero_p q (by omega)
  | succ p ih =>
    intro q hpq
    have hprev := ih q (by omega)
    unfold chartWeakDerivMulti chartDirectionWord
    simp only [List.replicate_succ, List.cons_append]
    refine ⟨fun y => ∑ j ∈ Finset.range (q + 1),
        (Nat.choose q j : ℝ) * iteratedDeriv j a (y 1) * G (p, q - j) y, hprev, ?_⟩
    have hterm : ∀ j ∈ Finset.range (q + 1),
        chartWeakDeriv U (planeDir 0)
          (fun y => (Nat.choose q j : ℝ) * (iteratedDeriv j a (y 1) * G (p, q - j) y))
          (fun y => (Nat.choose q j : ℝ) * (iteratedDeriv j a (y 1) * G (p + 1, q - j) y)) := fun j hj => by
      have hjle : j ≤ q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have hstep := chartWeakDeriv_of_jet_succ_fst hU hG (p := p) (q := q - j) (by omega)
      have hmul := weakDeriv_mul_axis hU 0 (contDiff_iteratedDeriv_axis ha j) hstep
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      simp only [h01, ↓reduceIte, add_zero] at hmul
      exact weakDeriv_const_mul (Nat.choose q j : ℝ) hmul
    have hsum := weakDeriv_finset_sum hU (Finset.range (q + 1)) hterm
    exact FloerThickening.Bridge.weak_congr hU hsum
      (Filter.Eventually.of_forall fun y => Finset.sum_congr rfl fun j _ => by ring)
      (Filter.Eventually.of_forall fun y => Finset.sum_congr rfl fun j _ => by ring)

/-- Constant for smooth 1D axial multiplication on `W^{k,2,δ}` tails. -/
def axisMultConst (k : ℕ) (M : ℝ) : ℝ :=
  ((chartMultiIndices k).card : ℝ) * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k * M

theorem axisMultConst_nonneg (k : ℕ) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ axisMultConst k M := by
  unfold axisMultConst
  positivity

/-- Multiplying a weighted tail by a smooth 1D axial function `a (y 1)` with uniform derivative
bound `M` on orders `≤ k` multiplies `floerTailNorm k δ N` by at most `axisMultConst k M`
(independent of `N`, `δ`, and translations of `a`). -/
theorem floerTailNorm_smul_axis_le {n k : ℕ} {δ N M : ℝ} (hM : 0 ≤ M)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (ha_bd : ∀ j ≤ k, ∀ s : ℝ, |iteratedDeriv j a s| ≤ M)
    {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail k δ N f) :
    IsFloerTail k δ N (fun y => a (y 1) • f y) ∧
    floerTailNorm k δ N (fun y => a (y 1) • f y) ≤ axisMultConst k M * floerTailNorm k δ N f := by
  refine floerTailNorm_le_of_forall_jet (axisMultConst_nonneg k hM) hf fun G hG _ => ?_
  let H : Fin n → ℕ × ℕ → PlaneCoord → ℝ := fun i ab y =>
    ∑ j ∈ Finset.range (ab.2 + 1),
      (Nat.choose ab.2 j : ℝ) * iteratedDeriv j a (y 1) * G i (ab.1, ab.2 - j) y
  have hO : IsOpen (endStrip N) := isOpen_endStrip' N
  refine ⟨H, fun i ab hab => ?_, ?_⟩
  · have hab_le : ab.1 + ab.2 ≤ k := (Finset.mem_filter.1 hab).2
    refine ⟨?_, ?_, ?_⟩
    · have h1 := chartWeakDerivMulti_mul_axis hO ha (fun cd hcd => (hG i cd hcd).1) ab.1 ab.2 hab_le
      simpa only [Pi.smul_apply, smul_eq_mul] using h1
    · intro y
      dsimp only [H]
      have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ ab.2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have hcd : (ab.1, ab.2 - j) ∈ chartMultiIndices k := by
        simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
      rw [h1, (hG i (ab.1, ab.2 - j) hcd).2.1 y]
    · refine Finset.aestronglyMeasurable_sum _ fun j hj => ?_
      have hjle : j ≤ ab.2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have hcd : (ab.1, ab.2 - j) ∈ chartMultiIndices k := by
        simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
      have hc : Continuous (fun y : PlaneCoord => (Nat.choose ab.2 j : ℝ) * iteratedDeriv j a (y 1)) :=
        continuous_const.mul ((contDiff_iteratedDeriv_axis ha j).continuous.comp
          (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)
      exact hc.aestronglyMeasurable.mul (hG i (ab.1, ab.2 - j) hcd).2.2
  · unfold floerTailJetPow
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hcard_ge : (1 : ℝ) ≤ ((chartMultiIndices k).card : ℝ) := by
      have h00 : (0, 0) ∈ chartMultiIndices k := by
        simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
      exact_mod_cast Finset.card_pos.2 ⟨(0, 0), h00⟩
    have hterm_le : ∀ ab ∈ chartMultiIndices k,
        ∫⁻ y in endPeriod N, ENNReal.ofReal ((H i ab y) ^ 2 * Real.exp (2 * δ * y 1)) ≤
        ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k * M) ^ 2) *
          ∑ cd ∈ chartMultiIndices k,
            ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i cd y) ^ 2 * Real.exp (2 * δ * y 1)) := by
      intro ab hab
      have hab_le : ab.1 + ab.2 ≤ k := (Finset.mem_filter.1 hab).2
      have hpt : ∀ y : PlaneCoord,
          (H i ab y) ^ 2 * Real.exp (2 * δ * y 1) ≤
          ((k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k * M) ^ 2 *
            ∑ cd ∈ chartMultiIndices k, (G i cd y) ^ 2 * Real.exp (2 * δ * y 1) := fun y => by
        have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range (ab.2 + 1))
          (f := fun j => (Nat.choose ab.2 j : ℝ) * iteratedDeriv j a (y 1) * G i (ab.1, ab.2 - j) y)
        rw [Finset.card_range] at hcs
        have hterm_sq : ∀ j ∈ Finset.range (ab.2 + 1),
            ((Nat.choose ab.2 j : ℝ) * iteratedDeriv j a (y 1) * G i (ab.1, ab.2 - j) y) ^ 2 ≤
            ((2 : ℝ) ^ k * M) ^ 2 * (G i (ab.1, ab.2 - j) y) ^ 2 := fun j hj => by
          have hjle : j ≤ ab.2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          have hch_le : (Nat.choose ab.2 j : ℝ) ≤ (2 : ℝ) ^ k := by
            have h1 : Nat.choose ab.2 j ≤ 2 ^ ab.2 := by
              rw [← Nat.sum_range_choose ab.2]
              exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
            have h2 : 2 ^ ab.2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
            exact_mod_cast h1.trans h2
          have habs : |(Nat.choose ab.2 j : ℝ) * iteratedDeriv j a (y 1)| ≤ (2 : ℝ) ^ k * M := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            exact mul_le_mul hch_le (ha_bd j (by omega) (y 1)) (abs_nonneg _) (by positivity)
          have hsq : ((Nat.choose ab.2 j : ℝ) * iteratedDeriv j a (y 1)) ^ 2 ≤ ((2 : ℝ) ^ k * M) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          calc ((Nat.choose ab.2 j : ℝ) * iteratedDeriv j a (y 1) * G i (ab.1, ab.2 - j) y) ^ 2
              = ((Nat.choose ab.2 j : ℝ) * iteratedDeriv j a (y 1)) ^ 2 * (G i (ab.1, ab.2 - j) y) ^ 2 := by ring
            _ ≤ ((2 : ℝ) ^ k * M) ^ 2 * (G i (ab.1, ab.2 - j) y) ^ 2 :=
                mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        have hsum_inj : ∑ j ∈ Finset.range (ab.2 + 1), (G i (ab.1, ab.2 - j) y) ^ 2 ≤
            ∑ cd ∈ chartMultiIndices k, (G i cd y) ^ 2 := by
          let emb : ℕ → ℕ × ℕ := fun j => (ab.1, ab.2 - j)
          have hinj : Set.InjOn emb (Finset.range (ab.2 + 1) : Set ℕ) := by
            intro j₁ hj₁ j₂ hj₂ heq
            have h1 : j₁ ≤ ab.2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj₁)
            have h2 : j₂ ≤ ab.2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj₂)
            have hsub : ab.2 - j₁ = ab.2 - j₂ := congrArg Prod.snd heq
            omega
          have hsub : (Finset.range (ab.2 + 1)).image emb ⊆ chartMultiIndices k := by
            intro cd hcd
            rcases Finset.mem_image.1 hcd with ⟨j, hj, rfl⟩
            have hjle : j ≤ ab.2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
            simp only [emb, chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            omega
          rw [← Finset.sum_image (f := fun cd => (G i cd y) ^ 2) hinj]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
        have hHsq : (H i ab y) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k * M) ^ 2 *
            ∑ cd ∈ chartMultiIndices k, (G i cd y) ^ 2 := by
          calc (H i ab y) ^ 2
              ≤ ((ab.2 + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (ab.2 + 1),
                  ((Nat.choose ab.2 j : ℝ) * iteratedDeriv j a (y 1) * G i (ab.1, ab.2 - j) y) ^ 2 := hcs
            _ ≤ ((k + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (ab.2 + 1),
                  (((2 : ℝ) ^ k * M) ^ 2 * (G i (ab.1, ab.2 - j) y) ^ 2) := by
                refine mul_le_mul (by exact_mod_cast (show ab.2 + 1 ≤ k + 1 by omega))
                  (Finset.sum_le_sum hterm_sq) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
            _ = ((k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k * M) ^ 2 *
                  ∑ j ∈ Finset.range (ab.2 + 1), (G i (ab.1, ab.2 - j) y) ^ 2 := by
                rw [← Finset.mul_sum]; ring
            _ ≤ ((k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k * M) ^ 2 *
                  ∑ cd ∈ chartMultiIndices k, (G i cd y) ^ 2 :=
                mul_le_mul_of_nonneg_left hsum_inj (by positivity)
        have hexp_nn : 0 ≤ Real.exp (2 * δ * y 1) := (Real.exp_pos _).le
        calc (H i ab y) ^ 2 * Real.exp (2 * δ * y 1)
            ≤ (((k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k * M) ^ 2 *
                ∑ cd ∈ chartMultiIndices k, (G i cd y) ^ 2) * Real.exp (2 * δ * y 1) :=
              mul_le_mul_of_nonneg_right hHsq hexp_nn
          _ = ((k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k * M) ^ 2 *
                ∑ cd ∈ chartMultiIndices k, (G i cd y) ^ 2 * Real.exp (2 * δ * y 1) := by
              rw [mul_assoc, Finset.sum_mul]
      have hmeas_cd : ∀ cd ∈ chartMultiIndices k,
          AEMeasurable (fun y => ENNReal.ofReal ((G i cd y) ^ 2 * Real.exp (2 * δ * y 1)))
            (volume.restrict (endPeriod N)) := fun cd hcd => by
        have hsub_m : volume.restrict (endPeriod N) ≤ volume.restrict (endStrip N) := by
          have hnull : volume {y : PlaneCoord | y 1 = N} = 0 := by
            let S : Submodule ℝ PlaneCoord :=
              LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap
            have hSne : S ≠ ⊤ := by
              intro htop
              have hmem : (planeDir 1 : PlaneCoord) ∈ S := by rw [htop]; trivial
              have h1 : (planeDir 1 : PlaneCoord) 1 = 0 := hmem
              simp [planeDir] at h1
            have heq : {y : PlaneCoord | y 1 = N} = (fun y => y + -(N • planeDir 1)) ⁻¹' (S : Set PlaneCoord) := by
              ext y; change y 1 = N ↔ (y + -(N • planeDir 1)) 1 = 0
              have : (y + -(N • planeDir 1) : PlaneCoord) 1 = y 1 - N := by simp [planeDir, sub_eq_add_neg]
              rw [this, sub_eq_zero]
            rw [heq, measure_preimage_add_right]
            exact Measure.addHaar_submodule volume S hSne
          refine Measure.le_iff.2 fun s _ => ?_
          rw [Measure.restrict_apply' (measurableSet_endPeriod' N),
            Measure.restrict_apply' (isOpen_endStrip' N).measurableSet]
          calc volume (s ∩ endPeriod N)
              ≤ volume ((s ∩ endStrip N) ∪ {y : PlaneCoord | y 1 = N}) := measure_mono fun y ⟨hys, hyp⟩ => by
                rcases lt_or_eq_of_le hyp.2.2 with hlt | heq
                · exact Or.inl ⟨hys, hlt⟩
                · exact Or.inr heq.symm
            _ ≤ volume (s ∩ endStrip N) + volume {y : PlaneCoord | y 1 = N} := measure_union_le _ _
            _ = volume (s ∩ endStrip N) := by rw [hnull, add_zero]
        have hm := ((hG i cd hcd).2.2.mono_measure hsub_m).aemeasurable
        have hexp_m : Measurable (fun y : PlaneCoord => Real.exp (2 * δ * y 1)) :=
          Real.continuous_exp.measurable.comp
            (measurable_const.mul (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.measurable)
        exact ((hm.pow_const 2).mul hexp_m.aemeasurable).ennreal_ofReal
      calc ∫⁻ y in endPeriod N, ENNReal.ofReal ((H i ab y) ^ 2 * Real.exp (2 * δ * y 1))
          ≤ ∫⁻ y in endPeriod N, ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k * M) ^ 2) *
              ∑ cd ∈ chartMultiIndices k, ENNReal.ofReal ((G i cd y) ^ 2 * Real.exp (2 * δ * y 1)) := by
            refine lintegral_mono fun y => ?_
            rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le),
              ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal (hpt y)
        _ = ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k * M) ^ 2) *
              ∑ cd ∈ chartMultiIndices k,
                ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i cd y) ^ 2 * Real.exp (2 * δ * y 1)) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finset_sum' _ hmeas_cd]
    calc ∑ ab ∈ chartMultiIndices k,
            ∫⁻ y in endPeriod N, ENNReal.ofReal ((H i ab y) ^ 2 * Real.exp (2 * δ * y 1))
        ≤ ∑ _ab ∈ chartMultiIndices k,
            ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k * M) ^ 2) *
              ∑ cd ∈ chartMultiIndices k,
                ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i cd y) ^ 2 * Real.exp (2 * δ * y 1)) :=
          Finset.sum_le_sum hterm_le
      _ = ENNReal.ofReal (((chartMultiIndices k).card : ℝ) * ((k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k * M) ^ 2) *
            ∑ cd ∈ chartMultiIndices k,
              ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i cd y) ^ 2 * Real.exp (2 * δ * y 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 2; ring
      _ ≤ ENNReal.ofReal (axisMultConst k M ^ 2) *
            ∑ cd ∈ chartMultiIndices k,
              ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i cd y) ^ 2 * Real.exp (2 * δ * y 1)) := by
          refine mul_le_mul_right' (ENNReal.ofReal_le_ofReal ?_) _
          unfold axisMultConst
          have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          have hprod : (1 : ℝ) ≤ ((chartMultiIndices k).card : ℝ) * ((k + 1 : ℕ) : ℝ) :=
            one_le_mul_of_one_le_of_one_le hcard_ge hk1
          have hsq : ((chartMultiIndices k).card : ℝ) * ((k + 1 : ℕ) : ℝ) ≤
              (((chartMultiIndices k).card : ℝ) * ((k + 1 : ℕ) : ℝ)) ^ 2 := by nlinarith
          have hnn : 0 ≤ ((2 : ℝ) ^ k * M) ^ 2 := sq_nonneg _
          calc ((chartMultiIndices k).card : ℝ) * ((k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k * M) ^ 2
              ≤ (((chartMultiIndices k).card : ℝ) * ((k + 1 : ℕ) : ℝ)) ^ 2 * ((2 : ℝ) ^ k * M) ^ 2 :=
                mul_le_mul_of_nonneg_right hsq hnn
            _ = (((chartMultiIndices k).card : ℝ) * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k * M) ^ 2 := by ring

end AxialMultiplier

/-! ### 5. Tail decay (`floerTailNorm k δ R f → 0` as `R → ∞`) -/

section TailDecay

/-- For any fixed `IsFloerTail k δ N f`, the tail norm over `endPeriod R` tends to `0` as `R → ∞`. -/
theorem floerTailNorm_tendsto_zero {n k : ℕ} {δ N : ℝ} {f : PlaneCoord → Fin n → ℝ}
    (hf : IsFloerTail k δ N f) :
    Tendsto (fun R : ℝ => floerTailNorm k δ R f) atTop (𝓝 0) := by
  obtain ⟨G, hG, hlt⟩ := hf
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε ^ 2 / 4) :=
    ENNReal.ofReal_pos.2 (by positivity)
  let M_fin : ℕ := Fintype.card (Fin n) * (chartMultiIndices k).card
  have hsub_each : ∀ (i : Fin n) (ab : ℕ × ℕ), ab ∈ chartMultiIndices k →
      Tendsto (fun R : ℝ =>
        ∫⁻ y in endPeriod R, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)))
        atTop (𝓝 0) := by
    intro i ab hab
    let φ : PlaneCoord → ℝ≥0∞ := fun y => ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))
    have hfin : ∫⁻ y in endPeriod N, φ y ≠ ⊤ := by
      have hle : ∫⁻ y in endPeriod N, φ y ≤ floerTailJetPow k δ N G := by
        unfold floerTailJetPow
        refine le_trans (Finset.single_le_sum (f := fun cd => ∫⁻ y in endPeriod N,
            ENNReal.ofReal ((G i cd y) ^ 2 * Real.exp (2 * δ * y 1))) (fun _ _ => zero_le _) hab) ?_
        exact Finset.single_le_sum (f := fun j => ∑ cd ∈ chartMultiIndices k, ∫⁻ y in endPeriod N,
            ENNReal.ofReal ((G j cd y) ^ 2 * Real.exp (2 * δ * y 1))) (fun _ _ => zero_le _) (Finset.mem_univ i)
      exact (lt_of_le_of_lt hle hlt).ne
    let g_mk : PlaneCoord → ℝ := (hG i ab hab).2.2.mk (G i ab)
    have hgm_meas : Measurable g_mk := (hG i ab hab).2.2.stronglyMeasurable_mk.measurable
    let φm : PlaneCoord → ℝ≥0∞ := fun y => ENNReal.ofReal ((g_mk y) ^ 2 * Real.exp (2 * δ * y 1))
    have hφm_meas : Measurable φm := by
      have hexp_m : Measurable (fun y : PlaneCoord => Real.exp (2 * δ * y 1)) :=
        Real.continuous_exp.measurable.comp
          (measurable_const.mul (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.measurable)
      exact ((hgm_meas.pow_const 2).mul hexp_m).ennreal_ofReal
    have hφ_ae : ∀ {R : ℝ}, N ≤ R → φ =ᵐ[volume.restrict (endPeriod R)] φm := by
      intro R hNR
      have hsub_m : volume.restrict (endPeriod R) ≤ volume.restrict (endStrip N) := by
        have hnull : volume {y : PlaneCoord | y 1 = R} = 0 := by
          let S : Submodule ℝ PlaneCoord :=
            LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap
          have hSne : S ≠ ⊤ := by
            intro htop
            have hmem : (planeDir 1 : PlaneCoord) ∈ S := by rw [htop]; trivial
            have h1 : (planeDir 1 : PlaneCoord) 1 = 0 := hmem
            simp [planeDir] at h1
          have heq : {y : PlaneCoord | y 1 = R} = (fun y => y + -(R • planeDir 1)) ⁻¹' (S : Set PlaneCoord) := by
            ext y; change y 1 = R ↔ (y + -(R • planeDir 1)) 1 = 0
            have : (y + -(R • planeDir 1) : PlaneCoord) 1 = y 1 - R := by simp [planeDir, sub_eq_add_neg]
            rw [this, sub_eq_zero]
          rw [heq, measure_preimage_add_right]
          exact Measure.addHaar_submodule volume S hSne
        refine Measure.le_iff.2 fun s _ => ?_
        rw [Measure.restrict_apply' (measurableSet_endPeriod' R),
          Measure.restrict_apply' (isOpen_endStrip' N).measurableSet]
        calc volume (s ∩ endPeriod R)
            ≤ volume ((s ∩ endStrip N) ∪ {y : PlaneCoord | y 1 = R}) := measure_mono fun y ⟨hys, hyp⟩ => by
              rcases lt_or_eq_of_le hyp.2.2 with hlt | heq
              · exact Or.inl ⟨hys, lt_of_le_of_lt hNR hlt⟩
              · exact Or.inr heq.symm
          _ ≤ volume (s ∩ endStrip N) + volume {y : PlaneCoord | y 1 = R} := measure_union_le _ _
          _ = volume (s ∩ endStrip N) := by rw [hnull, add_zero]
      have hae_g := ae_mono hsub_m (hG i ab hab).2.2.ae_eq_mk
      filter_upwards [hae_g] with y hy
      simp only [φ, φm, g_mk, hy]
    have hfin_m : ∫⁻ y in endPeriod N, φm y ≠ ⊤ := by
      rw [← lintegral_congr_ae (hφ_ae le_rfl)]; exact hfin
    have hseq : Tendsto (fun m : ℕ => ∫⁻ y in endPeriod N, Set.indicator (endPeriod (N + m)) φm y)
        atTop (𝓝 (∫⁻ _ in endPeriod N, (0 : ℝ≥0∞))) := by
      refine MeasureTheory.tendsto_lintegral_of_dominated_convergence φm
        (fun m => hφm_meas.indicator (measurableSet_endPeriod' (N + m)))
        (fun m => Filter.Eventually.of_forall fun y => Set.indicator_le_self _ _ y)
        hfin_m ?_
      refine Filter.Eventually.of_forall fun y => ?_
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨m₀, hm₀⟩ := exists_nat_gt (y 1 - N)
      filter_upwards [eventually_ge_atTop m₀] with m hm
      have hnot : y ∉ endPeriod (N + m) := by
        intro hy
        have h1 : (m₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hm
        linarith [hy.2.2]
      simp [Set.indicator_of_not_mem hnot]
    rw [lintegral_zero] at hseq
    rw [ENNReal.tendsto_nhds_zero] at hseq ⊢
    intro η hη
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (hseq η hη)
    filter_upwards [eventually_ge_atTop (N + m₀)] with R hR
    have hNR : N ≤ R := (le_add_of_nonneg_right (Nat.cast_nonneg m₀)).trans hR
    have hsub1 : endPeriod R ⊆ endPeriod (N + m₀) := fun y hy => ⟨hy.1, hy.2.1, hR.trans hy.2.2⟩
    have hsub2 : endPeriod (N + m₀) ⊆ endPeriod N := fun y hy =>
      ⟨hy.1, hy.2.1, (le_add_of_nonneg_right (Nat.cast_nonneg m₀)).trans hy.2.2⟩
    calc ∫⁻ y in endPeriod R, φ y
        = ∫⁻ y in endPeriod R, φm y := lintegral_congr_ae (hφ_ae hNR)
      _ ≤ ∫⁻ y in endPeriod (N + m₀), φm y := lintegral_mono_set hsub1
      _ = ∫⁻ y in endPeriod N, Set.indicator (endPeriod (N + m₀)) φm y := by
          rw [lintegral_indicator (measurableSet_endPeriod' (N + m₀)),
            Measure.restrict_restrict (measurableSet_endPeriod' (N + m₀)),
            Set.inter_eq_left.2 hsub2]
      _ ≤ η := hm₀ m₀ le_rfl
  have hpow_zero : Tendsto (fun R : ℝ => floerTailJetPow k δ R G) atTop (𝓝 0) := by
    have hsum : Tendsto (fun R : ℝ => ∑ i : Fin n, ∑ ab ∈ chartMultiIndices k,
        ∫⁻ y in endPeriod R, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)))
        atTop (𝓝 (∑ _i : Fin n, ∑ _ab ∈ chartMultiIndices k, (0 : ℝ≥0∞))) :=
      tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun ab hab => hsub_each i ab hab
    simpa only [Finset.sum_const_zero] using hsum
  have hev := (ENNReal.tendsto_nhds_zero.1 hpow_zero) (ENNReal.ofReal (ε ^ 2 / 4)) hε2
  filter_upwards [hev, eventually_ge_atTop N] with R hR hNR
  rw [Real.dist_eq, sub_zero, abs_of_nonneg floerTailNorm_nonneg]
  have hG_R : FloerTailJet k R f G := fun i ab hab => by
    have hsub_s : endStrip R ⊆ endStrip N := fun y hy => lt_of_le_of_lt hNR hy
    exact ⟨ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_restrict
      (isOpen_endStrip' R) (isOpen_endStrip' N) hsub_s _ _ _ (hG i ab hab).1,
      (hG i ab hab).2.1,
      (hG i ab hab).2.2.mono_measure (Measure.restrict_mono hsub_s le_rfl)⟩
  have hle_half : floerTailNorm k δ R f ≤ ε / 2 :=
    floerTailNorm_le_of_jetPow_le (by positivity) hG_R (by
      rw [show (ε / 2) ^ 2 = ε ^ 2 / 4 by ring]; exact hR)
  linarith

private theorem iteratedDeriv_comp_sub_const (f : ℝ → ℝ) (c : ℝ) :
    ∀ (j : ℕ) (s : ℝ), iteratedDeriv j (fun x => f (x - c)) s = iteratedDeriv j f (s - c)
  | 0, s => by simp [iteratedDeriv_zero]
  | j + 1, s => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv j (fun x => f (x - c)) = fun x => iteratedDeriv j f (x - c) :=
      funext (iteratedDeriv_comp_sub_const f c j)
    rw [hfun, deriv_comp_sub_const]

private theorem iteratedDeriv_zero_const : ∀ (j : ℕ) (x : ℝ), iteratedDeriv j (fun _ : ℝ => (0 : ℝ)) x = 0
  | 0, _ => by simp [iteratedDeriv_zero]
  | j + 1, x => by
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv j (fun _ : ℝ => (0 : ℝ)) = fun _ => (0 : ℝ) :=
      funext (iteratedDeriv_zero_const j)
    rw [hfun, deriv_const]

private theorem iteratedDeriv_const_succ (c : ℝ) (j : ℕ) (x : ℝ) :
    iteratedDeriv (j + 1) (fun _ : ℝ => c) x = 0 := by
  induction j generalizing x with
  | zero => simp [iteratedDeriv_succ, iteratedDeriv_zero, deriv_const]
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv (j + 1) (fun _ : ℝ => c) = fun _ => (0 : ℝ) := funext ih
    rw [hfun, deriv_const]

/-- Uniform derivative bound for `s ↦ floerCut (s - c)` on `ℝ` (independent of `c`). -/
theorem exists_floerCut_deriv_bound (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (c : ℝ) (j : ℕ), j ≤ k → ∀ s : ℝ,
      |iteratedDeriv j (fun x => floerCut (x - c)) s| ≤ M := by
  have hsm : ContDiff ℝ ∞ floerCut :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hsupp : ∀ j : ℕ, ∃ M_j : ℝ, 0 ≤ M_j ∧ ∀ x : ℝ, |iteratedDeriv j floerCut x| ≤ M_j := by
    intro j
    have hc : Continuous (iteratedDeriv j floerCut) := (contDiff_iteratedDeriv_axis hsm j).continuous
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 3)).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max C 1, by positivity, fun x => ?_⟩
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 3
    · have h1 : |iteratedDeriv j floerCut x| ≤ C := by simpa only [Real.norm_eq_abs] using hC x hx
      exact h1.trans (le_max_left C 1)
    · have h0 : iteratedDeriv j floerCut x = if j = 0 then floerCut x else 0 := by
        cases j with
        | zero => simp [iteratedDeriv_zero]
        | succ j' =>
          have hloc : floerCut =ᶠ[𝓝 x] fun _ => floerCut x := by
            simp only [Set.mem_Icc, not_and_or, not_le] at hx
            rcases hx with hlt | hgt
            · filter_upwards [Iio_mem_nhds (show x < 1 by linarith)] with y hy
              unfold floerCut
              rw [Real.smoothTransition.zero_of_nonpos (by linarith [(show y < 1 from hy)]),
                Real.smoothTransition.zero_of_nonpos (by linarith)]
            · filter_upwards [Ioi_mem_nhds (show 2 < x by linarith)] with y hy
              unfold floerCut
              rw [Real.smoothTransition.one_of_one_le (by linarith [(show 2 < y from hy)]),
                Real.smoothTransition.one_of_one_le (by linarith)]
          rw [hloc.iteratedDeriv_eq, iteratedDeriv_const_succ]
          simp
      rw [h0]
      split_ifs
      · have hle1 : |floerCut x| ≤ 1 := by
          unfold floerCut
          rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
          exact Real.smoothTransition.le_one _
        exact hle1.trans (le_max_right C 1)
      · simp
  choose Mj hMj0 hMj using hsupp
  refine ⟨∑ j ∈ Finset.range (k + 1), Mj j, Finset.sum_nonneg fun j _ => hMj0 j, fun c j hj s => ?_⟩
  rw [iteratedDeriv_comp_sub_const]
  exact (hMj j (s - c)).trans (Finset.single_le_sum (fun i _ => hMj0 i) (Finset.mem_range.2 (by omega)))

/-- Shifted cutoff tail `floerCut (y 1 - R) • f y` tends to `0` in `floerTailNorm k δ N` as `R → ∞`. -/
theorem floerTailNorm_floerCut_tendsto_zero {n k : ℕ} {δ N : ℝ} {f : PlaneCoord → Fin n → ℝ}
    (hf : IsFloerTail k δ N f) :
    Tendsto (fun R : ℝ => floerTailNorm k δ N (fun y => floerCut (y 1 - R) • f y)) atTop (𝓝 0) := by
  obtain ⟨M, hM0, hM⟩ := exists_floerCut_deriv_bound k
  have hC0 : 0 ≤ axisMultConst k M := axisMultConst_nonneg k hM0
  have ht0 := floerTailNorm_tendsto_zero hf
  rw [Metric.tendsto_nhds] at ht0 ⊢
  intro ε hε
  have hε' : 0 < ε / (axisMultConst k M + 1) := div_pos hε (by linarith)
  filter_upwards [ht0 (ε / (axisMultConst k M + 1)) hε', eventually_ge_atTop N] with R hR hNR
  rw [Real.dist_eq, sub_zero, abs_of_nonneg floerTailNorm_nonneg] at hR ⊢
  have hfR : IsFloerTail k δ R f := by
    obtain ⟨G, hG, hlt⟩ := hf
    have hsub_s : endStrip R ⊆ endStrip N := fun y hy => lt_of_le_of_lt hNR hy
    have hsub_p : endPeriod R ⊆ endPeriod N := fun y hy => ⟨hy.1, hy.2.1, hNR.trans hy.2.2⟩
    refine ⟨G, fun i ab hab => ⟨ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_restrict
      (isOpen_endStrip' R) (isOpen_endStrip' N) hsub_s _ _ _ (hG i ab hab).1,
      (hG i ab hab).2.1, (hG i ab hab).2.2.mono_measure (Measure.restrict_mono hsub_s le_rfl)⟩, ?_⟩
    exact lt_of_le_of_lt (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => lintegral_mono_set hsub_p) hlt
  have hsm_cut : ContDiff ℝ ∞ (fun x : ℝ => floerCut (x - R)) :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).comp
      (contDiff_id.sub contDiff_const)
  have hmul := floerTailNorm_smul_axis_le hM0 hsm_cut (hM R) hfR
  have hext := floerTailNorm_extend_left (ε := 1) hNR zero_lt_one hmul.1 (fun y hy => by
    have hc0 : floerCut (y 1 - R) = 0 := by
      unfold floerCut; exact Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hc0, zero_smul])
  calc floerTailNorm k δ N (fun y => floerCut (y 1 - R) • f y)
      ≤ floerTailNorm k δ R (fun y => floerCut (y 1 - R) • f y) := hext.2
    _ ≤ axisMultConst k M * floerTailNorm k δ R f := hmul.2
    _ ≤ (axisMultConst k M + 1) * floerTailNorm k δ R f :=
        mul_le_mul_of_nonneg_right (by linarith) floerTailNorm_nonneg
    _ < (axisMultConst k M + 1) * (ε / (axisMultConst k M + 1)) :=
        mul_lt_mul_of_pos_left hR (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- Compactly supported window `ψ (y 1 - L) • f y` (with `ψ` supported in `[-2, 2]`) tends to `0`
in `floerTailNorm k δ N` as `L → ∞`. -/
theorem floerTailNorm_window_tendsto_zero {n k : ℕ} {δ N : ℝ} {f : PlaneCoord → Fin n → ℝ}
    (hf : IsFloerTail k δ N f) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hsupp : ∀ s : ℝ, 2 ≤ |s| → ψ s = 0) :
    Tendsto (fun L : ℝ => floerTailNorm k δ N (fun y => ψ (y 1 - L) • f y)) atTop (𝓝 0) := by
  have hbd : ∃ M : ℝ, 0 ≤ M ∧ ∀ (L : ℝ) (j : ℕ), j ≤ k → ∀ s : ℝ,
      |iteratedDeriv j (fun x => ψ (x - L)) s| ≤ M := by
    have hsupj : ∀ j : ℕ, ∃ Mj : ℝ, 0 ≤ Mj ∧ ∀ x : ℝ, |iteratedDeriv j ψ x| ≤ Mj := fun j => by
      have hc := (contDiff_iteratedDeriv_axis hψ j).continuous
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-3 : ℝ)) (b := 3)).exists_bound_of_continuousOn hc.continuousOn
      refine ⟨max C 0, le_max_right C 0, fun x => ?_⟩
      by_cases hx : x ∈ Set.Icc (-3 : ℝ) 3
      · have h1 : |iteratedDeriv j ψ x| ≤ C := by simpa only [Real.norm_eq_abs] using hC x hx
        exact h1.trans (le_max_left C 0)
      · have hloc : ψ =ᶠ[𝓝 x] (fun _ : ℝ => (0 : ℝ)) := by
          simp only [Set.mem_Icc, not_and_or, not_le] at hx
          rcases hx with hlt | hgt
          · filter_upwards [Iio_mem_nhds (show x < -2 by linarith)] with y hy
            exact hsupp y (by rw [abs_of_neg (by linarith [(show y < -2 from hy)])]; linarith [(show y < -2 from hy)])
          · filter_upwards [Ioi_mem_nhds (show 2 < x by linarith)] with y hy
            exact hsupp y (by rw [abs_of_pos (by linarith [(show 2 < y from hy)])]; linarith [(show 2 < y from hy)])
        rw [hloc.iteratedDeriv_eq, iteratedDeriv_zero_const, abs_zero]
        exact le_max_right C 0
    choose Mj hMj0 hMj using hsupj
    refine ⟨∑ j ∈ Finset.range (k + 1), Mj j, Finset.sum_nonneg fun j _ => hMj0 j, fun L j hj s => ?_⟩
    rw [iteratedDeriv_comp_sub_const]
    exact (hMj j (s - L)).trans (Finset.single_le_sum (fun i _ => hMj0 i) (Finset.mem_range.2 (by omega)))
  obtain ⟨M, hM0, hM⟩ := hbd
  have ht0 := floerTailNorm_tendsto_zero hf
  rw [Metric.tendsto_nhds] at ht0 ⊢
  intro ε hε
  have hε' : 0 < ε / (axisMultConst k M + 1) := div_pos hε (by linarith [axisMultConst_nonneg k hM0])
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (ht0 (ε / (axisMultConst k M + 1)) hε')
  filter_upwards [eventually_ge_atTop (max (N + 3) (R₀ + 3))] with L hL
  have hL3N : N ≤ L - 3 := by linarith [(le_max_left _ _).trans hL]
  have hL3R : R₀ ≤ L - 3 := by linarith [(le_max_right _ _).trans hL]
  have hR := hR₀ (L - 3) hL3R
  rw [Real.dist_eq, sub_zero, abs_of_nonneg floerTailNorm_nonneg] at hR ⊢
  have hfR : IsFloerTail k δ (L - 3) f := by
    obtain ⟨G, hG, hlt⟩ := hf
    have hsub_s : endStrip (L - 3) ⊆ endStrip N := fun y hy => lt_of_le_of_lt hL3N hy
    have hsub_p : endPeriod (L - 3) ⊆ endPeriod N := fun y hy => ⟨hy.1, hy.2.1, hL3N.trans hy.2.2⟩
    refine ⟨G, fun i ab hab => ⟨ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_restrict
      (isOpen_endStrip' (L - 3)) (isOpen_endStrip' N) hsub_s _ _ _ (hG i ab hab).1,
      (hG i ab hab).2.1, (hG i ab hab).2.2.mono_measure (Measure.restrict_mono hsub_s le_rfl)⟩, ?_⟩
    exact lt_of_le_of_lt (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => lintegral_mono_set hsub_p) hlt
  have hsm_ψL : ContDiff ℝ ∞ (fun x : ℝ => ψ (x - L)) :=
    hψ.comp (contDiff_id.sub contDiff_const)
  have hmul := floerTailNorm_smul_axis_le hM0 hsm_ψL (hM L) hfR
  have hext := floerTailNorm_extend_left (ε := 1) hL3N zero_lt_one hmul.1 (fun y hy => by
    have h0 : ψ (y 1 - L) = 0 := hsupp (y 1 - L) (by
      rw [abs_of_neg (by linarith)]; linarith)
    rw [h0, zero_smul])
  calc floerTailNorm k δ N (fun y => ψ (y 1 - L) • f y)
      ≤ floerTailNorm k δ (L - 3) (fun y => ψ (y 1 - L) • f y) := hext.2
    _ ≤ axisMultConst k M * floerTailNorm k δ (L - 3) f := hmul.2
    _ ≤ (axisMultConst k M + 1) * floerTailNorm k δ (L - 3) f :=
        mul_le_mul_of_nonneg_right (by linarith) floerTailNorm_nonneg
    _ < (axisMultConst k M + 1) * (ε / (axisMultConst k M + 1)) :=
        mul_lt_mul_of_pos_left hR (by linarith [axisMultConst_nonneg k hM0])
    _ = ε := mul_div_cancel₀ ε (by linarith [axisMultConst_nonneg k hM0])

end TailDecay

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

end
