import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Tails

/-!
# The short-neck cutoff as a linear operator on the tail logarithms

Use the fixed-box estimates of ChoiceIndep.Tube.Ctrl.Anal. The same
estimate gives smallness at large length and continuity at fixed length
by applying it to differences.
-/
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topo
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
open scoped Manifold ContDiff ENNReal


variable {k n : ℕ} {δ L : ℝ}

def blend (L : ℝ) (f g : PlaneCoord → Fin n → ℝ) (y : PlaneCoord) : Fin n → ℝ :=
  (neckBump (y 1) * floerStep (y 1)) • f !₂[y 0,L - y 1] +
  (neckBump (y 1) * (1 - floerStep (y 1))) • g !₂[y 0,y 1 + L]

theorem blend_sub (L : ℝ) (f f' g g' : PlaneCoord → Fin n → ℝ) (j : Fin n) :
    (fun y => blend L f g y j - blend L f' g' y j) =
      (fun y => blend L (fun z => f z - f' z) (fun z => g z - g' z) y j) := by
  funext y
  simp only [blend, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

theorem blend_zero (f g : PlaneCoord → Fin n → ℝ) (y : PlaneCoord) (h : 2 ≤ |y 1|) :
    blend L f g y = 0 := by
  simp only [blend,neckBump_eq_zero h,zero_mul,zero_smul,zero_add]

theorem blend_norm {f g : PlaneCoord → Fin n → ℝ} {ε : ℝ} (he : 0 ≤ ε)
    (hf : ∀ y : PlaneCoord, L - 3 ≤ y 1 → ‖f y‖ ≤ ε)
    (hg : ∀ y : PlaneCoord, L - 3 ≤ y 1 → ‖g y‖ ≤ ε)
    (y : PlaneCoord) : ‖blend L f g y‖ ≤ ε := by
  by_cases h : 2 ≤ |y 1|
  · rw [blend_zero f g y h,norm_zero]
    exact he
  obtain ⟨h1,h2⟩ := abs_lt.mp (not_le.mp h)
  have hf' := hf !₂[y 0,L-y 1] (by change L-3 ≤ L-y 1; linarith)
  have hg' := hg !₂[y 0,y 1+L] (by change L-3 ≤ y 1+L; linarith)
  have ha := neckBump_mem_Icc (y 1)
  have hb := floerStep_mem_Icc (y 1)
  have hc := sub_nonneg.mpr hb.2
  unfold blend
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg ha.1 hb.1),abs_of_nonneg (mul_nonneg ha.1 hc)]
  refine (add_le_add (mul_le_mul_of_nonneg_left hf' (mul_nonneg ha.1 hb.1))
    (mul_le_mul_of_nonneg_left hg' (mul_nonneg ha.1 hc))).trans ?_
  convert mul_le_of_le_one_left he ha.2 using 1
  ring

theorem blend_bound (k n : ℕ) (hδ : 0 < δ) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (L : ℝ), 0 ≤ L - 3 →
      ∀ (f g : PlaneCoord → Fin n → ℝ), IsFloerTail k δ (L-3) f →
      IsFloerTail k δ (L-3) g → floerTailNorm k δ (L-3) f ≤ η →
      floerTailNorm k δ (L-3) g ≤ η → ∀ j,
      IsChartSobolev neckBox k 2 (fun y => blend L f g y j) ∧
      chartSobolevENorm neckBox k 2 (fun y => blend L f g y j) ≤ ENNReal.ofReal ε := by
  obtain ⟨C,hC,hm⟩ := chartSobolev_smul_axis_bound isOpen_neckBox isCompact_closure_neckBox
    (k := k) (neckBump_contDiff.mul contDiff_floerStep)
  obtain ⟨D,hD,hn⟩ := chartSobolev_smul_axis_bound isOpen_neckBox isCompact_closure_neckBox
    (k := k) (neckBump_contDiff.mul (contDiff_const.sub contDiff_floerStep))
  let K := (C+D)*Real.sqrt 3
  have hK : 0 ≤ K := by unfold K; positivity
  let η := ε / (K + 1)
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η,hη,fun L hL f g hf hg hfn hgn j => ?_⟩
  have s₁ := chartSobolev_reflect_le_floerTailNorm (m := 1) (L := L) (c := 3) hδ le_rfl hL hf j
  have s₂ := chartSobolev_shift_le_floerTailNorm (m := 1) (L := L) (c := 3) hδ le_rfl hL hg j
  have hb : rectBox (-(1 : ℕ) : ℝ) ((1 : ℕ) + 1 : ℝ) 3 = neckBox := by unfold neckBox; norm_num
  rw [hb] at s₁ s₂
  norm_num only [Nat.cast_one, mul_one, show (2 : ℝ) + 1 = 3 by norm_num] at s₁ s₂
  obtain ⟨hf',hf'e⟩ := hm s₁.1
  obtain ⟨hg',hg'e⟩ := hn s₂.1
  refine ⟨isChartSobolev_add_neck isOpen_neckBox hf' hg',
    (enorm_add_le_neck isOpen_neckBox hf' hg').trans ?_⟩
  have h₁ := s₁.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hfn (Real.sqrt_nonneg _)))
  have h₂ := s₂.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hgn (Real.sqrt_nonneg _)))
  refine (add_le_add (hf'e.trans (mul_le_mul' le_rfl h₁))
    (hg'e.trans (mul_le_mul' le_rfl h₂))).trans ?_
  have hnn : 0 ≤ Real.sqrt 3 * η := by positivity
  rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul hD,
    ← ENNReal.ofReal_add (mul_nonneg hC hnn) (mul_nonneg hD hnn)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← add_mul,← mul_assoc]
  change K * η ≤ ε
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le).trans_eq
    (mul_div_cancel₀ ε (by positivity : K + 1 ≠ 0))

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
