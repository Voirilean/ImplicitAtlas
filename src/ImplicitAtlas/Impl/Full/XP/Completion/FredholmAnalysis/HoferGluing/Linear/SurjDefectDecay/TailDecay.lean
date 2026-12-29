import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjDefectDecay.Leibniz
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd.RotationBase
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.FarGeometry
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.FarWeight
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail.Window
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange.Local
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel.Pieces
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel.Glue
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.Chart
import ImplicitAtlas.Impl.Full.EL.SobolevSectionsBanach.Algebra

/-!
# Exponential `W^{k,2}` neck decay of weighted Floer tails

Given a section `ξ` in a Floer source model with finite weighted tail `IsFloerTail k δ c.cut`
in `c.tube b`, this file:
1. transfers the weighted tail regularity to any prescribed endpoint tube `A` via `farGeometry`
   and `farWeightedMultiplier`,
2. deduces exponential decay `O(exp (-δ * L))` of the shifted `W^{k,2}` norm on the neck windows
   `U_neg = (-1/2, 3/2) × (-5/2, -1/2)` and `U_pos = (-1/2, 3/2) × (1/2, 5/2)` via
   `TgtTail.window_jet` and `TgtTail.refl_sob`, and
3. multiplies by smooth `t`-localized cutoff-derivative multipliers `a₁, a₂` and extends globally
   to `univ` so that the two defect pieces can be added and compared with `gluingNeckTubeExpr` on
   `gluingNeckBox`.
-/

noncomputable section

open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjDefectDecay

/-- Positive neck strip `(-1/2, 3/2) × (1/2, 5/2)`. -/
def neckPosWin : Set PlaneCoord := FloerEndMap.Tube.box (-1 / 2) (3 / 2) (1 / 2) (5 / 2)

/-- Negative neck strip `(-1/2, 3/2) × (-5/2, -1/2)`. -/
def neckNegWin : Set PlaneCoord := FloerEndMap.Tube.box (-1 / 2) (3 / 2) (-5 / 2) (-1 / 2)

/-- Smooth `t`-localization bump equal to `1` on `[-1/10, 11/10]` and `0` outside `[-1/4, 5/4]`. -/
def neckBumpT (t : ℝ) : ℝ :=
  Real.smoothTransition (10 * (t + 1 / 4)) * Real.smoothTransition (10 * (5 / 4 - t))

theorem contDiff_neckBumpT : ContDiff ℝ ∞ neckBumpT :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.add contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

theorem neckBumpT_eq_one {t : ℝ} (h0 : -1 / 10 ≤ t) (h1 : t ≤ 11 / 10) : neckBumpT t = 1 := by
  unfold neckBumpT
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem neckBumpT_eq_zero_of_lt {t : ℝ} (ht : t < -1 / 4) : neckBumpT t = 0 := by
  unfold neckBumpT
  rw [Real.smoothTransition.zero_of_nonpos (show 10 * (t + 1 / 4) ≤ 0 by linarith), zero_mul]

theorem neckBumpT_eq_zero_of_gt {t : ℝ} (ht : 5 / 4 < t) : neckBumpT t = 0 := by
  unfold neckBumpT
  rw [Real.smoothTransition.zero_of_nonpos (show 10 * (5 / 4 - t) ≤ 0 by linarith), mul_zero]

/-- Smooth localized positive cutoff-derivative multiplier. -/
def posCutoffMul (y : PlaneCoord) : ℝ :=
  neckBumpT (y 0) * ((1 / 2 : ℝ) * deriv floerCut (y 1))

/-- Smooth localized negative cutoff-derivative multiplier. -/
def negCutoffMul (y : PlaneCoord) : ℝ :=
  neckBumpT (y 0) * (-(1 / 2 : ℝ) * deriv floerCut (-(y 1)))

private theorem contDiff_coord0 : ContDiff ℝ ∞ (fun y : PlaneCoord => y 0) :=
  (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff

private theorem contDiff_coord1 : ContDiff ℝ ∞ (fun y : PlaneCoord => y 1) :=
  (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff

private theorem contDiff_deriv_floerCut : ContDiff ℝ ∞ (deriv floerCut) :=
  contDiffOn_univ.1 (contDiff_floerCut.contDiffOn.deriv_of_isOpen isOpen_univ (by simp))

theorem contDiff_posCutoffMul : ContDiff ℝ ∞ posCutoffMul :=
  (contDiff_neckBumpT.comp contDiff_coord0).mul
    (contDiff_const.mul (contDiff_deriv_floerCut.comp contDiff_coord1))

theorem contDiff_negCutoffMul : ContDiff ℝ ∞ negCutoffMul :=
  (contDiff_neckBumpT.comp contDiff_coord0).mul
    (contDiff_const.mul (contDiff_deriv_floerCut.comp contDiff_coord1.neg))

private theorem deriv_floerCut_eq_zero_of_lt_one {s : ℝ} (hs : s < 1) :
    deriv floerCut s = 0 := by
  have hev : floerCut =ᶠ[𝓝 s] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (Iio_mem_nhds hs) fun t ht => floerCut_zero_of_le_one (le_of_lt ht)
  rw [hev.deriv_eq, deriv_const]

private theorem deriv_floerCut_eq_zero_of_two_lt {s : ℝ} (hs : 2 < s) :
    deriv floerCut s = 0 := by
  have hev : floerCut =ᶠ[𝓝 s] fun _ => (1 : ℝ) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hs) fun t ht => floerCut_one_of_two_le (le_of_lt ht)
  rw [hev.deriv_eq, deriv_const]

/-- Closed support box for `posCutoffMul` inside `neckPosWin`. -/
def neckPosSupp : Set PlaneCoord :=
  {y : PlaneCoord | -1 / 4 ≤ y 0 ∧ y 0 ≤ 5 / 4 ∧ 1 ≤ y 1 ∧ y 1 ≤ 2}

/-- Closed support box for `negCutoffMul` inside `neckNegWin`. -/
def neckNegSupp : Set PlaneCoord :=
  {y : PlaneCoord | -1 / 4 ≤ y 0 ∧ y 0 ≤ 5 / 4 ∧ -2 ≤ y 1 ∧ y 1 ≤ -1}

theorem isClosed_neckPosSupp : IsClosed neckPosSupp := by
  have h0 : Continuous fun y : PlaneCoord => y 0 := contDiff_coord0.continuous
  have h1 : Continuous fun y : PlaneCoord => y 1 := contDiff_coord1.continuous
  exact (isClosed_le continuous_const h0).inter
    ((isClosed_le h0 continuous_const).inter
      ((isClosed_le continuous_const h1).inter (isClosed_le h1 continuous_const)))

theorem isClosed_neckNegSupp : IsClosed neckNegSupp := by
  have h0 : Continuous fun y : PlaneCoord => y 0 := contDiff_coord0.continuous
  have h1 : Continuous fun y : PlaneCoord => y 1 := contDiff_coord1.continuous
  exact (isClosed_le continuous_const h0).inter
    ((isClosed_le h0 continuous_const).inter
      ((isClosed_le continuous_const h1).inter (isClosed_le h1 continuous_const)))

theorem neckPosSupp_subset : neckPosSupp ⊆ neckPosWin := fun y hy =>
  ⟨⟨by linarith [hy.1], by linarith [hy.2.1]⟩, ⟨by linarith [hy.2.2.1], by linarith [hy.2.2.2]⟩⟩

theorem neckNegSupp_subset : neckNegSupp ⊆ neckNegWin := fun y hy =>
  ⟨⟨by linarith [hy.1], by linarith [hy.2.1]⟩, ⟨by linarith [hy.2.2.1], by linarith [hy.2.2.2]⟩⟩

theorem posCutoffMul_eq_zero_of_not_mem {y : PlaneCoord} (hy : y ∉ neckPosSupp) :
    posCutoffMul y = 0 := by
  unfold posCutoffMul
  by_cases h0l : y 0 < -1 / 4
  · rw [neckBumpT_eq_zero_of_lt h0l, zero_mul]
  by_cases h0r : 5 / 4 < y 0
  · rw [neckBumpT_eq_zero_of_gt h0r, zero_mul]
  by_cases h1l : y 1 < 1
  · rw [deriv_floerCut_eq_zero_of_lt_one h1l, mul_zero, mul_zero]
  by_cases h1r : 2 < y 1
  · rw [deriv_floerCut_eq_zero_of_two_lt h1r, mul_zero, mul_zero]
  exact absurd ⟨not_lt.1 h0l, not_lt.1 h0r, not_lt.1 h1l, not_lt.1 h1r⟩ hy

theorem negCutoffMul_eq_zero_of_not_mem {y : PlaneCoord} (hy : y ∉ neckNegSupp) :
    negCutoffMul y = 0 := by
  unfold negCutoffMul
  by_cases h0l : y 0 < -1 / 4
  · rw [neckBumpT_eq_zero_of_lt h0l, zero_mul]
  by_cases h0r : 5 / 4 < y 0
  · rw [neckBumpT_eq_zero_of_gt h0r, zero_mul]
  by_cases h1l : y 1 < -2
  · rw [deriv_floerCut_eq_zero_of_two_lt (by linarith), mul_zero, mul_zero]
  by_cases h1r : -1 < y 1
  · rw [deriv_floerCut_eq_zero_of_lt_one (by linarith), mul_zero, mul_zero]
  exact absurd ⟨not_lt.1 h0l, not_lt.1 h0r, not_lt.1 h1l, not_lt.1 h1r⟩ hy

/-! ### 1. Tube transfer of weighted tail regularity -/

/-- Transfer weighted tail membership from `c.tube b` to any prescribed endpoint tube `A`. -/
theorem tubeExpr_isFloerTail_of_tube (x : FloerOperatorDatum) (c : FloerNormChoice x.raw)
    (b : Bool) (A : FloerTube (floerOrbitAt x.raw.p x.raw.q b))
    {ξ : FloerAlong x.raw}
    (hξ : IsFloerTail x.raw.k x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) ξ)) :
    ∃ R : ℝ, 0 ≤ R ∧ IsFloerTail x.raw.k x.raw.δ (R + 1) (x.raw.tubeExpr b A ξ) := by
  classical
  let A' : ∀ b' : Bool, FloerTube (floerOrbitAt x.raw.p x.raw.q b') := fun b' =>
    if h : b' = b then h ▸ A else c.tube b'
  have hA'b : A' b = A := by simp [A']
  have hev : ∀ᶠ N : ℝ in atTop,
      0 ≤ N ∧ x.raw.map.inTube b (A' b) N ∧ x.raw.map.inTube (!b) (A' (!b)) N :=
    (eventually_ge_atTop (0 : ℝ)).and
      ((FloerEndMap.eventually_inTube x.raw.map b (A' b)).and
        (FloerEndMap.eventually_inTube x.raw.map (!b) (A' (!b))))
  obtain ⟨N, hN, hinb, hinnb⟩ := hev.exists
  have hin : ∀ b' : Bool, x.raw.map.inTube b' (A' b') N := fun b' => by
    by_cases h : b' = b
    · subst h; exact hinb
    · have hnb : b' = !b := by cases b <;> cases b' <;> simp_all
      subst hnb; exact hinnb
  let c' : FloerNormChoice x.raw := mkNormChoice x.raw N hN A' hin
  have hc'tube : c'.tube b = A := hA'b
  have hk4 : 4 ≤ x.raw.k := by have := x.raw.small.1; omega
  have hδ0 : 0 ≤ x.raw.δ := x.raw.small.2.1.le
  obtain ⟨R, W, K, Φ, hcR, -, hW, hK, hKW, hΦ, hlog, hlogc, hlogK, hper, heq⟩ :=
    Bound.farGeometry x c c' x.raw.k hk4 le_rfl b
  obtain ⟨_, _, hmul⟩ := Bound.farWeightedMultiplier
    (c.tube b).n (c.tube b).n (c'.tube b).n x.raw.k hk4 x.raw.δ c.cut R
    hδ0 c.zero_le_cut hcR (x.raw.map.logAt b (c.tube b)) W K hW hK hKW Φ hΦ
    hlog hlogc hlogK hper
  have htail := (hmul (x.raw.tubeExpr b (c.tube b) ξ) (x.raw.tubeExpr b (c'.tube b) ξ)
    hξ (fun y hy => heq ξ y hy)).1
  refine ⟨R, c.zero_le_cut.trans hcR, ?_⟩
  generalize hA₀ : c'.tube b = A₀ at htail hc'tube
  subst hc'tube
  exact htail

/-! ### 2. Exponential decay on the negative and positive neck windows -/

private theorem pt_zero_eq (h : ℝ) : FloerEndMap.Tube.pt 0 h = !₂[0, h] := by
  ext i
  fin_cases i <;> simp [FloerEndMap.Tube.pt, planeDir]

/-- Exponential `W^{k,2}` decay of a shifted weighted tail on `neckNegWin`. -/
theorem tail_negWin_decay {n k : ℕ} {δ R : ℝ} (hδ : 0 < δ) {f : PlaneCoord → Fin n → ℝ}
    (hf : IsFloerTail k δ R f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, R + 3 ≤ L →
      IsChartSobolevVec neckNegWin k 2 (fun y => f (y + !₂[0, L])) ∧
      chartSobolevNormVec neckNegWin k 2 (fun y => f (y + !₂[0, L])) ≤ C * Real.exp (-δ * L) := by
  obtain ⟨G, hG, hGfin⟩ := hf
  have hfin_i : ∀ i : Fin n, ∀ ab ∈ chartMultiIndices k,
      ∫⁻ y in endPeriod R, FloerEndMap.Tube.wsq δ (G i ab) y < ⊤ := by
    intro i ab hab
    have hle : ∫⁻ y in endPeriod R, FloerEndMap.Tube.wsq δ (G i ab) y ≤ floerTailJetPow k δ R G := by
      unfold floerTailJetPow
      exact (Finset.single_le_sum (fun _ _ => zero_le _) hab).trans
        (Finset.single_le_sum (f := fun j => ∑ ab ∈ chartMultiIndices k,
          ∫⁻ y in endPeriod R, FloerEndMap.Tube.wsq δ (G j ab) y) (fun _ _ => zero_le _) (Finset.mem_univ i))
    exact lt_of_le_of_lt hle hGfin
  let M : ℝ≥0∞ := 3 * floerTailJetPow k δ R G
  have hMfin : M ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hGfin.ne
  let C : ℝ := (n : ℝ) * Real.exp (5 / 2 * δ) * (M ^ (1 / 2 : ℝ)).toReal
  refine ⟨C, by positivity, fun L hL => ?_⟩
  have hcomp : ∀ i : Fin n,
      IsChartSobolev neckNegWin k 2 (fun y => f (y + !₂[0, L]) i) ∧
      chartSobolevNorm neckNegWin k 2 (fun y => f (y + !₂[0, L]) i) ≤
        Real.exp (5 / 2 * δ) * (M ^ (1 / 2 : ℝ)).toReal * Real.exp (-δ * L) := by
    intro i
    have hw := TgtTail.window_jet hδ.le (f := fun y => f y i) (G := G i)
      (fun ab hab => hG i ab hab) (hfin_i i)
      (a := -1 / 2) (b := 3 / 2) (d := -5 / 2) (e := -1 / 2) (h := L)
      (by norm_num) (by norm_num) (by linarith)
    rw [pt_zero_eq] at hw
    refine ⟨hw.1, ?_⟩
    have hsq : chartSobolevENorm neckNegWin k 2 (fun y => f (y + !₂[0, L]) i) ^ 2 ≤
        ENNReal.ofReal (Real.exp (-(2 * δ * (L + (-5 / 2))))) * M := by
      refine hw.2.trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_left' ?_ _
      calc ∑ ab ∈ chartMultiIndices k,
              ∫⁻ y in FloerEndMap.Tube.box (-1) 2 (L + -5 / 2) (L + -1 / 2),
                FloerEndMap.Tube.wsq δ (G i ab) y
          ≤ ∑ ab ∈ chartMultiIndices k,
              3 * ∫⁻ y in endPeriod R, FloerEndMap.Tube.wsq δ (G i ab) y := by
            refine Finset.sum_le_sum fun ab hab => ?_
            refine (FloerEndMap.Tube.box_le_band (hG i ab hab).2.1 _ _).trans ?_
            refine mul_le_mul_left' (lintegral_mono_set fun y hy => ?_) _
            exact ⟨hy.1, hy.2.1, by linarith [hy.2.2.1]⟩
        _ = 3 * ∑ ab ∈ chartMultiIndices k,
              ∫⁻ y in endPeriod R, FloerEndMap.Tube.wsq δ (G i ab) y := by
            rw [Finset.mul_sum]
        _ ≤ 3 * floerTailJetPow k δ R G := by
            refine mul_le_mul_left' ?_ _
            unfold floerTailJetPow
            exact Finset.single_le_sum
              (f := fun j => ∑ ab ∈ chartMultiIndices k,
                ∫⁻ y in endPeriod R, FloerEndMap.Tube.wsq δ (G j ab) y)
              (fun _ _ => zero_le _) (Finset.mem_univ i)
    have hrpow := ENNReal.rpow_le_rpow hsq (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    have hlhs : (chartSobolevENorm neckNegWin k 2 (fun y => f (y + !₂[0, L]) i) ^ 2) ^ (1 / 2 : ℝ) =
        chartSobolevENorm neckNegWin k 2 (fun y => f (y + !₂[0, L]) i) := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [hlhs, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num),
      ← Real.exp_mul] at hrpow
    have hfin_rhs : ENNReal.ofReal (Real.exp (-(2 * δ * (L + -5 / 2)) * (1 / 2))) *
        M ^ (1 / 2 : ℝ) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hMfin)
    have htr := ENNReal.toReal_mono hfin_rhs hrpow
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at htr
    refine htr.trans_eq ?_
    have hexp : Real.exp (-(2 * δ * (L + -5 / 2)) * (1 / 2)) =
        Real.exp (5 / 2 * δ) * Real.exp (-δ * L) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  refine ⟨fun i => (hcomp i).1, ?_⟩
  unfold chartSobolevNormVec
  calc ∑ i : Fin n, chartSobolevNorm neckNegWin k 2 (fun y => f (y + !₂[0, L]) i)
      ≤ ∑ _i : Fin n, Real.exp (5 / 2 * δ) * (M ^ (1 / 2 : ℝ)).toReal * Real.exp (-δ * L) :=
        Finset.sum_le_sum fun i _ => (hcomp i).2
    _ = C * Real.exp (-δ * L) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp only [C]
        ring

/-- Exponential `W^{k,2}` decay of a reflected-shifted weighted tail on `neckPosWin`. -/
theorem tail_posWin_decay {n k : ℕ} {δ R : ℝ} (hδ : 0 < δ) {f : PlaneCoord → Fin n → ℝ}
    (hf : IsFloerTail k δ R f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, R + 3 ≤ L →
      IsChartSobolevVec neckPosWin k 2 (fun y => f (reflectAt false (y + !₂[0, -L]))) ∧
      chartSobolevNormVec neckPosWin k 2 (fun y => f (reflectAt false (y + !₂[0, -L]))) ≤
        C * Real.exp (-δ * L) := by
  obtain ⟨C, hC, hdec⟩ := tail_negWin_decay hδ hf
  refine ⟨C, hC, fun L hL => ?_⟩
  obtain ⟨hsob, hnorm⟩ := hdec L hL
  have hmaps : ∀ y ∈ neckPosWin, reflectAt false y ∈ neckNegWin := by
    intro y hy
    refine ⟨?_, ?_⟩
    · rw [TgtTail.refl_zero]; exact hy.1
    · rw [TgtTail.refl_one]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨by linarith [hy.2.2], by linarith [hy.2.1]⟩
  have hrew : (fun y : PlaneCoord => f (reflectAt false (y + !₂[0, -L]))) =
      fun y => (fun z => f (z + !₂[0, L])) (reflectAt false y) := by
    funext y
    dsimp only
    refine congrArg f ?_
    ext i
    fin_cases i
    · simp [TgtTail.refl_zero]
    · simp [TgtTail.refl_one]; ring
  rw [hrew]
  have hcomp : ∀ i : Fin n,
      IsChartSobolev neckPosWin k 2 (fun y => f (reflectAt false y + !₂[0, L]) i) ∧
      chartSobolevNorm neckPosWin k 2 (fun y => f (reflectAt false y + !₂[0, L]) i) ≤
        chartSobolevNorm neckNegWin k 2 (fun z => f (z + !₂[0, L]) i) := by
    intro i
    have hr := TgtTail.refl_sob false (FloerEndMap.Tube.isOpen_box _ _ _ _)
      (FloerEndMap.Tube.isOpen_box _ _ _ _) hmaps (hsob i)
    refine ⟨hr.1, ?_⟩
    unfold chartSobolevNorm
    exact ENNReal.toReal_mono (TgtTail.enorm_ne_top (hsob i)) hr.2
  refine ⟨fun i => (hcomp i).1, ?_⟩
  exact (Finset.sum_le_sum fun i _ => (hcomp i).2).trans hnorm

/-! ### 3. Global localized cutoff-derivative pieces -/

/-- Global `W^{k,2}` decay of the positive localized cutoff-derivative tail piece. -/
theorem posPiece_global_decay {n k : ℕ} {δ R : ℝ} (hδ : 0 < δ) {f : PlaneCoord → Fin n → ℝ}
    (hf : IsFloerTail k δ R f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, R + 3 ≤ L →
      IsChartSobolevVec univ k 2
        (fun y => posCutoffMul y • f (reflectAt false (y + !₂[0, -L]))) ∧
      chartSobolevNormVec univ k 2
        (fun y => posCutoffMul y • f (reflectAt false (y + !₂[0, -L]))) ≤
        C * Real.exp (-δ * L) := by
  obtain ⟨C₁, hC₁, hdec⟩ := tail_posWin_decay hδ hf
  have hrel : IsChartRelCompact neckPosWin (FloerEndMap.Tube.box (-1) 2 0 3) :=
    FloerEndMap.Tube.box_relCompact (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨M, hM, hmul⟩ := KernelRange.scalar_mult (ι := Fin n)
    (FloerEndMap.Tube.isOpen_box _ _ _ _) (FloerEndMap.Tube.isOpen_box _ _ _ _)
    hrel contDiff_posCutoffMul k
  refine ⟨((chartMultiIndices k).card : ℝ) * M * C₁, by positivity, fun L hL => ?_⟩
  obtain ⟨hsob, hnorm⟩ := hdec L hL
  obtain ⟨hsob_m, hnorm_m⟩ := hmul _ hsob
  have hzero : ∀ y ∉ neckPosSupp, posCutoffMul y • f (reflectAt false (y + !₂[0, -L])) = 0 := by
    intro y hy
    rw [posCutoffMul_eq_zero_of_not_mem hy, zero_smul]
  obtain ⟨hsob_u, hnorm_u⟩ := Cokernel.vec_univ (FloerEndMap.Tube.isOpen_box _ _ _ _)
    isClosed_neckPosSupp neckPosSupp_subset hsob_m hzero
  refine ⟨hsob_u, hnorm_u.trans ?_⟩
  calc ((chartMultiIndices k).card : ℝ) *
          chartSobolevNormVec neckPosWin k 2
            (fun y => posCutoffMul y • f (reflectAt false (y + !₂[0, -L])))
      ≤ ((chartMultiIndices k).card : ℝ) * (M * (C₁ * Real.exp (-δ * L))) :=
        mul_le_mul_of_nonneg_left (hnorm_m.trans (mul_le_mul_of_nonneg_left hnorm hM))
          (Nat.cast_nonneg _)
    _ = ((chartMultiIndices k).card : ℝ) * M * C₁ * Real.exp (-δ * L) := by ring

/-- Global `W^{k,2}` decay of the negative localized cutoff-derivative tail piece. -/
theorem negPiece_global_decay {n k : ℕ} {δ R : ℝ} (hδ : 0 < δ) {f : PlaneCoord → Fin n → ℝ}
    (hf : IsFloerTail k δ R f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, R + 3 ≤ L →
      IsChartSobolevVec univ k 2 (fun y => negCutoffMul y • f (y + !₂[0, L])) ∧
      chartSobolevNormVec univ k 2 (fun y => negCutoffMul y • f (y + !₂[0, L])) ≤
        C * Real.exp (-δ * L) := by
  obtain ⟨C₁, hC₁, hdec⟩ := tail_negWin_decay hδ hf
  have hrel : IsChartRelCompact neckNegWin (FloerEndMap.Tube.box (-1) 2 (-3) 0) :=
    FloerEndMap.Tube.box_relCompact (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨M, hM, hmul⟩ := KernelRange.scalar_mult (ι := Fin n)
    (FloerEndMap.Tube.isOpen_box _ _ _ _) (FloerEndMap.Tube.isOpen_box _ _ _ _)
    hrel contDiff_negCutoffMul k
  refine ⟨((chartMultiIndices k).card : ℝ) * M * C₁, by positivity, fun L hL => ?_⟩
  obtain ⟨hsob, hnorm⟩ := hdec L hL
  obtain ⟨hsob_m, hnorm_m⟩ := hmul _ hsob
  have hzero : ∀ y ∉ neckNegSupp, negCutoffMul y • f (y + !₂[0, L]) = 0 := by
    intro y hy
    rw [negCutoffMul_eq_zero_of_not_mem hy, zero_smul]
  obtain ⟨hsob_u, hnorm_u⟩ := Cokernel.vec_univ (FloerEndMap.Tube.isOpen_box _ _ _ _)
    isClosed_neckNegSupp neckNegSupp_subset hsob_m hzero
  refine ⟨hsob_u, hnorm_u.trans ?_⟩
  calc ((chartMultiIndices k).card : ℝ) *
          chartSobolevNormVec neckNegWin k 2 (fun y => negCutoffMul y • f (y + !₂[0, L]))
      ≤ ((chartMultiIndices k).card : ℝ) * (M * (C₁ * Real.exp (-δ * L))) :=
        mul_le_mul_of_nonneg_left (hnorm_m.trans (mul_le_mul_of_nonneg_left hnorm hM))
          (Nat.cast_nonneg _)
    _ = ((chartMultiIndices k).card : ℝ) * M * C₁ * Real.exp (-δ * L) := by ring

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjDefectDecay

end
