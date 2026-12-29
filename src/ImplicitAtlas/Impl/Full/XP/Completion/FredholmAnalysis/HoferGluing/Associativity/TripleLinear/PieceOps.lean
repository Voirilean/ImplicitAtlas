import ImplicitAtlas.Specs.Full.EL.FloerGluingAssocSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityLocal.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.TailEst
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.AdaptedNorm
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.ShiftComm

/-!
# Piece-level bounded operators on adapted Banach models

Provides:
1. Smooth step functions `stepUp`, `stepDown` with translation-invariant derivative bounds.
2. Tail and patch norm helpers (`floerTailNorm_zero_of_eq_zero`, `chartSobolevNormVec_eq_of_eq_on`,
   `floerTailNorm_mono_order`, arbitrary-sign tail shift `isFloerTail_of_shift_far_any`).
3. Three reusable bounded linear operators between `AdaptedPiece` spaces:
   - `diagAxisMulY : P.Y →L[ℝ] P.Y` (diagonal axial cutoff equal to `1` on patches);
   - `crossTailShiftY : P_src.Y →L[ℝ] P_dst.Y` (off-diagonal overlap cutoff on a shared tube);
   - `crossCommWY : P_src.W →L[ℝ] P_dst.Y` (off-diagonal commutator `[D, φ]` on a shared tube,
     with explicit exponential decay `C_J * (k * 2^{k-1} * B) * exp (2 * δ * (v - g))`).
-/

noncomputable section

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear

open MeasureTheory Filter Topology Set
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Full.AN (FloerTime)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityLocal
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityTail
  (tail_congr)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped Manifold ContDiff ENNReal

section SmoothSteps

/-- Smooth step function transitioning from `0` on `(-∞, a]` to `1` on `[a + 1, ∞)`. -/
def stepUp (a s : ℝ) : ℝ := Real.smoothTransition (s - a)

/-- Smooth step function transitioning from `1` on `(-∞, a]` to `0` on `[a + 1, ∞)`. -/
def stepDown (a s : ℝ) : ℝ := 1 - stepUp a s

theorem contDiff_stepUp (a : ℝ) : ContDiff ℝ ∞ (stepUp a) :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem contDiff_stepDown (a : ℝ) : ContDiff ℝ ∞ (stepDown a) :=
  contDiff_const.sub (contDiff_stepUp a)

theorem stepUp_zero_of_le {a s : ℝ} (h : s ≤ a) : stepUp a s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem stepUp_one_of_le {a s : ℝ} (h : a + 1 ≤ s) : stepUp a s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem stepDown_one_of_le {a s : ℝ} (h : s ≤ a) : stepDown a s = 1 := by
  simp only [stepDown, stepUp_zero_of_le h, sub_zero]

theorem stepDown_zero_of_le {a s : ℝ} (h : a + 1 ≤ s) : stepDown a s = 0 := by
  simp only [stepDown, stepUp_one_of_le h, sub_self]

theorem stepUp_nonneg (a s : ℝ) : 0 ≤ stepUp a s :=
  Real.smoothTransition.nonneg (s - a)

theorem stepUp_le_one (a s : ℝ) : stepUp a s ≤ 1 :=
  Real.smoothTransition.le_one (s - a)

theorem stepDown_nonneg (a s : ℝ) : 0 ≤ stepDown a s := by
  unfold stepDown; linarith [stepUp_le_one a s]

theorem stepDown_le_one (a s : ℝ) : stepDown a s ≤ 1 := by
  unfold stepDown; linarith [stepUp_nonneg a s]

theorem deriv_stepUp_zero_outside {a s : ℝ} (h : s < a ∨ a + 1 < s) : deriv (stepUp a) s = 0 := by
  rcases h with hlt | hgt
  · have hev : stepUp a =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
      exact stepUp_zero_of_le (le_of_lt ht)
    rw [hev.deriv_eq, deriv_const]
  · have hev : stepUp a =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
      exact stepUp_one_of_le (le_of_lt ht)
    rw [hev.deriv_eq, deriv_const]

theorem deriv_stepDown_eq (a s : ℝ) : deriv (stepDown a) s = -deriv (stepUp a) s := by
  have h1 : HasDerivAt (stepUp a) (deriv (stepUp a) s) s :=
    ((contDiff_stepUp a).differentiable (by simp) s).hasDerivAt
  have h2 : HasDerivAt (stepDown a) (0 - deriv (stepUp a) s) s :=
    (hasDerivAt_const s (1 : ℝ)).sub h1
  rw [h2.deriv, zero_sub]

private theorem contDiff_iteratedDeriv_infty' {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (r : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv r ψ) := by
  induction r with
  | zero => simpa only [iteratedDeriv_zero] using hψ
  | succ r ih =>
    rw [iteratedDeriv_succ, contDiff_infty]
    intro n
    have h1 : ContDiff ℝ ((n : ℕ∞) + 1) (iteratedDeriv r ψ) := by
      simpa only [Nat.cast_succ] using contDiff_infty.mp ih (n + 1)
    exact (contDiff_succ_iff_deriv.mp h1).2.2

theorem iteratedDeriv_comp_sub_const (f : ℝ → ℝ) (a : ℝ) (r : ℕ) (s : ℝ) :
    iteratedDeriv r (fun t => f (t - a)) s = iteratedDeriv r f (s - a) := by
  induction r generalizing s with
  | zero => simp only [iteratedDeriv_zero]
  | succ r ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv r (fun t => f (t - a)) = fun t => iteratedDeriv r f (t - a) :=
      funext ih
    rw [hfun]
    exact deriv_comp_sub_const (iteratedDeriv r f) a s

theorem iteratedDeriv_comp_neg (f : ℝ → ℝ) (r : ℕ) (s : ℝ) :
    iteratedDeriv r (fun t => f (-t)) s = (-1 : ℝ) ^ r * iteratedDeriv r f (-s) := by
  induction r generalizing s with
  | zero => simp only [iteratedDeriv_zero, pow_zero, one_mul]
  | succ r ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv r (fun t => f (-t)) = fun t => (-1 : ℝ) ^ r * iteratedDeriv r f (-t) :=
      funext ih
    rw [hfun, deriv_const_mul_field, deriv_comp_neg, pow_succ]
    ring

/-- Universal bound on derivatives up to order `m` of `stepUp a` independent of `a`. -/
theorem exists_stepUp_deriv_bound (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a : ℝ, ∀ r ≤ m, ∀ s : ℝ, |iteratedDeriv r (stepUp a) s| ≤ B := by
  have hbd : ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |iteratedDeriv r Real.smoothTransition t| ≤ C := by
    intro r
    have hcont : Continuous (iteratedDeriv r Real.smoothTransition) :=
      (contDiff_iteratedDeriv_infty' Real.smoothTransition.contDiff r).continuous
    obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max (max C 0) 1, le_trans zero_le_one (le_max_right _ _), fun t => ?_⟩
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · have h := hC t ht
      rw [Real.norm_eq_abs] at h
      exact h.trans ((le_max_left C 0).trans (le_max_left _ 1))
    · cases r with
      | zero =>
        rw [iteratedDeriv_zero, abs_of_nonneg (Real.smoothTransition.nonneg t)]
        exact (Real.smoothTransition.le_one t).trans (le_max_right _ 1)
      | succ r =>
        have hor : t < 0 ∨ 1 < t := by
          by_contra h; push_neg at h; exact ht h
        have hzero : iteratedDeriv (r + 1) Real.smoothTransition t = 0 := by
          rcases hor with hlt | hgt
          · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
              filter_upwards [isOpen_Iio.mem_nhds hlt] with x hx
              exact Real.smoothTransition.zero_of_nonpos (le_of_lt hx)
            rw [hev.iteratedDeriv_eq (r + 1), iteratedDeriv_succ']
            have h0 : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := funext fun _ => deriv_const _ _
            rw [h0]
            clear hev h0 hlt ht hC hcont C
            induction r generalizing t with
            | zero => rfl
            | succ r ih =>
              rw [iteratedDeriv_succ]
              have : iteratedDeriv r (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := funext ih
              rw [this, deriv_const]
          · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
              filter_upwards [isOpen_Ioi.mem_nhds hgt] with x hx
              exact Real.smoothTransition.one_of_one_le (le_of_lt hx)
            rw [hev.iteratedDeriv_eq (r + 1), iteratedDeriv_succ']
            have h0 : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => 0 := funext fun _ => deriv_const _ _
            rw [h0]
            clear hev h0 hgt ht hC hcont C
            induction r generalizing t with
            | zero => rfl
            | succ r ih =>
              rw [iteratedDeriv_succ]
              have : iteratedDeriv r (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := funext ih
              rw [this, deriv_const]
        rw [hzero, abs_zero]
        exact le_trans zero_le_one (le_max_right _ 1)
  choose Cr hCr0 hCr using hbd
  refine ⟨∑ r ∈ Finset.range (m + 1), Cr r, Finset.sum_nonneg fun r _ => hCr0 r, fun a r hr s => ?_⟩
  have heq : iteratedDeriv r (stepUp a) s = iteratedDeriv r Real.smoothTransition (s - a) :=
    iteratedDeriv_comp_sub_const Real.smoothTransition a r s
  rw [heq]
  exact (hCr r (s - a)).trans
    (Finset.single_le_sum (fun j _ => hCr0 j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)))

/-- Universal bound on derivatives up to order `m` of `deriv (stepUp a)` independent of `a`. -/
theorem exists_deriv_stepUp_bound (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a : ℝ, ∀ r ≤ m, ∀ s : ℝ, |iteratedDeriv r (deriv (stepUp a)) s| ≤ B := by
  obtain ⟨B, hB0, hB⟩ := exists_stepUp_deriv_bound (m + 1)
  refine ⟨B, hB0, fun a r hr s => ?_⟩
  rw [← iteratedDeriv_succ']
  exact hB a (r + 1) (by omega) s

/-- Any smooth function supported on `[u, v]` has bounded derivatives up to order `m`. -/
theorem exists_compact_deriv_bound {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {u v : ℝ}
    (hsupp : ∀ s : ℝ, s < u ∨ v < s → ψ s = 0) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r ≤ m, ∀ s : ℝ, |iteratedDeriv r ψ s| ≤ B := by
  have hbd : ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, |iteratedDeriv r ψ s| ≤ C := by
    intro r
    have hcont : Continuous (iteratedDeriv r ψ) := (contDiff_iteratedDeriv_infty' hψ r).continuous
    obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Set.Icc u v)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun s => ?_⟩
    by_cases hs : s ∈ Set.Icc u v
    · have h := hC s hs
      rw [Real.norm_eq_abs] at h
      exact h.trans (le_max_left C 0)
    · have hor : s < u ∨ v < s := by
        by_contra h; push_neg at h; exact hs h
      have hopen : IsOpen {t : ℝ | t < u ∨ v < t} := isOpen_Iio.union isOpen_Ioi
      have hev : ψ =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hor] with t ht
        exact hsupp t ht
      have hz : iteratedDeriv r ψ s = 0 := by
        rw [hev.iteratedDeriv_eq r]
        clear hev hopen hor hs hC hcont C hsupp hψ
        induction r generalizing s with
        | zero => rfl
        | succ r ih =>
          rw [iteratedDeriv_succ]
          have : iteratedDeriv r (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := funext ih
          rw [this, deriv_const]
      rw [hz, abs_zero]
      exact le_max_right C 0
  choose Cr hCr0 hCr using hbd
  refine ⟨∑ r ∈ Finset.range (m + 1), Cr r, Finset.sum_nonneg fun r _ => hCr0 r, fun r hr s => ?_⟩
  exact (hCr r s).trans
    (Finset.single_le_sum (fun j _ => hCr0 j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)))

end SmoothSteps

section NormAndCarrierHelpers

theorem floerTailNorm_nonneg' {n m : ℕ} {δ N : ℝ} (f : PlaneCoord → Fin n → ℝ) :
    0 ≤ floerTailNorm m δ N f :=
  ENNReal.toReal_nonneg

theorem chartSobolevNormVec_nonneg' {ι : Type*} [Fintype ι] (U : Set PlaneCoord) (m : ℕ)
    (f : PlaneCoord → ι → ℝ) : 0 ≤ chartSobolevNormVec U m 2 f :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem alongNorm_nonneg {X : FloerCylinderInput} (c : FloerNormChoice X) (m : ℕ) (δ : ℝ)
    (f : FloerAlong X) : 0 ≤ c.alongNorm m δ f :=
  add_nonneg
    (Finset.sum_nonneg fun _ _ => chartSobolevNormVec_nonneg' _ _ _)
    (Finset.sum_nonneg fun _ _ => floerTailNorm_nonneg' _)

theorem floerTailNorm_le_sourceNorm {X : FloerCylinderInput} (c : FloerNormChoice X)
    (b : Bool) (ξ : FloerAlong X) :
    floerTailNorm X.k X.δ c.cut (X.tubeExpr b (c.tube b) ξ) ≤ c.sourceNorm ξ := by
  unfold FloerNormChoice.sourceNorm FloerNormChoice.alongNorm
  have h1 : 0 ≤ ∑ j, chartSobolevNormVec (c.patch j).region X.k 2 ((c.patch j).expr ξ) :=
    Finset.sum_nonneg fun _ _ => chartSobolevNormVec_nonneg' _ _ _
  have h2 : floerTailNorm X.k X.δ c.cut (X.tubeExpr b (c.tube b) ξ) ≤
      ∑ b' : Bool, floerTailNorm X.k X.δ c.cut (X.tubeExpr b' (c.tube b') ξ) :=
    Finset.single_le_sum (f := fun b' : Bool => floerTailNorm X.k X.δ c.cut (X.tubeExpr b' (c.tube b') ξ))
      (fun _ _ => floerTailNorm_nonneg' _) (Finset.mem_univ b)
  linarith

theorem floerTailNorm_le_targetNorm {X : FloerCylinderInput} (c : FloerNormChoice X)
    (d : Fin 2) (b : Bool) (η : FloerForms X) :
    floerTailNorm (X.k - 1) X.δ c.cut (X.tubeExpr b (c.tube b) (fun y => η y (planeDir d))) ≤
      c.targetNorm η := by
  unfold FloerNormChoice.targetNorm
  have hd : c.alongNorm (X.k - 1) X.δ (fun y => η y (planeDir d)) ≤
      ∑ d' : Fin 2, c.alongNorm (X.k - 1) X.δ (fun y => η y (planeDir d')) :=
    Finset.single_le_sum (f := fun d' : Fin 2 => c.alongNorm (X.k - 1) X.δ (fun y => η y (planeDir d')))
      (fun _ _ => alongNorm_nonneg c _ _ _) (Finset.mem_univ d)
  have h1 : 0 ≤ ∑ j, chartSobolevNormVec (c.patch j).region (X.k - 1) 2
      ((c.patch j).expr (fun y => η y (planeDir d))) :=
    Finset.sum_nonneg fun _ _ => chartSobolevNormVec_nonneg' _ _ _
  have h2 : floerTailNorm (X.k - 1) X.δ c.cut
      (X.tubeExpr b (c.tube b) (fun y => η y (planeDir d))) ≤
      ∑ b' : Bool, floerTailNorm (X.k - 1) X.δ c.cut
        (X.tubeExpr b' (c.tube b') (fun y => η y (planeDir d))) :=
    Finset.single_le_sum
      (f := fun b' : Bool => floerTailNorm (X.k - 1) X.δ c.cut
        (X.tubeExpr b' (c.tube b') (fun y => η y (planeDir d))))
      (fun _ _ => floerTailNorm_nonneg' _) (Finset.mem_univ b)
  have h12 : floerTailNorm (X.k - 1) X.δ c.cut
      (X.tubeExpr b (c.tube b) (fun y => η y (planeDir d))) ≤
      c.alongNorm (X.k - 1) X.δ (fun y => η y (planeDir d)) := by
    unfold FloerNormChoice.alongNorm
    linarith
  exact h12.trans hd

private theorem chartWeakDerivWord_congr_left {U : Set PlaneCoord} (hU : IsOpen U) :
    ∀ (w : List PlaneCoord) {f₁ f₂ g : PlaneCoord → ℝ},
      f₁ =ᵐ[volume.restrict U] f₂ →
      chartWeakDerivWord U w f₁ g → chartWeakDerivWord U w f₂ g
  | [], _, _, _, hEq, h => hEq.symm.trans h
  | _ :: w, _, _, _, hEq, ⟨h', hh', hd⟩ => ⟨h', chartWeakDerivWord_congr_left hU w hEq hh', hd⟩

theorem chartSobolevNormVec_eq_of_eq_on {ι : Type*} [Fintype ι] {U : Set PlaneCoord}
    (hU : IsOpen U) (m : ℕ) {f g : PlaneCoord → ι → ℝ} (hfg : ∀ y ∈ U, f y = g y) :
    chartSobolevNormVec U m 2 f = chartSobolevNormVec U m 2 g := by
  unfold chartSobolevNormVec chartSobolevNorm chartSobolevENorm chartSobolevNormPow
  refine Finset.sum_congr rfl fun i _ => ?_
  have hae : (fun x => f x i) =ᵐ[volume.restrict U] fun x => g x i := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
    exact congrFun (hfg y hy) i
  have hiff : ∀ G, HasChartWeakJet U m 2 (fun x => f x i) G ↔
      HasChartWeakJet U m 2 (fun x => g x i) G := fun G =>
    ⟨fun h ab hab => ⟨chartWeakDerivWord_congr_left hU _ hae (h ab hab).1, (h ab hab).2⟩,
     fun h ab hab => ⟨chartWeakDerivWord_congr_left hU _ hae.symm (h ab hab).1, (h ab hab).2⟩⟩
  simp_rw [hiff]

private theorem chartWeakDerivWord_zero (U : Set PlaneCoord) :
    ∀ (w : List PlaneCoord), chartWeakDerivWord U w (fun _ => 0) (fun _ => 0)
  | [] => EventuallyEq.rfl
  | v :: w => ⟨fun _ => 0, chartWeakDerivWord_zero U w, Seminorm.weakDeriv_zero U v⟩

theorem chartSobolevNormVec_zero_of_eq_zero {ι : Type*} [Fintype ι] {U : Set PlaneCoord}
    (hU : IsOpen U) (m : ℕ) {f : PlaneCoord → ι → ℝ} (hf0 : ∀ y ∈ U, f y = 0) :
    chartSobolevNormVec U m 2 f = 0 := by
  rw [chartSobolevNormVec_eq_of_eq_on hU m hf0]
  unfold chartSobolevNormVec chartSobolevNorm chartSobolevENorm chartSobolevNormPow
  refine Finset.sum_eq_zero fun i _ => ?_
  have h0jet : HasChartWeakJet U m 2 (fun _ => (0 : ℝ)) (fun _ _ => 0) := fun ab _ =>
    ⟨chartWeakDerivWord_zero U _, aestronglyMeasurable_const, by
      show eLpNorm (0 : PlaneCoord → ℝ) 2 (volume.restrict U) < ⊤
      rw [eLpNorm_zero]
      exact ENNReal.zero_lt_top⟩
  have hpow0 : chartJetNormPow U m 2 (fun _ _ => (0 : ℝ)) = 0 := by
    unfold chartJetNormPow
    simp only [nnnorm_zero, ENNReal.coe_zero,
      ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < ENNReal.toReal 2),
      lintegral_zero, Finset.sum_const_zero]
  have hle : (⨅ G, ⨅ (_ : HasChartWeakJet U m 2 (fun _ => (0 : ℝ)) G),
      chartJetNormPow U m 2 G) ≤ 0 :=
    (iInf₂_le (fun _ _ => (0 : ℝ)) h0jet).trans_eq hpow0
  change ((⨅ G, ⨅ (_ : HasChartWeakJet U m 2 (fun _ => (0 : ℝ)) G),
      chartJetNormPow U m 2 G) ^ (1 / ENNReal.toReal 2)).toReal = 0
  rw [le_antisymm hle (zero_le _)]
  simp

theorem floerTailNorm_eq_of_eq_on {n m : ℕ} {δ N : ℝ} {f g : PlaneCoord → Fin n → ℝ}
    (hfg : ∀ y ∈ endStrip N, f y = g y) :
    (IsFloerTail m δ N f ↔ IsFloerTail m δ N g) ∧
    floerTailNorm m δ N f = floerTailNorm m δ N g := by
  have hU := Seminorm.isOpen_endStrip' N
  have hiff : ∀ G, FloerTailJet m N f G ↔ FloerTailJet m N g G := fun G => by
    constructor <;> intro h i ab hab
    · have hae : (fun y => f y i) =ᵐ[volume.restrict (endStrip N)] fun y => g y i := by
        filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
        exact congrFun (hfg y hy) i
      exact ⟨chartWeakDerivWord_congr_left hU _ hae (h i ab hab).1, (h i ab hab).2⟩
    · have hae : (fun y => g y i) =ᵐ[volume.restrict (endStrip N)] fun y => f y i := by
        filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
        exact (congrFun (hfg y hy) i).symm
      exact ⟨chartWeakDerivWord_congr_left hU _ hae (h i ab hab).1, (h i ab hab).2⟩
  refine ⟨⟨fun ⟨G, hG, hf⟩ => ⟨G, (hiff G).mp hG, hf⟩,
           fun ⟨G, hG, hf⟩ => ⟨G, (hiff G).mpr hG, hf⟩⟩, ?_⟩
  unfold floerTailNorm
  simp_rw [hiff]

theorem floerTailNorm_zero_of_eq_zero {n m : ℕ} {δ N : ℝ} {f : PlaneCoord → Fin n → ℝ}
    (hf0 : ∀ y ∈ endStrip N, f y = 0) :
    IsFloerTail m δ N f ∧ floerTailNorm m δ N f = 0 := by
  have h0jet : FloerTailJet m N (fun _ => (0 : Fin n → ℝ)) (fun _ _ _ => 0) := fun i ab _ =>
    ⟨chartWeakDerivWord_zero (endStrip N) _, fun _ => rfl, aestronglyMeasurable_const⟩
  have hpow0 : floerTailJetPow (n := n) m δ N (fun _ _ _ => (0 : ℝ)) = 0 := by
    unfold floerTailJetPow
    simp only [Pi.zero_apply, zero_pow (by norm_num : 2 ≠ 0), zero_mul, ENNReal.ofReal_zero,
      lintegral_zero, Finset.sum_const_zero]
  have heq := floerTailNorm_eq_of_eq_on (m := m) (δ := δ) (N := N) hf0
  refine ⟨heq.1.mpr ⟨fun _ _ _ => 0, h0jet, by rw [hpow0]; exact ENNReal.zero_lt_top⟩, ?_⟩
  rw [heq.2]
  unfold floerTailNorm
  have hle : (⨅ G, ⨅ (_ : FloerTailJet m N (fun _ => (0 : Fin n → ℝ)) G),
      floerTailJetPow m δ N G) ≤ 0 :=
    (iInf₂_le (fun _ _ _ => (0 : ℝ)) h0jet).trans_eq hpow0
  rw [le_antisymm hle (zero_le _)]
  simp

theorem floerTailNorm_mono_order {n m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {δ N : ℝ}
    {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail m₂ δ N f) :
    IsFloerTail m₁ δ N f ∧ floerTailNorm m₁ δ N f ≤ floerTailNorm m₂ δ N f := by
  have hsub : chartMultiIndices m₁ ⊆ chartMultiIndices m₂ := by
    intro ab hab
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
    omega
  have hstep : ∀ G, FloerTailJet m₂ N f G →
      FloerTailJet m₁ N f G ∧ floerTailJetPow m₁ δ N G ≤ floerTailJetPow m₂ δ N G := fun G hG =>
    ⟨fun i ab hab => hG i ab (hsub hab),
     Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset hsub⟩
  obtain ⟨G0, hG0, hfin0⟩ := hf
  have h1 : IsFloerTail m₁ δ N f :=
    ⟨G0, (hstep G0 hG0).1, lt_of_le_of_lt (hstep G0 hG0).2 hfin0⟩
  refine ⟨h1, ?_⟩
  let I₁ := ⨅ G, ⨅ (_ : FloerTailJet m₁ N f G), floerTailJetPow m₁ δ N G
  let I₂ := ⨅ G, ⨅ (_ : FloerTailJet m₂ N f G), floerTailJetPow m₂ δ N G
  have hle : I₁ ≤ I₂ := le_iInf fun G => le_iInf fun hG =>
    (iInf₂_le G (hstep G hG).1).trans (hstep G hG).2
  have hfin₂ : I₂ ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (lt_of_le_of_lt (iInf₂_le G0 hG0) hfin0).ne
  exact ENNReal.toReal_mono hfin₂ (ENNReal.rpow_le_rpow hle (by norm_num))

private theorem weakDeriv_mono_local' {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ⊆ V) {v : PlaneCoord} {f g : PlaneCoord → ℝ} (h : chartWeakDeriv V v f g) :
    chartWeakDeriv U v f g := by
  refine ⟨h.1.mono_set hUV, h.2.1.mono_set hUV, fun φ hφ => ?_⟩
  have hφV : IsChartTestFunction V φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hUV⟩
  have hstep := h.2.2 φ hφV
  have h1 : (∫ y in V, f y * fderiv ℝ φ y v) = ∫ y in U, f y * fderiv ℝ φ y v := by
    rw [← integral_indicator hV.measurableSet, ← integral_indicator hU.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ U
    · simp only [Set.indicator_of_mem hy, Set.indicator_of_mem (hUV hy)]
    · by_cases hyV : y ∈ V
      · simp only [Set.indicator_of_not_mem hy, Set.indicator_of_mem hyV]
        have hnot : y ∉ tsupport φ := fun hmem => hy (hφ.2.2 hmem)
        have hev : φ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with z hz
          exact image_eq_zero_of_nmem_tsupport hz
        rw [hev.fderiv_eq, fderiv_const_apply, ContinuousLinearMap.zero_apply, mul_zero]
      · simp only [Set.indicator_of_not_mem hy, Set.indicator_of_not_mem hyV]
  have h2 : (∫ y in V, g y * φ y) = ∫ y in U, g y * φ y := by
    rw [← integral_indicator hV.measurableSet, ← integral_indicator hU.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ U
    · simp only [Set.indicator_of_mem hy, Set.indicator_of_mem (hUV hy)]
    · by_cases hyV : y ∈ V
      · simp only [Set.indicator_of_not_mem hy, Set.indicator_of_mem hyV]
        have hnot : y ∉ tsupport φ := fun hmem => hy (hφ.2.2 hmem)
        rw [image_eq_zero_of_nmem_tsupport hnot, mul_zero]
      · simp only [Set.indicator_of_not_mem hy, Set.indicator_of_not_mem hyV]
  rw [← h1, ← h2]; exact hstep

private theorem weakDerivWord_mono_local' {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ⊆ V) : ∀ (w : List PlaneCoord) {f g : PlaneCoord → ℝ},
      chartWeakDerivWord V w f g → chartWeakDerivWord U w f g
  | [], _, _, h => ae_mono (Measure.restrict_mono hUV le_rfl) h
  | _ :: w, _, _, ⟨h', hh', hd⟩ =>
    ⟨h', weakDerivWord_mono_local' hU hV hUV w hh', weakDeriv_mono_local' hU hV hUV hd⟩

/-- Arbitrary-sign axial shift of `IsFloerTail`: for any `L : ℝ` and `M ≥ N + L`,
shifting an `IsFloerTail m δ N` function by `-L` along the axis gives `IsFloerTail m δ M`. -/
theorem isFloerTail_shift_any {n m : ℕ} {δ N M : ℝ} (L : ℝ) (hNL : N + L ≤ M)
    {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail m δ N f) :
    IsFloerTail m δ M (fun y => f (y + !₂[0, -L])) := by
  obtain ⟨G, hG, hfin⟩ := hf
  let sh : PlaneCoord → PlaneCoord := fun y => y + !₂[0, -L]
  have hmp : MeasurePreserving sh volume volume := measurePreserving_add_right volume !₂[0, -L]
  have hme : MeasurableEmbedding sh := measurableEmbedding_addRight !₂[0, -L]
  have hpre_strip : sh '' endStrip M ⊆ endStrip N := by
    rintro _ ⟨y, hy, rfl⟩
    change N < y 1 + (-L)
    have : M < y 1 := hy
    linarith
  have hpre_per : sh '' endPeriod M ⊆ endPeriod N := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · change 0 ≤ y 0 + 0; linarith [hy.1]
    · change y 0 + 0 < 1; linarith [hy.2.1]
    · change N ≤ y 1 + (-L); linarith [hy.2.2]
  have hsh_word : ∀ {U : Set PlaneCoord} (w : List PlaneCoord)
      {p q : PlaneCoord → ℝ},
      chartWeakDerivWord (sh '' U) w p q →
      chartWeakDerivWord U w (fun y => p (sh y)) (fun y => q (sh y)) := by
    intro U w
    induction w with
    | nil =>
      intro p q h
      have hmpU : MeasurePreserving sh (volume.restrict U) (volume.restrict (sh '' U)) := by
        have hpre : sh ⁻¹' (sh '' U) = U := Set.preimage_image_eq U (add_left_injective _)
        have := hmp.restrict_preimage_emb hme (sh '' U)
        rwa [hpre] at this
      exact hmpU.quasiMeasurePreserving.ae h
    | cons v w ih =>
      intro p q ⟨h', hh', hd⟩
      exact ⟨fun y => h' (sh y), ih hh',
        ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.chartWeakDeriv_comp_add_right hd⟩
  have hM_open := Seminorm.isOpen_endStrip' M
  have hsh_open : IsOpen (sh '' endStrip M) :=
    (Homeomorph.addRight !₂[0, -L]).isOpenMap (endStrip M) hM_open
  have hmp_M : MeasurePreserving sh (volume.restrict (endStrip M))
      (volume.restrict (sh '' endStrip M)) := by
    have hpre : sh ⁻¹' (sh '' endStrip M) = endStrip M :=
      Set.preimage_image_eq _ (add_left_injective _)
    have := hmp.restrict_preimage_emb hme (sh '' endStrip M)
    rwa [hpre] at this
  let Gs : Fin n → ℕ × ℕ → PlaneCoord → ℝ := fun i ab y => G i ab (sh y)
  have hGs_jet : FloerTailJet m M (fun y => f (sh y)) Gs := by
    intro i ab hab
    refine ⟨?_, ?_, ?_⟩
    · have hres := weakDerivWord_mono_local' hsh_open (Seminorm.isOpen_endStrip' N)
        hpre_strip _ (hG i ab hab).1
      exact hsh_word _ hres
    · intro y
      have hcomm : sh (y + planeDir 0) = sh y + planeDir 0 := by simp [sh]; abel
      dsimp only [Gs]
      rw [hcomm, (hG i ab hab).2.1]
    · exact ((hG i ab hab).2.2.mono_set hpre_strip).comp_measurePreserving hmp_M
  refine ⟨Gs, hGs_jet, ?_⟩
  have hmp_P : MeasurePreserving sh (volume.restrict (endPeriod M))
      (volume.restrict (sh '' endPeriod M)) := by
    have hpre : sh ⁻¹' (sh '' endPeriod M) = endPeriod M :=
      Set.preimage_image_eq _ (add_left_injective _)
    have := hmp.restrict_preimage_emb hme (sh '' endPeriod M)
    rwa [hpre] at this
  have hle : floerTailJetPow m δ M Gs ≤
      ENNReal.ofReal (Real.exp (2 * δ * L)) * floerTailJetPow m δ N G := by
    unfold floerTailJetPow
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ab _ => ?_
    have hpt : ∀ y : PlaneCoord,
        ENNReal.ofReal ((Gs i ab y) ^ 2 * Real.exp (2 * δ * y 1)) =
          ENNReal.ofReal (Real.exp (2 * δ * L)) *
            ENNReal.ofReal ((G i ab (sh y)) ^ 2 * Real.exp (2 * δ * (sh y) 1)) := by
      intro y
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      have h1 : (sh y) 1 = y 1 - L := by
        change y 1 + (-L) = y 1 - L; ring
      have hexp : Real.exp (2 * δ * y 1) =
          Real.exp (2 * δ * L) * Real.exp (2 * δ * (y 1 - L)) := by
        rw [← Real.exp_add]; congr 1; ring
      dsimp only [Gs]
      rw [h1, hexp]; ring
    simp_rw [hpt]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_left' ?_ _
    rw [hmp_P.lintegral_comp_emb hme
      (fun z => ENNReal.ofReal ((G i ab z) ^ 2 * Real.exp (2 * δ * z 1)))]
    exact lintegral_mono_set hpre_per
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)

/-- Arbitrary-sign version of `ShiftComm.isFloerTail_of_shift_far` (no `0 ≤ L` requirement). -/
theorem isFloerTail_of_shift_far_any {x_a x_b : FloerOperatorDatum}
    (ht : x_a.raw.target = x_b.raw.target) (hk : x_a.raw.k = x_b.raw.k) (hδ : x_a.raw.δ = x_b.raw.δ)
    {m : ℕ} (hm : 4 ≤ m) (hmk : m ≤ x_b.raw.k)
    (b : Bool) (horb : HEq (floerOrbitAt x_a.raw.p x_a.raw.q b) (floerOrbitAt x_b.raw.p x_b.raw.q b))
    (c_a : FloerNormChoice x_a.raw) (c_b : FloerNormChoice x_b.raw)
    (htube : HEq (c_a.tube b) (c_b.tube b))
    (c₀ : ℝ)
    {ξ : FloerAlong x_a.raw} {f : FloerAlong x_b.raw}
    (hξ_tail : IsFloerTail m x_a.raw.δ c_a.cut (x_a.raw.tubeExpr b (c_a.tube b) ξ))
    (hper : IsPeriodicAE f) (hloc : x_b.raw.IsLocalSobolev m f)
    (R_far : ℝ)
    (hagree : ∀ y : PlaneCoord, R_far ≤ y 1 →
      HEq (x_b.raw.map.outward b y) (x_a.raw.map.outward b (y + !₂[0, -(if b then c₀ else -c₀)])) ∧
      HEq (f (reflectAt b y)) (ξ (reflectAt b (y + !₂[0, -(if b then c₀ else -c₀)])))) :
    IsFloerTail m x_b.raw.δ c_b.cut (x_b.raw.tubeExpr b (c_b.tube b) f) := by
  let L : ℝ := if b then c₀ else -c₀
  let M : ℝ := max c_b.cut (max R_far (c_a.cut + L + 1))
  have hL_le : c_a.cut + L ≤ M :=
    le_trans (by linarith) ((le_max_right _ _).trans (le_max_right _ _))
  have hshift_a : IsFloerTail m x_a.raw.δ M
      (fun y => x_a.raw.tubeExpr b (c_a.tube b) ξ (y + !₂[0, -L])) :=
    isFloerTail_shift_any L hL_le hξ_tail
  have hfar_b : IsFloerTail m x_b.raw.δ M (x_b.raw.tubeExpr b (c_b.tube b) f) := by
    cases x_a with | mk raw_a w_a =>
    cases x_b with | mk raw_b w_b =>
    cases raw_a with | mk T_a p_a q_a path_a map_a k_a δ_a sm_a =>
    cases raw_b with | mk T_b p_b q_b path_b map_b k_b δ_b sm_b =>
    dsimp only at ht hk hδ horb htube hagree hshift_a ⊢
    subst ht; subst hk; subst hδ
    have horb' : floerOrbitAt p_a q_a b = floerOrbitAt p_b q_b b := eq_of_heq horb
    have hshift_a' : IsFloerTail m δ_a M (fun y =>
        mfderiv T_a.I 𝓘(ℝ, Fin (c_a.tube b).n → ℝ)
          ((c_a.tube b).log (y 0 : FloerTime))
          (map_a.outward b (y + !₂[0, -L])) (ξ (reflectAt b (y + !₂[0, -L])))) := by
      refine tail_congr (Eventually.of_forall fun y => ?_) hshift_a
      have h0 : (y + !₂[0, -L]) 0 = y 0 := by simp
      unfold FloerCylinderInput.tubeExpr
      rw [h0]
    exact isFloerTail_heq_transfer horb' (c_a.tube b) (c_b.tube b) htube
      (fun y => map_a.outward b (y + !₂[0, -L])) (fun y => map_b.outward b y)
      (fun y => ξ (reflectAt b (y + !₂[0, -L]))) (fun y => f (reflectAt b y))
      (fun y hy => by
        have hRy : R_far ≤ y 1 := by
          have h1 : max R_far (c_a.cut + L + 1) ≤ M := le_max_right _ _
          have h2 : R_far ≤ max R_far (c_a.cut + L + 1) := le_max_left _ _
          linarith [show M < y 1 from hy]
        obtain ⟨hu, hf_eq⟩ := hagree y hRy
        exact ⟨eq_of_heq hu, eq_of_heq hf_eq⟩)
      hshift_a'
  set g : FloerAlong x_b.raw := fun y => f (y + (-⌊y 0⌋ : ℤ) • planeDir 0)
  have hgf : ∀ᵐ y : PlaneCoord, g y = f y := by
    have h : ∀ᵐ y : PlaneCoord, ∀ n : ℤ, f (y + n • planeDir 0) = f y :=
      ae_all_iff.2 fun n => Bound.Compact.Core.Shift.periodicAE_zsmul hper n
    filter_upwards [h] with y hy; exact hy _
  have hgp : Function.Periodic g (planeDir 0) := by
    intro y
    have e0 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
    show f (y + planeDir 0 + (-⌊(y + planeDir 0) 0⌋ : ℤ) • planeDir 0) =
      f (y + (-⌊y 0⌋ : ℤ) • planeDir 0)
    rw [e0, Int.floor_add_one]; congr 1; rw [neg_add, add_zsmul, neg_one_zsmul]; abel
  have hg_loc : x_b.raw.IsLocalSobolev m g := by
    intro P i
    refine (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant P.region P.isOpen_region
      m 2 ⟨by norm_num, by norm_num⟩ (fun y => P.expr f y i) (fun y => P.expr g y i) ?_ (hloc P i)).1
    filter_upwards [ae_restrict_of_ae hgf] with y hy
    simp only [FloerPatch.expr, hy]
  have hgf_ref : ∀ᵐ y : PlaneCoord, g (reflectAt b y) = f (reflectAt b y) := by
    cases b with
    | true => exact hgf
    | false =>
      have href : ∀ y : PlaneCoord, reflectAt false y =
          ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.refl1 y := fun y => by
        ext j; fin_cases j <;>
          simp [reflectAt, planeDir,
            ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.refl1_zero,
            ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.refl1_one]
        ring
      simpa only [href] using
        ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.refl1.measurePreserving.quasiMeasurePreserving.ae hgf
  have hfar_g : IsFloerTail m x_b.raw.δ M (x_b.raw.tubeExpr b (c_b.tube b) g) :=
    tail_congr (by filter_upwards [ae_restrict_of_ae hgf_ref] with y hy; simp only [FloerCylinderInput.tubeExpr, hy])
      hfar_b
  obtain ⟨M', hM', hin⟩ := inward c_b b
  have hg_tail : IsFloerTail m x_b.raw.δ c_b.cut (x_b.raw.tubeExpr b (c_b.tube b) g) :=
    tail_glue x_b.raw.small.2.1.le hM' _ (tubeExpr_periodic_of_periodic b (c_b.tube b) g hgp)
      (fun z hz => tube_local hm hmk b (c_b.tube b) M' hin g hg_loc z hz)
      hfar_g (le_max_left _ _)
  exact tail_congr (by filter_upwards [ae_restrict_of_ae hgf_ref] with y hy; simp only [FloerCylinderInput.tubeExpr, hy])
    hg_tail

theorem isLocalSobolev_add {X : FloerCylinderInput} {m : ℕ} {f g : FloerAlong X}
    (hf : X.IsLocalSobolev m f) (hg : X.IsLocalSobolev m g) :
    X.IsLocalSobolev m (fun y => f y + g y) := by
  intro P i
  obtain ⟨Gf, hGf⟩ := hf P i
  obtain ⟨Gg, hGg⟩ := hg P i
  refine ⟨fun ab y => Gf ab y + Gg ab y, fun ab hab => ?_⟩
  have hsum := chartWeakDerivMulti_finset_sum' (Finset.univ : Finset (Fin 2)) P.isOpen_region ab
    (fun j y => if j = 0 then P.expr f y i else P.expr g y i)
    (fun j y => if j = 0 then Gf ab y else Gg ab y)
    (fun j _ => by fin_cases j <;> [exact (hGf ab hab).1; exact (hGg ab hab).1])
  have hfun : (fun y => ∑ j : Fin 2, if j = 0 then P.expr f y i else P.expr g y i) =
      fun y => P.expr (fun z => f z + g z) y i := by
    funext y; rw [Fin.sum_univ_two]
    simp only [↓reduceIte, Fin.reduceEq, FloerPatch.expr, map_add, Pi.add_apply]
  have hGfun : (fun y => ∑ j : Fin 2, if j = 0 then Gf ab y else Gg ab y) =
      fun y => Gf ab y + Gg ab y := by
    funext y; rw [Fin.sum_univ_two]; simp only [↓reduceIte, Fin.reduceEq]
  rw [hfun, hGfun] at hsum
  have h1 : Memℒp (Gf ab) 2 (volume.restrict P.region) := (hGf ab hab).2
  have h2 : Memℒp (Gg ab) 2 (volume.restrict P.region) := (hGg ab hab).2
  exact ⟨hsum, h1.add h2⟩

theorem isLocalSobolev_neg {X : FloerCylinderInput} {m : ℕ} {f : FloerAlong X}
    (hf : X.IsLocalSobolev m f) : X.IsLocalSobolev m (fun y => -f y) := by
  have heq : (fun y => -f y) = fun y => (-1 : ℝ) • f (y - !₂[0, 0]) := by
    funext y
    have h0 : y - !₂[0, 0] = y := by ext j; fin_cases j <;> simp
    rw [h0, neg_one_smul]
  rw [heq]
  exact isLocalSobolev_shiftCutoff (X_a := X) (X_b := X) rfl rfl m 0 contDiff_const isOpen_univ
    (Set.subset_univ _) (fun _ _ _ => by simp only [sub_zero]) hf

theorem isLocalSobolev_sub {X : FloerCylinderInput} {m : ℕ} {f g : FloerAlong X}
    (hf : X.IsLocalSobolev m f) (hg : X.IsLocalSobolev m g) :
    X.IsLocalSobolev m (fun y => f y - g y) := by
  have heq : (fun y => f y - g y) = fun y => f y + (-g y) := funext fun y => sub_eq_add_neg _ _
  rw [heq]
  exact isLocalSobolev_add hf (isLocalSobolev_neg hg)

end NormAndCarrierHelpers

section PieceOperators

variable {T : FloerTarget}

/-- Helper: build a bounded linear map `P₁.Y →L[ℝ] P₂.Y` (or `P₁.W →L[ℝ] P₂.Y`) from a linear
representative rule and a norm bound `C`. -/
private def mkTargetCLM
    {x₂ : FloerOperatorDatum} {E₁ E₂ : Type}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {F₁ : Type} [AddCommGroup F₁] [Module ℝ F₁]
    {carr₁ : Set F₁} {norm₁ : F₁ → ℝ} {rel₁ : E₁ → F₁ → Prop}
    (hR₁ : IsClassRealization E₁ rel₁ carr₁ norm₁)
    (mt₂ : FloerTargetModel x₂ E₂)
    (opRep : F₁ → FloerForms x₂.raw)
    (hadd : ∀ f g, opRep (f + g) = opRep f + opRep g)
    (hsmul : ∀ (r : ℝ) f, opRep (r • f) = r • opRep f)
    (hmem : ∀ f ∈ carr₁, opRep f ∈ mt₂.choice.targetCarrier)
    (hae : ∀ f g, (∀ v : E₁, rel₁ v f → rel₁ v g → AEEqOnPlane (opRep f) (opRep g)))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ f ∈ carr₁, mt₂.choice.targetNorm (opRep f) ≤ C * norm₁ f) :
    {T : E₁ →L[ℝ] E₂ // ‖T‖ ≤ C ∧ ∀ v f, rel₁ v f → mt₂.rel (T v) (opRep f)} := by
  have hex : ∀ v : E₁, ∃ u : E₂, ∀ f, rel₁ v f → mt₂.rel u (opRep f) := by
    intro v
    obtain ⟨f₀, hf₀⟩ := hR₁.exists_rep v
    obtain ⟨u, hu⟩ := mt₂.isRealization.surj (opRep f₀) (hmem f₀ (hR₁.rep_mem v f₀ hf₀))
    refine ⟨u, fun f hf => ?_⟩
    exact mt₂.ae_rep u (opRep f₀) (opRep f) hu (hae f₀ f v hf₀ hf) (hmem f (hR₁.rep_mem v f hf))
  let toFun : E₁ → E₂ := fun v => Classical.choose (hex v)
  have hrel : ∀ v f, rel₁ v f → mt₂.rel (toFun v) (opRep f) :=
    fun v f hf => Classical.choose_spec (hex v) f hf
  let lin : E₁ →ₗ[ℝ] E₂ :=
    { toFun := toFun
      map_add' := fun v₁ v₂ => by
        obtain ⟨f₁, hf₁⟩ := hR₁.exists_rep v₁
        obtain ⟨f₂, hf₂⟩ := hR₁.exists_rep v₂
        have hsum := hrel (v₁ + v₂) (f₁ + f₂) (hR₁.rel_add v₁ v₂ f₁ f₂ hf₁ hf₂)
        rw [hadd] at hsum
        exact mt₂.rel_injective hsum (mt₂.isRealization.rel_add _ _ _ _ (hrel v₁ f₁ hf₁) (hrel v₂ f₂ hf₂))
      map_smul' := fun r v => by
        obtain ⟨f, hf⟩ := hR₁.exists_rep v
        have hsm := hrel (r • v) (r • f) (hR₁.rel_smul r v f hf)
        rw [hsmul] at hsm
        exact mt₂.rel_injective hsm (mt₂.isRealization.rel_smul r _ _ (hrel v f hf)) }
  have hnorm : ∀ v : E₁, ‖lin v‖ ≤ C * ‖v‖ := by
    intro v
    obtain ⟨f, hf⟩ := hR₁.exists_rep v
    change ‖toFun v‖ ≤ C * ‖v‖
    rw [mt₂.isRealization.norm_rep (toFun v) (opRep f) (hrel v f hf), hR₁.norm_rep v f hf]
    exact hbound f (hR₁.rep_mem v f hf)
  refine ⟨lin.mkContinuous C hnorm, LinearMap.mkContinuous_norm_le lin hC hnorm, hrel⟩

/-- **Building block 1 (`diagAxisMulY`)**: multiplying a form in `P.Y` by a smooth axial function `ψ`
that equals `1` on `[-(R₀ + 2), R₀ + 2]` and has derivatives bounded by `B` up to order `k - 1`
yields a continuous linear map `P.Y →L[ℝ] P.Y`. -/
def diagAxisMulY {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m : FloerModelledDatum T p q k δ} {C : FloerCompactStabilization m}
    {R₀ : ℕ} {A_pos : FloerTube p} {A_neg : FloerTube q}
    (P : AdaptedPiece m C R₀ A_pos A_neg)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψ1 : ∀ s : ℝ, |s| ≤ (R₀ : ℝ) + 2 → ψ s = 1)
    {B : ℝ} (hB : 0 ≤ B) (hψB : ∀ r ≤ k - 1, ∀ s : ℝ, |iteratedDeriv r ψ s| ≤ B) :
    {op : P.Y →L[ℝ] P.Y // ∀ u η, P.mt.rel u η → P.mt.rel (op u) (fun y => ψ (y 1) • η y)} := by
  let x := m.stage.includeData.1
  let opRep : FloerForms x.raw → FloerForms x.raw := fun η y => ψ (y 1) • η y
  let K : ℝ := 1 + (k : ℝ) * ((2 : ℝ) ^ (k - 1) * B)
  have hK : 0 ≤ K := by positivity
  have hmem_and_bound : ∀ η ∈ P.mt.choice.targetCarrier,
      opRep η ∈ P.mt.choice.targetCarrier ∧
      P.mt.choice.targetNorm (opRep η) ≤ K * P.mt.choice.targetNorm η := by
    intro η hη
    have hper : IsPeriodicAE (opRep η) := by
      filter_upwards [hη.1] with y hy
      have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
      simp only [opRep, h1, hy]
    have hanti : AntiLinearForm x.raw (opRep η) := by
      filter_upwards [hη.2.1] with y hy v
      simp only [opRep, x, ContinuousLinearMap.smul_apply, hy v, _root_.map_smul, smul_neg]
    have hcomp : ∀ d : Fin 2,
        x.raw.IsLocalSobolev (x.raw.k - 1) (fun y => opRep η y (planeDir d)) ∧
        (∀ b : Bool, IsFloerTail (x.raw.k - 1) x.raw.δ P.mt.choice.cut
          (x.raw.tubeExpr b (P.mt.choice.tube b) (fun y => opRep η y (planeDir d)))) ∧
        P.mt.choice.alongNorm (x.raw.k - 1) x.raw.δ (fun y => opRep η y (planeDir d)) ≤
          K * P.mt.choice.alongNorm (x.raw.k - 1) x.raw.δ (fun y => η y (planeDir d)) := by
      intro d
      have hloc_d : x.raw.IsLocalSobolev (x.raw.k - 1) (fun y => opRep η y (planeDir d)) := by
        have heq : (fun y => opRep η y (planeDir d)) =
            fun y => ψ (y 1) • (η (y - !₂[0, 0]) (planeDir d)) := by
          funext y
          have h0 : y - !₂[0, 0] = y := by ext j; fin_cases j <;> simp
          simp only [opRep, h0]
          rfl
        rw [heq]
        exact isLocalSobolev_shiftCutoff (X_a := x.raw) (X_b := x.raw) rfl rfl (x.raw.k - 1) 0
          hψ isOpen_univ (Set.subset_univ _) (fun _ _ _ => by simp only [sub_zero]) (hη.2.2 d).1
      have htail_d : ∀ b : Bool,
          IsFloerTail (x.raw.k - 1) x.raw.δ P.mt.choice.cut
            (x.raw.tubeExpr b (P.mt.choice.tube b) (fun y => opRep η y (planeDir d))) ∧
          floerTailNorm (x.raw.k - 1) x.raw.δ P.mt.choice.cut
            (x.raw.tubeExpr b (P.mt.choice.tube b) (fun y => opRep η y (planeDir d))) ≤
            ((k : ℝ) * ((2 : ℝ) ^ (k - 1) * B)) *
              floerTailNorm (x.raw.k - 1) x.raw.δ P.mt.choice.cut
                (x.raw.tubeExpr b (P.mt.choice.tube b) (fun y => η y (planeDir d))) := by
        intro b
        let ψb : ℝ → ℝ := fun s => ψ (if b then s else -s)
        have hψb_cd : ContDiff ℝ ∞ ψb := by
          cases b
          · exact hψ.comp contDiff_neg
          · exact hψ
        have hψb_B : ∀ r ≤ k - 1, ∀ s : ℝ, |iteratedDeriv r ψb s| ≤ B := by
          intro r hr s
          cases b
          · change |iteratedDeriv r (fun t => ψ (-t)) s| ≤ B
            rw [iteratedDeriv_comp_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            exact hψB r hr (-s)
          · exact hψB r hr s
        have hte_eq : x.raw.tubeExpr b (P.mt.choice.tube b) (fun y => opRep η y (planeDir d)) =
            fun y => ψb (y 1) • x.raw.tubeExpr b (P.mt.choice.tube b) (fun y => η y (planeDir d)) y := by
          funext y
          have h1 : (reflectAt b y) 1 = if b then y 1 else -y 1 := by
            cases b <;> simp [reflectAt, planeDir]; ring
          unfold FloerCylinderInput.tubeExpr opRep
          dsimp only
          rw [h1, ContinuousLinearMap.smul_apply]
          exact _root_.map_smul _ _ _
        rw [hte_eq]
        have hkpos : 1 ≤ k := le_trans (by norm_num) x.raw.small.1
        have hkcast : ((x.raw.k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
          change ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ)
          rw [Nat.cast_sub hkpos, Nat.cast_one]; ring
        have hres := floerTailNorm_le_of_jetPow (C := (k : ℝ) * ((2 : ℝ) ^ (k - 1) * B))
          (by positivity) ((hη.2.2 d).2 b) fun G hG => by
            have ha := axisMulJet_tail (m := x.raw.k - 1) (δ := x.raw.δ) (N := P.mt.choice.cut)
              hB hψb_cd (fun r hr s _ => hψb_B r hr s) hG
            refine ⟨_, ha.1, ?_⟩
            simpa only [hkcast, mul_pow] using ha.2
        exact hres
      refine ⟨hloc_d, fun b => (htail_d b).1, ?_⟩
      unfold FloerNormChoice.alongNorm
      have hpatches :
          (∑ j, chartSobolevNormVec (P.mt.choice.patch j).region (x.raw.k - 1) 2
            ((P.mt.choice.patch j).expr (fun y => opRep η y (planeDir d)))) =
          ∑ j, chartSobolevNormVec (P.mt.choice.patch j).region (x.raw.k - 1) 2
            ((P.mt.choice.patch j).expr (fun y => η y (planeDir d))) := by
        refine Finset.sum_congr rfl fun j _ =>
          chartSobolevNormVec_eq_of_eq_on (P.mt.choice.patch j).isOpen_region _ fun y hy => ?_
        have hyb : |y 1| < (R₀ : ℝ) + 2 := by
          have hpb : ∀ (c' : FloerNormChoice x.raw) (_ : c' = P.c) (j' : Fin c'.m) (z : PlaneCoord),
              z ∈ (c'.patch j').region → |z 1| < (R₀ : ℝ) + 2 := by
            rintro _ rfl j' z hz; exact P.patch_bound j' z hz
          exact hpb P.mt.choice P.mt_choice j y hy
        simp only [FloerPatch.expr, opRep, ContinuousLinearMap.smul_apply, hψ1 (y 1) hyb.le,
          one_smul]
        rfl
      rw [hpatches]
      have hp_nn : 0 ≤ ∑ j, chartSobolevNormVec (P.mt.choice.patch j).region (x.raw.k - 1) 2
          ((P.mt.choice.patch j).expr (fun y => η y (planeDir d))) :=
        Finset.sum_nonneg fun _ _ => chartSobolevNormVec_nonneg' _ _ _
      have ht_le : (∑ b : Bool, floerTailNorm (x.raw.k - 1) x.raw.δ P.mt.choice.cut
            (x.raw.tubeExpr b (P.mt.choice.tube b) (fun y => opRep η y (planeDir d)))) ≤
          ((k : ℝ) * ((2 : ℝ) ^ (k - 1) * B)) *
            ∑ b : Bool, floerTailNorm (x.raw.k - 1) x.raw.δ P.mt.choice.cut
              (x.raw.tubeExpr b (P.mt.choice.tube b) (fun y => η y (planeDir d))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun b _ => (htail_d b).2
      have ht_nn : 0 ≤ ∑ b : Bool, floerTailNorm (x.raw.k - 1) x.raw.δ P.mt.choice.cut
          (x.raw.tubeExpr b (P.mt.choice.tube b) (fun y => η y (planeDir d))) :=
        Finset.sum_nonneg fun _ _ => floerTailNorm_nonneg' _
      have hK1 : 1 ≤ K := by dsimp only [K]; linarith [show 0 ≤ (k : ℝ) * ((2 : ℝ) ^ (k - 1) * B) by positivity]
      have hK2 : (k : ℝ) * ((2 : ℝ) ^ (k - 1) * B) ≤ K := by dsimp only [K]; linarith
      nlinarith
    refine ⟨⟨hper, hanti, fun d => ⟨(hcomp d).1, (hcomp d).2.1⟩⟩, ?_⟩
    unfold FloerNormChoice.targetNorm
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun d _ => (hcomp d).2.2
  obtain ⟨op, _, hrel⟩ := mkTargetCLM P.mt.isRealization P.mt opRep
    (fun f g => by funext y; simp [opRep, smul_add])
    (fun r f => by
      funext y; ext v
      simp only [opRep, Pi.smul_apply, ContinuousLinearMap.smul_apply]
      exact smul_comm _ _ _)
    (fun f hf => (hmem_and_bound f hf).1)
    (fun f g u hf hg => by
      have hae : AEEqOnPlane f g := by
        have := P.mt.isRealization.rel_add u (-u) f (-g) hf
          (by simpa using P.mt.isRealization.rel_smul (-1) u g hg)
        rw [add_neg_cancel] at this
        have h0 : P.mt.choice.targetNorm (f + -g) = 0 := by
          rw [← P.mt.isRealization.norm_rep 0 (f + -g) this, norm_zero]
        have hmem_diff := P.mt.isRealization.rep_mem 0 (f + -g) this
        have hd0 : ∀ d : Fin 2, ∀ᵐ y : PlaneCoord, (f + -g) y (planeDir d) = 0 := fun d => by
          have hal : P.mt.choice.alongNorm (x.raw.k - 1) x.raw.δ (fun y => (f + -g) y (planeDir d)) = 0 := by
            have hle : P.mt.choice.alongNorm (x.raw.k - 1) x.raw.δ (fun y => (f + -g) y (planeDir d)) ≤
                P.mt.choice.targetNorm (f + -g) :=
              Finset.single_le_sum
                (f := fun d' : Fin 2 => P.mt.choice.alongNorm (x.raw.k - 1) x.raw.δ (fun y => (f + -g) y (planeDir d')))
                (fun _ _ => alongNorm_nonneg _ _ _ _) (Finset.mem_univ d)
            exact le_antisymm (hle.trans_eq h0) (alongNorm_nonneg _ _ _ _)
          exact ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.ae_zero_of_alongNorm
            P.mt.choice (x.raw.k - 1) (by filter_upwards [hmem_diff.1] with y hy; simp [hy])
            (hmem_diff.2.2 d).1 (hmem_diff.2.2 d).2 hal
        filter_upwards [hd0 0, hd0 1] with y h0y h1y
        ext v
        have hv : v = v 0 • planeDir 0 + v 1 • planeDir 1 := by
          ext j; fin_cases j <;> simp [planeDir]
        rw [hv]
        simp only [map_add, _root_.map_smul]
        have heq0 : f y (planeDir 0) = g y (planeDir 0) :=
          sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h0y)
        have heq1 : f y (planeDir 1) = g y (planeDir 1) :=
          sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h1y)
        rw [heq0, heq1]
      filter_upwards [hae] with y hy
      simp only [opRep, hy])
    K hK (fun f hf => (hmem_and_bound f hf).2)
  exact ⟨op, hrel⟩

/-- Shared reflection-shift coordinate identity for opposite ends `b_src = !b_dst`. -/
theorem reflectAt_shift_eq_refShift (b_dst : Bool) (g : ℝ) (y : PlaneCoord) :
    reflectAt b_dst y - !₂[0, if b_dst then 2 * g else -(2 * g)] =
      reflectAt (!b_dst) (refShift g y) := by
  cases b_dst <;> ext i <;> fin_cases i <;> simp [reflectAt, planeDir, refShift] <;> ring

/-- Opposite-end coordinate sign identity. -/
theorem reflectAt_not_coord1 (b : Bool) (y : PlaneCoord) :
    (if b then (reflectAt (!b) y) 1 else -(reflectAt (!b) y) 1) = -y 1 := by
  cases b <;> (simp [reflectAt, planeDir]; try ring)

theorem reflectAt_same_coord1 (b : Bool) (y : PlaneCoord) :
    (if b then (reflectAt b y) 1 else -(reflectAt b y) 1) = y 1 := by
  cases b <;> (simp [reflectAt, planeDir]; try ring)

private theorem endConst_outward_eq {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m : FloerModelledDatum T p q k δ} {R₀ : ℕ}
    (hSm : IsSmoothEndConstantAt m R₀) (b : Bool) (y : PlaneCoord) (hy : (R₀ : ℝ) + 1 < y 1) :
    m.stage.includeData.1.raw.map.outward b y = (floerOrbitAt p q b).loop (y 0 : FloerTime) := by
  have hy0 : 0 ≤ y 1 := by linarith [Nat.cast_nonneg (α := ℝ) R₀]
  have h1 := hSm.2 (reflectAt b y) (by
    cases b
    · have hrc : (reflectAt false y) 1 = -y 1 := by simp [reflectAt, planeDir]; ring
      rw [hrc, abs_of_neg (by linarith)]; linarith
    · have hrc : (reflectAt true y) 1 = y 1 := rfl
      rw [hrc, abs_of_nonneg hy0]; linarith)
  cases b
  · have hneg : ¬ (0 ≤ -y 1) := by linarith
    have hrc0 : (reflectAt false y) 0 = y 0 := by simp [reflectAt, planeDir]
    have hrc1 : (reflectAt false y) 1 = -y 1 := by simp [reflectAt, planeDir]; ring
    rw [FloerCylinderMap.outward]
    simp only [Bool.false_eq_true, ↓reduceIte, floerOrbitAt]
    simpa only [FloerCylinderMap.outward, ↓reduceIte, hrc0, hrc1, hneg] using h1
  · have hrc0 : (reflectAt true y) 0 = y 0 := rfl
    have hrc1 : (reflectAt true y) 1 = y 1 := rfl
    rw [FloerCylinderMap.outward]
    simp only [↓reduceIte, floerOrbitAt]
    simpa only [FloerCylinderMap.outward, ↓reduceIte, hrc0, hrc1, hy0] using h1

private theorem endConst_map_agree_shift {p₁ q₁ p₂ q₂ : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m_src : FloerModelledDatum T p₁ q₁ k δ} {m_dst : FloerModelledDatum T p₂ q₂ k δ}
    {R₀ : ℕ} (hSm_src : IsSmoothEndConstantAt m_src R₀) (hSm_dst : IsSmoothEndConstantAt m_dst R₀)
    (b_dst : Bool) (horb : floerOrbitAt p₁ q₁ (!b_dst) = floerOrbitAt p₂ q₂ b_dst)
    (g s : ℝ)
    (hs1 : (R₀ : ℝ) < (if b_dst then s else -s))
    (hs2 : (R₀ : ℝ) < 2 * g - (if b_dst then s else -s)) (t : FloerTime) :
    m_dst.stage.includeData.1.raw.map.u (t, s) =
      m_src.stage.includeData.1.raw.map.u (t, s - (if b_dst then 2 * g else -(2 * g))) := by
  have hdst_u : m_dst.stage.includeData.1.raw.map.u (t, s) = (floerOrbitAt p₂ q₂ b_dst).loop t := by
    induction t using QuotientAddGroup.induction_on with
    | H t₀ =>
      have h1 := hSm_dst.2 !₂[t₀, s] (by
        change (R₀ : ℝ) ≤ |s|
        cases b_dst
        · simp only [Bool.false_eq_true, ↓reduceIte] at hs1
          rw [abs_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) R₀])]; linarith
        · simp only [↓reduceIte] at hs1
          rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) R₀])]; linarith)
      have h0_eq : !₂[t₀, s] 0 = t₀ := rfl
      have h1_eq : !₂[t₀, s] 1 = s := rfl
      rw [FloerCylinderMap.outward, h0_eq, h1_eq] at h1
      cases b_dst
      · simp only [Bool.false_eq_true, ↓reduceIte] at hs1
        have hneg : ¬ (0 ≤ s) := by linarith [Nat.cast_nonneg (α := ℝ) R₀]
        simpa only [floerOrbitAt, Bool.false_eq_true, ↓reduceIte, hneg] using h1
      · simp only [↓reduceIte] at hs1
        have hpos : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) R₀]
        simpa only [floerOrbitAt, ↓reduceIte, hpos] using h1
  have hsrc_u : m_src.stage.includeData.1.raw.map.u (t, s - (if b_dst then 2 * g else -(2 * g))) =
      (floerOrbitAt p₁ q₁ (!b_dst)).loop t := by
    induction t using QuotientAddGroup.induction_on with
    | H t₀ =>
      let s_shift : ℝ := if b_dst then 2 * g else -(2 * g)
      have h1 := hSm_src.2 !₂[t₀, s - s_shift] (by
        change (R₀ : ℝ) ≤ |s - s_shift|
        cases b_dst
        · simp only [Bool.false_eq_true, ↓reduceIte, s_shift] at hs2 ⊢
          rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) R₀])]; linarith
        · simp only [↓reduceIte, s_shift] at hs2 ⊢
          rw [abs_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) R₀])]; linarith)
      have h0_eq : !₂[t₀, s - s_shift] 0 = t₀ := rfl
      have h1_eq : !₂[t₀, s - s_shift] 1 = s - s_shift := rfl
      rw [FloerCylinderMap.outward, h0_eq, h1_eq] at h1
      cases b_dst
      · simp only [Bool.false_eq_true, ↓reduceIte, s_shift] at hs2 h1 ⊢
        have hpos : 0 ≤ s - -(2 * g) := by linarith [Nat.cast_nonneg (α := ℝ) R₀]
        simpa only [floerOrbitAt, Bool.not_false, ↓reduceIte, hpos] using h1
      · simp only [↓reduceIte, s_shift] at hs2 h1 ⊢
        have hneg : ¬ (0 ≤ s - 2 * g) := by linarith [Nat.cast_nonneg (α := ℝ) R₀]
        simpa only [floerOrbitAt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hneg] using h1
  rw [hdst_u, hsrc_u, horb]

private theorem tubeExpr_heq_tail_norm
    {o_src o_dst : FloerEnd T} (ho : o_src = o_dst)
    (A_src : FloerTube o_src) (A_dst : FloerTube o_dst) (hA : HEq A_src A_dst)
    {m : ℕ} {δ N : ℝ} (u : PlaneCoord → T.M) (f : PlaneCoord → T.E)
    (hf : IsFloerTail m δ N (fun y =>
      mfderiv T.I 𝓘(ℝ, Fin A_src.n → ℝ) (A_src.log (y 0 : FloerTime)) (u y) (f y))) :
    IsFloerTail m δ N (fun y =>
      mfderiv T.I 𝓘(ℝ, Fin A_dst.n → ℝ) (A_dst.log (y 0 : FloerTime)) (u y) (f y)) ∧
    floerTailNorm m δ N (fun y =>
      mfderiv T.I 𝓘(ℝ, Fin A_dst.n → ℝ) (A_dst.log (y 0 : FloerTime)) (u y) (f y)) =
    floerTailNorm m δ N (fun y =>
      mfderiv T.I 𝓘(ℝ, Fin A_src.n → ℝ) (A_src.log (y 0 : FloerTime)) (u y) (f y)) := by
  cases ho
  cases eq_of_heq hA
  exact ⟨hf, rfl⟩

/-- **Building block 2 (`crossTailShiftY`)**: off-diagonal cutoff transfer `P_src.Y →L[ℝ] P_dst.Y`
between two smooth end-constant pieces sharing orbit `o`, tube `A`, and matching `(H, J)` on
opposite ends `b_src = !b_dst`. -/
def crossTailShiftY {p₁ q₁ p₂ q₂ : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m_src : FloerModelledDatum T p₁ q₁ k δ} {C_src : FloerCompactStabilization m_src}
    {m_dst : FloerModelledDatum T p₂ q₂ k δ} {C_dst : FloerCompactStabilization m_dst}
    {R₀ : ℕ} {A_pos₁ : FloerTube p₁} {A_neg₁ : FloerTube q₁}
    {A_pos₂ : FloerTube p₂} {A_neg₂ : FloerTube q₂}
    (P_src : AdaptedPiece m_src C_src R₀ A_pos₁ A_neg₁)
    (P_dst : AdaptedPiece m_dst C_dst R₀ A_pos₂ A_neg₂)
    (hSm_src : IsSmoothEndConstantAt m_src R₀) (hSm_dst : IsSmoothEndConstantAt m_dst R₀)
    (b_dst : Bool)
    (horb : floerOrbitAt p₁ q₁ (!b_dst) = floerOrbitAt p₂ q₂ b_dst)
    (htube : HEq (P_src.c.tube (!b_dst)) (P_dst.c.tube b_dst))
    (hJ_end : ∀ s₁ s₂ : ℝ, (R₀ : ℝ) < (if !b_dst then s₁ else -s₁) →
      (R₀ : ℝ) < (if b_dst then s₂ else -s₂) →
      m_dst.stage.path.J s₂ = m_src.stage.path.J s₁)
    (g u v : ℝ) (hu : (R₀ : ℝ) + 2 ≤ u) (huv : u ≤ v) (hv : (R₀ : ℝ) + 2 ≤ 2 * g - v)
    (ψ_out : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ_out)
    (hψ_supp : ∀ s : ℝ, s < u ∨ v < s → ψ_out s = 0) :
    {op : P_src.Y →L[ℝ] P_dst.Y //
      ∀ w η, P_src.mt.rel w η →
        P_dst.mt.rel (op w) (fun y =>
          ψ_out (if b_dst then y 1 else -y 1) •
            η (y - !₂[0, if b_dst then 2 * g else -(2 * g)]))} := by
  let x_src := m_src.stage.includeData.1
  let x_dst := m_dst.stage.includeData.1
  let s_shift : ℝ := if b_dst then 2 * g else -(2 * g)
  let ψ_dst : ℝ → ℝ := fun s => ψ_out (if b_dst then s else -s)
  let opRep : FloerForms x_src.raw → FloerForms x_dst.raw :=
    fun η y => ψ_dst (y 1) • η (y - !₂[0, s_shift])
  let B : ℝ := Classical.choose (exists_compact_deriv_bound hψ hψ_supp (k - 1))
  have hB_spec := Classical.choose_spec (exists_compact_deriv_bound hψ hψ_supp (k - 1))
  have hB0 : 0 ≤ B := hB_spec.1
  have hψB : ∀ r ≤ k - 1, ∀ s : ℝ, |iteratedDeriv r ψ_out s| ≤ B := hB_spec.2
  let K : ℝ := (k : ℝ) * ((2 : ℝ) ^ (k - 1) * B) * Real.exp (2 * δ * (v - g))
  have hK : 0 ≤ K := by positivity
  have hψ_dst_cd : ContDiff ℝ ∞ ψ_dst := by
    cases b_dst
    · exact hψ.comp contDiff_neg
    · exact hψ
  let I_s : Set ℝ := {s : ℝ | (R₀ : ℝ) < (if b_dst then s else -s) ∧
    (R₀ : ℝ) < 2 * g - (if b_dst then s else -s)}
  have hIo : IsOpen I_s := by
    cases b_dst
    · exact (isOpen_lt continuous_const continuous_neg).inter
        (isOpen_lt continuous_const (continuous_const.sub continuous_neg))
    · exact (isOpen_lt continuous_const continuous_id).inter
        (isOpen_lt continuous_const (continuous_const.sub continuous_id))
  have hsupp_I : tsupport ψ_dst ⊆ I_s := by
    let cl : Set ℝ := {s : ℝ | u ≤ (if b_dst then s else -s) ∧ (if b_dst then s else -s) ≤ v}
    have hcl_closed : IsClosed cl := by
      cases b_dst
      · exact (isClosed_le continuous_const continuous_neg).inter
          (isClosed_le continuous_neg continuous_const)
      · exact (isClosed_le continuous_const continuous_id).inter
          (isClosed_le continuous_id continuous_const)
    have hsub : Function.support ψ_dst ⊆ cl := by
      intro s hs
      by_contra hnot
      have hor : (if b_dst then s else -s) < u ∨ v < (if b_dst then s else -s) := by
        by_contra h; push_neg at h; exact hnot h
      exact hs (hψ_supp _ hor)
    exact (closure_minimal hsub hcl_closed).trans fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hmap_agree : ∀ s ∈ I_s, ∀ t : FloerTime,
      x_dst.raw.map.u (t, s) = x_src.raw.map.u (t, s - s_shift) :=
    fun s hs t => endConst_map_agree_shift hSm_src hSm_dst b_dst horb g s hs.1 hs.2 t
  have hmem_and_bound : ∀ η ∈ P_src.mt.choice.targetCarrier,
      opRep η ∈ P_dst.mt.choice.targetCarrier ∧
      P_dst.mt.choice.targetNorm (opRep η) ≤ K * P_src.mt.choice.targetNorm η := by
    intro η hη
    have hper : IsPeriodicAE (opRep η) := by
      have hsh := (measurePreserving_add_right volume (-!₂[0, s_shift])).quasiMeasurePreserving.ae hη.1
      filter_upwards [hsh] with y hy
      have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
      have hcomm : y + planeDir 0 - !₂[0, s_shift] = (y - !₂[0, s_shift]) + planeDir 0 := by abel
      simp only [opRep, h1, hcomm]
      rw [sub_eq_add_neg]
      rw [hy]
    have hanti : AntiLinearForm x_dst.raw (opRep η) := by
      have hsh := (measurePreserving_add_right volume (-!₂[0, s_shift])).quasiMeasurePreserving.ae hη.2.1
      filter_upwards [hsh] with y hy v
      by_cases hyI : y 1 ∈ I_s
      · have hs1 : (R₀ : ℝ) < (if !b_dst then y 1 - s_shift else -(y 1 - s_shift)) := by
          cases b_dst <;> simp only [I_s, Set.mem_setOf_eq, Bool.false_eq_true, Bool.not_false,
            Bool.not_true, ↓reduceIte, s_shift] at hyI ⊢ <;> linarith [hyI.2]
        have hs2 : (R₀ : ℝ) < (if b_dst then y 1 else -y 1) := hyI.1
        have hJ := hJ_end (y 1 - s_shift) (y 1) hs1 hs2
        have hu' : x_dst.raw.liftMap y = x_src.raw.liftMap (y - !₂[0, s_shift]) := by
          change x_dst.raw.map.u ((y 0 : FloerTime), y 1) =
            x_src.raw.map.u (((y - !₂[0, s_shift]) 0 : FloerTime), (y - !₂[0, s_shift]) 1)
          have h0 : (y - !₂[0, s_shift]) 0 = y 0 := by change y 0 - 0 = y 0; ring
          have h1 : (y - !₂[0, s_shift]) 1 = y 1 - s_shift := rfl
          rw [h0, h1]
          exact hmap_agree (y 1) hyI (y 0 : FloerTime)
        have hsh_eq : y - !₂[0, s_shift] = y + -!₂[0, s_shift] := sub_eq_add_neg _ _
        have h1 : (y + -!₂[0, s_shift]) 1 = y 1 - s_shift := by
          change y 1 + -s_shift = y 1 - s_shift; ring
        have hJ' : (x_dst.raw.path.J (y 1)).endo (x_dst.raw.liftMap y) =
            (x_src.raw.path.J ((y + -!₂[0, s_shift]) 1)).endo (x_src.raw.liftMap (y + -!₂[0, s_shift])) := by
          change (m_dst.stage.path.J (y 1)).endo (x_dst.raw.liftMap y) =
            (m_src.stage.path.J ((y + -!₂[0, s_shift]) 1)).endo (x_src.raw.liftMap (y + -!₂[0, s_shift]))
          rw [h1, ← hsh_eq, hJ, hu']
        change ψ_dst (y 1) • (η (y - !₂[0, s_shift]) (planeRot v)) =
          -((x_dst.raw.path.J (y 1)).endo (x_dst.raw.liftMap y)) (ψ_dst (y 1) • (η (y - !₂[0, s_shift]) v))
        rw [hsh_eq, hy v, _root_.map_smul, smul_neg, hJ']
        rfl
      · have h0 : ψ_dst (y 1) = 0 := by
          by_contra hne
          exact hyI (hsupp_I (subset_closure hne))
        change ψ_dst (y 1) • (η (y - !₂[0, s_shift]) (planeRot v)) =
          -((x_dst.raw.path.J (y 1)).endo (x_dst.raw.liftMap y)) (ψ_dst (y 1) • (η (y - !₂[0, s_shift]) v))
        simp only [h0, zero_smul, map_zero, neg_zero]
    have hcomp : ∀ d : Fin 2,
        x_dst.raw.IsLocalSobolev (x_dst.raw.k - 1) (fun y => opRep η y (planeDir d)) ∧
        (∀ b : Bool, IsFloerTail (x_dst.raw.k - 1) x_dst.raw.δ P_dst.mt.choice.cut
          (x_dst.raw.tubeExpr b (P_dst.mt.choice.tube b) (fun y => opRep η y (planeDir d)))) ∧
        P_dst.mt.choice.alongNorm (x_dst.raw.k - 1) x_dst.raw.δ (fun y => opRep η y (planeDir d)) ≤
          K * P_src.mt.choice.alongNorm (x_src.raw.k - 1) x_src.raw.δ (fun y => η y (planeDir d)) := by
      intro d
      have hloc_d : x_dst.raw.IsLocalSobolev (x_dst.raw.k - 1) (fun y => opRep η y (planeDir d)) :=
        isLocalSobolev_shiftCutoff (X_a := x_src.raw) (X_b := x_dst.raw) rfl rfl (k - 1) s_shift
          hψ_dst_cd hIo hsupp_I (fun s hs t => hmap_agree s hs t) (hη.2.2 d).1
      have hcut_dst : P_dst.mt.choice.cut = (R₀ : ℝ) + 1 := by rw [P_dst.mt_choice, P_dst.cut_eq]
      have hcut_src : P_src.mt.choice.cut = (R₀ : ℝ) + 1 := by rw [P_src.mt_choice, P_src.cut_eq]
      have htail_opp :
          IsFloerTail (k - 1) δ P_dst.mt.choice.cut
            (x_dst.raw.tubeExpr (!b_dst) (P_dst.mt.choice.tube (!b_dst))
              (fun y => opRep η y (planeDir d))) ∧
          floerTailNorm (k - 1) δ P_dst.mt.choice.cut
            (x_dst.raw.tubeExpr (!b_dst) (P_dst.mt.choice.tube (!b_dst))
              (fun y => opRep η y (planeDir d))) = 0 := by
        refine floerTailNorm_zero_of_eq_zero fun y hy => ?_
        have hlt : (if b_dst then (reflectAt (!b_dst) y) 1 else -(reflectAt (!b_dst) y) 1) < u := by
          rw [reflectAt_not_coord1]
          have h1 : (R₀ : ℝ) + 1 < y 1 := by rwa [← hcut_dst]
          linarith [Nat.cast_nonneg (α := ℝ) R₀]
        have h0 : ψ_dst ((reflectAt (!b_dst) y) 1) = 0 := hψ_supp _ (Or.inl hlt)
        have hv0 : opRep η (reflectAt (!b_dst) y) (planeDir d) = 0 := by
          change ψ_dst ((reflectAt (!b_dst) y) 1) • (η (reflectAt (!b_dst) y - !₂[0, s_shift]) (planeDir d)) = 0
          rw [h0, zero_smul]
        simp only [FloerCylinderInput.tubeExpr, hv0, map_zero]
      have htail_match :
          IsFloerTail (k - 1) δ P_dst.mt.choice.cut
            (x_dst.raw.tubeExpr b_dst (P_dst.mt.choice.tube b_dst)
              (fun y => opRep η y (planeDir d))) ∧
          floerTailNorm (k - 1) δ P_dst.mt.choice.cut
            (x_dst.raw.tubeExpr b_dst (P_dst.mt.choice.tube b_dst)
              (fun y => opRep η y (planeDir d))) ≤
          K * floerTailNorm (k - 1) δ P_src.mt.choice.cut
            (x_src.raw.tubeExpr (!b_dst) (P_src.mt.choice.tube (!b_dst))
              (fun y => η y (planeDir d))) := by
        let A_dst : FloerTube (floerOrbitAt p₂ q₂ b_dst) := P_dst.mt.choice.tube b_dst
        have htube_mt : HEq (P_src.mt.choice.tube (!b_dst)) A_dst := by
          dsimp only [A_dst]; rw [P_src.mt_choice, P_dst.mt_choice]; exact htube
        rw [hcut_dst, hcut_src]
        have hte_src0 : IsFloerTail (k - 1) δ ((R₀ : ℝ) + 1)
            (x_src.raw.tubeExpr (!b_dst) (P_src.mt.choice.tube (!b_dst))
              (fun y => η y (planeDir d))) := by
          rw [← hcut_src]; exact (hη.2.2 d).2 (!b_dst)
        let f_src_t : PlaneCoord → Fin A_dst.n → ℝ := fun y =>
          mfderiv T.I 𝓘(ℝ, Fin A_dst.n → ℝ) (A_dst.log (y 0 : FloerTime))
            (m_src.stage.map.outward (!b_dst) y) (η (reflectAt (!b_dst) y) (planeDir d))
        have htr : IsFloerTail (k - 1) δ ((R₀ : ℝ) + 1) f_src_t ∧
            floerTailNorm (k - 1) δ ((R₀ : ℝ) + 1) f_src_t =
              floerTailNorm (k - 1) δ ((R₀ : ℝ) + 1)
                (x_src.raw.tubeExpr (!b_dst) (P_src.mt.choice.tube (!b_dst))
                  (fun y => η y (planeDir d))) :=
          tubeExpr_heq_tail_norm horb (P_src.mt.choice.tube (!b_dst)) A_dst htube_mt
            (fun y => m_src.stage.map.outward (!b_dst) y)
            (fun y => η (reflectAt (!b_dst) y) (planeDir d)) hte_src0
        have hcongr : ∀ y ∈ endStrip ((R₀ : ℝ) + 1),
            x_dst.raw.tubeExpr b_dst A_dst (fun z => opRep η z (planeDir d)) y =
            ψ_out (y 1) • f_src_t (refShift g y) := by
          intro y hy
          by_cases huv_y : u ≤ y 1 ∧ y 1 ≤ v
          · have hy1 : (R₀ : ℝ) + 1 < y 1 := hy
            have hy2 : (R₀ : ℝ) + 1 < (refShift g y) 1 := by
              rw [refShift_one]; linarith [huv_y.2]
            rw [tubeExpr_eq_frame_symm b_dst A_dst _ y (endConst_outward_eq hSm_dst b_dst y hy1)]
            have hsrc_symm : f_src_t (refShift g y) =
                (A_dst.frame ((refShift g y) 0 : FloerTime)).symm
                  (η (reflectAt (!b_dst) (refShift g y)) (planeDir d)) := by
              have hEnd_s := endConst_outward_eq hSm_src (!b_dst) (refShift g y) hy2
              rw [horb] at hEnd_s
              change mfderiv T.I 𝓘(ℝ, Fin A_dst.n → ℝ) (A_dst.log ((refShift g y) 0 : FloerTime))
                (m_src.stage.includeData.1.raw.map.outward (!b_dst) (refShift g y))
                (η (reflectAt (!b_dst) (refShift g y)) (planeDir d)) = _
              rw [hEnd_s]
              set t' : FloerTime := ((refShift g y) 0 : FloerTime)
              set w' : Fin A_dst.n → ℝ := (A_dst.frame t').symm (η (reflectAt (!b_dst) (refShift g y)) (planeDir d))
              have hfw : A_dst.frame t' w' = η (reflectAt (!b_dst) (refShift g y)) (planeDir d) :=
                (A_dst.frame t').apply_symm_apply _
              rw [← hfw]
              exact A_dst.derivative t' w'
            rw [hsrc_symm, refShift_zero]
            simp only [opRep, ψ_dst, reflectAt_same_coord1, s_shift, reflectAt_shift_eq_refShift]
            change (A_dst.frame (y 0 : FloerTime)).symm
                (ψ_out (y 1) • (η (reflectAt (!b_dst) (refShift g y)) (planeDir d))) = _
            exact _root_.map_smul _ _ _
          · have hor : y 1 < u ∨ v < y 1 := by by_contra h; push_neg at h; exact huv_y h
            have h0 : ψ_out (y 1) = 0 := hψ_supp (y 1) hor
            have hv0 : opRep η (reflectAt b_dst y) (planeDir d) = 0 := by
              change ψ_dst ((reflectAt b_dst y) 1) • (η (reflectAt b_dst y - !₂[0, s_shift]) (planeDir d)) = 0
              simp only [ψ_dst, reflectAt_same_coord1, h0, zero_smul]
            simp only [FloerCylinderInput.tubeExpr, hv0, h0, zero_smul, map_zero]
        have hres := floerTailNorm_cutoff_refShift_le (n := A_dst.n) (m := k - 1) (δ := δ)
          (N := (R₀ : ℝ) + 1) (g := g) (u := u) (v := v) (B := B)
          x_src.raw.small.2.1.le hB0 (by linarith) huv (by linarith) hψ hψ_supp hψB htr.1
        have hkpos : 1 ≤ k := le_trans (by norm_num) x_src.raw.small.1
        have hkcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
          rw [Nat.cast_sub hkpos, Nat.cast_one]; ring
        have hceq := floerTailNorm_eq_of_eq_on (m := k - 1) (δ := δ) (N := (R₀ : ℝ) + 1) hcongr
        refine ⟨hceq.1.mpr hres.1, ?_⟩
        rw [hceq.2, ← htr.2]
        simpa only [K, hkcast] using hres.2
      refine ⟨hloc_d, fun b => ?_, ?_⟩
      · by_cases hb : b = b_dst
        · subst hb; exact htail_match.1
        · have hne : b = !b_dst := by cases b <;> cases b_dst <;> first | rfl | exact absurd rfl hb
          subst hne; exact htail_opp.1
      · unfold FloerNormChoice.alongNorm
        have hp0 : (∑ j, chartSobolevNormVec (P_dst.mt.choice.patch j).region (x_dst.raw.k - 1) 2
            ((P_dst.mt.choice.patch j).expr (fun y => opRep η y (planeDir d)))) = 0 := by
          refine Finset.sum_eq_zero fun j _ =>
            chartSobolevNormVec_zero_of_eq_zero (P_dst.mt.choice.patch j).isOpen_region _ fun y hy => ?_
          have hyb : |y 1| < (R₀ : ℝ) + 2 := by
            have hpb : ∀ (c' : FloerNormChoice x_dst.raw) (_ : c' = P_dst.c) (j' : Fin c'.m) (z : PlaneCoord),
                z ∈ (c'.patch j').region → |z 1| < (R₀ : ℝ) + 2 := by
              rintro _ rfl j' z hz; exact P_dst.patch_bound j' z hz
            exact hpb P_dst.mt.choice P_dst.mt_choice j y hy
          have hlt : (if b_dst then y 1 else -y 1) < u := by
            cases b_dst
            · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [(abs_lt.mp hyb).1, hu]
            · simp only [↓reduceIte]; linarith [(abs_lt.mp hyb).2, hu]
          have hv0 : opRep η y (planeDir d) = 0 := by
            change ψ_dst (y 1) • (η (y - !₂[0, s_shift]) (planeDir d)) = 0
            simp only [ψ_dst, hψ_supp _ (Or.inl hlt), zero_smul]
          simp only [FloerPatch.expr, hv0, map_zero]
        rw [hp0, zero_add]
        have hsum_b : (∑ b : Bool, floerTailNorm (x_dst.raw.k - 1) x_dst.raw.δ P_dst.mt.choice.cut
            (x_dst.raw.tubeExpr b (P_dst.mt.choice.tube b) (fun y => opRep η y (planeDir d)))) =
          floerTailNorm (k - 1) δ P_dst.mt.choice.cut
            (x_dst.raw.tubeExpr b_dst (P_dst.mt.choice.tube b_dst)
              (fun y => opRep η y (planeDir d))) := by
          rw [Fintype.sum_bool]
          change floerTailNorm (k - 1) δ P_dst.mt.choice.cut
              (x_dst.raw.tubeExpr true (P_dst.mt.choice.tube true) (fun y => opRep η y (planeDir d))) +
            floerTailNorm (k - 1) δ P_dst.mt.choice.cut
              (x_dst.raw.tubeExpr false (P_dst.mt.choice.tube false) (fun y => opRep η y (planeDir d))) = _
          cases b_dst
          · have h0 : floerTailNorm (k - 1) δ P_dst.mt.choice.cut
                (x_dst.raw.tubeExpr true (P_dst.mt.choice.tube true)
                  (fun y => opRep η y (planeDir d))) = 0 := htail_opp.2
            rw [h0, zero_add]
          · have h0 : floerTailNorm (k - 1) δ P_dst.mt.choice.cut
                (x_dst.raw.tubeExpr false (P_dst.mt.choice.tube false)
                  (fun y => opRep η y (planeDir d))) = 0 := htail_opp.2
            rw [h0, add_zero]
        rw [hsum_b]
        have hsrc_le : floerTailNorm (k - 1) δ P_src.mt.choice.cut
            (x_src.raw.tubeExpr (!b_dst) (P_src.mt.choice.tube (!b_dst))
              (fun y => η y (planeDir d))) ≤
            P_src.mt.choice.alongNorm (x_src.raw.k - 1) x_src.raw.δ
              (fun y => η y (planeDir d)) := by
          unfold FloerNormChoice.alongNorm
          have hp_nn : 0 ≤ ∑ j, chartSobolevNormVec (P_src.mt.choice.patch j).region (x_src.raw.k - 1) 2
              ((P_src.mt.choice.patch j).expr (fun y => η y (planeDir d))) :=
            Finset.sum_nonneg fun _ _ => chartSobolevNormVec_nonneg' _ _ _
          have ht_le : floerTailNorm (k - 1) δ P_src.mt.choice.cut
              (x_src.raw.tubeExpr (!b_dst) (P_src.mt.choice.tube (!b_dst))
                (fun y => η y (planeDir d))) ≤
              ∑ b : Bool, floerTailNorm (x_src.raw.k - 1) x_src.raw.δ P_src.mt.choice.cut
                (x_src.raw.tubeExpr b (P_src.mt.choice.tube b) (fun y => η y (planeDir d))) :=
            Finset.single_le_sum
              (f := fun b : Bool => floerTailNorm (x_src.raw.k - 1) x_src.raw.δ P_src.mt.choice.cut
                (x_src.raw.tubeExpr b (P_src.mt.choice.tube b) (fun y => η y (planeDir d))))
              (fun _ _ => floerTailNorm_nonneg' _) (Finset.mem_univ (!b_dst))
          linarith
        exact htail_match.2.trans (mul_le_mul_of_nonneg_left hsrc_le hK)
    refine ⟨⟨hper, hanti, fun d => ⟨(hcomp d).1, (hcomp d).2.1⟩⟩, ?_⟩
    unfold FloerNormChoice.targetNorm
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun d _ => (hcomp d).2.2
  let res := mkTargetCLM P_src.mt.isRealization P_dst.mt opRep
    (fun f g => by funext y; simp [opRep, smul_add])
    (fun r f => by
      funext y; ext v
      simp only [opRep, Pi.smul_apply, ContinuousLinearMap.smul_apply]
      exact smul_comm _ _ _)
    (fun f hf => (hmem_and_bound f hf).1)
    (fun f g w hf hg => by
      have hae : AEEqOnPlane f g := by
        have := P_src.mt.isRealization.rel_add w (-w) f (-g) hf
          (by simpa using P_src.mt.isRealization.rel_smul (-1) w g hg)
        rw [add_neg_cancel] at this
        have h0 : P_src.mt.choice.targetNorm (f + -g) = 0 := by
          rw [← P_src.mt.isRealization.norm_rep 0 (f + -g) this, norm_zero]
        have hmem_diff := P_src.mt.isRealization.rep_mem 0 (f + -g) this
        have hd0 : ∀ d : Fin 2, ∀ᵐ y : PlaneCoord, (f + -g) y (planeDir d) = 0 := fun d => by
          have hal : P_src.mt.choice.alongNorm (x_src.raw.k - 1) x_src.raw.δ
              (fun y => (f + -g) y (planeDir d)) = 0 := by
            have hle : P_src.mt.choice.alongNorm (x_src.raw.k - 1) x_src.raw.δ
                (fun y => (f + -g) y (planeDir d)) ≤ P_src.mt.choice.targetNorm (f + -g) :=
              Finset.single_le_sum
                (f := fun d' : Fin 2 => P_src.mt.choice.alongNorm (x_src.raw.k - 1) x_src.raw.δ
                  (fun y => (f + -g) y (planeDir d')))
                (fun _ _ => alongNorm_nonneg _ _ _ _) (Finset.mem_univ d)
            exact le_antisymm (hle.trans_eq h0) (alongNorm_nonneg _ _ _ _)
          exact ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.ae_zero_of_alongNorm
            P_src.mt.choice (x_src.raw.k - 1) (by filter_upwards [hmem_diff.1] with y hy; simp [hy])
            (hmem_diff.2.2 d).1 (hmem_diff.2.2 d).2 hal
        filter_upwards [hd0 0, hd0 1] with y h0y h1y
        ext v
        have hv : v = v 0 • planeDir 0 + v 1 • planeDir 1 := by
          ext j; fin_cases j <;> simp [planeDir]
        rw [hv]; simp only [map_add, _root_.map_smul]
        have heq0 : f y (planeDir 0) = g y (planeDir 0) :=
          sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h0y)
        have heq1 : f y (planeDir 1) = g y (planeDir 1) :=
          sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h1y)
        rw [heq0, heq1]
      have hsh := (measurePreserving_add_right volume (-!₂[0, s_shift])).quasiMeasurePreserving.ae hae
      filter_upwards [hsh] with y hy
      simp only [opRep, sub_eq_add_neg, hy])
    K hK (fun f hf => (hmem_and_bound f hf).2)
  exact ⟨res.1, res.2.2⟩

/-- **Building block 3 (`crossCommWY`)**: off-diagonal commutator map `P_src.W →L[ℝ] P_dst.Y`
sending `ξ` to `commForm x_dst φ (ξ (· - s_shift))` where `deriv φ` is supported in
`u ≤ s_out ≤ v` and bounded by `B` up to order `k - 1`. Its operator norm decays exponentially
like `C_J * ((k : ℝ) * (2 ^ (k - 1) * B) * Real.exp (2 * δ * (v - g)))`, where `C_J` depends ONLY
on the tube `A` and end complex structure `J_end` (not on `g, u, v, φ`). -/
theorem exists_crossCommWY_const {p₁ q₁ p₂ q₂ : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m_src : FloerModelledDatum T p₁ q₁ k δ) (C_src : FloerCompactStabilization m_src)
    (m_dst : FloerModelledDatum T p₂ q₂ k δ) (C_dst : FloerCompactStabilization m_dst)
    (R₀ : ℕ) {A_pos₁ : FloerTube p₁} {A_neg₁ : FloerTube q₁}
    {A_pos₂ : FloerTube p₂} {A_neg₂ : FloerTube q₂}
    (P_src : AdaptedPiece m_src C_src R₀ A_pos₁ A_neg₁)
    (P_dst : AdaptedPiece m_dst C_dst R₀ A_pos₂ A_neg₂)
    (hSm_src : IsSmoothEndConstantAt m_src R₀) (hSm_dst : IsSmoothEndConstantAt m_dst R₀)
    (b_dst : Bool)
    (horb : floerOrbitAt p₁ q₁ (!b_dst) = floerOrbitAt p₂ q₂ b_dst)
    (htube : HEq (P_src.c.tube (!b_dst)) (P_dst.c.tube b_dst))
    (hHJ_end : ∀ s₁ s₂ : ℝ, (R₀ : ℝ) < (if !b_dst then s₁ else -s₁) →
      (R₀ : ℝ) < (if b_dst then s₂ else -s₂) →
      m_dst.stage.path.H s₂ = m_src.stage.path.H s₁ ∧
      m_dst.stage.path.J s₂ = m_src.stage.path.J s₁) :
    ∃ C_J : ℝ, 0 ≤ C_J ∧
      ∀ (g u v B : ℝ), 0 ≤ B → (R₀ : ℝ) + 2 ≤ u → u ≤ v → (R₀ : ℝ) + 2 ≤ 2 * g - v →
        ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ →
          (∀ s : ℝ, (if b_dst then s else -s) < u ∨ v < (if b_dst then s else -s) → deriv φ s = 0) →
          (∀ r ≤ k - 1, ∀ s : ℝ, |iteratedDeriv r (deriv φ) s| ≤ B) →
          ∃ op : P_src.W →L[ℝ] P_dst.Y,
            ‖op‖ ≤ C_J * ((k : ℝ) * ((2 : ℝ) ^ (k - 1) * B) * Real.exp (2 * δ * (v - g))) ∧
            ∀ w ξ, P_src.ms.rel w ξ →
              P_dst.mt.rel (op w)
                (commForm m_dst.stage.includeData.1.raw φ
                  (fun y => ξ (y - !₂[0, if b_dst then 2 * g else -(2 * g)]))) := by
  let x_src := m_src.stage.includeData.1
  let x_dst := m_dst.stage.includeData.1
  let s₀_end : ℝ := if b_dst then (R₀ : ℝ) + 1 else -((R₀ : ℝ) + 1)
  let A_dst : FloerTube (floerOrbitAt p₂ q₂ b_dst) := P_dst.c.tube b_dst
  have hJmat_cd : ∀ i j : Fin A_dst.n,
      ContDiff ℝ ∞ (fun t => tubeJMatrix A_dst (m_dst.stage.path.J s₀_end) t i j) :=
    fun i j => tubeJMatrix_contDiff m_dst.stage.path s₀_end A_dst i j
  have hJmat_per : ∀ i j : Fin A_dst.n,
      Function.Periodic (fun t => tubeJMatrix A_dst (m_dst.stage.path.J s₀_end) t i j) 1 :=
    fun i j => tubeJMatrix_periodic A_dst (m_dst.stage.path.J s₀_end) i j
  obtain ⟨C_mat, hCmat0, hCmat⟩ :=
    matTimeMul_tail (m := k - 1) (δ := δ) (N := (R₀ : ℝ) + 1)
      (tubeJMatrix A_dst (m_dst.stage.path.J s₀_end)) hJmat_cd hJmat_per
  refine ⟨(1 / 2 : ℝ) + C_mat, by positivity, fun g u v B hB0 hu huv hv φ hφ hφ_supp hφB => ?_⟩
  let s_shift : ℝ := if b_dst then 2 * g else -(2 * g)
  let opRep : FloerAlong x_src.raw → FloerForms x_dst.raw :=
    fun ξ => commForm x_dst.raw φ (fun y => ξ (y - !₂[0, s_shift]))
  let K_tail : ℝ := (k : ℝ) * ((2 : ℝ) ^ (k - 1) * B) * Real.exp (2 * δ * (v - g))
  let K : ℝ := ((1 / 2 : ℝ) + C_mat) * K_tail
  have hK : 0 ≤ K := by positivity
  -- Open interval `I_s` where `x_dst` agrees with `x_src` shifted by `s_shift`
  let I_s : Set ℝ := {s : ℝ | (R₀ : ℝ) < (if b_dst then s else -s) ∧
    (R₀ : ℝ) < 2 * g - (if b_dst then s else -s)}
  have hIo : IsOpen I_s := by
    cases b_dst
    · exact (isOpen_lt continuous_const continuous_neg).inter
        (isOpen_lt continuous_const (continuous_const.sub continuous_neg))
    · exact (isOpen_lt continuous_const continuous_id).inter
        (isOpen_lt continuous_const (continuous_const.sub continuous_id))
  have hmap_agree : ∀ s ∈ I_s, ∀ t : FloerTime,
      x_dst.raw.map.u (t, s) = x_src.raw.map.u (t, s - s_shift) :=
    fun s hs t => endConst_map_agree_shift hSm_src hSm_dst b_dst horb g s hs.1 hs.2 t
  -- Smooth compact bumps `ρ₀, ρ₁` on `I_s` to establish `IsLocalSobolev` via `mem_local`
  let ρ₀_out : ℝ → ℝ := fun t =>
    Real.smoothTransition (4 * (t - (u - 1 / 2))) *
      Real.smoothTransition (4 * ((v + 1 / 2) - t))
  let ρ₁_out : ℝ → ℝ := fun t =>
    Real.smoothTransition (4 * (t - (u - 1 / 4))) *
      Real.smoothTransition (4 * ((v + 1 / 4) - t))
  let ρ₀ : ℝ → ℝ := fun s => ρ₀_out (if b_dst then s else -s)
  let ρ₁ : ℝ → ℝ := fun s => ρ₁_out (if b_dst then s else -s)
  have hρ₀_cd : ContDiff ℝ ∞ ρ₀ := by
    have hcd : ContDiff ℝ ∞ ρ₀_out :=
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
        (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))
    cases b_dst
    · exact hcd.comp contDiff_neg
    · exact hcd
  have hρ₁_cd : ContDiff ℝ ∞ ρ₁ := by
    have hcd : ContDiff ℝ ∞ ρ₁_out :=
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
        (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))
    cases b_dst
    · exact hcd.comp contDiff_neg
    · exact hcd
  have hρ₀_supp : ∀ s : ℝ, (if b_dst then s else -s) ≤ u - 1 / 2 ∨
      v + 1 / 2 ≤ (if b_dst then s else -s) → ρ₀ s = 0 := by
    intro s hs
    rcases hs with h | h
    · have hz : 4 * ((if b_dst then s else -s) - (u - 1 / 2)) ≤ 0 := by linarith
      simp only [ρ₀, ρ₀_out, Real.smoothTransition.zero_of_nonpos hz, zero_mul]
    · have hz : 4 * ((v + 1 / 2) - (if b_dst then s else -s)) ≤ 0 := by linarith
      simp only [ρ₀, ρ₀_out, Real.smoothTransition.zero_of_nonpos hz, mul_zero]
  have hρ₀_one : ∀ s : ℝ, u - 1 / 4 ≤ (if b_dst then s else -s) →
      (if b_dst then s else -s) ≤ v + 1 / 4 → ρ₀ s = 1 := by
    intro s h1 h2
    have ho1 : 1 ≤ 4 * ((if b_dst then s else -s) - (u - 1 / 2)) := by linarith
    have ho2 : 1 ≤ 4 * ((v + 1 / 2) - (if b_dst then s else -s)) := by linarith
    simp only [ρ₀, ρ₀_out, Real.smoothTransition.one_of_one_le ho1,
      Real.smoothTransition.one_of_one_le ho2, mul_one]
  have hρ₁_supp : ∀ s : ℝ, (if b_dst then s else -s) ≤ u - 1 / 4 ∨
      v + 1 / 4 ≤ (if b_dst then s else -s) → ρ₁ s = 0 := by
    intro s hs
    rcases hs with h | h
    · have hz : 4 * ((if b_dst then s else -s) - (u - 1 / 4)) ≤ 0 := by linarith
      simp only [ρ₁, ρ₁_out, Real.smoothTransition.zero_of_nonpos hz, zero_mul]
    · have hz : 4 * ((v + 1 / 4) - (if b_dst then s else -s)) ≤ 0 := by linarith
      simp only [ρ₁, ρ₁_out, Real.smoothTransition.zero_of_nonpos hz, mul_zero]
  have hρ₁_one : ∀ s : ℝ, u ≤ (if b_dst then s else -s) →
      (if b_dst then s else -s) ≤ v → ρ₁ s = 1 := by
    intro s h1 h2
    have ho1 : 1 ≤ 4 * ((if b_dst then s else -s) - (u - 1 / 4)) := by linarith
    have ho2 : 1 ≤ 4 * ((v + 1 / 4) - (if b_dst then s else -s)) := by linarith
    simp only [ρ₁, ρ₁_out, Real.smoothTransition.one_of_one_le ho1,
      Real.smoothTransition.one_of_one_le ho2, mul_one]
  let ψ_tot : ℝ → ℝ := fun s => ρ₀ s * φ s
  have hψ_tot_cd : ContDiff ℝ ∞ ψ_tot := hρ₀_cd.mul hφ
  have hψ_tot_supp_I : tsupport ψ_tot ⊆ I_s := by
    let cl : Set ℝ := {s : ℝ | u - 1 / 2 ≤ (if b_dst then s else -s) ∧
      (if b_dst then s else -s) ≤ v + 1 / 2}
    have hcl_closed : IsClosed cl := by
      cases b_dst
      · exact (isClosed_le continuous_const continuous_neg).inter
          (isClosed_le continuous_neg continuous_const)
      · exact (isClosed_le continuous_const continuous_id).inter
          (isClosed_le continuous_id continuous_const)
    have hsub : Function.support ψ_tot ⊆ cl := by
      intro s hs
      by_contra hnot
      have hor : (if b_dst then s else -s) ≤ u - 1 / 2 ∨ v + 1 / 2 ≤ (if b_dst then s else -s) := by
        by_contra h; push_neg at h; exact hnot ⟨h.1.le, h.2.le⟩
      exact hs (by simp only [ψ_tot, hρ₀_supp s hor, zero_mul])
    exact (closure_minimal hsub hcl_closed).trans fun s hs =>
      ⟨by linarith [hs.1, hu], by linarith [hs.2, hv]⟩
  obtain ⟨C_src_conn⟩ := P_src.models.1
  obtain ⟨C_dst_conn⟩ := P_dst.models.1
  have hmem_and_bound : ∀ ξ ∈ P_src.ms.choice.sourceCarrier,
      opRep ξ ∈ P_dst.mt.choice.targetCarrier ∧
      P_dst.mt.choice.targetNorm (opRep ξ) ≤ K * P_src.ms.choice.sourceNorm ξ := by
    intro ξ hξ
    have hξ_sh_per : IsPeriodicAE (fun y => ξ (y - !₂[0, s_shift])) := by
      have hsh := (measurePreserving_add_right volume (-!₂[0, s_shift])).quasiMeasurePreserving.ae hξ.1
      filter_upwards [hsh] with y hy
      have hcomm : y + planeDir 0 - !₂[0, s_shift] = (y - !₂[0, s_shift]) + planeDir 0 := by abel
      rw [hcomm, sub_eq_add_neg]; exact hy
    have hper : IsPeriodicAE (opRep ξ) := commForm_periodic x_dst.raw φ hξ_sh_per
    have hanti : AntiLinearForm x_dst.raw (opRep ξ) := commForm_antiLinear x_dst.raw φ _
    -- Prove `IsLocalSobolev (k - 1)` for both components via `floerWeakEquation_shiftCutoff` + `mem_local`
    have hloc_both : ∀ d : Fin 2,
        x_dst.raw.IsLocalSobolev (x_dst.raw.k - 1) (fun y => opRep ξ y (planeDir d)) := by
      obtain ⟨w_src, hw_src⟩ := P_src.ms.isRealization.surj ξ hξ
      obtain ⟨η_src, hη_src⟩ := P_src.mt.isRealization.exists_rep (P_src.op w_src)
      have hweq_src : FloerWeakEquation C_src_conn .trajectory ξ η_src :=
        P_src.models.weak C_src_conn hw_src hη_src
      have hweq_tot := floerWeakEquation_shiftCutoff (x_a := x_src) (x_b := x_dst) rfl
        C_src_conn C_dst_conn s_shift hψ_tot_cd hIo hψ_tot_supp_I
        (fun s hs => by
          have hs1 : (R₀ : ℝ) < (if !b_dst then s - s_shift else -(s - s_shift)) := by
            cases b_dst <;> simp only [I_s, Set.mem_setOf_eq, Bool.false_eq_true, Bool.not_false,
              Bool.not_true, ↓reduceIte, s_shift] at hs ⊢ <;> linarith [hs.2]
          have hHJ := hHJ_end (s - s_shift) s hs1 hs.1
          exact ⟨heq_of_eq hHJ.1, heq_of_eq hHJ.2, fun t => heq_of_eq (hmap_agree s hs t)⟩)
        hξ.2.1 le_rfl hweq_src
      dsimp only at hweq_tot
      let ξ_tot : FloerAlong x_dst.raw := fun y => ψ_tot (y 1) • ξ (y - !₂[0, s_shift])
      have hξ_tot_per : IsPeriodicAE ξ_tot := by
        filter_upwards [hξ_sh_per] with y hy
        have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
        simp only [ξ_tot, h1, hy]
      have hξ_tot_loc : x_dst.raw.IsLocalSobolev x_dst.raw.k ξ_tot :=
        isLocalSobolev_shiftCutoff (X_a := x_src.raw) (X_b := x_dst.raw) rfl rfl k s_shift
          hψ_tot_cd hIo hψ_tot_supp_I (fun s hs t => hmap_agree s hs t) hξ.2.1
      have hξ_tot_tail : ∀ b : Bool,
          IsFloerTail x_dst.raw.k x_dst.raw.δ P_dst.c.cut
            (x_dst.raw.tubeExpr b (P_dst.c.tube b) ξ_tot) := fun b =>
        isFloerTail_of_zero_far (x := x_dst) (m := k) (le_trans (by norm_num) x_dst.raw.small.1)
          le_rfl P_dst.c b ξ_tot hξ_tot_per hξ_tot_loc (max (v + 1) ((R₀ : ℝ) + 1)) fun y hy => by
            have hy_v : v + 1 ≤ y 1 := (le_max_left _ _).trans hy
            have hy_R : (R₀ : ℝ) + 1 ≤ y 1 := (le_max_right _ _).trans hy
            have h0 : ψ_tot ((reflectAt b y) 1) = 0 := by
              have hnot : ¬ ((reflectAt b y) 1 ∈ I_s) ∨ v + 1 / 2 ≤ (if b_dst then (reflectAt b y) 1 else -(reflectAt b y) 1) := by
                by_cases hbb : b = b_dst
                · subst hbb
                  right; rw [reflectAt_same_coord1]; linarith
                · have hne : b = !b_dst := by
                    cases b <;> cases b_dst <;> first | rfl | exact absurd rfl hbb
                  subst hne; left
                  intro hmem
                  have h1 := hmem.1
                  rw [reflectAt_not_coord1] at h1
                  linarith [Nat.cast_nonneg (α := ℝ) R₀]
              rcases hnot with hni | hge
              · by_contra hne; exact hni (hψ_tot_supp_I (subset_closure hne))
              · simp only [ψ_tot, hρ₀_supp _ (Or.inr hge), zero_mul]
            simp only [ξ_tot, h0, zero_smul]
      have hξ_tot_mem : ξ_tot ∈ P_dst.c.sourceCarrier := ⟨hξ_tot_per, hξ_tot_loc, hξ_tot_tail⟩
      let η_src' : FloerForms x_dst.raw := η_src
      let η_tot : FloerForms x_dst.raw := fun y =>
        ψ_tot (y 1) • η_src' (y - !₂[0, s_shift]) +
          commForm x_dst.raw ψ_tot (fun z => ξ (z - !₂[0, s_shift])) y
      have hη_tot_per : IsPeriodicAE η_tot := by
        have hη_sh := (measurePreserving_add_right volume (-!₂[0, s_shift])).quasiMeasurePreserving.ae
          (P_src.mt.isRealization.rep_mem _ _ hη_src).1
        have hc_per := commForm_periodic x_dst.raw ψ_tot hξ_sh_per
        filter_upwards [hη_sh, hc_per] with y hy1 hy2
        have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
        have hcomm : y + planeDir 0 - !₂[0, s_shift] = (y - !₂[0, s_shift]) + planeDir 0 := by abel
        simp only [η_tot, η_src', h1, hcomm, hy2]
        rw [sub_eq_add_neg, hy1]
      have hloc_tot := mem_local x_dst C_dst_conn P_dst.c ξ_tot hξ_tot_mem η_tot hη_tot_per hweq_tot
      intro d
      have hloc_part1 : x_dst.raw.IsLocalSobolev (x_dst.raw.k - 1)
          (fun y => ψ_tot (y 1) • η_src' (y - !₂[0, s_shift]) (planeDir d)) :=
        isLocalSobolev_shiftCutoff (X_a := x_src.raw) (X_b := x_dst.raw) rfl rfl (k - 1) s_shift
          hψ_tot_cd hIo hψ_tot_supp_I (fun s hs t => hmap_agree s hs t)
          ((P_src.mt.isRealization.rep_mem _ _ hη_src).2.2 d).1
      have hloc_comm_tot : x_dst.raw.IsLocalSobolev (x_dst.raw.k - 1)
          (fun y => commForm x_dst.raw ψ_tot (fun z => ξ (z - !₂[0, s_shift])) y (planeDir d)) := by
        have heq : (fun y => commForm x_dst.raw ψ_tot (fun z => ξ (z - !₂[0, s_shift])) y (planeDir d)) =
            fun y => η_tot y (planeDir d) - ψ_tot (y 1) • η_src' (y - !₂[0, s_shift]) (planeDir d) := by
          funext y
          simp only [η_tot, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
            add_sub_cancel_left]
        rw [heq]
        exact isLocalSobolev_sub (hloc_tot d) hloc_part1
      have hmul_eq : (fun y => opRep ξ y (planeDir d)) =
          fun y => ρ₁ (y 1) • commForm x_dst.raw ψ_tot (fun z => ξ (z - !₂[0, s_shift]))
            (y - !₂[0, 0]) (planeDir d) := by
        funext y
        have h00 : y - !₂[0, 0] = y := by ext j; fin_cases j <;> simp
        rw [h00]
        dsimp only [opRep]
        by_cases hy_in : u - 1 / 4 < (if b_dst then y 1 else -y 1) ∧
            (if b_dst then y 1 else -y 1) < v + 1 / 4
        · have hopen_nb : IsOpen {s : ℝ | u - 1 / 4 < (if b_dst then s else -s) ∧
              (if b_dst then s else -s) < v + 1 / 4} := by
            cases b_dst
            · exact (isOpen_lt continuous_const continuous_neg).inter
                (isOpen_lt continuous_neg continuous_const)
            · exact (isOpen_lt continuous_const continuous_id).inter
                (isOpen_lt continuous_id continuous_const)
          have hev : ψ_tot =ᶠ[𝓝 (y 1)] φ := by
            filter_upwards [hopen_nb.mem_nhds hy_in] with s hs
            simp only [ψ_tot, hρ₀_one s hs.1.le hs.2.le, one_mul]
          have hdeq : deriv ψ_tot (y 1) = deriv φ (y 1) := hev.deriv_eq
          by_cases huv_y : u ≤ (if b_dst then y 1 else -y 1) ∧ (if b_dst then y 1 else -y 1) ≤ v
          · rw [hρ₁_one (y 1) huv_y.1 huv_y.2, one_smul]
            simp only [commForm, hdeq]
          · have hor : (if b_dst then y 1 else -y 1) < u ∨ v < (if b_dst then y 1 else -y 1) := by
              by_contra h; push_neg at h; exact huv_y h
            have h0 : deriv φ (y 1) = 0 := hφ_supp (y 1) hor
            simp only [commForm, hdeq, h0, zero_div, zero_smul, ContinuousLinearMap.zero_apply,
              smul_zero, map_zero, neg_zero]
        · have hor1 : (if b_dst then y 1 else -y 1) ≤ u - 1 / 4 ∨
              v + 1 / 4 ≤ (if b_dst then y 1 else -y 1) := by
            by_contra h; push_neg at h; exact hy_in h
          have hor2 : (if b_dst then y 1 else -y 1) < u ∨ v < (if b_dst then y 1 else -y 1) := by
            rcases hor1 with h | h
            · exact Or.inl (by linarith)
            · exact Or.inr (by linarith)
          rw [hρ₁_supp (y 1) hor1, zero_smul]
          simp only [commForm, hφ_supp (y 1) hor2, zero_div, zero_smul,
            ContinuousLinearMap.zero_apply, map_zero, neg_zero]
      rw [hmul_eq]
      exact isLocalSobolev_shiftCutoff (X_a := x_dst.raw) (X_b := x_dst.raw) rfl rfl (k - 1) 0
        hρ₁_cd isOpen_univ (Set.subset_univ _) (fun _ _ _ => by simp only [sub_zero]) hloc_comm_tot
    -- Tail estimates for `d = 0` and `d = 1`
    have hcut_dst : P_dst.mt.choice.cut = (R₀ : ℝ) + 1 := by rw [P_dst.mt_choice, P_dst.cut_eq]
    have hcut_src : P_src.ms.choice.cut = (R₀ : ℝ) + 1 := by rw [P_src.ms_choice, P_src.cut_eq]
    have htail_opp : ∀ d : Fin 2,
        IsFloerTail (k - 1) δ P_dst.mt.choice.cut
          (x_dst.raw.tubeExpr (!b_dst) (P_dst.mt.choice.tube (!b_dst))
            (fun y => opRep ξ y (planeDir d))) ∧
        floerTailNorm (k - 1) δ P_dst.mt.choice.cut
          (x_dst.raw.tubeExpr (!b_dst) (P_dst.mt.choice.tube (!b_dst))
            (fun y => opRep ξ y (planeDir d))) = 0 := fun d =>
      floerTailNorm_zero_of_eq_zero fun y hy => by
        have hlt : (if b_dst then (reflectAt (!b_dst) y) 1 else -(reflectAt (!b_dst) y) 1) < u := by
          rw [reflectAt_not_coord1]
          have h1 : (R₀ : ℝ) + 1 < y 1 := by rwa [← hcut_dst]
          linarith [Nat.cast_nonneg (α := ℝ) R₀]
        simp only [FloerCylinderInput.tubeExpr, opRep, commForm, hφ_supp _ (Or.inl hlt), zero_div,
          zero_smul, ContinuousLinearMap.zero_apply, map_zero, neg_zero]
    -- Matching tail `b_dst`: relate `d = 1` and `d = 0` directly to `tubeExpr (!b_dst) A_dst ξ (refShift g y)`
    have htail_match :
        (IsFloerTail (k - 1) δ P_dst.mt.choice.cut
          (x_dst.raw.tubeExpr b_dst (P_dst.mt.choice.tube b_dst)
            (fun y => opRep ξ y (planeDir 1))) ∧
         floerTailNorm (k - 1) δ P_dst.mt.choice.cut
          (x_dst.raw.tubeExpr b_dst (P_dst.mt.choice.tube b_dst)
            (fun y => opRep ξ y (planeDir 1))) ≤
          (1 / 2 : ℝ) * K_tail * floerTailNorm k δ P_src.ms.choice.cut
            (x_src.raw.tubeExpr (!b_dst) (P_src.ms.choice.tube (!b_dst)) ξ)) ∧
        (IsFloerTail (k - 1) δ P_dst.mt.choice.cut
          (x_dst.raw.tubeExpr b_dst (P_dst.mt.choice.tube b_dst)
            (fun y => opRep ξ y (planeDir 0))) ∧
         floerTailNorm (k - 1) δ P_dst.mt.choice.cut
          (x_dst.raw.tubeExpr b_dst (P_dst.mt.choice.tube b_dst)
            (fun y => opRep ξ y (planeDir 0))) ≤
          C_mat * K_tail * floerTailNorm k δ P_src.ms.choice.cut
            (x_src.raw.tubeExpr (!b_dst) (P_src.ms.choice.tube (!b_dst)) ξ)) := by
      have hte_src_k : IsFloerTail k δ ((R₀ : ℝ) + 1)
          (x_src.raw.tubeExpr (!b_dst) (P_src.ms.choice.tube (!b_dst)) ξ) := by
        rw [← hcut_src]; exact hξ.2.2 (!b_dst)
      have htube_ms : HEq (P_src.ms.choice.tube (!b_dst)) A_dst := by
        dsimp only [A_dst]; rw [P_src.ms_choice]; exact htube
      have hAd_eq : P_dst.mt.choice.tube b_dst = A_dst := by rw [P_dst.mt_choice]
      have hJ_const : ∀ y : PlaneCoord, (R₀ : ℝ) + 1 < y 1 →
          x_dst.raw.path.J ((reflectAt b_dst y) 1) = m_dst.stage.path.J s₀_end := by
        intro y hy
        have haux1 : (R₀ : ℝ) < (if b_dst then (reflectAt b_dst y) 1 else -(reflectAt b_dst y) 1) := by
          rw [reflectAt_same_coord1]; linarith
        have haux2 : (R₀ : ℝ) < (if b_dst then s₀_end else -s₀_end) := by
          cases b_dst <;> simp only [s₀_end, Bool.false_eq_true, ↓reduceIte, neg_neg] <;> linarith
        let s₁_end : ℝ := if !b_dst then (R₀ : ℝ) + 1 else -((R₀ : ℝ) + 1)
        have hs1 : (R₀ : ℝ) < (if !b_dst then s₁_end else -s₁_end) := by
          cases b_dst <;> simp only [s₁_end, Bool.false_eq_true, Bool.not_false, Bool.not_true,
            ↓reduceIte, neg_neg] <;> linarith
        exact (hHJ_end s₁_end _ hs1 haux1).2.trans (hHJ_end s₁_end _ hs1 haux2).2.symm
      rw [hcut_dst, hcut_src, hAd_eq]
      let f_src_t : PlaneCoord → Fin A_dst.n → ℝ := fun y =>
        mfderiv T.I 𝓘(ℝ, Fin A_dst.n → ℝ) (A_dst.log (y 0 : FloerTime))
          (m_src.stage.map.outward (!b_dst) y) (ξ (reflectAt (!b_dst) y))
      have htr : IsFloerTail k δ ((R₀ : ℝ) + 1) f_src_t ∧
          floerTailNorm k δ ((R₀ : ℝ) + 1) f_src_t =
            floerTailNorm k δ ((R₀ : ℝ) + 1)
              (x_src.raw.tubeExpr (!b_dst) (P_src.ms.choice.tube (!b_dst)) ξ) :=
        tubeExpr_heq_tail_norm horb (P_src.ms.choice.tube (!b_dst)) A_dst htube_ms
          (fun y => m_src.stage.map.outward (!b_dst) y) (fun y => ξ (reflectAt (!b_dst) y)) hte_src_k
      have hte_src := floerTailNorm_mono_order (Nat.sub_le k 1) htr.1
      -- Define scalar cutoff `ψ_d (t) = deriv φ (if b_dst then t else -t)`
      let ψ_d : ℝ → ℝ := fun t => deriv φ (if b_dst then t else -t)
      have hψ_d_cd : ContDiff ℝ ∞ ψ_d := by
        have hcd := contDiff_iteratedDeriv_infty' hφ 1
        rw [iteratedDeriv_one] at hcd
        cases b_dst
        · exact hcd.comp contDiff_neg
        · exact hcd
      have hψ_d_supp : ∀ t : ℝ, t < u ∨ v < t → ψ_d t = 0 := fun t ht => by
        refine hφ_supp (if b_dst then t else -t) ?_
        cases b_dst <;> simpa using ht
      have hψ_d_B : ∀ r ≤ k - 1, ∀ t : ℝ, |iteratedDeriv r ψ_d t| ≤ B := fun r hr t => by
        cases b_dst
        · change |iteratedDeriv r (fun s => deriv φ (-s)) t| ≤ B
          rw [iteratedDeriv_comp_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact hφB r hr (-t)
        · exact hφB r hr t
      have hcore := floerTailNorm_cutoff_refShift_le (n := A_dst.n) (m := k - 1) (δ := δ)
        (N := (R₀ : ℝ) + 1) (g := g) (u := u) (v := v) (B := B)
        x_src.raw.small.2.1.le hB0 (by linarith) huv (by linarith) hψ_d_cd hψ_d_supp hψ_d_B hte_src.1
      have hkpos : 1 ≤ k := le_trans (by norm_num) x_src.raw.small.1
      have hkcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
        rw [Nat.cast_sub hkpos, Nat.cast_one]; ring
      have hcore_le : floerTailNorm (k - 1) δ ((R₀ : ℝ) + 1)
          (fun y => ψ_d (y 1) • f_src_t (refShift g y)) ≤
          K_tail * floerTailNorm k δ ((R₀ : ℝ) + 1)
            (x_src.raw.tubeExpr (!b_dst) (P_src.ms.choice.tube (!b_dst)) ξ) := by
        have h1 : floerTailNorm (k - 1) δ ((R₀ : ℝ) + 1)
            (fun y => ψ_d (y 1) • f_src_t (refShift g y)) ≤
            K_tail * floerTailNorm (k - 1) δ ((R₀ : ℝ) + 1) f_src_t := by
          simpa only [K_tail, hkcast] using hcore.2
        rw [← htr.2]
        exact h1.trans (mul_le_mul_of_nonneg_left hte_src.2 (by positivity))
      -- Helper equality on `endStrip (R₀ + 1)`
      have hvec_eq : ∀ y ∈ endStrip ((R₀ : ℝ) + 1),
          (x_dst.raw.tubeExpr b_dst A_dst (fun z => opRep ξ z (planeDir 1)) y =
            (1 / 2 : ℝ) • (ψ_d (y 1) • f_src_t (refShift g y))) ∧
          (x_dst.raw.tubeExpr b_dst A_dst (fun z => opRep ξ z (planeDir 0)) y =
            (tubeJMatrix A_dst (m_dst.stage.path.J s₀_end) (y 0)).mulVec
              (ψ_d (y 1) • f_src_t (refShift g y))) := by
        intro y hy
        by_cases huv_y : u ≤ y 1 ∧ y 1 ≤ v
        · have hy1 : (R₀ : ℝ) + 1 < y 1 := hy
          have hy2 : (R₀ : ℝ) + 1 < (refShift g y) 1 := by rw [refShift_one]; linarith [huv_y.2]
          have hsrc_symm : f_src_t (refShift g y) =
              (A_dst.frame (y 0 : FloerTime)).symm (ξ (reflectAt (!b_dst) (refShift g y))) := by
            have hEnd_s := endConst_outward_eq hSm_src (!b_dst) (refShift g y) hy2
            rw [horb] at hEnd_s
            dsimp only [f_src_t]
            change mfderiv T.I 𝓘(ℝ, Fin A_dst.n → ℝ) (A_dst.log ((refShift g y) 0 : FloerTime))
              (m_src.stage.includeData.1.raw.map.outward (!b_dst) (refShift g y))
              (ξ (reflectAt (!b_dst) (refShift g y))) = _
            rw [hEnd_s, refShift_zero]
            set t' : FloerTime := (y 0 : FloerTime)
            set w' : Fin A_dst.n → ℝ := (A_dst.frame t').symm (ξ (reflectAt (!b_dst) (refShift g y)))
            have hfw : A_dst.frame t' w' = ξ (reflectAt (!b_dst) (refShift g y)) :=
              (A_dst.frame t').apply_symm_apply _
            rw [← hfw]
            exact A_dst.derivative t' w'
          have hψd_eq : ψ_d (y 1) = deriv φ ((reflectAt b_dst y) 1) := by
            cases b_dst <;> (simp [ψ_d, reflectAt, planeDir]; try ring)
          constructor
          · rw [tubeExpr_eq_frame_symm b_dst A_dst _ y (endConst_outward_eq hSm_dst b_dst y hy1),
              hsrc_symm, hψd_eq]
            simp only [opRep, commForm_apply_dir1, s_shift, reflectAt_shift_eq_refShift,
              _root_.map_smul, smul_smul]
            congr 1; ring
          · rw [tubeExpr_eq_frame_symm b_dst A_dst _ y (endConst_outward_eq hSm_dst b_dst y hy1),
              hsrc_symm, hψd_eq, Matrix.mulVec_smul, tubeJMatrix_mulVec,
              (A_dst.frame (y 0 : FloerTime)).apply_symm_apply]
            have hlift : x_dst.raw.liftMap (reflectAt b_dst y) =
                (floerOrbitAt p₂ q₂ b_dst).loop (y 0 : FloerTime) := by
              have h := endConst_outward_eq hSm_dst b_dst y hy1
              cases b_dst
              · have hr0 : (reflectAt false y) 0 = y 0 := by simp [reflectAt, planeDir]
                have hr1 : (reflectAt false y) 1 = -y 1 := by simp [reflectAt, planeDir]; ring
                simpa only [FloerCylinderInput.liftMap, FloerCylinderMap.outward, Bool.false_eq_true,
                  ↓reduceIte, hr0, hr1] using h
              · exact h
            have hJ_endo : ∀ m₁ m₂ : T.M, m₁ = m₂ →
                (((m_dst.stage.path.J s₀_end).endo m₁ (ξ (reflectAt (!b_dst) (refShift g y))) : T.E)) =
                (((m_dst.stage.path.J s₀_end).endo m₂ (ξ (reflectAt (!b_dst) (refShift g y))) : T.E)) := by
              rintro _ _ rfl; rfl
            simp only [opRep, commForm_apply_dir0, s_shift, reflectAt_shift_eq_refShift,
              hJ_const y hy1, _root_.map_smul, map_neg, smul_neg, neg_smul, smul_smul]
            congr 1
            have hdiv : deriv φ ((reflectAt b_dst y) 1) / 2 = deriv φ ((reflectAt b_dst y) 1) * (1 / 2) := by
              ring
            rw [hdiv]
            exact congrArg (fun v : T.E => (deriv φ ((reflectAt b_dst y) 1) * (1 / 2)) •
              (A_dst.frame (y 0 : FloerTime)).symm v) (hJ_endo _ _ hlift)
        · have hor : y 1 < u ∨ v < y 1 := by by_contra h; push_neg at h; exact huv_y h
          have h0 : ψ_d (y 1) = 0 := hψ_d_supp (y 1) hor
          have h0' : deriv φ ((reflectAt b_dst y) 1) = 0 := by
            rw [← (show ψ_d (y 1) = deriv φ ((reflectAt b_dst y) 1) by
              cases b_dst <;> (simp [ψ_d, reflectAt, planeDir]; try ring))]
            exact h0
          constructor
          · simp only [FloerCylinderInput.tubeExpr, opRep, commForm_apply_dir1, h0, h0',
              zero_div, zero_smul, map_zero, smul_zero]
          · simp only [FloerCylinderInput.tubeExpr, opRep, commForm_apply_dir0, h0, h0',
              zero_div, zero_smul, map_zero, neg_zero, Matrix.mulVec_zero]
      -- Finish `d = 1` (constant scaling by `1 / 2`)
      have hd1 : IsFloerTail (k - 1) δ ((R₀ : ℝ) + 1)
            (x_dst.raw.tubeExpr b_dst A_dst (fun z => opRep ξ z (planeDir 1))) ∧
          floerTailNorm (k - 1) δ ((R₀ : ℝ) + 1)
            (x_dst.raw.tubeExpr b_dst A_dst (fun z => opRep ξ z (planeDir 1))) ≤
          (1 / 2 : ℝ) * K_tail * floerTailNorm k δ ((R₀ : ℝ) + 1)
            (x_src.raw.tubeExpr (!b_dst) (P_src.ms.choice.tube (!b_dst)) ξ) := by
        have hsc : IsFloerTail (k - 1) δ ((R₀ : ℝ) + 1)
              (fun y => (1 / 2 : ℝ) • (ψ_d (y 1) • f_src_t (refShift g y))) ∧
            floerTailNorm (k - 1) δ ((R₀ : ℝ) + 1)
              (fun y => (1 / 2 : ℝ) • (ψ_d (y 1) • f_src_t (refShift g y))) ≤
            (1 / 2 : ℝ) * floerTailNorm (k - 1) δ ((R₀ : ℝ) + 1)
              (fun y => ψ_d (y 1) • f_src_t (refShift g y)) := by
          refine floerTailNorm_le_of_jetPow (C := (1 / 2 : ℝ)) (by norm_num) hcore.1 fun G hG => ?_
          refine ⟨fun i ab y => (1 / 2 : ℝ) * G i ab y, fun i ab hab => ?_, ?_⟩
          · refine ⟨?_, fun y => by dsimp only; rw [(hG i ab hab).2.1 y], (hG i ab hab).2.2.const_mul _⟩
            have hword : ∀ (w : List PlaneCoord) {p q : PlaneCoord → ℝ},
                chartWeakDerivWord (endStrip ((R₀ : ℝ) + 1)) w p q →
                chartWeakDerivWord (endStrip ((R₀ : ℝ) + 1)) w (fun y => (1 / 2 : ℝ) * p y)
                  (fun y => (1 / 2 : ℝ) * q y) := by
              intro w
              induction w with
              | nil => intro p q h; exact h.mono fun y hy => by dsimp only; rw [hy]
              | cons v w ih =>
                intro p q ⟨h', hh', hd⟩
                exact ⟨fun y => (1 / 2 : ℝ) * h' y, ih hh', Seminorm.weakDeriv_smul (1 / 2 : ℝ) hd⟩
            exact hword _ (hG i ab hab).1
          · unfold floerTailJetPow
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun ab _ => ?_
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine le_of_eq (lintegral_congr fun y => ?_)
            rw [← ENNReal.ofReal_mul (by norm_num)]
            congr 1; ring
        have hceq := floerTailNorm_eq_of_eq_on (m := k - 1) (δ := δ) (N := (R₀ : ℝ) + 1)
          (fun y hy => (hvec_eq y hy).1)
        refine ⟨hceq.1.mpr hsc.1, ?_⟩
        rw [hceq.2, mul_assoc]
        exact hsc.2.trans (mul_le_mul_of_nonneg_left hcore_le (by norm_num))
      -- Finish `d = 0` (periodic matrix multiplier `tubeJMatrix`)
      have hd0 : IsFloerTail (k - 1) δ ((R₀ : ℝ) + 1)
            (x_dst.raw.tubeExpr b_dst A_dst (fun z => opRep ξ z (planeDir 0))) ∧
          floerTailNorm (k - 1) δ ((R₀ : ℝ) + 1)
            (x_dst.raw.tubeExpr b_dst A_dst (fun z => opRep ξ z (planeDir 0))) ≤
          C_mat * K_tail * floerTailNorm k δ ((R₀ : ℝ) + 1)
            (x_src.raw.tubeExpr (!b_dst) (P_src.ms.choice.tube (!b_dst)) ξ) := by
        have hmat := hCmat _ hcore.1
        have hceq := floerTailNorm_eq_of_eq_on (m := k - 1) (δ := δ) (N := (R₀ : ℝ) + 1)
          (fun y hy => (hvec_eq y hy).2)
        refine ⟨hceq.1.mpr hmat.1, ?_⟩
        rw [hceq.2, mul_assoc]
        exact hmat.2.trans (mul_le_mul_of_nonneg_left hcore_le hCmat0)
      exact ⟨hd1, hd0⟩
    -- Assemble carrier membership and total targetNorm bound
    have hmem : opRep ξ ∈ P_dst.mt.choice.targetCarrier := by
      refine ⟨hper, hanti, fun d => ⟨hloc_both d, fun b => ?_⟩⟩
      by_cases hb : b = b_dst
      · subst hb
        fin_cases d
        · exact htail_match.2.1
        · exact htail_match.1.1
      · have hne : b = !b_dst := by cases b <;> cases b_dst <;> first | rfl | exact absurd rfl hb
        subst hne
        exact (htail_opp d).1
    refine ⟨hmem, ?_⟩
    unfold FloerNormChoice.targetNorm
    rw [Fin.sum_univ_two]
    have hal_eq : ∀ d : Fin 2,
        P_dst.mt.choice.alongNorm (x_dst.raw.k - 1) x_dst.raw.δ
          (fun y => opRep ξ y (planeDir d)) =
        floerTailNorm (k - 1) δ P_dst.mt.choice.cut
          (x_dst.raw.tubeExpr b_dst (P_dst.mt.choice.tube b_dst)
            (fun y => opRep ξ y (planeDir d))) := by
      intro d
      unfold FloerNormChoice.alongNorm
      have hp0 : (∑ j, chartSobolevNormVec (P_dst.mt.choice.patch j).region (x_dst.raw.k - 1) 2
          ((P_dst.mt.choice.patch j).expr (fun y => opRep ξ y (planeDir d)))) = 0 := by
        refine Finset.sum_eq_zero fun j _ =>
          chartSobolevNormVec_zero_of_eq_zero (P_dst.mt.choice.patch j).isOpen_region _ fun y hy => ?_
        have hyb : |y 1| < (R₀ : ℝ) + 2 := by
          have hpb : ∀ (c' : FloerNormChoice x_dst.raw) (_ : c' = P_dst.c) (j' : Fin c'.m) (z : PlaneCoord),
              z ∈ (c'.patch j').region → |z 1| < (R₀ : ℝ) + 2 := by
            rintro _ rfl j' z hz; exact P_dst.patch_bound j' z hz
          exact hpb P_dst.mt.choice P_dst.mt_choice j y hy
        have hlt : (if b_dst then y 1 else -y 1) < u := by
          cases b_dst
          · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [(abs_lt.mp hyb).1, hu]
          · simp only [↓reduceIte]; linarith [(abs_lt.mp hyb).2, hu]
        simp only [FloerPatch.expr, opRep, commForm, hφ_supp (y 1) (Or.inl hlt), zero_div,
          zero_smul, ContinuousLinearMap.zero_apply, map_zero, neg_zero]
      rw [hp0, zero_add]
      rw [Fintype.sum_bool]
      change floerTailNorm (k - 1) δ P_dst.mt.choice.cut
          (x_dst.raw.tubeExpr true (P_dst.mt.choice.tube true) (fun y => opRep ξ y (planeDir d))) +
        floerTailNorm (k - 1) δ P_dst.mt.choice.cut
          (x_dst.raw.tubeExpr false (P_dst.mt.choice.tube false) (fun y => opRep ξ y (planeDir d))) = _
      cases b_dst
      · have h0 : floerTailNorm (k - 1) δ P_dst.mt.choice.cut
            (x_dst.raw.tubeExpr true (P_dst.mt.choice.tube true)
              (fun y => opRep ξ y (planeDir d))) = 0 := (htail_opp d).2
        rw [h0, zero_add]
      · have h0 : floerTailNorm (k - 1) δ P_dst.mt.choice.cut
            (x_dst.raw.tubeExpr false (P_dst.mt.choice.tube false)
              (fun y => opRep ξ y (planeDir d))) = 0 := (htail_opp d).2
        rw [h0, add_zero]
    rw [hal_eq 0, hal_eq 1]
    have hsrc_le : floerTailNorm k δ P_src.ms.choice.cut
        (x_src.raw.tubeExpr (!b_dst) (P_src.ms.choice.tube (!b_dst)) ξ) ≤
        P_src.ms.choice.sourceNorm ξ :=
      floerTailNorm_le_sourceNorm P_src.ms.choice (!b_dst) ξ
    have hsum : C_mat * K_tail * floerTailNorm k δ P_src.ms.choice.cut
          (x_src.raw.tubeExpr (!b_dst) (P_src.ms.choice.tube (!b_dst)) ξ) +
        (1 / 2 : ℝ) * K_tail * floerTailNorm k δ P_src.ms.choice.cut
          (x_src.raw.tubeExpr (!b_dst) (P_src.ms.choice.tube (!b_dst)) ξ) =
        K * floerTailNorm k δ P_src.ms.choice.cut
          (x_src.raw.tubeExpr (!b_dst) (P_src.ms.choice.tube (!b_dst)) ξ) := by
      dsimp only [K]; ring
    linarith [htail_match.2.2, htail_match.1.2, mul_le_mul_of_nonneg_left hsrc_le hK]
  obtain ⟨op, hop_norm, hop_rel⟩ := mkTargetCLM P_src.ms.isRealization P_dst.mt opRep
    (fun f g => by
      funext y; ext v
      simp only [opRep, commForm, Pi.add_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smulRight_apply, map_add, smul_add]
      module)
    (fun r f => by
      funext y; ext v
      simp only [opRep, commForm, Pi.smul_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.smulRight_apply,
        _root_.map_smul, smul_neg, smul_add]
      module)
    (fun f hf => (hmem_and_bound f hf).1)
    (fun f g w hf hg => by
      have hae : AEEqOnPlane f g := by
        have := P_src.ms.isRealization.rel_add w (-w) f (-g) hf
          (by simpa using P_src.ms.isRealization.rel_smul (-1) w g hg)
        rw [add_neg_cancel] at this
        have h0 : P_src.ms.choice.sourceNorm (f + -g) = 0 := by
          rw [← P_src.ms.isRealization.norm_rep 0 (f + -g) this, norm_zero]
        have hmem_diff := P_src.ms.isRealization.rep_mem 0 (f + -g) this
        have hdiff0 := ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.ae_zero_of_alongNorm
          P_src.ms.choice x_src.raw.k hmem_diff.1 hmem_diff.2.1 hmem_diff.2.2 h0
        filter_upwards [hdiff0] with y hy
        exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hy)
      have hsh := (measurePreserving_add_right volume (-!₂[0, s_shift])).quasiMeasurePreserving.ae hae
      filter_upwards [hsh] with y hy
      simp only [opRep, commForm, sub_eq_add_neg, hy])
    K hK (fun f hf => (hmem_and_bound f hf).2)
  exact ⟨op, hop_norm, hop_rel⟩

end PieceOperators

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear

end
