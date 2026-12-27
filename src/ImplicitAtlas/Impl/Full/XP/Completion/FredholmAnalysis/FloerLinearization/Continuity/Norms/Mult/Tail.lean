import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Mult.Local
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.FarWeight
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Seminorm.Basic

/-! Continuity of multiplication by `Φ(y₀, h y)` on weighted tails (C.13.2). -/

open private U0 V0 shift_zero shift_U0 shift_V0 lintegral_shift translated_jet box_bound
  box_sum_le from
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.FarWeight

noncomputable section

set_option autoImplicit false

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Mult

open MeasureTheory Set Filter ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped ENNReal ContDiff Topology

/-- A periodic coefficient built from a continuous function on the end is continuous. -/
theorem coeff_cont {n a l : ℕ} {R : ℝ} {h : PlaneCoord → Fin n → ℝ} {W K : Set (ℝ × (Fin n → ℝ))}
    (hW : IsOpen W) (hKW : K ⊆ W) {Φ : ℝ × (Fin n → ℝ) → (Fin a → ℝ) →L[ℝ] (Fin l → ℝ)}
    (hΦ : ContDiffOn ℝ ∞ Φ W) (hhc : ContinuousOn h (endStrip R))
    (hhK : ∀ y ∈ endStrip R, -1 ≤ y 0 → y 0 ≤ 2 → (y 0, h y) ∈ K)
    (hper : Function.Periodic (fun y => Φ (y 0, h y)) (planeDir 0)) :
    ContinuousOn (fun y => Φ (y 0, h y)) (endStrip R) := by
  have hRopen : IsOpen (endStrip R) := isOpen_lt continuous_const cont1
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  set d : PlaneCoord := pt (-(⌊z 0⌋ : ℝ)) 0 with hd
  have hdz : d = (-⌊z 0⌋) • planeDir 0 := by simp [hd, pt, Int.cast_smul_eq_zsmul]
  have heq : (fun y => Φ ((y + d) 0, h (y + d))) = fun y => Φ (y 0, h y) := by
    funext y
    rw [hdz]
    exact hper.zsmul (-⌊z 0⌋) y
  rw [← heq]
  have hzd : z + d ∈ endStrip R := by
    show R < (z + d) 1
    rw [hd, add_pt_one, add_zero]
    exact hz
  have h0 : (z + d) 0 = z 0 - ⌊z 0⌋ := by rw [hd, add_pt_zero, sub_eq_add_neg]
  have hmem : ((z + d) 0, h (z + d)) ∈ W := by
    refine hKW (hhK _ hzd ?_ ?_)
    · rw [h0]; linarith [Int.floor_le (z 0)]
    · rw [h0]; linarith [Int.lt_floor_add_one (z 0)]
  have h1 : ContinuousAt (fun y => ((y + d) 0, h (y + d))) z := by
    refine ContinuousAt.prod (cont0.continuousAt.comp (continuousAt_id.add continuousAt_const)) ?_
    exact ContinuousAt.comp (g := h) (f := fun y => y + d)
      (hhc.continuousAt (hRopen.mem_nhds hzd)) (continuousAt_id.add continuousAt_const)
  exact ContinuousAt.comp (g := Φ) (f := fun y => ((y + d) 0, h (y + d)))
    (hΦ.continuousOn.continuousAt (hW.mem_nhds hmem)) h1

/-- The shifted components of a tail are bounded on the unit box by its jet. -/
theorem shift_norm_le {n m : ℕ} {δ N s : ℝ} (hδ : 0 ≤ δ) (hs : 0 ≤ s) (hNs : N ≤ s)
    {f : PlaneCoord → Fin n → ℝ} {G : Fin n → ℕ × ℕ → PlaneCoord → ℝ}
    (hG : FloerTailJet m N f G) {P : ℝ≥0∞} (hP : floerTailJetPow m δ N G ≤ P) (hPfin : P ≠ ⊤)
    (i : Fin n) :
    chartSobolevENorm U0 m 2 (fun y => f (y + pt 0 s) i) ≤ (3 * P) ^ (1 / 2 : ℝ) := by
  have hsum := fun i => (box_sum_le (s := s) hδ hs hNs hG i).trans (mul_le_mul_left' hP 3)
  have hfin : ∀ i, ∀ ab ∈ chartMultiIndices m,
      ∫⁻ y in box (-1) 2 s (s + 3), ENNReal.ofReal ((G i ab y) ^ 2) < ⊤ := by
    intro i ab hab
    refine lt_of_le_of_lt ((Finset.single_le_sum (f := fun ab =>
      ∫⁻ y in box (-1) 2 s (s + 3), ENNReal.ofReal ((G i ab y) ^ 2))
      (fun _ _ => zero_le _) hab).trans (hsum i)) ?_
    exact (ENNReal.mul_ne_top (by norm_num) hPfin).lt_top
  refine (enorm_le_jet (translated_jet (s := s) hNs hG (fun _ => EventuallyEq.rfl) hfin i)).trans
    (ENNReal.rpow_le_rpow ?_ (by norm_num))
  rw [jetPow_eq]
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun ab _ =>
    lintegral_shift s (shift_U0 s) (fun y => ENNReal.ofReal ((G i ab y) ^ 2)))) (hsum i)

/-- A jet of a tail of norm at most `c` has weighted square norm at most `c²`. -/
theorem jetPow_le {n m : ℕ} {δ N c : ℝ} {f : PlaneCoord → Fin n → ℝ}
    {G : Fin n → ℕ × ℕ → PlaneCoord → ℝ} (hG : FloerTailJet m N f G)
    (hfin : Seminorm.jetQ m δ N G < ⊤) (hc : floerTailNorm m δ N f ≤ c) :
    floerTailJetPow m δ N G ≤ ENNReal.ofReal (c ^ 2) := by
  rw [Seminorm.floerTailNorm_eq hG] at hc
  have h0 : 0 ≤ c := le_trans ENNReal.toReal_nonneg hc
  rw [Seminorm.floerTailJetPow_eq hG, ENNReal.ofReal_pow h0]
  exact pow_le_pow_left' ((ENNReal.le_ofReal_iff_toReal_le hfin.ne h0).2 hc) 2

set_option maxHeartbeats 1600000 in
theorem tail_continuity : FloerTailMultiplierContinuity := by
  intro n a l m hm δ N R hδ hN hNR W K hW hK hKW Φ hΦ M ε hε
  have hR : 0 ≤ R := hN.trans hNR
  have hRopen : IsOpen (endStrip R) := isOpen_lt continuous_const cont1
  set Rb : ℝ≥0∞ := ∑ _i : Fin n, (3 * ENNReal.ofReal (M ^ 2)) ^ (1 / 2 : ℝ) with hRb
  have hRbfin : Rb ≠ ⊤ :=
    (ENNReal.sum_lt_top.2 fun _ _ => ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)).ne
  have hrel : IsChartRelCompact V0 U0 :=
    box_relCompact (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  set K0 : ℝ := (l : ℝ) * ((chartMultiIndices m).card : ℝ) * Real.exp (4 * δ) *
    ((a : ℝ) * 3) * 3 with hK0
  have hK00 : 0 ≤ K0 := by positivity
  set ε' : ℝ := ε / (Real.sqrt K0 + 1) with hε'def
  have hsq0 := Real.sqrt_nonneg K0
  have hε' : 0 < ε' := div_pos hε (by linarith)
  have hKε : K0 * ε' ^ 2 ≤ ε ^ 2 := by
    have h1 : Real.sqrt K0 * ε' ≤ ε := by
      have h2 : (Real.sqrt K0 + 1) * ε' = ε := by
        rw [hε'def]
        have : Real.sqrt K0 + 1 ≠ 0 := by linarith
        field_simp
      nlinarith
    calc K0 * ε' ^ 2 = (Real.sqrt K0 * ε') ^ 2 := by rw [mul_pow, Real.sq_sqrt hK00]
      _ ≤ ε ^ 2 := pow_le_pow_left₀ (mul_nonneg hsq0 hε'.le) h1 2
  obtain ⟨η₀, hη₀, hmul⟩ := local_continuity n a l m hm U0 V0 (isOpen_box _ _ _ _)
    (isOpen_box _ _ _ _) hrel W K hW hK hKW Φ hΦ Rb hRbfin ε' hε'
  have hn4 : (0 : ℝ) < 4 * n + 4 := by positivity
  set η : ℝ := η₀ / (4 * n + 4) with hηdef
  have hη : 0 < η := div_pos hη₀ hn4
  refine ⟨η, hη, fun h h₁ hh hh₁ hM hd hhc hh₁c hhK hh₁K hper hper₁ g q hg hq => ?_⟩
  obtain ⟨G₁, hG₁, hG₁fin⟩ := Seminorm.isFloerTail_iff_jetQ.1 hh₁
  have hG₁P := jetPow_le hG₁ hG₁fin hM
  obtain ⟨Gh, hGh, hGhfin⟩ := Seminorm.isFloerTail_iff_jetQ.1 hh
  have hGd := Seminorm.jet_add hGh (Seminorm.jet_smul (-1) hG₁)
  have hGdfin : Seminorm.jetQ m δ N (fun i ab y => Gh i ab y + -1 * G₁ i ab y) < ⊤ := by
    refine (Seminorm.jetQ_add_le hGh (Seminorm.jet_smul (-1) hG₁)).trans_lt
      (ENNReal.add_lt_top.2 ⟨hGhfin, ?_⟩)
    rw [Seminorm.jetQ_smul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hG₁fin
  have efd : (fun y => h y + (-1 : ℝ) • h₁ y) = fun y => h y - h₁ y := by
    funext y
    rw [neg_one_smul, ← sub_eq_add_neg]
  rw [efd] at hGd
  have hGdP := jetPow_le hGd hGdfin hd
  have hcoefg : ∀ (u : PlaneCoord → Fin n → ℝ), ContinuousOn u (endStrip R) →
      (∀ y ∈ endStrip R, -1 ≤ y 0 → y 0 ≤ 2 → (y 0, u y) ∈ K) → ∀ j : ℕ,
      ContinuousOn (fun y => u (y + pt 0 (R + j))) U0 ∧
        ∀ y ∈ U0, (y 0, u (y + pt 0 (R + j))) ∈ K := by
    intro u huc huK j
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hmap : ∀ y ∈ U0, y + pt 0 (R + j) ∈ endStrip R := fun y hy => by
      show R < (y + pt 0 (R + j)) 1
      rw [add_pt_one]
      linarith [hy.2.1]
    refine ⟨huc.comp (continuous_id.add continuous_const).continuousOn hmap, fun y hy => ?_⟩
    have h1 := huK _ (hmap y hy) (by rw [shift_zero]; exact hy.1.1.le)
      (by rw [shift_zero]; exact hy.1.2.le)
    rwa [shift_zero] at h1
  have hcoef := hcoefg h hhc hhK
  have hcoef₁ := hcoefg h₁ hh₁c hh₁K
  have hsmall₁ : ∀ j : ℕ, (∑ i, chartSobolevENorm U0 m 2 (fun y => h₁ (y + pt 0 (R + j)) i)) ≤
      Rb := by
    intro j
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    exact Finset.sum_le_sum fun i _ => shift_norm_le (s := R + j) hδ (by linarith) (by linarith)
      hG₁ hG₁P ENNReal.ofReal_ne_top i
  have hsmalld : ∀ j : ℕ, (∑ i, chartSobolevENorm U0 m 2
      (fun y => h (y + pt 0 (R + j)) i - h₁ (y + pt 0 (R + j)) i)) ≤ ENNReal.ofReal η₀ := by
    intro j
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h1 : ∀ i : Fin n, chartSobolevENorm U0 m 2
        (fun y => h (y + pt 0 (R + j)) i - h₁ (y + pt 0 (R + j)) i) ≤
          ENNReal.ofReal (2 * η) := by
      intro i
      refine (shift_norm_le (s := R + j) hδ (by linarith) (by linarith) hGd hGdP
        ENNReal.ofReal_ne_top i).trans ?_
      have h2 : 3 * ENNReal.ofReal (η ^ 2) ≤ ENNReal.ofReal ((2 * η) ^ 2) := by
        rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg η])
      refine (ENNReal.rpow_le_rpow h2 (by norm_num)).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
        Real.sqrt_sq (by linarith)]
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : η * (4 * n + 4) = η₀ := by
      rw [hηdef]
      field_simp
    have h4 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  set A : PlaneCoord → (Fin a → ℝ) →L[ℝ] (Fin l → ℝ) :=
    fun y => Φ (y 0, h y) - Φ (y 0, h₁ y) with hA
  have hAc : ContinuousOn A (endStrip R) :=
    (coeff_cont hW hKW hΦ hhc hhK hper).sub (coeff_cont hW hKW hΦ hh₁c hh₁K hper₁)
  set E : ℝ≥0∞ := (ENNReal.ofReal ε') ^ 2 * (a : ℝ≥0∞) with hE
  have hEfin : E ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (ENNReal.natCast_ne_top _)
  set D : ℝ≥0∞ := ∑ _r : Fin l, ∑ _ab ∈ chartMultiIndices m,
    ENNReal.ofReal (Real.exp (4 * δ)) * (E * 3) * 3 with hD
  have hDtop : D ≠ ⊤ :=
    (ENNReal.sum_lt_top.2 fun _ _ => ENNReal.sum_lt_top.2 fun _ _ =>
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top hEfin (by norm_num))) (by norm_num)).lt_top).ne
  have key : ∀ (g : PlaneCoord → Fin a → ℝ) (q : PlaneCoord → Fin l → ℝ),
      (∀ y ∈ endStrip R, q y = (Φ (y 0, h y) - Φ (y 0, h₁ y)) (g y)) →
      ∀ G, FloerTailJet m N g G → floerTailJetPow m δ N G < ⊤ →
      ∃ H, FloerTailJet m (R + 1) q H ∧
        floerTailJetPow m δ (R + 1) H ≤ D * floerTailJetPow m δ N G := by
    intro g q hq G hG hGfin
    have h00 : ((0, 0) : ℕ × ℕ) ∈ chartMultiIndices m := by simp [chartMultiIndices]
    set gt : PlaneCoord → Fin a → ℝ := fun y i => G i (0, 0) y with hgt
    have hgae : ∀ i, (fun y => g y i) =ᵐ[volume.restrict (endStrip N)] fun y => gt y i :=
      fun i => (hG i (0, 0) h00).1
    have hgtper : Function.Periodic gt (planeDir 0) := fun y =>
      funext fun i => (hG i (0, 0) h00).2.1 y
    set qt : PlaneCoord → Fin l → ℝ := fun y => A y (gt y) with hqt
    have hqtper : Function.Periodic qt (planeDir 0) := by
      intro y
      have h1 : A (y + planeDir 0) = A y := by
        have e1 : Φ ((y + planeDir 0) 0, h (y + planeDir 0)) = Φ (y 0, h y) := hper y
        have e2 : Φ ((y + planeDir 0) 0, h₁ (y + planeDir 0)) = Φ (y 0, h₁ y) := hper₁ y
        simp only [hA, e1, e2]
      simp only [hqt, h1, hgtper y]
    set M : ℝ := R + 1 / 2 with hM
    have hMo : IsOpen (endStrip M) := isOpen_lt continuous_const cont1
    have hMR : endStrip M ⊆ endStrip R := fun y hy =>
      lt_trans (show R < M by rw [hM]; linarith) hy
    have hMN : endStrip M ⊆ endStrip N := fun y hy => lt_of_le_of_lt hNR (hMR hy)
    set X_ : ℕ → ℝ≥0∞ := fun j => ∑ i, ∑ ab ∈ chartMultiIndices m,
      ∫⁻ y in box (-1) 2 (R + j) (R + j + 3), ENNReal.ofReal ((G i ab y) ^ 2) with hX
    set S : ℕ → ℝ≥0∞ := fun j => ∑ i, ∑ ab ∈ chartMultiIndices m,
      ∫⁻ y in band (R + j) (R + j + 3), wsq δ (G i ab) y with hS
    have hXS : ∀ j : ℕ, X_ j ≤ ENNReal.ofReal (Real.exp (-(2 * δ * (R + j)))) * (3 * S j) := by
      intro j
      simp only [hX, hS, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab hab => ?_
      exact box_bound hδ (hG i ab hab).2.1 _
    have hlocal : ∀ j : ℕ, (∀ r, IsChartSobolev V0 m 2 (fun y => qt (y + pt 0 (R + j)) r)) ∧
        ∀ r, chartSobolevENorm V0 m 2 (fun y => qt (y + pt 0 (R + j)) r) ^ 2 ≤ E * X_ j := by
      intro j
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hfin : ∀ i, ∀ ab ∈ chartMultiIndices m,
          ∫⁻ y in box (-1) 2 (R + j) (R + j + 3), ENNReal.ofReal ((G i ab y) ^ 2) < ⊤ := by
        intro i ab hab
        refine lt_of_le_of_lt ((Finset.single_le_sum (f := fun ab =>
          ∫⁻ y in box (-1) 2 (R + j) (R + j + 3), ENNReal.ofReal ((G i ab y) ^ 2))
          (fun _ _ => zero_le _) hab).trans
            (box_sum_le (s := R + j) hδ (by linarith) (by linarith) hG i)) ?_
        exact (ENNReal.mul_ne_top (by norm_num) hGfin.ne).lt_top
      have hjet : ∀ i, HasChartWeakJet U0 m 2 (fun y => gt (y + pt 0 (R + j)) i)
          (fun ab y => G i ab (y + pt 0 (R + j))) :=
        translated_jet (s := R + j) (by linarith) hG hgae hfin
      have hres := hmul (fun y => h (y + pt 0 (R + j))) (fun y => h₁ (y + pt 0 (R + j)))
        (fun y => gt (y + pt 0 (R + j))) (hcoef j).1 (hcoef₁ j).1 (hcoef j).2 (hcoef₁ j).2
        (hsmall₁ j) (hsmalld j) (fun i => ⟨_, hjet i⟩)
      have e : ∀ r, (fun y => (Φ (y 0, h (y + pt 0 (R + j))) -
          Φ (y 0, h₁ (y + pt 0 (R + j)))) (gt (y + pt 0 (R + j))) r) =
          fun y => qt (y + pt 0 (R + j)) r := by
        intro r
        funext y
        simp only [hqt, hA, shift_zero]
      simp only [e] at hres
      refine ⟨hres.1, fun r => ?_⟩
      have h1 : chartSobolevENorm V0 m 2 (fun y => qt (y + pt 0 (R + j)) r) ≤
          ENNReal.ofReal ε' * ∑ i, chartSobolevENorm U0 m 2 (fun y => gt (y + pt 0 (R + j)) i) :=
        le_trans (Finset.single_le_sum
          (f := fun r => chartSobolevENorm V0 m 2 (fun y => qt (y + pt 0 (R + j)) r))
          (fun _ _ => zero_le _) (Finset.mem_univ r)) hres.2
      have h2 : ∑ i, chartSobolevENorm U0 m 2 (fun y => gt (y + pt 0 (R + j)) i) ^ 2 ≤ X_ j := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [enorm_sq]
        refine (iInf₂_le _ (hjet i)).trans ?_
        rw [jetPow_eq]
        exact le_of_eq (Finset.sum_congr rfl fun ab _ =>
          lintegral_shift (R + j) (shift_U0 (R + j))
            (fun y => ENNReal.ofReal ((G i ab y) ^ 2)))
      have h3 : (∑ i, chartSobolevENorm U0 m 2 (fun y => gt (y + pt 0 (R + j)) i)) ^ 2 ≤
          (a : ℝ≥0∞) * ∑ i, chartSobolevENorm U0 m 2 (fun y => gt (y + pt 0 (R + j)) i) ^ 2 := by
        have h4 := ENNReal.rpow_sum_le_const_mul_sum_rpow (Finset.univ : Finset (Fin a))
          (fun i => chartSobolevENorm U0 m 2 (fun y => gt (y + pt 0 (R + j)) i))
          (p := 2) (by norm_num)
        norm_num [ENNReal.rpow_two] at h4
        exact h4
      refine (pow_le_pow_left' h1 2).trans ?_
      rw [mul_pow, hE, mul_assoc]
      exact mul_le_mul_left' (h3.trans (mul_le_mul_left' h2 _)) _
    have hex : ∀ (r : Fin l) (ab : ℕ × ℕ), ∃ H : PlaneCoord → ℝ, ab ∈ chartMultiIndices m →
        Function.Periodic H (planeDir 0) ∧
          chartWeakDerivMulti (endStrip M) ab (fun y => qt y r) H := by
      intro r ab
      by_cases hab : ab ∈ chartMultiIndices m
      swap
      · exact ⟨0, fun h' => absurd h' hab⟩
      obtain ⟨g1, hg1⟩ := word_of_local hMo (fun y => qt y r) (chartDirectionWord ab) (by
        intro z hz
        set j : ℕ := ⌊z 1 - (R + 1)⌋₊ with hj
        set k : ℤ := ⌊z 0⌋ with hk
        set d : PlaneCoord := pt (-(k : ℝ)) (-(R + j)) with hd
        have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        have hz' : R + 1 / 2 < z 1 := hz
        have hz1 : (j : ℝ) + 1 / 2 < z 1 - R ∧ z 1 - R < j + 5 / 2 := by
          have hup : z 1 - (R + 1) < j + 1 := Nat.lt_floor_add_one _
          refine ⟨?_, by linarith⟩
          rcases le_or_lt 0 (z 1 - (R + 1)) with h0 | h0
          · have := Nat.floor_le h0
            rw [← hj] at this
            linarith
          · have : j = 0 := Nat.floor_of_nonpos h0.le
            rw [this, Nat.cast_zero]
            linarith
        set V : Set PlaneCoord := (fun y => y + d) ⁻¹' V0 with hV
        have hVo : IsOpen V := (isOpen_box _ _ _ _).preimage (continuous_id.add continuous_const)
        have hVM : V ⊆ endStrip M := by
          intro y hy
          have h1 : (y + d) 1 = y 1 + -(R + j) := by rw [hd, add_pt_one]
          have h2 : 1 / 2 < (y + d) 1 := hy.2.1
          rw [h1] at h2
          show R + 1 / 2 < y 1
          linarith
        have hzV : z ∈ V := by
          have h0 : (z + d) 0 = z 0 + -(k : ℝ) := by rw [hd, add_pt_zero]
          have h1 : (z + d) 1 = z 1 + -(R + j) := by rw [hd, add_pt_one]
          have hf1 := Int.floor_le (z 0)
          have hf2 := Int.lt_floor_add_one (z 0)
          rw [← hk] at hf1 hf2
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
          · show -(1 / 2) < (z + d) 0
            rw [h0]; linarith
          · show (z + d) 0 < 3 / 2
            rw [h0]; linarith
          · show 1 / 2 < (z + d) 1
            rw [h1]; linarith [hz1.1]
          · show (z + d) 1 < 5 / 2
            rw [h1]; linarith [hz1.2]
        obtain ⟨J, hJ⟩ := (hlocal j).1 r
        refine ⟨V, hVo, hzV, hVM, fun y => J ab (y + d), ?_⟩
        have hw := word_translate (isOpen_box _ _ _ _ : IsOpen V0) d _ _ _ (hJ ab hab).1
        have e : (fun y => qt (y + d + pt 0 (R + j)) r) = fun y => qt y r := by
          funext y
          have h1 : y + d + pt 0 (R + j) = y + (-k) • planeDir 0 := by
            have h2 : d + pt 0 (R + j) = (-k) • planeDir 0 := by
              rw [← Int.cast_smul_eq_zsmul ℝ, hd]
              unfold pt
              push_cast
              module
            rw [add_assoc, h2]
          rw [h1, hqtper.zsmul (-k) y]
        simpa only [e] using hw)
      obtain ⟨g2, hp, hg2⟩ := word_periodic hMo (e := planeDir 0) (fun y n => by
          have : (y + n • planeDir 0) 1 = y 1 := by
            rw [← Int.cast_smul_eq_zsmul ℝ]
            show y 1 + (n : ℝ) * (planeDir 0 : PlaneCoord) 1 = y 1
            simp [planeDir]
          simp only [endStrip, mem_setOf_eq, this])
        (f := fun y => qt y r) (fun y => congrFun (hqtper y) r) _ g1 hg1
        (fun y => ⌊y 0⌋) (fun y => by
          have : (y + planeDir 0) 0 = y 0 + 1 := by
            show y 0 + (planeDir 0 : PlaneCoord) 0 = y 0 + 1
            simp [planeDir]
          show ⌊(y + planeDir 0) 0⌋ = ⌊y 0⌋ + 1
          rw [this, Int.floor_add_one])
      exact ⟨g2, fun _ => ⟨hp, hg2⟩⟩
    choose H hH using hex
    have hqtm : ∀ r, AEStronglyMeasurable (fun y => qt y r) (volume.restrict (endStrip M)) := by
      intro r
      have h1 : AEStronglyMeasurable A (volume.restrict (endStrip M)) :=
        (hAc.mono hMR).aestronglyMeasurable hMo.measurableSet
      have h2 : AEStronglyMeasurable gt (volume.restrict (endStrip M)) := by
        have h3 : AEMeasurable gt (volume.restrict (endStrip M)) := by
          have hm := fun i =>
            ((hG i (0, 0) h00).2.2.mono_measure (Measure.restrict_mono hMN le_rfl)).aemeasurable
          refine ⟨fun y i => (hm i).mk _ y, measurable_pi_lambda _ fun i => (hm i).measurable_mk, ?_⟩
          filter_upwards [ae_all_iff.2 fun i => (hm i).ae_eq_mk] with y hy
          exact funext hy
        exact h3.aestronglyMeasurable
      have h4 := (ContinuousLinearMap.id ℝ
        ((Fin a → ℝ) →L[ℝ] (Fin l → ℝ))).aestronglyMeasurable_comp₂ h1 h2
      exact (continuous_apply r).comp_aestronglyMeasurable h4
    have hHm : ∀ r, ∀ ab ∈ chartMultiIndices m,
        AEStronglyMeasurable (H r ab) (volume.restrict (endStrip M)) := fun r ab hab =>
      word_aesm (hqtm r) _ _ (hH r ab hab).2
    have hMR1 : endStrip (R + 1) ⊆ endStrip M := fun y hy =>
      lt_trans (show M < R + 1 by rw [hM]; linarith) hy
    have hSsum : (∑' j, S j) ≤ 3 * floerTailJetPow m δ N G := by
      unfold floerTailJetPow
      simp only [hS, Finset.mul_sum]
      rw [tsum_sum fun _ _ => ENNReal.summable]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [tsum_sum fun _ _ => ENNReal.summable]
      refine Finset.sum_le_sum fun ab _ => (tsum_thick R _).trans (mul_le_mul_left' ?_ _)
      exact lintegral_mono_set fun y hy => ⟨hy.1, hy.2.1, le_trans hNR hy.2.2⟩
    have htail : ∀ (r : Fin l), ∀ ab ∈ chartMultiIndices m,
        ∫⁻ y in endPeriod (R + 1), wsq δ (H r ab) y ≤
          ENNReal.ofReal (Real.exp (4 * δ)) * (E * 3) * 3 * floerTailJetPow m δ N G := by
      intro r ab hab
      have hcover : endPeriod (R + 1) ⊆ ⋃ j : ℕ, band (R + 1 + j) (R + 1 + j + 1) := by
        rintro y ⟨h1, h2, h3⟩
        have h0 : 0 ≤ y 1 - (R + 1) := by linarith
        refine mem_iUnion.2 ⟨⌊y 1 - (R + 1)⌋₊, h1, h2, ?_, ?_⟩
        · have := Nat.floor_le h0; linarith
        · have := Nat.lt_floor_add_one (y 1 - (R + 1)); linarith
      have hpiece : ∀ j : ℕ, ∫⁻ y in band (R + 1 + j) (R + 1 + j + 1), wsq δ (H r ab) y ≤
          ENNReal.ofReal (Real.exp (4 * δ)) * (E * 3) * S j := by
        intro j
        have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        have hsubV : band (R + 1 + j) (R + 1 + j + 1) ⊆
            box (-(1 / 2)) (3 / 2) (1 / 2 + (R + j)) (5 / 2 + (R + j)) := by
          rintro y ⟨h1, h2, h3, h4⟩
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        have hVM : V0 ⊆ (fun y => y + pt 0 (R + j)) ⁻¹' endStrip M := fun y hy => by
          show R + 1 / 2 < (y + pt 0 (R + j)) 1
          rw [add_pt_one]
          linarith [hy.2.1]
        have hHj : ∀ ab ∈ chartMultiIndices m, chartWeakDerivMulti V0 ab
            (fun y => qt (y + pt 0 (R + j)) r) (fun y => H r ab (y + pt 0 (R + j))) := by
          intro ab hab
          have hw := word_translate hMo (pt 0 (R + j)) _ _ _ (hH r ab hab).2
          exact word_restrict (isOpen_box _ _ _ _)
            (hMo.preimage (continuous_id.add continuous_const)) hVM _ _ _ hw
        have hsq := (jet_le_enorm (isOpen_box _ _ _ _) hHj).trans ((hlocal j).2 r)
        rw [jetPow_eq] at hsq
        have hone : ∫⁻ y in box (-(1 / 2)) (3 / 2) (1 / 2 + (R + j)) (5 / 2 + (R + j)),
            ENNReal.ofReal ((H r ab y) ^ 2) ≤ E * X_ j := by
          rw [← lintegral_shift (R + j) (shift_V0 (R + j))
            (fun y => ENNReal.ofReal ((H r ab y) ^ 2))]
          exact le_trans (Finset.single_le_sum
            (f := fun ab => ∫⁻ y in V0, ENNReal.ofReal ((H r ab (y + pt 0 (R + j))) ^ 2))
            (fun _ _ => zero_le _) hab) hsq
        refine (wsq_le_sq hδ (band_meas _ _) (s := R + j + 2)
          (fun y hy => by linarith [hy.2.2.2]) (H r ab)).trans ?_
        refine (mul_le_mul_left' ((lintegral_mono_set hsubV).trans (hone.trans
          (mul_le_mul_left' (hXS j) _))) _).trans_eq ?_
        have hexp : ENNReal.ofReal (Real.exp (2 * δ * (R + j + 2))) *
            ENNReal.ofReal (Real.exp (-(2 * δ * (R + j)))) =
              ENNReal.ofReal (Real.exp (4 * δ)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 2
          ring
        rw [← hexp]
        ring
      refine (lintegral_mono_set hcover).trans ((lintegral_iUnion_le _ _).trans
        ((ENNReal.tsum_le_tsum hpiece).trans ?_))
      rw [ENNReal.tsum_mul_left, mul_assoc (ENNReal.ofReal (Real.exp (4 * δ)) * (E * 3))]
      exact mul_le_mul_left' hSsum _
    refine ⟨H, fun r ab hab => ⟨?_, (hH r ab hab).1, ?_⟩, ?_⟩
    · have hw := word_restrict (isOpen_lt continuous_const cont1 : IsOpen (endStrip (R + 1)))
        hMo hMR1 _ _ _ (hH r ab hab).2
      refine word_congr_left ?_ _ _ hw
      have hsubN : endStrip (R + 1) ⊆ endStrip N := hMR1.trans hMN
      filter_upwards [ae_all_iff.2 fun i => ae_restrict_of_ae_restrict_of_subset hsubN (hgae i),
        ae_restrict_mem (isOpen_lt continuous_const cont1 :
          IsOpen (endStrip (R + 1))).measurableSet] with y hy hmem
      have h1 : gt y = g y := funext fun i => (hy i).symm
      have h2 : y ∈ endStrip R := hMR (hMR1 hmem)
      rw [hq y h2]
      simp only [hqt, hA, h1]
    · exact (hHm r ab hab).mono_measure (Measure.restrict_mono hMR1 le_rfl)
    · have h1 : floerTailJetPow m δ (R + 1) H ≤
          ∑ _r : Fin l, ∑ _ab ∈ chartMultiIndices m,
            ENNReal.ofReal (Real.exp (4 * δ)) * (E * 3) * 3 * floerTailJetPow m δ N G :=
        Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun ab hab => htail r ab hab
      refine h1.trans_eq ?_
      rw [hD, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
  have hDval : D = ENNReal.ofReal (K0 * ε' ^ 2) := by
    rw [← ENNReal.ofReal_toReal hDtop]
    congr 1
    simp only [hD, hE, hK0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_nat,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal hε'.le,
      ENNReal.toReal_ofNat]
    ring
  obtain ⟨G, hG, hGfin⟩ := Seminorm.isFloerTail_iff_jetQ.1 hg
  have hGP : floerTailJetPow m δ N G < ⊤ := by
    rw [Seminorm.floerTailJetPow_eq hG]
    exact ENNReal.pow_lt_top hGfin 2
  obtain ⟨H, hH, hle⟩ := key g q hq G hG hGP
  have hle2 : Seminorm.jetQ m δ (R + 1) H ≤ ENNReal.ofReal ε * Seminorm.jetQ m δ N G := by
    have h1 : Seminorm.jetQ m δ (R + 1) H ^ 2 ≤
        (ENNReal.ofReal ε * Seminorm.jetQ m δ N G) ^ 2 := by
      rw [← Seminorm.floerTailJetPow_eq hH, mul_pow, ← Seminorm.floerTailJetPow_eq hG,
        ← ENNReal.ofReal_pow hε.le]
      exact hle.trans (mul_le_mul_right' (hDval.trans_le (ENNReal.ofReal_le_ofReal hKε)) _)
    have h2 : ∀ x : ℝ≥0∞, (x ^ 2) ^ (1 / 2 : ℝ) = x := fun x => by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    have h3 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [h2, h2] at h3
  have hHfin : Seminorm.jetQ m δ (R + 1) H < ⊤ :=
    hle2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hGfin)
  refine ⟨Seminorm.isFloerTail_iff_jetQ.2 ⟨H, hH, hHfin⟩, ?_⟩
  rw [Seminorm.floerTailNorm_eq hH, Seminorm.floerTailNorm_eq hG]
  have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hGfin.ne) hle2
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le] at h4

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Mult

end
