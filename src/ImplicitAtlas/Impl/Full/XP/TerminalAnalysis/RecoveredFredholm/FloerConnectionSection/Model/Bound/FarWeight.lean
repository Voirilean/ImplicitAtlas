import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerSectionModels
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Multiplier.Basic

/-!
Pardon, arXiv:1309.2370, C.4.1–C.4.2 and B.4: multiplication by a coefficient built from a
weighted tail is bounded between weighted tails on a slightly shorter end.

On the unit boxes moved along the end the coefficient argument has a uniform `H^m` bound, so the
local multiplier estimate applies with one constant.  The local weak derivatives are moved by
integers in the circle direction, glued, and summed with the exponential weights.
-/

noncomputable section

set_option autoImplicit false

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound

open MeasureTheory Set Filter ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
open scoped ENNReal ContDiff Topology

private abbrev U0 : Set PlaneCoord := box (-1) 2 0 3

private abbrev V0 : Set PlaneCoord := box (-(1 / 2)) (3 / 2) (1 / 2) (5 / 2)

private theorem shift_zero (s : ℝ) (y : PlaneCoord) : (y + pt 0 s) 0 = y 0 := by
  rw [add_pt_zero, add_zero]

private theorem shift_U0 (s : ℝ) : U0 = (fun y => y + pt 0 s) ⁻¹' box (-1) 2 s (s + 3) := by
  ext y
  simp only [box, mem_preimage, mem_setOf_eq, add_pt_zero, add_pt_one, add_zero, mem_Ioo]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩

private theorem shift_V0 (s : ℝ) : V0 = (fun y => y + pt 0 s) ⁻¹'
    box (-(1 / 2)) (3 / 2) (1 / 2 + s) (5 / 2 + s) := by
  ext y
  simp only [box, mem_preimage, mem_setOf_eq, add_pt_zero, add_pt_one, add_zero, mem_Ioo]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩

private theorem lintegral_shift (s : ℝ) {S T : Set PlaneCoord}
    (e : S = (fun y => y + pt 0 s) ⁻¹' T) (φ : PlaneCoord → ℝ≥0∞) :
    ∫⁻ y in S, φ (y + pt 0 s) = ∫⁻ y in T, φ y := by
  rw [e]
  exact (measurePreserving_add_right volume (pt 0 s)).setLIntegral_comp_preimage_emb
    (Homeomorph.addRight (pt 0 s)).measurableEmbedding φ _

private theorem translated_jet {n m : ℕ} {N s : ℝ} (hs : N ≤ s)
    {f f' : PlaneCoord → Fin n → ℝ} {G : Fin n → ℕ × ℕ → PlaneCoord → ℝ}
    (hG : FloerTailJet m N f G)
    (hf : ∀ i, (fun y => f y i) =ᵐ[volume.restrict (endStrip N)] fun y => f' y i)
    (hfin : ∀ i, ∀ ab ∈ chartMultiIndices m,
      ∫⁻ y in box (-1) 2 s (s + 3), ENNReal.ofReal ((G i ab y) ^ 2) < ⊤) (i : Fin n) :
    HasChartWeakJet U0 m 2 (fun y => f' (y + pt 0 s) i) (fun ab y => G i ab (y + pt 0 s)) := by
  intro ab hab
  have hN : IsOpen (endStrip N) := isOpen_lt continuous_const cont1
  have hsub : U0 ⊆ (fun y => y + pt 0 s) ⁻¹' endStrip N := fun y hy => by
    show N < (y + pt 0 s) 1
    rw [add_pt_one]
    linarith [hy.2.1]
  have hw := word_translate hN (pt 0 s) _ _ _ (word_congr_left (hf i) _ _ (hG i ab hab).1)
  refine ⟨word_restrict (isOpen_box _ _ _ _)
    (hN.preimage (continuous_id.add continuous_const)) hsub _ _ _ hw, ?_⟩
  refine memL2_of_sq ?_ ?_
  · exact ((hG i ab hab).2.2.comp_measurePreserving
      ((measurePreserving_add_right volume (pt 0 s)).restrict_preimage
        hN.measurableSet)).mono_measure (Measure.restrict_mono hsub le_rfl)
  · rw [lintegral_shift s (shift_U0 s) (fun y => ENNReal.ofReal ((G i ab y) ^ 2))]
    exact hfin i ab hab

private theorem box_bound {δ : ℝ} (hδ : 0 ≤ δ) {g : PlaneCoord → ℝ}
    (hg : Function.Periodic g (planeDir 0)) (s : ℝ) :
    ∫⁻ y in box (-1) 2 s (s + 3), ENNReal.ofReal ((g y) ^ 2) ≤
      ENNReal.ofReal (Real.exp (-(2 * δ * s))) * (3 * ∫⁻ y in band s (s + 3), wsq δ g y) :=
  (sq_le_wsq hδ (isOpen_box _ _ _ _).measurableSet (fun _ hy => hy.2.1.le) g).trans
    (mul_le_mul_left' (box_le_band hg _ _) _)

private theorem box_bound_total {δ N s : ℝ} (hδ : 0 ≤ δ) (hs : 0 ≤ s) (hNs : N ≤ s)
    {g : PlaneCoord → ℝ} (hg : Function.Periodic g (planeDir 0)) :
    ∫⁻ y in box (-1) 2 s (s + 3), ENNReal.ofReal ((g y) ^ 2) ≤
      3 * ∫⁻ y in endPeriod N, wsq δ g y := by
  refine (box_bound hδ hg s).trans ?_
  have h1 : ENNReal.ofReal (Real.exp (-(2 * δ * s))) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 (by nlinarith))
  refine (mul_le_mul_right' h1 _).trans ?_
  rw [one_mul]
  exact mul_le_mul_left'
    (lintegral_mono_set (show band s (s + 3) ⊆ endPeriod N from
      fun y hy => ⟨hy.1, hy.2.1, hNs.trans hy.2.2.1⟩)) _

/-- The sum of the box integrals of one component is controlled by the whole weighted jet. -/
private theorem box_sum_le {n m : ℕ} {δ N s : ℝ} (hδ : 0 ≤ δ) (hs : 0 ≤ s) (hNs : N ≤ s)
    {f : PlaneCoord → Fin n → ℝ} {G : Fin n → ℕ × ℕ → PlaneCoord → ℝ}
    (hG : FloerTailJet m N f G) (i : Fin n) :
    ∑ ab ∈ chartMultiIndices m,
        ∫⁻ y in box (-1) 2 s (s + 3), ENNReal.ofReal ((G i ab y) ^ 2) ≤
      3 * floerTailJetPow m δ N G := by
  refine (Finset.sum_le_sum fun ab hab => box_bound_total hδ hs hNs (hG i ab hab).2.1).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_left' ?_ _
  exact Finset.single_le_sum
    (f := fun i => ∑ ab ∈ chartMultiIndices m, ∫⁻ y in endPeriod N, wsq δ (G i ab) y)
    (fun _ _ => zero_le _) (Finset.mem_univ i)

/-- A coefficient depending on a weighted tail multiplies weighted tails boundedly. -/
theorem farWeightedMultiplier :
    ∀ (n a l m : ℕ), 4 ≤ m → ∀ (δ N R : ℝ), 0 ≤ δ → 0 ≤ N → N ≤ R →
    ∀ (h : PlaneCoord → Fin n → ℝ) (W K : Set (ℝ × (Fin n → ℝ))),
      IsOpen W → IsCompact K → K ⊆ W →
    ∀ (Φ : ℝ × (Fin n → ℝ) → (Fin a → ℝ) →L[ℝ] (Fin l → ℝ)),
      ContDiffOn ℝ ∞ Φ W → IsFloerTail m δ N h → ContinuousOn h (endStrip R) →
      (∀ y ∈ endStrip R, -1 ≤ y 0 → y 0 ≤ 2 → (y 0, h y) ∈ K) →
      Function.Periodic (fun y => Φ (y 0, h y)) (planeDir 0) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : PlaneCoord → Fin a → ℝ) (q : PlaneCoord → Fin l → ℝ),
        IsFloerTail m δ N g →
        (∀ y ∈ endStrip R, q y = Φ (y 0, h y) (g y)) →
        IsFloerTail m δ (R + 1) q ∧
        floerTailNorm m δ (R + 1) q ≤ C * floerTailNorm m δ N g := by
  intro n a l m hm δ N R hδ hN hNR h W K hW hK hKW Φ hΦ hh hhc hhK hper
  have hR : 0 ≤ R := hN.trans hNR
  have hRopen : IsOpen (endStrip R) := isOpen_lt continuous_const cont1
  obtain ⟨Gh, hGh, hGhfin⟩ := hh
  set Rb : ℝ≥0∞ := ∑ _i : Fin n, (3 * floerTailJetPow m δ N Gh) ^ (1 / 2 : ℝ) with hRb
  have hRbfin : Rb ≠ ⊤ :=
    (ENNReal.sum_lt_top.2 fun _ _ => ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (ENNReal.mul_ne_top (by norm_num) hGhfin.ne)).ne
  have hrel : IsChartRelCompact V0 U0 :=
    box_relCompact (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C₀, hC₀, hmul⟩ := Multiplier.linearMultiplier n a l m hm U0 V0 (isOpen_box _ _ _ _)
    (isOpen_box _ _ _ _) hrel W K hW hK hKW Φ hΦ Rb hRbfin
  have hcoef : ∀ j : ℕ, ContinuousOn (fun y => h (y + pt 0 (R + j))) U0 ∧
      (∀ y ∈ U0, (y 0, h (y + pt 0 (R + j))) ∈ K) ∧
      (∑ i, chartSobolevENorm U0 m 2 (fun y => h (y + pt 0 (R + j)) i)) ≤ Rb := by
    intro j
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hmap : ∀ y ∈ U0, y + pt 0 (R + j) ∈ endStrip R := fun y hy => by
      show R < (y + pt 0 (R + j)) 1
      rw [add_pt_one]
      linarith [hy.2.1]
    refine ⟨hhc.comp (continuous_id.add continuous_const).continuousOn hmap, fun y hy => ?_, ?_⟩
    · have h1 := hhK _ (hmap y hy) (by rw [shift_zero]; exact hy.1.1.le)
        (by rw [shift_zero]; exact hy.1.2.le)
      rwa [shift_zero] at h1
    · have hsum := fun i => box_sum_le (s := R + j) hδ (by linarith) (by linarith) hGh i
      have hfin : ∀ i, ∀ ab ∈ chartMultiIndices m,
          ∫⁻ y in box (-1) 2 (R + j) (R + j + 3), ENNReal.ofReal ((Gh i ab y) ^ 2) < ⊤ := by
        intro i ab hab
        refine lt_of_le_of_lt ((Finset.single_le_sum (f := fun ab =>
          ∫⁻ y in box (-1) 2 (R + j) (R + j + 3), ENNReal.ofReal ((Gh i ab y) ^ 2))
          (fun _ _ => zero_le _) hab).trans (hsum i)) ?_
        exact (ENNReal.mul_ne_top (by norm_num) hGhfin.ne).lt_top
      refine Finset.sum_le_sum fun i _ => ?_
      refine (enorm_le_jet (translated_jet (s := R + j) (by linarith) hGh
        (fun _ => EventuallyEq.rfl) hfin i)).trans (ENNReal.rpow_le_rpow ?_ (by norm_num))
      rw [jetPow_eq]
      exact le_trans (le_of_eq (Finset.sum_congr rfl fun ab _ =>
        lintegral_shift (R + j) (shift_U0 (R + j))
          (fun y => ENNReal.ofReal ((Gh i ab y) ^ 2)))) (hsum i)
  have hAc : ContinuousOn (fun y => Φ (y 0, h y)) (endStrip R) := by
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
  set E : ℝ≥0∞ := C₀ ^ 2 * (a : ℝ≥0∞) with hE
  have hEfin : E ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top hC₀) (ENNReal.natCast_ne_top _)
  set D : ℝ≥0∞ := ∑ _r : Fin l, ∑ _ab ∈ chartMultiIndices m,
    ENNReal.ofReal (Real.exp (4 * δ)) * (E * 3) * 3 with hD
  have hDtop : D ≠ ⊤ :=
    (ENNReal.sum_lt_top.2 fun _ _ => ENNReal.sum_lt_top.2 fun _ _ =>
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top hEfin (by norm_num))) (by norm_num)).lt_top).ne
  have key : ∀ (g : PlaneCoord → Fin a → ℝ) (q : PlaneCoord → Fin l → ℝ),
      (∀ y ∈ endStrip R, q y = Φ (y 0, h y) (g y)) →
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
    set qt : PlaneCoord → Fin l → ℝ := fun y => Φ (y 0, h y) (gt y) with hqt
    have hqtper : Function.Periodic qt (planeDir 0) := by
      intro y
      have h1 : Φ ((y + planeDir 0) 0, h (y + planeDir 0)) = Φ (y 0, h y) := hper y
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
      have hres := hmul (fun y => h (y + pt 0 (R + j))) (fun y => gt (y + pt 0 (R + j)))
        (hcoef j).1 (hcoef j).2.1 (hcoef j).2.2 (fun i => ⟨_, hjet i⟩)
      have e : ∀ r, (fun y => Φ (y 0, h (y + pt 0 (R + j))) (gt (y + pt 0 (R + j))) r) =
          fun y => qt (y + pt 0 (R + j)) r := by
        intro r
        funext y
        simp only [hqt, shift_zero]
      simp only [e] at hres
      refine ⟨hres.1, fun r => ?_⟩
      have h1 : chartSobolevENorm V0 m 2 (fun y => qt (y + pt 0 (R + j)) r) ≤
          C₀ * ∑ i, chartSobolevENorm U0 m 2 (fun y => gt (y + pt 0 (R + j)) i) :=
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
      have h1 : AEStronglyMeasurable (fun y => Φ (y 0, h y)) (volume.restrict (endStrip M)) :=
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
      simp only [hqt, h1]
    · exact (hHm r ab hab).mono_measure (Measure.restrict_mono hMR1 le_rfl)
    · have h1 : floerTailJetPow m δ (R + 1) H ≤
          ∑ _r : Fin l, ∑ _ab ∈ chartMultiIndices m,
            ENNReal.ofReal (Real.exp (4 * δ)) * (E * 3) * 3 * floerTailJetPow m δ N G :=
        Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun ab hab => htail r ab hab
      refine h1.trans_eq ?_
      rw [hD, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
  refine ⟨((D + 1) ^ (1 / 2 : ℝ)).toReal, ENNReal.toReal_nonneg, fun g q hg hq => ?_⟩
  obtain ⟨G, hG, hfin⟩ := hg
  obtain ⟨H, hH, hle⟩ := key g q hq G hG hfin
  have hD1top : D + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hDtop, ENNReal.one_ne_top⟩
  have hD10 : D + 1 ≠ 0 := by simp
  refine ⟨⟨H, hH, lt_of_le_of_lt hle (ENNReal.mul_ne_top hDtop hfin.ne).lt_top⟩, ?_⟩
  have hmin : (⨅ (G' : Fin l → ℕ × ℕ → PlaneCoord → ℝ) (_ : FloerTailJet m (R + 1) q G'),
        floerTailJetPow m δ (R + 1) G') ≤
      (D + 1) * ⨅ (G : Fin a → ℕ × ℕ → PlaneCoord → ℝ) (_ : FloerTailJet m N g G),
        floerTailJetPow m δ N G := by
    rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hD10) (Or.inl hD1top)]
    refine le_iInf₂ fun G2 hG2 => ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl hD10) (Or.inl hD1top), mul_comm]
    by_cases h2 : floerTailJetPow m δ N G2 = ⊤
    · rw [h2, ENNReal.mul_top hD10]
      exact le_top
    · obtain ⟨H2, hH2, hle2⟩ := key g q hq G2 hG2 (lt_top_iff_ne_top.2 h2)
      exact (iInf₂_le H2 hH2).trans (hle2.trans (mul_le_mul_right' le_self_add _))
  have hfin' : (⨅ (G : Fin a → ℕ × ℕ → PlaneCoord → ℝ) (_ : FloerTailJet m N g G),
      floerTailJetPow m δ N G) ≠ ⊤ := ne_top_of_le_ne_top hfin.ne (iInf₂_le G hG)
  unfold floerTailNorm
  rw [← ENNReal.toReal_mul, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.mul_ne_top hD1top hfin')) (ENNReal.rpow_le_rpow hmin (by norm_num))

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound
