import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerSectionModels
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Seminorm.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Multiplier.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.FarGeometry

/-!
# The local weighted norm on a compact patch at the ends

Pardon, arXiv:1309.2370v6, C.4.1–C.4.2 and C.1.6: a periodic section of `u^*TM` whose two
weighted tails are finite has a local `W^{m,2}` bound on any compactly contained piece of a patch
lying strictly beyond the cut in the outward variable.  The bound only involves the chosen tail
norm (hence `alongNorm`).

The proof is in three steps:

1. the tail coordinates of a patch expression are related to the tube coordinates by the smooth
   coefficient given by the derivative of `log` composed with the chart and the frame of the
   patch, evaluated on the tube coordinates of the reference map `x.raw.map`;
2. `Model.Multiplier.linearMultiplier` bounds the local Sobolev norm of this product on a smaller
   ball by the local norm of the tube expression on a larger ball, uniformly in the section;
3. `tail_local_bound_const` (periodicity of the weighted jet and positivity of the weight on the
   end strip) bounds that local norm by a constant times the weighted tail norm over one period.
   The negative end is reduced to the positive one by the reflection `s ↦ -s`, which preserves the
   Lebesgue measure and transforms chart derivatives with sign factors of square `1`.
-/

noncomputable section
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL MeasureTheory Filter Set
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Seminorm
open scoped Manifold ContDiff ENNReal Topology

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact.Tail

private theorem periodic_box_le_band {δ : ℝ} {g : PlaneCoord → ℝ}
    (hg : Function.Periodic g (planeDir 0)) (M : ℕ) (s t : ℝ) :
    ∫⁻ y in box (-(M : ℝ)) (M : ℝ) s t, wsq δ g y ≤
      ENNReal.ofReal (2 * (M : ℝ) + 1) * ∫⁻ y in band s t, wsq δ g y := by
  classical
  let n : ℕ := 2 * M + 1
  let c : Fin n → ℤ := fun i => (i : ℤ) - (M : ℤ)
  let B : Fin n → Set PlaneCoord := fun i =>
    (fun y : PlaneCoord => y + ((c i : ℝ) • planeDir 0)) ⁻¹' band s t
  have hsub : box (-(M : ℝ)) (M : ℝ) s t ⊆ ⋃ i, B i := by
    rintro y ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    have hf1 : (-(M : ℤ) : ℤ) ≤ ⌊y 0⌋ := by
      exact Int.le_floor.mpr (by exact_mod_cast h1.le)
    have hf2 : ⌊y 0⌋ ≤ (M : ℤ) := by
      have h0 : (⌊y 0⌋ : ℝ) ≤ y 0 := Int.floor_le (y 0)
      have h0' : (⌊y 0⌋ : ℝ) ≤ (M : ℝ) := h0.trans h2.le
      exact_mod_cast h0'
    have hlow : 0 ≤ (-(⌊y 0⌋) : ℤ) + M := by omega
    let j : ℕ := ((-(⌊y 0⌋) : ℤ) + M).toNat
    have hjcast : (j : ℤ) = (-(⌊y 0⌋) : ℤ) + M := by
      rw [Int.toNat_of_nonneg hlow]
    have hjlt : j < n := by
      have h1' : (-(⌊y 0⌋) : ℤ) + M < (n : ℤ) := by
        simp only [n]
        push_cast
        omega
      have h1'' : (j : ℤ) < (n : ℤ) := by rw [hjcast]; exact h1'
      exact_mod_cast h1''
    refine mem_iUnion.2 ⟨⟨j, hjlt⟩, ?_⟩
    show y + (((c ⟨j, hjlt⟩ : ℤ) : ℝ) • planeDir 0) ∈ band s t
    have hcval : c ⟨j, hjlt⟩ = -(⌊y 0⌋) := by
      show (j : ℤ) - (M : ℤ) = -(⌊y 0⌋)
      rw [hjcast]
      ring
    have h0 : (y + (((c ⟨j, hjlt⟩ : ℤ) : ℝ) • planeDir 0)) 0 = Int.fract (y 0) := by
      rw [hcval]
      show y 0 + ((-(⌊y 0⌋) : ℤ) : ℝ) * (planeDir 0 : PlaneCoord) 0 = Int.fract (y 0)
      rw [show (planeDir 0 : PlaneCoord) 0 = 1 by simp [planeDir]]
      simp [Int.fract, sub_eq_add_neg]
    have h1' : (y + (((c ⟨j, hjlt⟩ : ℤ) : ℝ) • planeDir 0)) 1 = y 1 := by
      rw [hcval]
      show y 1 + ((-(⌊y 0⌋) : ℤ) : ℝ) * (planeDir 0 : PlaneCoord) 1 = y 1
      simp [planeDir]
    exact ⟨h0 ▸ Int.fract_nonneg _, h0 ▸ Int.fract_lt_one _, h1' ▸ le_of_lt h3, h1' ▸ h4⟩
  calc ∫⁻ y in box (-(M : ℝ)) (M : ℝ) s t, wsq δ g y
      ≤ ∫⁻ y in ⋃ i, B i, wsq δ g y := lintegral_mono_set hsub
    _ ≤ ∑' i : Fin n, ∫⁻ y in B i, wsq δ g y := lintegral_iUnion_le _ _
    _ = ∑' _i : Fin n, ∫⁻ y in band s t, wsq δ g y := by
        refine tsum_congr fun i => ?_
        have hset : B i = {y : PlaneCoord | ((-(c i) : ℤ) : ℝ) ≤ y 0 ∧
            y 0 < ((-(c i) : ℤ) : ℝ) + 1 ∧ s ≤ y 1 ∧ y 1 < t} := by
          ext y
          simp only [B, Set.mem_preimage, band, Set.mem_setOf_eq]
          have h0 : (y + ((c i : ℝ) • planeDir 0)) 0 = y 0 + (c i : ℝ) := by
            show y 0 + (c i : ℝ) * (planeDir 0 : PlaneCoord) 0 = y 0 + (c i : ℝ)
            simp [planeDir]
          have h1 : (y + ((c i : ℝ) • planeDir 0)) 1 = y 1 := by
            show y 1 + (c i : ℝ) * (planeDir 0 : PlaneCoord) 1 = y 1
            simp [planeDir]
          have hneg : ((-(c i) : ℤ) : ℝ) = -(c i : ℝ) := by norm_num
          rw [h0, h1, hneg]
          constructor <;> rintro ⟨ha, hb, hc, hd⟩
          · exact ⟨by linarith, by linarith, hc, hd⟩
          · exact ⟨by linarith, by linarith, hc, hd⟩
        rw [hset]
        exact band_shift (δ := δ) hg (-(c i)) s t
    _ = ENNReal.ofReal (2 * (M : ℝ) + 1) * ∫⁻ y in band s t, wsq δ g y := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        congr 1
        simp only [n]
        rw [← ENNReal.ofReal_natCast]
        congr 1
        push_cast
        ring

private theorem local_sq_le_period {δ : ℝ} (hδ : 0 ≤ δ) {g : PlaneCoord → ℝ}
    (hg : Function.Periodic g (planeDir 0)) (M : ℕ) (N S : ℝ) :
    ∫⁻ y in box (-(M : ℝ)) (M : ℝ) N (S + 1), ENNReal.ofReal ((g y) ^ 2) ≤
      ENNReal.ofReal (Real.exp (-(2 * δ * N)) * (2 * (M : ℝ) + 1)) *
        ∫⁻ y in endPeriod N, wsq δ g y := by
  have h1 := sq_le_wsq (δ := δ) hδ (isOpen_box (-(M : ℝ)) (M : ℝ) N (S + 1)).measurableSet
    (s := N) (fun y hy => hy.2.1.le) g
  have h2 := periodic_box_le_band (δ := δ) hg M N (S + 1)
  have h3 : ∫⁻ y in band N (S + 1), wsq δ g y ≤
      ∫⁻ y in endPeriod N, wsq δ g y := by
    refine lintegral_mono_set ?_
    intro y hy
    exact ⟨hy.1, hy.2.1, hy.2.2.1⟩
  calc ∫⁻ y in box (-(M : ℝ)) (M : ℝ) N (S + 1), ENNReal.ofReal ((g y) ^ 2)
      ≤ ENNReal.ofReal (Real.exp (-(2 * δ * N))) *
          ∫⁻ y in box (-(M : ℝ)) (M : ℝ) N (S + 1), wsq δ g y := h1
    _ ≤ ENNReal.ofReal (Real.exp (-(2 * δ * N))) *
          (ENNReal.ofReal (2 * (M : ℝ) + 1) * ∫⁻ y in band N (S + 1), wsq δ g y) := by
        exact mul_le_mul_left' h2 _
    _ = ENNReal.ofReal (Real.exp (-(2 * δ * N)) * (2 * (M : ℝ) + 1)) *
          ∫⁻ y in band N (S + 1), wsq δ g y := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    _ ≤ ENNReal.ofReal (Real.exp (-(2 * δ * N)) * (2 * (M : ℝ) + 1)) *
          ∫⁻ y in endPeriod N, wsq δ g y := by
        exact mul_le_mul_left' h3 _

private theorem tail_local_bound_const {n k : ℕ} {δ N T S : ℝ} (hδ : 0 ≤ δ)
    {U : Set PlaneCoord} (hU : IsOpen U) (hUsub : U ⊆ endStrip N)
    (hT : ∀ y ∈ U, |y 0| ≤ T) (hS : ∀ y ∈ U, y 1 ≤ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : PlaneCoord → Fin n → ℝ), IsFloerTail k δ N f →
      (∀ i, IsChartSobolev U k 2 (fun y => f y i)) ∧
      ∀ i, chartSobolevNorm U k 2 (fun y => f y i) ≤ C * floerTailNorm k δ N f := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : ℕ, T < (M : ℝ) := exists_nat_gt T
  have hUbox : U ⊆ box (-(M : ℝ)) (M : ℝ) N (S + 1) := by
    intro y hy
    refine ⟨⟨?_, ?_⟩, hUsub hy, ?_⟩
    · have h1 : -T ≤ y 0 := (abs_le.mp (hT y hy)).1
      linarith [h1, hM]
    · have h1 : y 0 ≤ T := (abs_le.mp (hT y hy)).2
      linarith [h1, hM]
    · have h1 : y 1 ≤ S := hS y hy
      linarith
  set Cbox : ℝ := Real.exp (-(2 * δ * N)) * (2 * (M : ℝ) + 1) with hCboxdef
  have hCbox0 : 0 ≤ Cbox := by
    rw [hCboxdef]
    have h := (Real.exp_pos (-(2 * δ * N))).le
    positivity
  refine ⟨Real.sqrt Cbox, Real.sqrt_nonneg _, fun f hf => ?_⟩
  obtain ⟨G, hG, hGfin⟩ := isFloerTail_iff_jetQ.1 hf
  set Q : ℝ≥0∞ := ∑ i : Fin n, ∑ ab ∈ chartMultiIndices k,
    ∫⁻ y in endPeriod N, wsq δ (G i ab) y with hQdef
  have hQeq : Q = floerTailJetPow k δ N G := by
    simp only [Q, floerTailJetPow, wsq]
  have hQjet : Q = jetQ k δ N G ^ 2 := by
    rw [hQeq, floerTailJetPow_eq hG]
  have hQfin : Q < ⊤ := by
    rw [hQjet]
    exact ENNReal.pow_lt_top hGfin 2
  have hQreal : Q.toReal = (floerTailNorm k δ N f) ^ 2 := by
    rw [hQjet, pow_two, ENNReal.toReal_mul, pow_two, floerTailNorm_eq hG]
  have hkey : ∀ i : Fin n,
      IsChartSobolev U k 2 (fun y => f y i) ∧
      chartSobolevNorm U k 2 (fun y => f y i) ≤
        Real.sqrt Cbox * floerTailNorm k δ N f := by
    intro i
    set Qi : ℝ≥0∞ := ∑ ab ∈ chartMultiIndices k,
      ∫⁻ y in endPeriod N, wsq δ (G i ab) y with hQidef
    have hQi_le : Qi ≤ Q := by
      rw [hQidef, hQdef]
      exact Finset.single_le_sum
        (f := fun i : Fin n => ∑ ab ∈ chartMultiIndices k,
          ∫⁻ y in endPeriod N, wsq δ (G i ab) y)
        (fun _ _ => zero_le _) (Finset.mem_univ i)
    have hQi_fin : Qi < ⊤ := lt_of_le_of_lt hQi_le hQfin
    have hterm : ∀ ab ∈ chartMultiIndices k,
        ∫⁻ y in endPeriod N, wsq δ (G i ab) y < ⊤ := by
      intro ab hab
      exact lt_of_le_of_lt
        (Finset.single_le_sum (f := fun ab => ∫⁻ y in endPeriod N, wsq δ (G i ab) y)
          (fun _ _ => zero_le _) hab) hQi_fin
    have hInt_le : ∀ ab ∈ chartMultiIndices k,
        ∫⁻ y in U, ENNReal.ofReal ((G i ab y) ^ 2) ≤
          ENNReal.ofReal Cbox * ∫⁻ y in endPeriod N, wsq δ (G i ab) y := by
      intro ab hab
      refine (lintegral_mono_set hUbox).trans ?_
      simpa [Cbox, hCboxdef] using local_sq_le_period (δ := δ) hδ (hG i ab hab).2.1 M N S
    have hInt_fin : ∀ ab ∈ chartMultiIndices k,
        ∫⁻ y in U, ENNReal.ofReal ((G i ab y) ^ 2) < ⊤ := by
      intro ab hab
      have h1 := hInt_le ab hab
      have hmul_ne : ENNReal.ofReal Cbox *
          (∫⁻ y in endPeriod N, wsq δ (G i ab) y) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hterm ab hab).ne
      exact lt_of_le_of_lt h1 (lt_top_iff_ne_top.2 hmul_ne)
    have hjet_i : HasChartWeakJet U k 2 (fun y => f y i) (fun ab y => G i ab y) := by
      intro ab hab
      refine ⟨word_restrict hU (isOpen_endStrip' N) hUsub _ _ _ (hG i ab hab).1, ?_⟩
      exact memL2_of_sq
        ((hG i ab hab).2.2.mono_measure (Measure.restrict_mono hUsub le_rfl))
        (hInt_fin ab hab)
    have hmem_i : IsChartSobolev U k 2 (fun y => f y i) := ⟨_, hjet_i⟩
    have hJetPow_le : chartJetNormPow U k 2 (fun ab y => G i ab y) ≤
        ENNReal.ofReal Cbox * Qi := by
      rw [jetPow_eq]
      rw [hQidef, Finset.mul_sum]
      exact Finset.sum_le_sum fun ab hab => hInt_le ab hab
    have hsq_le : chartSobolevENorm U k 2 (fun y => f y i) ^ 2 ≤
        ENNReal.ofReal Cbox * Qi := by
      rw [enorm_sq]
      exact (iInf₂_le _ hjet_i).trans hJetPow_le
    have hCQi_ne : ENNReal.ofReal Cbox * Qi ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQi_fin.ne
    have hsq_lt : chartSobolevENorm U k 2 (fun y => f y i) ^ 2 < ⊤ :=
      lt_of_le_of_lt hsq_le (lt_top_iff_ne_top.2 hCQi_ne)
    have hEnorm_fin : chartSobolevENorm U k 2 (fun y => f y i) < ⊤ := by
      by_contra h
      rw [not_lt, top_le_iff] at h
      have htop : chartSobolevENorm U k 2 (fun y => f y i) ^ 2 = ⊤ := by
        rw [h]
        norm_num
      rw [htop] at hsq_lt
      exact lt_irrefl _ hsq_lt
    have hreal_le : chartSobolevNorm U k 2 (fun y => f y i) ^ 2 ≤
        Cbox * Qi.toReal := by
      have h1 := ENNReal.toReal_mono hCQi_ne hsq_le
      have hL : (chartSobolevENorm U k 2 (fun y => f y i) ^ 2).toReal =
          chartSobolevNorm U k 2 (fun y => f y i) ^ 2 := by
        rw [pow_two, ENNReal.toReal_mul, pow_two]
        rfl
      have hR : (ENNReal.ofReal Cbox * Qi).toReal = Cbox * Qi.toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCbox0]
      rwa [hL, hR] at h1
    have hQi_real_le : Qi.toReal ≤ (floerTailNorm k δ N f) ^ 2 := by
      rw [← hQreal]
      exact ENNReal.toReal_mono hQfin.ne hQi_le
    have hnorm_sq : chartSobolevNorm U k 2 (fun y => f y i) ^ 2 ≤
        Cbox * (floerTailNorm k δ N f) ^ 2 :=
      hreal_le.trans (mul_le_mul_of_nonneg_left hQi_real_le hCbox0)
    have htail_nonneg : 0 ≤ floerTailNorm k δ N f := ENNReal.toReal_nonneg
    have hnorm_nonneg : 0 ≤ chartSobolevNorm U k 2 (fun y => f y i) := ENNReal.toReal_nonneg
    have hsq2 : chartSobolevNorm U k 2 (fun y => f y i) ^ 2 ≤
        (Real.sqrt Cbox * floerTailNorm k δ N f) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hCbox0]
      exact hnorm_sq
    have habs := (sq_le_sq).1 hsq2
    rw [abs_of_nonneg hnorm_nonneg,
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) htail_nonneg)] at habs
    exact ⟨hmem_i, habs⟩
  exact ⟨fun i => (hkey i).1, fun i => (hkey i).2⟩



-- Reflection lemmas

private theorem reflectAt_false_apply_zero (z : PlaneCoord) : (reflectAt false z) 0 = z 0 := by
  simp [reflectAt, planeDir]

private theorem reflectAt_false_apply_one (z : PlaneCoord) : (reflectAt false z) 1 = -(z 1) := by
  simp [reflectAt, planeDir]
  ring

private theorem reflectAt_false_eq_refl1 (z : PlaneCoord) : reflectAt false z = refl1 z := by
  ext i
  fin_cases i
  · exact reflectAt_false_apply_zero z
  · exact reflectAt_false_apply_one z

private theorem liftMap_reflectAt (X : FloerCylinderInput) (b : Bool) (z : PlaneCoord) :
    X.liftMap (reflectAt b z) = X.map.outward b z := by
  cases b with
  | true => rfl
  | false =>
    have h0 : (reflectAt false z) 0 = z 0 := reflectAt_false_apply_zero z
    have h1 : (reflectAt false z) 1 = -(z 1) := reflectAt_false_apply_one z
    show X.map.u (((reflectAt false z) 0 : FloerTime), (reflectAt false z) 1) =
      X.map.u ((z 0 : FloerTime), -(z 1))
    rw [h0, h1]

-- Explicit form of tube_recover with the derivative of the exponential

private theorem tube_recover_explicit {X : FloerCylinderInput}
    (b : Bool) (A : FloerTube (floerOrbitAt X.p X.q b)) {z : PlaneCoord}
    (hz : X.map.outward b z ∈ A.image (z 0 : FloerTime)) (f : FloerAlong X) :
    f (reflectAt b z) =
      mfderiv 𝓘(ℝ, Fin A.n → ℝ) X.target.I (A.exp (z 0 : FloerTime))
        (A.log (z 0 : FloerTime) (X.map.outward b z)) (X.tubeExpr b A f z) := by
  letI := X.target.σ.manifold
  set s : ℝ := z 0 with hs
  set t : FloerTime := (s : FloerTime) with ht
  set u := X.map.outward b z with hu
  have hIo : IsOpen (A.image t) := by
    have h : Continuous fun w : X.target.M => ((s, w) : ℝ × X.target.M) :=
      continuous_const.prod_mk continuous_id
    exact A.openImage.preimage h
  have hDo : IsOpen (A.dom t) := by
    have h : Continuous fun w : Fin A.n → ℝ => ((s, w) : ℝ × (Fin A.n → ℝ)) :=
      continuous_const.prod_mk continuous_id
    exact A.openDom.preimage h
  have hlog := (A.exp_log t u hz).1
  have d1 : MDifferentiableAt X.target.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t) u := by
    have h1 : ContMDiffOn X.target.I (𝓘(ℝ, ℝ).prod X.target.I) ∞
        (fun w : X.target.M => (s, w)) (A.image t) :=
      (contMDiff_const.prod_mk contMDiff_id).contMDiffOn
    have h2 := A.smoothLog.comp h1 (fun w hw => hw)
    exact (h2.contMDiffAt (hIo.mem_nhds hz)).mdifferentiableAt (by simp)
  have d2 : MDifferentiableAt 𝓘(ℝ, Fin A.n → ℝ) X.target.I (A.exp t) (A.log t u) := by
    have h1 : ContMDiffOn 𝓘(ℝ, Fin A.n → ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) ∞
        (fun w : Fin A.n → ℝ => (s, w)) (A.dom t) :=
      (contMDiff_const.prod_mk contMDiff_id).contMDiffOn
    have h2 := A.smoothExp.comp h1 (fun w hw => hw)
    exact (h2.contMDiffAt (hDo.mem_nhds hlog)).mdifferentiableAt (by simp)
  have hc := d2.hasMFDerivAt.comp u d1.hasMFDerivAt
  have hid := hc.congr_of_eventuallyEq (f₁ := (id : X.target.M → X.target.M)) (by
    filter_upwards [hIo.mem_nhds hz] with w hw
    exact ((A.exp_log t w hw).2).symm)
  have huniq := hid.mfderiv.symm.trans (mfderiv_id (I := X.target.I) (x := u))
  unfold FloerCylinderInput.tubeExpr
  exact (DFunLike.congr_fun huniq (f (reflectAt b z))).symm

private theorem expr_reflectAt_eq_coeff {X : FloerCylinderInput}
    (b : Bool) (A : FloerTube (floerOrbitAt X.p X.q b)) (P : FloerPatch X)
    (f : FloerAlong X) {z : PlaneCoord}
    (hin : X.map.outward b z ∈ A.image (z 0 : FloerTime))
    (hsrc : X.map.outward b z ∈ (extChartAt X.target.I P.base).source) :
    P.expr f (reflectAt b z) =
      (fderiv ℝ (fun v : Fin A.n → ℝ =>
          P.frame (extChartAt X.target.I P.base
            (A.exp (z 0 : FloerTime) v)))
        (A.log (z 0 : FloerTime) (X.map.outward b z)))
        (X.tubeExpr b A f z) := by
  letI := X.target.σ.manifold
  haveI : X.target.I.Boundaryless := ⟨X.target.boundaryless⟩
  set t : ℝ := z 0 with ht
  set u : X.target.M := X.map.outward b z with hu
  set v₀ : Fin A.n → ℝ := A.log (t : FloerTime) u with hv
  have hexp : A.exp (t : FloerTime) v₀ = u := (A.exp_log (t : FloerTime) u hin).2
  have hdom : v₀ ∈ A.dom (t : FloerTime) := (A.exp_log (t : FloerTime) u hin).1
  have hrec : f (reflectAt b z) =
      mfderiv 𝓘(ℝ, Fin A.n → ℝ) X.target.I (A.exp (t : FloerTime)) v₀
        (X.tubeExpr b A f z) := tube_recover_explicit b A hin f
  have hchartD : MDifferentiableAt X.target.I 𝓘(ℝ, X.target.E)
      (extChartAt X.target.I P.base) u :=
    (contMDiffAt_extChartAt' (I := X.target.I) (n := ∞)
      (by rwa [extChartAt_source] at hsrc)).mdifferentiableAt (by simp)
  have hExpD : MDifferentiableAt 𝓘(ℝ, Fin A.n → ℝ) X.target.I
      (A.exp (t : FloerTime)) v₀ := by
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) X.target.I ∞
        (fun p : ℝ × (Fin A.n → ℝ) => A.exp (p.1 : FloerTime) p.2) (t, v₀) :=
      A.smoothExp.contMDiffAt (A.openDom.mem_nhds (by simpa using hdom))
    have h2 : ContMDiffAt 𝓘(ℝ, Fin A.n → ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) ∞
        (fun v : Fin A.n → ℝ => (t, v)) v₀ :=
      contMDiffAt_const.prod_mk contMDiffAt_id
    exact (h1.comp v₀ h2).mdifferentiableAt (by simp)
  have hchartD' : MDifferentiableAt X.target.I 𝓘(ℝ, X.target.E)
      (extChartAt X.target.I P.base) (A.exp (t : FloerTime) v₀) := by
    rw [hexp]; exact hchartD
  have hchain := mfderiv_comp (I := 𝓘(ℝ, Fin A.n → ℝ)) (I' := X.target.I)
    (I'' := 𝓘(ℝ, X.target.E)) (f := A.exp (t : FloerTime)) v₀ hchartD' hExpD
  have hfderiv : mfderiv 𝓘(ℝ, Fin A.n → ℝ) 𝓘(ℝ, X.target.E)
      (extChartAt X.target.I P.base ∘ A.exp (t : FloerTime)) v₀ =
      fderiv ℝ (extChartAt X.target.I P.base ∘ A.exp (t : FloerTime)) v₀ :=
    mfderiv_eq_fderiv
  rw [hfderiv] at hchain
  rw [hexp] at hchain
  have hcomp : MDifferentiableAt 𝓘(ℝ, Fin A.n → ℝ) 𝓘(ℝ, X.target.E)
      (extChartAt X.target.I P.base ∘ A.exp (t : FloerTime)) v₀ :=
    hchartD'.comp v₀ hExpD
  have hgdiff : DifferentiableAt ℝ
      (extChartAt X.target.I P.base ∘ A.exp (t : FloerTime)) v₀ :=
    mdifferentiableAt_iff_differentiableAt.1 hcomp
  let Pf : X.target.E →L[ℝ] (Fin P.dim → ℝ) := P.frame
  have hL : DifferentiableAt ℝ (⇑Pf)
      ((extChartAt X.target.I P.base ∘ A.exp (t : FloerTime)) v₀) :=
    Pf.hasFDerivAt.differentiableAt
  have hF : fderiv ℝ (⇑Pf ∘
      (extChartAt X.target.I P.base ∘ A.exp (t : FloerTime))) v₀ =
      Pf.comp (fderiv ℝ (extChartAt X.target.I P.base ∘ A.exp (t : FloerTime)) v₀) := by
    have h0 := fderiv_comp v₀ hL hgdiff
    simpa [ContinuousLinearMap.fderiv] using h0
  rw [hchain] at hF
  unfold FloerPatch.expr
  rw [liftMap_reflectAt, hrec]
  have h := DFunLike.congr_fun hF (X.tubeExpr b A f z)
  simpa [ContinuousLinearMap.comp_apply] using h.symm

-- Elementary helpers for the local bound

private theorem enorm_eq_of_real {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f) :
    chartSobolevENorm U k 2 f = ENNReal.ofReal (chartSobolevNorm U k 2 f) := by
  have hp : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩
  have hfin : chartSobolevENorm U k 2 f ≠ ⊤ :=
    (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant U hU k 2 hp f f
      (Filter.EventuallyEq.refl _ _) hf).2.1
  unfold chartSobolevNorm
  rw [ENNReal.ofReal_toReal hfin]

private theorem continuousOn_logAt (X : FloerCylinderInput) (b : Bool)
    (A : FloerTube (floerOrbitAt X.p X.q b)) (N : ℝ)
    (hin : ∀ z : PlaneCoord, N ≤ z 1 → X.map.outward b z ∈ A.image (z 0 : FloerTime)) :
    ContinuousOn (X.map.logAt b A) (endStrip N) := by
  have h0 : Continuous fun z : PlaneCoord => z 0 := cont0
  have h1 : Continuous fun z : PlaneCoord => X.map.outward b z := outward_cont X.map b
  have hmap : ContinuousOn (fun z : PlaneCoord => ((z 0 : ℝ), X.map.outward b z)) (endStrip N) :=
    h0.continuousOn.prod h1.continuousOn
  have hcomp := A.smoothLog.continuousOn.comp hmap (fun z hz => ?_)
  · simpa [FloerCylinderMap.logAt] using hcomp
  · exact hin z (le_of_lt hz)

private theorem reflectAt_dist (b : Bool) (z w : PlaneCoord) :
    dist (reflectAt b z) (reflectAt b w) = dist z w := by
  cases b with
  | true => rfl
  | false =>
    rw [reflectAt_false_eq_refl1, reflectAt_false_eq_refl1]
    exact refl1.dist_map z w

private theorem reflectAt_image_ball (b : Bool) {yb y : PlaneCoord}
    (hyb : reflectAt b yb = y) (r : ℝ) :
    reflectAt b '' Metric.ball y r = Metric.ball yb r := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [Metric.mem_ball] at hw ⊢
    have h : dist (reflectAt b w) yb = dist w y := by
      rw [← hyb, ← reflectAt_dist b (reflectAt b w) yb, reflectAt_reflectAt]
    rw [h]
    exact hw
  · intro hz
    refine ⟨reflectAt b z, ?_, reflectAt_reflectAt b z⟩
    rw [Metric.mem_ball] at hz ⊢
    have h : dist (reflectAt b z) y = dist z yb := by
      rw [← hyb, reflectAt_dist b z yb]
    rw [h]
    exact hz

private theorem reflectAt_injective (b : Bool) : Function.Injective (reflectAt b) := by
  intro z w h
  have := congrArg (reflectAt b) h
  simpa [reflectAt_reflectAt] using this

private theorem reflectAt_image_inter_ball (b : Bool) {yb y : PlaneCoord}
    (hyb : reflectAt b yb = y) (r : ℝ) (S : Set PlaneCoord) :
    reflectAt b '' (S ∩ Metric.ball y r) =
      (reflectAt b '' S) ∩ Metric.ball yb r := by
  rw [Set.image_inter (reflectAt_injective b), reflectAt_image_ball b hyb r]

private theorem coefficient_smooth {X : FloerCylinderInput}
    (b : Bool) (A : FloerTube (floerOrbitAt X.p X.q b)) (P : FloerPatch X) :
    let D : Set (ℝ × (Fin A.n → ℝ)) :=
      {p | p.2 ∈ A.dom (p.1 : FloerTime) ∧
        A.exp (p.1 : FloerTime) p.2 ∈ (extChartAt X.target.I P.base).source}
    IsOpen D ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × (Fin A.n → ℝ) =>
      P.frame (extChartAt X.target.I P.base (A.exp (p.1 : FloerTime) p.2))) D ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × (Fin A.n → ℝ) =>
      fderiv ℝ (fun v : Fin A.n → ℝ =>
        P.frame (extChartAt X.target.I P.base (A.exp (p.1 : FloerTime) v))) p.2) D := by
  letI := X.target.σ.manifold
  haveI : X.target.I.Boundaryless := ⟨X.target.boundaryless⟩
  set D0 : Set (ℝ × (Fin A.n → ℝ)) := {z | z.2 ∈ A.dom (z.1 : FloerTime)} with hD0
  set D : Set (ℝ × (Fin A.n → ℝ)) :=
    {p | p.2 ∈ A.dom (p.1 : FloerTime) ∧
      A.exp (p.1 : FloerTime) p.2 ∈ (extChartAt X.target.I P.base).source} with hD
  let E : ℝ × (Fin A.n → ℝ) → X.target.M :=
    fun p => A.exp (p.1 : FloerTime) p.2
  have hDopen : IsOpen D := by
    have hcont : ContinuousOn E D0 := A.smoothExp.continuousOn
    have h := hcont.isOpen_inter_preimage A.openDom
      (isOpen_extChartAt_source (I := X.target.I) P.base)
    simpa [hD, hD0, E] using h
  have hchart : ContMDiffOn X.target.I (𝓘(ℝ, X.target.E)) ∞
      (extChartAt X.target.I P.base) (extChartAt X.target.I P.base).source := by
    have h := contMDiffOn_extChartAt (I := X.target.I) (x := P.base) (n := ∞)
    have heq : (extChartAt X.target.I P.base).source = (chartAt X.target.B P.base).source :=
      extChartAt_source (I := X.target.I) (x := P.base)
    rw [heq]
    exact h
  have hE : ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, Fin A.n → ℝ))) X.target.I ∞ E D0 :=
    A.smoothExp
  have hcomp : ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, Fin A.n → ℝ))) (𝓘(ℝ, X.target.E)) ∞
      (extChartAt X.target.I P.base ∘ E) D :=
    hchart.comp (hE.mono fun p hp => hp.1) (fun p hp => hp.2)
  let ψ : ℝ × (Fin A.n → ℝ) → (Fin P.dim → ℝ) :=
    fun p => P.frame (extChartAt X.target.I P.base (A.exp (p.1 : FloerTime) p.2))
  have hPf : ContMDiff (𝓘(ℝ, X.target.E)) (𝓘(ℝ, Fin P.dim → ℝ)) ∞
      (P.frame : X.target.E →L[ℝ] (Fin P.dim → ℝ)) :=
    ContinuousLinearMap.contMDiff _
  have hψ_mdiff : ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, Fin A.n → ℝ)))
      (𝓘(ℝ, Fin P.dim → ℝ)) ∞ ψ D := by
    have h := hPf.comp_contMDiffOn hcomp
    simpa [ψ, Function.comp_def] using h
  have hψ : ContDiffOn ℝ ∞ ψ D := by
    have h := hψ_mdiff
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiffOn
  refine ⟨hDopen, hψ, ?_⟩
  have hone : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ ⊤)
  have hpd : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin A.n → ℝ) => fderiv ℝ ψ p) D :=
    hψ.fderiv_of_isOpen hDopen (le_of_eq rfl)
  have hclm := hpd.clm_comp
    (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ (Fin A.n → ℝ)) :
      ContDiffOn ℝ ∞ (fun _ : ℝ × (Fin A.n → ℝ) =>
        ContinuousLinearMap.inr ℝ ℝ (Fin A.n → ℝ)) D)
  refine hclm.congr ?_
  intro z hz
  have hzAt : ContDiffAt ℝ ∞ ψ z := hψ.contDiffAt (hDopen.mem_nhds hz)
  exact ((((hzAt.differentiableAt hone).hasFDerivAt).comp z.2
    (hasFDerivAt_prod_mk_right (𝕜 := ℝ) z.1 z.2)).fderiv)



private theorem coord_abs_le_norm (z : PlaneCoord) (i : Fin 2) : |z i| ≤ ‖z‖ := by
  have hsum : ‖z i‖ ^ 2 ≤ ∑ j : Fin 2, ‖z j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖z j‖) (Finset.mem_univ i)
  have h2 : ‖z i‖ ≤ Real.sqrt (∑ j : Fin 2, ‖z j‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (z i))]
    exact Real.sqrt_le_sqrt hsum
  rw [EuclideanSpace.norm_eq]
  simpa [Real.norm_eq_abs] using h2

private theorem norm_le_norm_add_of_dist {z yb : PlaneCoord} {R : ℝ} (hz : dist z yb < R) :
    ‖z‖ ≤ ‖yb‖ + R := by
  have h3 : ‖z - yb‖ < R := by simpa [dist_eq_norm] using hz
  calc ‖z‖ = ‖(z - yb) + yb‖ := by rw [sub_add_cancel]
    _ ≤ ‖z - yb‖ + ‖yb‖ := norm_add_le _ _
    _ ≤ R + ‖yb‖ := by linarith
    _ = ‖yb‖ + R := by ring

private theorem enorm_ne_top {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f) :
    chartSobolevENorm U k 2 f ≠ ⊤ := by
  have hp : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩
  exact (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant U hU k 2 hp f f
    (Filter.EventuallyEq.refl _ _) hf).2.1

private theorem local_bound_at
    (x : FloerOperatorDatum) (c : FloerNormChoice x.raw) (m : ℕ)
    (hm : 4 ≤ m) (hmk : m ≤ x.raw.k)
    (P : FloerPatch x.raw) (b : Bool) (y yb : PlaneCoord)
    (hy : y ∈ closure P.region)
    (hyb : reflectAt b yb = y)
    (hcut : c.cut < yb 1) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
      ∀ f : FloerAlong x.raw, IsPeriodicAE f → x.raw.IsLocalSobolev m f →
      (∀ b', IsFloerTail m x.raw.δ c.cut (x.raw.tubeExpr b' (c.tube b') f)) →
      chartSobolevNormVec (P.region ∩ Metric.ball y r) m 2 (P.expr f) ≤
        C * c.alongNorm m x.raw.δ f := by
  classical
  let X := x.raw
  let N := c.cut
  let A := c.tube b
  let h : PlaneCoord → Fin A.n → ℝ := X.map.logAt b A
  haveI : X.target.I.Boundaryless := ⟨X.target.boundaryless⟩
  have hδ : 0 ≤ X.δ := le_of_lt x.raw.small.2.1
  have hy_src : X.liftMap y ∈ (extChartAt X.target.I P.base).source :=
    P.inPatch hy
  have hout_yb : X.map.outward b yb = X.liftMap y := by
    rw [← liftMap_reflectAt X b yb, hyb]
  -- radii
  obtain ⟨ρ1, hρ1pos, hρ1sub⟩ :=
    Metric.mem_nhds_iff.1 ((isOpen_endStrip' N).mem_nhds hcut)
  have hsrc_open : IsOpen ((X.map.outward b) ⁻¹' (extChartAt X.target.I P.base).source) :=
    (isOpen_extChartAt_source (I := X.target.I) P.base).preimage (outward_cont X.map b)
  have hyb_pre : yb ∈ (X.map.outward b) ⁻¹' (extChartAt X.target.I P.base).source := by
    change X.map.outward b yb ∈ (extChartAt X.target.I P.base).source
    rw [hout_yb]; exact hy_src
  obtain ⟨ρ2, hρ2pos, hρ2sub⟩ := Metric.mem_nhds_iff.1 (hsrc_open.mem_nhds hyb_pre)
  set R : ℝ := min ρ1 ρ2 / 2 with hRdef
  set r : ℝ := R / 2 with hrdef
  have hRpos : 0 < R := by
    rw [hRdef]
    have : 0 < min ρ1 ρ2 := lt_min hρ1pos hρ2pos
    positivity
  have hrpos : 0 < r := by rw [hrdef]; linarith
  have hrR : r < R := by rw [hrdef]; linarith
  have hRρ1 : R < ρ1 := by
    rw [hRdef]
    have := min_le_left ρ1 ρ2
    linarith
  have hRρ2 : R < ρ2 := by
    rw [hRdef]
    have := min_le_right ρ1 ρ2
    linarith
  have hcb_end : Metric.closedBall yb R ⊆ endStrip N :=
    (Metric.closedBall_subset_ball hRρ1).trans hρ1sub
  have hcb_src : Metric.closedBall yb R ⊆
      (X.map.outward b) ⁻¹' (extChartAt X.target.I P.base).source :=
    (Metric.closedBall_subset_ball hRρ2).trans hρ2sub
  let U : Set PlaneCoord := Metric.ball yb R
  have hUopen : IsOpen U := Metric.isOpen_ball
  have hUsub_end : U ⊆ endStrip N :=
    (Metric.ball_subset_closedBall).trans hcb_end
  have hUsub_src : U ⊆ (X.map.outward b) ⁻¹' (extChartAt X.target.I P.base).source :=
    (Metric.ball_subset_closedBall).trans hcb_src
  have hT : ∀ z ∈ U, |z 0| ≤ ‖yb‖ + R + 1 := by
    intro z hz
    have hd : dist z yb < R := Metric.mem_ball.1 hz
    have h1 : |z 0| ≤ ‖z‖ := coord_abs_le_norm z 0
    have h2 : ‖z‖ ≤ ‖yb‖ + R := norm_le_norm_add_of_dist hd
    linarith
  have hS : ∀ z ∈ U, z 1 ≤ ‖yb‖ + R + 1 := by
    intro z hz
    have hd : dist z yb < R := Metric.mem_ball.1 hz
    have h1 : z 1 ≤ |z 1| := le_abs_self _
    have h2 : |z 1| ≤ ‖z‖ := coord_abs_le_norm z 1
    have h3 : ‖z‖ ≤ ‖yb‖ + R := norm_le_norm_add_of_dist hd
    linarith
  -- the uniform tail-to-local constant
  obtain ⟨C₀, hC₀, hTailBound⟩ :=
    tail_local_bound_const (n := A.n) (k := m) (δ := X.δ) (N := N)
      (T := ‖yb‖ + R + 1) (S := ‖yb‖ + R + 1) hδ (U := U) hUopen hUsub_end hT hS
  -- `logAt` is a tail
  obtain ⟨Rfar, Wfar, Kfar, Φfar, _, _, _, _, _, _, hhTail, _, _, _, _⟩ :=
    farGeometry x c c m hm hmk b
  have hh_bound := hTailBound h hhTail
  -- the cap for the coefficient argument
  let Rcap : ℝ≥0∞ := ENNReal.ofReal ((A.n : ℝ) * (C₀ * floerTailNorm m X.δ N h))
  have hRcap_ne : Rcap ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsum_h : ∑ i, chartSobolevENorm U m 2 (fun y => h y i) ≤ Rcap := by
    have hstep : ∀ i : Fin A.n,
        chartSobolevENorm U m 2 (fun y => h y i) =
          ENNReal.ofReal (chartSobolevNorm U m 2 (fun y => h y i)) :=
      fun i => enorm_eq_of_real hUopen (hh_bound.1 i)
    calc ∑ i, chartSobolevENorm U m 2 (fun y => h y i)
        = ∑ i, ENNReal.ofReal (chartSobolevNorm U m 2 (fun y => h y i)) :=
          Finset.sum_congr rfl fun i _ => hstep i
      _ = ENNReal.ofReal (∑ i, chartSobolevNorm U m 2 (fun y => h y i)) := by
          exact (ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
            (f := fun i : Fin A.n => chartSobolevNorm U m 2 (fun y => h y i))
            (fun i _ => ENNReal.toReal_nonneg)).symm
      _ ≤ ENNReal.ofReal ((A.n : ℝ) * (C₀ * floerTailNorm m X.δ N h)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc ∑ i, chartSobolevNorm U m 2 (fun y => h y i)
              ≤ ∑ _i : Fin A.n, C₀ * floerTailNorm m X.δ N h :=
                Finset.sum_le_sum fun i _ => hh_bound.2 i
            _ = (A.n : ℝ) * (C₀ * floerTailNorm m X.δ N h) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- the smooth coefficient
  let Dcoef : Set (ℝ × (Fin A.n → ℝ)) :=
    {p | p.2 ∈ A.dom (p.1 : FloerTime) ∧
      A.exp (p.1 : FloerTime) p.2 ∈ (extChartAt X.target.I P.base).source}
  let Φ : ℝ × (Fin A.n → ℝ) → (Fin A.n → ℝ) →L[ℝ] (Fin P.dim → ℝ) :=
    fun p => fderiv ℝ (fun v : Fin A.n → ℝ =>
      P.frame (extChartAt X.target.I P.base (A.exp (p.1 : FloerTime) v))) p.2
  have hcoef := coefficient_smooth b A P
  have hDopen : IsOpen Dcoef := by
    simpa [Dcoef] using hcoef.1
  have hΦcd : ContDiffOn ℝ ∞ Φ Dcoef := by
    simpa [Φ, Dcoef] using hcoef.2.2
  -- the compact set of coefficient arguments
  let F : PlaneCoord → ℝ × (Fin A.n → ℝ) := fun z => (z 0, h z)
  have hcont_h_closed : ContinuousOn h (Metric.closedBall yb R) :=
    (continuousOn_logAt X b A N (fun z hz => c.inTube b z hz)).mono hcb_end
  have hcont_h : ContinuousOn h U :=
    hcont_h_closed.mono Metric.ball_subset_closedBall
  have hFcont : ContinuousOn F (Metric.closedBall yb R) :=
    cont0.continuousOn.prod hcont_h_closed
  let K : Set (ℝ × (Fin A.n → ℝ)) := F '' Metric.closedBall yb R
  have hKcompact : IsCompact K :=
    (isCompact_closedBall yb R).image_of_continuousOn hFcont
  have hKsub : K ⊆ Dcoef := by
    rintro p ⟨z, hz, rfl⟩
    have hz_end : z ∈ endStrip N := hcb_end hz
    have hz_in : X.map.outward b z ∈ A.image (z 0 : FloerTime) :=
      c.inTube b z (le_of_lt hz_end)
    have hz_src : X.map.outward b z ∈ (extChartAt X.target.I P.base).source := hcb_src hz
    refine ⟨(A.exp_log (z 0 : FloerTime) _ hz_in).1, ?_⟩
    show A.exp (z 0 : FloerTime) (A.log (z 0 : FloerTime) (X.map.outward b z)) ∈ _
    rw [(A.exp_log (z 0 : FloerTime) _ hz_in).2]
    exact hz_src
  have hUK : ∀ z ∈ U, (z 0, h z) ∈ K := by
    intro z hz
    exact ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
  -- the reflected set
  let V : Set PlaneCoord := P.region ∩ Metric.ball y r
  let W : Set PlaneCoord := reflectAt b '' V
  have hVopen : IsOpen V := P.isOpen_region.inter Metric.isOpen_ball
  have hWeq : W = (reflectAt b '' P.region) ∩ Metric.ball yb r :=
    reflectAt_image_inter_ball b hyb r P.region
  have hWopen : IsOpen W := by
    cases b with
    | true =>
      have : W = V := by
        simp [W, V, reflectAt]
      rw [this]; exact hVopen
    | false =>
      have hrefl : reflectAt false '' V = refl1 '' V := by
        rw [show reflectAt false = refl1 from funext reflectAt_false_eq_refl1]
      have hpre : refl1 '' V = refl1 ⁻¹' V := by
        ext z
        constructor
        · rintro ⟨w, hw, rfl⟩
          show refl1 (refl1 w) ∈ V
          rwa [refl1_refl1]
        · intro hz
          exact ⟨refl1 z, by simpa [refl1_refl1] using hz, refl1_refl1 z⟩
      change IsOpen (reflectAt false '' V)
      rw [hrefl, hpre]
      exact hVopen.preimage refl1.continuous
  have hWball : W ⊆ Metric.ball yb r := by
    rw [hWeq]; exact Set.inter_subset_right
  have hWclosure : closure W ⊆ Metric.closedBall yb r :=
    (closure_mono hWball).trans Metric.closure_ball_subset_closedBall
  have hWcompact : IsCompact (closure W) :=
    (isCompact_closedBall yb r).of_isClosed_subset isClosed_closure hWclosure
  have hWrelc : IsChartRelCompact W U :=
    ⟨hWcompact, hWclosure.trans (Metric.closedBall_subset_ball hrR)⟩
  -- apply the multiplier
  obtain ⟨CM, hCMne, hLM⟩ :=
    Multiplier.linearMultiplier A.n A.n P.dim m hm U W hUopen hWopen hWrelc
      Dcoef K hDopen hKcompact hKsub Φ hΦcd Rcap hRcap_ne
  refine ⟨r, CM.toReal * (A.n : ℝ) * C₀, hrpos, ?_, ?_⟩
  · exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)) hC₀
  intro f hfper hfloc hftail
  have hftail_b : IsFloerTail m X.δ N (X.tubeExpr b A f) := hftail b
  have hg_bound := hTailBound (X.tubeExpr b A f) hftail_b
  obtain ⟨hΦsob, hΦbound⟩ := hLM h (X.tubeExpr b A f) hcont_h hUK hsum_h hg_bound.1
  have hpoint : ∀ z ∈ W, P.expr f (reflectAt b z) =
      Φ (z 0, h z) (X.tubeExpr b A f z) := by
    intro z hz
    have hz_ball : z ∈ Metric.ball yb r := hWball hz
    have hz_U : z ∈ U := Metric.ball_subset_ball (le_of_lt hrR) hz_ball
    have hz_end : z ∈ endStrip N := hUsub_end hz_U
    have hz_closed : z ∈ Metric.closedBall yb R := Metric.ball_subset_closedBall hz_U
    have hz_src : X.map.outward b z ∈ (extChartAt X.target.I P.base).source := hcb_src hz_closed
    have hz_in : X.map.outward b z ∈ A.image (z 0 : FloerTime) :=
      c.inTube b z (le_of_lt hz_end)
    have hmain := expr_reflectAt_eq_coeff b A P f hz_in hz_src
    simpa [Φ, h, FloerCylinderMap.logAt] using hmain
  -- transfer the norm from V to the reflected set W
  have hENorm_j : ∀ j : Fin P.dim,
      chartSobolevENorm V m 2 (fun z => P.expr f z j) ≤
        chartSobolevENorm W m 2
          (fun z => Φ (z 0, h z) (X.tubeExpr b A f z) j) := by
    intro j
    have htransfer : chartSobolevENorm V m 2 (fun z => P.expr f z j) ≤
        chartSobolevENorm W m 2 (fun z => P.expr f (reflectAt b z) j) := by
      cases b with
      | true =>
        have hW_eq : W = V := by simp [W, reflectAt]
        rw [hW_eq]
        simp [reflectAt]
      | false =>
        have hrefl : reflectAt false = refl1 := funext reflectAt_false_eq_refl1
        have hW_eq : W = refl1 ⁻¹' V := by
          change reflectAt false '' V = refl1 ⁻¹' V
          rw [hrefl]
          ext z
          constructor
          · rintro ⟨w, hw, rfl⟩
            show refl1 (refl1 w) ∈ V
            rwa [refl1_refl1]
          · intro hz
            exact ⟨refl1 z, by simpa [refl1_refl1] using hz, refl1_refl1 z⟩
        have h := FloerEndMap.Topo.enorm_refl_le (U := W) (k := m) hWopen
          (fun z => P.expr f (refl1 z) j)
        have hWpre : refl1 ⁻¹' W = V := by
          rw [hW_eq]
          ext z
          constructor
          · intro hz
            simpa [refl1_refl1] using hz
          · intro hz
            simpa [refl1_refl1] using hz
        have hL : chartSobolevENorm (refl1 ⁻¹' W) m 2
            (fun y => P.expr f (refl1 (refl1 y)) j) =
            chartSobolevENorm V m 2 (fun z => P.expr f z j) := by
          rw [hWpre]
          exact FloerEndMap.Topo.enorm_congr
            (Filter.Eventually.of_forall fun y =>
              congrArg (fun z => P.expr f z j) (refl1_refl1 y))
        rw [hL] at h
        simpa [hrefl] using h
    have heqfun : (fun z => P.expr f (reflectAt b z) j) =ᵐ[volume.restrict W]
        (fun z => Φ (z 0, h z) (X.tubeExpr b A f z) j) := by
      refine (ae_restrict_iff' hWopen.measurableSet).2
        (Filter.Eventually.of_forall fun z hz => ?_)
      exact congrFun (hpoint z hz) j
    exact htransfer.trans (le_of_eq (FloerEndMap.Topo.enorm_congr heqfun))
  have hsum_j : ∑ j : Fin P.dim, chartSobolevENorm V m 2 (fun z => P.expr f z j) ≤
      ∑ j : Fin P.dim, chartSobolevENorm W m 2
        (fun z => Φ (z 0, h z) (X.tubeExpr b A f z) j) :=
    Finset.sum_le_sum fun j _ => hENorm_j j
  -- the input tail controls the sum on U
  have hsum_g : ∑ i, chartSobolevENorm U m 2 (fun y => X.tubeExpr b A f y i) ≤
      ENNReal.ofReal ((A.n : ℝ) * (C₀ * floerTailNorm m X.δ N (X.tubeExpr b A f))) := by
    have hstep : ∀ i : Fin A.n,
        chartSobolevENorm U m 2 (fun y => X.tubeExpr b A f y i) =
          ENNReal.ofReal (chartSobolevNorm U m 2 (fun y => X.tubeExpr b A f y i)) :=
      fun i => enorm_eq_of_real hUopen (hg_bound.1 i)
    calc ∑ i, chartSobolevENorm U m 2 (fun y => X.tubeExpr b A f y i)
        = ∑ i, ENNReal.ofReal (chartSobolevNorm U m 2 (fun y => X.tubeExpr b A f y i)) :=
          Finset.sum_congr rfl fun i _ => hstep i
      _ = ENNReal.ofReal (∑ i, chartSobolevNorm U m 2 (fun y => X.tubeExpr b A f y i)) := by
          exact (ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
            (f := fun i : Fin A.n =>
              chartSobolevNorm U m 2 (fun y => X.tubeExpr b A f y i))
            (fun i _ => ENNReal.toReal_nonneg)).symm
      _ ≤ ENNReal.ofReal ((A.n : ℝ) * (C₀ * floerTailNorm m X.δ N (X.tubeExpr b A f))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc ∑ i, chartSobolevNorm U m 2 (fun y => X.tubeExpr b A f y i)
              ≤ ∑ _i : Fin A.n, C₀ * floerTailNorm m X.δ N (X.tubeExpr b A f) :=
                Finset.sum_le_sum fun i _ => hg_bound.2 i
            _ = (A.n : ℝ) * (C₀ * floerTailNorm m X.δ N (X.tubeExpr b A f)) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hbig : ∑ j : Fin P.dim, chartSobolevENorm V m 2 (fun z => P.expr f z j) ≤
      CM * ENNReal.ofReal ((A.n : ℝ) * (C₀ * floerTailNorm m X.δ N (X.tubeExpr b A f))) :=
    (hsum_j.trans hΦbound).trans (mul_le_mul_left' hsum_g CM)
  have hbig_ne : CM * ENNReal.ofReal ((A.n : ℝ) *
      (C₀ * floerTailNorm m X.δ N (X.tubeExpr b A f))) ≠ ⊤ :=
    ENNReal.mul_ne_top hCMne ENNReal.ofReal_ne_top
  have hfin_j : ∀ j : Fin P.dim,
      chartSobolevENorm V m 2 (fun z => P.expr f z j) ≠ ⊤ := by
    intro j
    refine ne_top_of_le_ne_top ?_ (hENorm_j j)
    exact enorm_ne_top hWopen (hΦsob j)
  have hsum_fin : ∑ j : Fin P.dim,
      chartSobolevENorm V m 2 (fun z => P.expr f z j) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun j _ => hfin_j j
  have hreal : chartSobolevNormVec V m 2 (P.expr f) ≤
      (CM * ENNReal.ofReal ((A.n : ℝ) *
        (C₀ * floerTailNorm m X.δ N (X.tubeExpr b A f)))).toReal := by
    unfold chartSobolevNormVec chartSobolevNorm
    rw [← ENNReal.toReal_sum (fun j _ => hfin_j j)]
    exact ENNReal.toReal_mono hbig_ne hbig
  have hreal_rhs : (CM * ENNReal.ofReal ((A.n : ℝ) *
      (C₀ * floerTailNorm m X.δ N (X.tubeExpr b A f)))).toReal =
      CM.toReal * ((A.n : ℝ) * (C₀ * floerTailNorm m X.δ N (X.tubeExpr b A f))) := by
    have hnn : 0 ≤ (A.n : ℝ) *
        (C₀ * floerTailNorm m X.δ N (X.tubeExpr b A f)) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hC₀ ENNReal.toReal_nonneg)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn]
  have htail_le : floerTailNorm m X.δ N (X.tubeExpr b A f) ≤ c.alongNorm m X.δ f := by
    unfold FloerNormChoice.alongNorm
    have hnonneg_patch : 0 ≤ ∑ j, chartSobolevNormVec (c.patch j).region m 2 ((c.patch j).expr f) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have hnonneg_tail : ∀ b' : Bool,
        0 ≤ floerTailNorm m X.δ c.cut (X.tubeExpr b' (c.tube b') f) :=
      fun _ => ENNReal.toReal_nonneg
    have hsingle := Finset.single_le_sum
      (f := fun b' : Bool => floerTailNorm m X.δ c.cut (X.tubeExpr b' (c.tube b') f))
      (fun b' _ => hnonneg_tail b') (Finset.mem_univ b)
    exact le_trans hsingle (le_add_of_nonneg_left hnonneg_patch)
  calc chartSobolevNormVec V m 2 (P.expr f)
      ≤ CM.toReal * ((A.n : ℝ) * (C₀ * floerTailNorm m X.δ N (X.tubeExpr b A f))) := by
        rw [← hreal_rhs]; exact hreal
    _ = (CM.toReal * (A.n : ℝ) * C₀) * floerTailNorm m X.δ N (X.tubeExpr b A f) := by ring
    _ ≤ (CM.toReal * (A.n : ℝ) * C₀) * c.alongNorm m X.δ f := by
        exact mul_le_mul_of_nonneg_left htail_le
          (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)) hC₀)


theorem tailLocalBound :
    ∀ (x : FloerOperatorDatum) (c : FloerNormChoice x.raw) (m : ℕ), 4 ≤ m → m ≤ x.raw.k →
    ∀ (P : FloerPatch x.raw) (y : PlaneCoord), y ∈ closure P.region → c.cut < |y 1| →
      ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ f : FloerAlong x.raw, IsPeriodicAE f → x.raw.IsLocalSobolev m f →
      (∀ b, IsFloerTail m x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) f)) →
      chartSobolevNormVec (P.region ∩ Metric.ball y r) m 2 (P.expr f) ≤ C * c.alongNorm m x.raw.δ f := by
  intro x c m hm hmk P y hy hcut
  by_cases hpos : c.cut < y 1
  · exact local_bound_at x c m hm hmk P true y y hy rfl hpos
  · have hyneg : y 1 < 0 := by
      by_contra h
      push_neg at h
      rw [abs_of_nonneg h] at hcut
      linarith [le_of_not_gt hpos]
    have hneg : c.cut < -(y 1) := by
      rwa [abs_of_neg hyneg] at hcut
    have hcut' : c.cut < (reflectAt false y) 1 := by
      rw [reflectAt_apply_one]; exact hneg
    exact local_bound_at x c m hm hmk P false y (reflectAt false y) hy
      (reflectAt_reflectAt false y) hcut'


end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact.Tail
