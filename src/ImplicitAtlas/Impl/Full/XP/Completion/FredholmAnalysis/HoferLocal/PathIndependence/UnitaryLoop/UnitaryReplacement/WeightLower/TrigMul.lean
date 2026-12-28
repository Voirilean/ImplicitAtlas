import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Weight.Helpers

/-!
# Trigonometric smooth multipliers and the exact weight-commutator identity

Defines `trig n s = sin (s + n * π / 2)` and `trigWeight n y = trig n (absSmooth (y 1))`.
Because `trigWeight 0 y = sin (absSmooth (y 1))` and `trigWeight 1 y = cos (absSmooth (y 1))`
are smooth, `1`-periodic in `y 0`, and have all derivatives uniformly bounded by `1` on
`endStrip N` (`2 ≤ N`), multiplication by `trigWeight n` defines bounded linear endomorphisms
`source_trig_clm` and `target_trig_clm` on arbitrary weighted Floer source/target models.

On any Floer linearization, combining the commutators with `trigWeight 0` and `trigWeight 1`
recovers the exact zeroth-order weight-conjugation commutator via `cos² + sin² = 1`
(`weakEquation_trig_commutator`), valid for all real weight shifts `α` (including `α = 0`).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.WeightLower

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Weight
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped Manifold ContDiff ENNReal

/-! ### Trigonometric profile `trig n s = sin (s + n * π / 2)` -/

/-- The `n`-th derivative of `Real.sin`, written uniformly as `sin (s + n * π / 2)`. -/
def trig (n : ℕ) (s : ℝ) : ℝ :=
  Real.sin (s + (n : ℝ) * (Real.pi / 2))

/-- Smooth bounded `1`-periodic profile `sin (absSmooth (y 1) + n * π / 2)` on `PlaneCoord`. -/
def trigWeight (n : ℕ) (y : PlaneCoord) : ℝ :=
  trig n (absSmooth (y 1))

/-- Pointwise multiplication of a section along `u` by `trigWeight n`. -/
def mulTrigAlong {E : Type*} [SMul ℝ E] (n : ℕ) (ξ : PlaneCoord → E) : PlaneCoord → E :=
  fun y => trigWeight n y • ξ y

/-- Pointwise multiplication of a bundle-valued `1`-form by `trigWeight n`. -/
def mulTrigForms {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ)
    (η : PlaneCoord → (PlaneCoord →L[ℝ] E)) : PlaneCoord → (PlaneCoord →L[ℝ] E) :=
  fun y => trigWeight n y • η y

theorem trig_zero (s : ℝ) : trig 0 s = Real.sin s := by
  simp [trig]

theorem trig_one (s : ℝ) : trig 1 s = Real.cos s := by
  simp [trig, Real.sin_add_pi_div_two]

theorem trig_two (s : ℝ) : trig 2 s = -Real.sin s := by
  unfold trig
  have h : s + (2 : ℕ) * (Real.pi / 2) = s + Real.pi := by push_cast; ring
  rw [h, Real.sin_add_pi]

theorem abs_trig_le_one (n : ℕ) (s : ℝ) : |trig n s| ≤ 1 :=
  Real.abs_sin_le_one _

theorem trig_sq_le_one (n : ℕ) (s : ℝ) : (trig n s) ^ 2 ≤ 1 := by
  have h := abs_trig_le_one n s
  nlinarith [abs_le.1 h]

theorem hasDerivAt_trig (n : ℕ) (s : ℝ) : HasDerivAt (trig n) (trig (n + 1) s) s := by
  have h1 : HasDerivAt (fun x : ℝ => x + (n : ℝ) * (Real.pi / 2)) 1 s :=
    (hasDerivAt_id s).add_const _
  have h2 := (Real.hasDerivAt_sin (s + (n : ℝ) * (Real.pi / 2))).comp s h1
  rw [mul_one] at h2
  have h3 : Real.cos (s + (n : ℝ) * (Real.pi / 2)) = trig (n + 1) s := by
    unfold trig
    rw [← Real.sin_add_pi_div_two]
    congr 1
    push_cast
    ring
  rw [h3] at h2
  exact h2

theorem contDiff_trig (n : ℕ) : ContDiff ℝ ∞ (trig n) := by
  unfold trig
  exact Real.contDiff_sin.comp (contDiff_id.add contDiff_const)

theorem contDiff_trig_axis (n : ℕ) : ContDiff ℝ ∞ (fun z : PlaneCoord => trig n (z 1)) :=
  (contDiff_trig n).comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff

theorem fderiv_trig_axis (n : ℕ) (y : PlaneCoord) (d : Fin 2) :
    fderiv ℝ (fun z : PlaneCoord => trig n (z 1)) y (planeDir d) =
      if d = 1 then trig (n + 1) (y 1) else 0 := by
  have h1 : HasFDerivAt (fun z : PlaneCoord => z 1)
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ) y :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).hasFDerivAt
  have h2 := (hasDerivAt_trig n (y 1)).hasFDerivAt.comp y h1
  change fderiv ℝ (trig n ∘ fun z : PlaneCoord => z 1) y (planeDir d) = _
  rw [h2.fderiv]
  fin_cases d <;> simp [planeDir, EuclideanSpace.single_apply]

theorem contDiff_trigWeight (n : ℕ) : ContDiff ℝ ∞ (trigWeight n) :=
  (contDiff_trig n).comp (contDiff_absSmooth.comp
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff)

theorem trigWeight_periodic (n : ℕ) (y : PlaneCoord) :
    trigWeight n (y + planeDir 0) = trigWeight n y := by
  unfold trigWeight
  have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
  rw [h1]

theorem trigWeight_reflectAt (n : ℕ) (b : Bool) {y : PlaneCoord} (hy : 2 ≤ y 1) :
    trigWeight n (reflectAt b y) = trig n (y 1) := by
  unfold trigWeight
  cases b with
  | true =>
    change trig n (absSmooth (y 1)) = trig n (y 1)
    rw [absSmooth_of_two_le hy]
  | false =>
    rw [Seminorm.reflectAt_apply_one, absSmooth_of_le_neg_two (by linarith), neg_neg]

theorem trigWeight_sq_add (y : PlaneCoord) :
    (trigWeight 0 y) ^ 2 + (trigWeight 1 y) ^ 2 = 1 := by
  simp only [trigWeight, trig_zero, trig_one, Real.sin_sq_add_cos_sq]

theorem trigWeight_two (y : PlaneCoord) :
    trigWeight 2 y = -trigWeight 0 y := by
  simp only [trigWeight, trig_two, trig_zero]

theorem hasFDerivAt_trigWeight (n : ℕ) (y : PlaneCoord) :
    HasFDerivAt (trigWeight n)
      ((deriv absSmooth (y 1) * trigWeight (n + 1) y) •
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ)) y := by
  have hρ : HasDerivAt absSmooth (deriv absSmooth (y 1)) (y 1) :=
    (contDiff_absSmooth.differentiable (by simp) (y 1)).hasDerivAt
  have h1 : HasFDerivAt (fun z : PlaneCoord => z 1)
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ) y :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).hasFDerivAt
  have hcomp : HasFDerivAt (fun z : PlaneCoord => absSmooth (z 1))
      ((deriv absSmooth (y 1)) • (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ)) y := by
    have := hρ.hasFDerivAt.comp y h1
    convert this using 1
    ext v
    simp [mul_comm]
  have htr := (hasDerivAt_trig n (absSmooth (y 1))).hasFDerivAt.comp y hcomp
  convert htr using 1
  ext v
  simp [trigWeight, mul_comm, mul_left_comm, mul_assoc]

/-! ### Weak derivative helpers (local copies of private lemmas) -/

private theorem locallyIntegrableOn_continuous_mul {U : Set PlaneCoord} {a f : PlaneCoord → ℝ}
    (ha : Continuous a) (hf : LocallyIntegrableOn f U volume) :
    LocallyIntegrableOn (fun y => a y * f y) U volume := by
  intro x hx
  obtain ⟨s, hs, hint⟩ := hf x hx
  let t : Set PlaneCoord := {y | ‖a y‖ ≤ ‖a x‖ + 1}
  have ht : t ∈ 𝓝 x := ha.continuousAt.norm.eventually (Iic_mem_nhds (lt_add_one _))
  refine ⟨s ∩ t, Filter.inter_mem hs (nhdsWithin_le_nhds ht), ?_⟩
  have hmeas : MeasurableSet t := (isClosed_le ha.norm continuous_const).measurableSet
  have hbdd : ∀ᵐ y ∂volume.restrict (s ∩ t), ‖a y‖ ≤ ‖a x‖ + 1 := by
    have : ∀ᵐ y ∂volume.restrict t, ‖a y‖ ≤ ‖a x‖ + 1 :=
      (ae_restrict_mem hmeas).mono fun y hy => hy
    exact ae_mono (Measure.restrict_mono inter_subset_right le_rfl) this
  exact (hint.mono_set inter_subset_left).bdd_mul' ha.aestronglyMeasurable hbdd

private theorem weakDeriv_mul_smooth {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord}
    {a f g : PlaneCoord → ℝ} (ha : ContDiff ℝ ∞ a) (hfg : chartWeakDeriv U v f g) :
    chartWeakDeriv U v (fun y => a y * f y)
      (fun y => a y * g y + fderiv ℝ a y v * f y) := by
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by simp)
  have hda : Continuous (fun y => fderiv ℝ a y v) :=
    (ha1.continuous_fderiv le_rfl).clm_apply continuous_const
  have hloc1 : LocallyIntegrableOn (fun y => a y * f y) U volume :=
    locallyIntegrableOn_continuous_mul ha.continuous hfg.1
  have hloc2 : LocallyIntegrableOn (fun y => a y * g y + fderiv ℝ a y v * f y) U volume :=
    (locallyIntegrableOn_continuous_mul ha.continuous hfg.2.1).add
      (locallyIntegrableOn_continuous_mul hda hfg.1)
  refine ⟨hloc1, hloc2, fun φ hφ => ?_⟩
  have haφ : IsChartTestFunction U (fun y => a y * φ y) := by
    refine ⟨fun m => (ha.of_le (mod_cast le_top)).mul (hφ.1 m),
      hφ.2.1.mul_left, (tsupport_mul_subset_right (f := a) (g := φ)).trans hφ.2.2⟩
  have hfderiv : ∀ y, fderiv ℝ (fun z => a z * φ z) y v =
      a y * fderiv ℝ φ y v + fderiv ℝ a y v * φ y := by
    intro y
    have hda' : HasFDerivAt a (fderiv ℝ a y) y :=
      (ha.differentiable (by simp) y).hasFDerivAt
    have hdφ' : HasFDerivAt φ (fderiv ℝ φ y) y :=
      ((hφ.1 1).differentiable le_rfl y).hasFDerivAt
    have hmul := (hda'.mul hdφ').fderiv
    have := congrArg (fun L => L v) hmul
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul] at this
    linarith
  have hstep := hfg.2.2 (fun y => a y * φ y) haφ
  have hφ1 : ContDiff ℝ 1 φ := hφ.1 1
  have hdφc : Continuous (fun y => fderiv ℝ φ y v) :=
    (hφ1.continuous_fderiv le_rfl).clm_apply continuous_const
  have hd0 : ∀ y, y ∉ tsupport φ → fderiv ℝ φ y v = 0 := by
    intro y hy
    have : fderiv ℝ φ y = 0 := by
      by_contra hne
      exact hy (support_fderiv_subset ℝ hne)
    rw [this]; rfl
  have h0 : ∀ y, y ∉ tsupport φ → φ y = 0 := fun y hy => image_eq_zero_of_nmem_tsupport hy
  have i1 : IntegrableOn (fun y => (a y * f y) * fderiv ℝ φ y v) U volume :=
    Seminorm.integrableOn_mul_test hU hloc1 hdφc hφ.2.1 hφ.2.2 hd0
  have i2 : IntegrableOn (fun y => (fderiv ℝ a y v * f y) * φ y) U volume :=
    Seminorm.integrableOn_mul_test hU
      (locallyIntegrableOn_continuous_mul hda hfg.1) hφ1.continuous hφ.2.1 hφ.2.2 h0
  have i3 : IntegrableOn (fun y => (a y * g y) * φ y) U volume :=
    Seminorm.integrableOn_mul_test hU
      (locallyIntegrableOn_continuous_mul ha.continuous hfg.2.1) hφ1.continuous hφ.2.1 hφ.2.2 h0
  have hlhs : (∫ y in U, f y * fderiv ℝ (fun z => a z * φ z) y v) =
      (∫ y in U, (a y * f y) * fderiv ℝ φ y v) +
      (∫ y in U, (fderiv ℝ a y v * f y) * φ y) := by
    rw [← integral_add i1 i2]
    refine setIntegral_congr_fun hU.measurableSet fun y _ => ?_
    rw [hfderiv y]; ring
  have hrhs : (∫ y in U, g y * (a y * φ y)) = ∫ y in U, (a y * g y) * φ y :=
    setIntegral_congr_fun hU.measurableSet fun y _ => by ring
  rw [hlhs, hrhs] at hstep
  have hadd : (∫ y in U, (a y * g y + fderiv ℝ a y v * f y) * φ y) =
      (∫ y in U, (a y * g y) * φ y) + (∫ y in U, (fderiv ℝ a y v * f y) * φ y) := by
    rw [← integral_add i3 i2]
    exact setIntegral_congr_fun hU.measurableSet fun y _ => by ring
  rw [hadd]; linarith

private theorem locallyIntegrableOn_congr_ae {U : Set PlaneCoord} {f f' : PlaneCoord → ℝ}
    (hf : f =ᵐ[volume.restrict U] f') (h : LocallyIntegrableOn f U volume) :
    LocallyIntegrableOn f' U volume := by
  intro x hx
  obtain ⟨s, hs, hint⟩ := h x hx
  refine ⟨s ∩ U, Filter.inter_mem hs self_mem_nhdsWithin, ?_⟩
  exact (hint.mono_set inter_subset_left).congr_fun_ae
    (ae_mono (Measure.restrict_mono inter_subset_right le_rfl) hf)

private theorem weakDeriv_congr_both {U : Set PlaneCoord} (_hU : IsOpen U) {v : PlaneCoord}
    {f f' g g' : PlaneCoord → ℝ}
    (hf : f =ᵐ[volume.restrict U] f') (hg : g =ᵐ[volume.restrict U] g')
    (h : chartWeakDeriv U v f g) : chartWeakDeriv U v f' g' := by
  refine ⟨locallyIntegrableOn_congr_ae hf h.1, locallyIntegrableOn_congr_ae hg h.2.1, ?_⟩
  intro φ hφ
  have h1 : (∫ x in U, f' x * fderiv ℝ φ x v) = ∫ x in U, f x * fderiv ℝ φ x v :=
    integral_congr_ae (hf.symm.mono fun x hx => by dsimp only; rw [hx])
  have h2 : (∫ x in U, g' x * φ x) = ∫ x in U, g x * φ x :=
    integral_congr_ae (hg.symm.mono fun x hx => by dsimp only; rw [hx])
  rw [h1, h2, h.2.2 φ hφ]

private theorem word_unique {U : Set PlaneCoord} (hU : IsOpen U) (w : List PlaneCoord)
    {f g₁ g₂ : PlaneCoord → ℝ}
    (h₁ : chartWeakDerivWord U w f g₁) (h₂ : chartWeakDerivWord U w f g₂) :
    g₁ =ᵐ[volume.restrict U] g₂ := by
  induction w generalizing g₁ g₂ with
  | nil => exact h₁.symm.trans h₂
  | cons v w ih =>
    obtain ⟨a₁, hw₁, hd₁⟩ := h₁
    obtain ⟨a₂, hw₂, hd₂⟩ := h₂
    have ha := ih hw₁ hw₂
    have hd₁' := weakDeriv_congr_both hU ha EventuallyEq.rfl hd₁
    exact ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge.weak_unique
      hU hd₁' hd₂

private theorem weakDeriv_finset_sum {ι : Type*} (s : Finset ι) {U : Set PlaneCoord}
    (hU : IsOpen U) {v : PlaneCoord} {f g : ι → PlaneCoord → ℝ}
    (h : ∀ j ∈ s, chartWeakDeriv U v (f j) (g j)) :
    chartWeakDeriv U v (fun y => ∑ j ∈ s, f j y) (fun y => ∑ j ∈ s, g j y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Seminorm.weakDeriv_zero U v
  | insert ha ih =>
    rename_i a s
    simp only [Finset.sum_insert ha]
    exact Seminorm.weakDeriv_add hU (h a (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-! ### Weighted tail preservation under `trig n (y 1)` -/

private def trigTailJet (n : ℕ) (G : ℕ × ℕ → PlaneCoord → ℝ) (ab : ℕ × ℕ) (y : PlaneCoord) : ℝ :=
  ∑ j ∈ Finset.range (ab.2 + 1),
    (Nat.choose ab.2 j : ℝ) * trig (n + (ab.2 - j)) (y 1) * G (ab.1, j) y

private theorem mem_multiIndices_iff {m : ℕ} {ab : ℕ × ℕ} :
    ab ∈ chartMultiIndices m ↔ ab.1 + ab.2 ≤ m := by
  simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

private theorem trigTailJet_weak {m : ℕ} {N : ℝ} (n : ℕ)
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : ∀ ab ∈ chartMultiIndices m, chartWeakDerivMulti (endStrip N) ab f (G ab))
    {a b : ℕ} (hab : a + b ≤ m) :
    chartWeakDerivMulti (endStrip N) (a, b)
      (fun y => trig n (y 1) * f y) (trigTailJet n G (a, b)) := by
  have hU : IsOpen (endStrip N) := Seminorm.isOpen_endStrip' N
  induction a with
  | zero =>
    induction b with
    | zero =>
      have h0 := hG (0, 0) (mem_multiIndices_iff.2 (by omega))
      change f =ᵐ[volume.restrict (endStrip N)] G (0, 0) at h0
      refine h0.mono fun y hy => ?_
      simp [trigTailJet, hy]
    | succ b ih =>
      have hstep : ∀ j ≤ b, chartWeakDeriv (endStrip N) (planeDir 1)
          (G (0, j)) (G (0, j + 1)) := by
        intro j hj
        have h1 := hG (0, j + 1) (mem_multiIndices_iff.2 (by omega))
        change ∃ h, chartWeakDerivMulti (endStrip N) (0, j) f h ∧
          chartWeakDeriv (endStrip N) (planeDir 1) h (G (0, j + 1)) at h1
        obtain ⟨h, hh, hd⟩ := h1
        have heq := word_unique hU _ hh (hG (0, j) (mem_multiIndices_iff.2 (by omega)))
        exact weakDeriv_congr_both hU heq EventuallyEq.rfl hd
      have hmul : ∀ j ∈ Finset.range (b + 1),
          chartWeakDeriv (endStrip N) (planeDir 1)
            (fun y => (Nat.choose b j : ℝ) * (trig (n + (b - j)) (y 1) * G (0, j) y))
            (fun y => (Nat.choose b j : ℝ) *
              (trig (n + (b - j)) (y 1) * G (0, j + 1) y +
                trig (n + (b - j) + 1) (y 1) * G (0, j) y)) := by
        intro j hj
        have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hd := weakDeriv_mul_smooth hU (contDiff_trig_axis (n + (b - j))) (hstep j hjb)
        have hd' : chartWeakDeriv (endStrip N) (planeDir 1)
            (fun y => trig (n + (b - j)) (y 1) * G (0, j) y)
            (fun y => trig (n + (b - j)) (y 1) * G (0, j + 1) y +
              trig (n + (b - j) + 1) (y 1) * G (0, j) y) :=
          weakDeriv_congr_both hU EventuallyEq.rfl
            (Eventually.of_forall fun y => by
              simp only [fderiv_trig_axis, ↓reduceIte]) hd
        exact Seminorm.weakDeriv_smul _ hd'
      have hsum := weakDeriv_finset_sum (Finset.range (b + 1)) hU hmul
      refine ⟨trigTailJet n G (0, b), ih (by omega), ?_⟩
      refine weakDeriv_congr_both hU
        (Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_) hsum
      · simp only [trigTailJet]
        refine Finset.sum_congr rfl fun j _ => by ring
      · unfold trigTailJet
        have hsplit :
            (∑ j ∈ Finset.range (b + 1),
              (Nat.choose b j : ℝ) *
                (trig (n + (b - j)) (y 1) * G (0, j + 1) y +
                  trig (n + (b - j) + 1) (y 1) * G (0, j) y)) =
            (∑ j ∈ Finset.range (b + 1),
              (Nat.choose b j : ℝ) * trig (n + (b - j)) (y 1) * G (0, j + 1) y) +
            (∑ j ∈ Finset.range (b + 1),
              (Nat.choose b j : ℝ) * trig (n + (b + 1 - j)) (y 1) * G (0, j) y) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hp : n + (b + 1 - j) = n + (b - j) + 1 := by omega
          rw [hp]
          ring
        rw [hsplit]
        rw [Finset.sum_range_succ' (f := fun j =>
          (Nat.choose (b + 1) j : ℝ) * trig (n + (b + 1 - j)) (y 1) * G (0, j) y)]
        rw [Finset.sum_range_succ (f := fun j =>
          (Nat.choose b j : ℝ) * trig (n + (b - j)) (y 1) * G (0, j + 1) y)]
        rw [Finset.sum_range_succ' (f := fun j =>
          (Nat.choose b j : ℝ) * trig (n + (b + 1 - j)) (y 1) * G (0, j) y)]
        rw [Finset.sum_range_succ (f := fun j =>
          (Nat.choose (b + 1) (j + 1) : ℝ) *
            trig (n + (b + 1 - (j + 1))) (y 1) * G (0, j + 1) y)]
        have hcomb : ∀ k ∈ Finset.range b,
            (Nat.choose b k : ℝ) * trig (n + (b - k)) (y 1) * G (0, k + 1) y +
            (Nat.choose b (k + 1) : ℝ) * trig (n + (b + 1 - (k + 1))) (y 1) * G (0, k + 1) y =
            (Nat.choose (b + 1) (k + 1) : ℝ) * trig (n + (b + 1 - (k + 1))) (y 1) * G (0, k + 1) y := by
          intro k hk
          have hkb : k < b := Finset.mem_range.mp hk
          have he1 : b + 1 - (k + 1) = b - k := by omega
          rw [he1, Nat.choose_succ_succ, Nat.cast_add]
          ring
        have hmid :
            (∑ k ∈ Finset.range b,
              (Nat.choose b k : ℝ) * trig (n + (b - k)) (y 1) * G (0, k + 1) y) +
            (∑ k ∈ Finset.range b,
              (Nat.choose b (k + 1) : ℝ) * trig (n + (b + 1 - (k + 1))) (y 1) * G (0, k + 1) y) =
            ∑ k ∈ Finset.range b,
              (Nat.choose (b + 1) (k + 1) : ℝ) * trig (n + (b + 1 - (k + 1))) (y 1) * G (0, k + 1) y := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl hcomb
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_self,
          Nat.choose_self, Nat.sub_zero]
        linarith
  | succ a ih =>
    have hstep : ∀ j ≤ b, chartWeakDeriv (endStrip N) (planeDir 0)
        (G (a, j)) (G (a + 1, j)) := by
      intro j hj
      have h1 := hG (a + 1, j) (mem_multiIndices_iff.2 (by omega))
      change ∃ h, chartWeakDerivMulti (endStrip N) (a, j) f h ∧
        chartWeakDeriv (endStrip N) (planeDir 0) h (G (a + 1, j)) at h1
      obtain ⟨h, hh, hd⟩ := h1
      have heq := word_unique hU _ hh (hG (a, j) (mem_multiIndices_iff.2 (by omega)))
      exact weakDeriv_congr_both hU heq EventuallyEq.rfl hd
    have hmul : ∀ j ∈ Finset.range (b + 1),
        chartWeakDeriv (endStrip N) (planeDir 0)
          (fun y => (Nat.choose b j : ℝ) * (trig (n + (b - j)) (y 1) * G (a, j) y))
          (fun y => (Nat.choose b j : ℝ) * (trig (n + (b - j)) (y 1) * G (a + 1, j) y)) := by
      intro j hj
      have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hd := weakDeriv_mul_smooth hU (contDiff_trig_axis (n + (b - j))) (hstep j hjb)
      have hd' : chartWeakDeriv (endStrip N) (planeDir 0)
          (fun y => trig (n + (b - j)) (y 1) * G (a, j) y)
          (fun y => trig (n + (b - j)) (y 1) * G (a + 1, j) y) :=
        weakDeriv_congr_both hU EventuallyEq.rfl
          (Eventually.of_forall fun y => by
            simp only [fderiv_trig_axis, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, zero_mul, add_zero])
          hd
      exact Seminorm.weakDeriv_smul _ hd'
    have hsum := weakDeriv_finset_sum (Finset.range (b + 1)) hU hmul
    refine ⟨trigTailJet n G (a, b), ih (by omega), ?_⟩
    refine weakDeriv_congr_both hU
      (Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_) hsum
    · simp only [trigTailJet]
      refine Finset.sum_congr rfl fun j _ => by ring
    · simp only [trigTailJet]
      refine Finset.sum_congr rfl fun j _ => by ring

theorem isFloerTail_mul_trig {d m : ℕ} {δ N : ℝ} (n : ℕ) {f : PlaneCoord → Fin d → ℝ}
    (hf : IsFloerTail m δ N f) :
    IsFloerTail m δ N (fun y i => trig n (y 1) * f y i) := by
  obtain ⟨G, hG, hfin⟩ := hf
  refine ⟨fun i ab => trigTailJet n (G i) ab, fun i ab hab => ?_, ?_⟩
  · have hmem : ab.1 + ab.2 ≤ m := mem_multiIndices_iff.1 hab
    refine ⟨trigTailJet_weak n (fun cd hcd => (hG i cd hcd).1) hmem, ?_, ?_⟩
    · intro y
      dsimp only [trigTailJet]
      have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjb : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [h1, (hG i (ab.1, j) (mem_multiIndices_iff.2 (by omega))).2.1 y]
    · unfold trigTailJet
      refine Finset.aestronglyMeasurable_sum _ fun j hj => ?_
      have hjb : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have htr : AEStronglyMeasurable
          (fun y : PlaneCoord => (Nat.choose ab.2 j : ℝ) * trig (n + (ab.2 - j)) (y 1))
          (volume.restrict (endStrip N)) :=
        (continuous_const.mul (contDiff_trig_axis (n + (ab.2 - j))).continuous).aestronglyMeasurable
      exact htr.mul (hG i (ab.1, j) (mem_multiIndices_iff.2 (by omega))).2.2
  · unfold floerTailJetPow at hfin ⊢
    refine ENNReal.sum_lt_top.2 fun i _ => ENNReal.sum_lt_top.2 fun ab hab => ?_
    have hmem : ab.1 + ab.2 ≤ m := mem_multiIndices_iff.1 hab
    set C : ℝ := ∑ j ∈ Finset.range (ab.2 + 1), (Nat.choose ab.2 j : ℝ) ^ 2 with hCdef
    have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hpt : ∀ y : PlaneCoord,
        ENNReal.ofReal ((trigTailJet n (G i) ab y) ^ 2 * Real.exp (2 * δ * y 1)) ≤
          ENNReal.ofReal C * ∑ j ∈ Finset.range (ab.2 + 1),
            ENNReal.ofReal ((G i (ab.1, j) y) ^ 2 * Real.exp (2 * δ * y 1)) := by
      intro y
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le),
        ← ENNReal.ofReal_mul hC0]
      refine ENNReal.ofReal_le_ofReal ?_
      unfold trigTailJet
      have hcs : (∑ j ∈ Finset.range (ab.2 + 1),
          ((Nat.choose ab.2 j : ℝ) * trig (n + (ab.2 - j)) (y 1)) * G i (ab.1, j) y) ^ 2 ≤
          (∑ j ∈ Finset.range (ab.2 + 1),
            ((Nat.choose ab.2 j : ℝ) * trig (n + (ab.2 - j)) (y 1)) ^ 2) *
          ∑ j ∈ Finset.range (ab.2 + 1), (G i (ab.1, j) y) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      have hcoef : (∑ j ∈ Finset.range (ab.2 + 1),
          ((Nat.choose ab.2 j : ℝ) * trig (n + (ab.2 - j)) (y 1)) ^ 2) ≤ C := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [mul_pow]
        have hsq : (trig (n + (ab.2 - j)) (y 1)) ^ 2 ≤ 1 := trig_sq_le_one _ _
        nlinarith [sq_nonneg (Nat.choose ab.2 j : ℝ)]
      have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range (ab.2 + 1), (G i (ab.1, j) y) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hbound : (∑ j ∈ Finset.range (ab.2 + 1),
          (Nat.choose ab.2 j : ℝ) * trig (n + (ab.2 - j)) (y 1) * G i (ab.1, j) y) ^ 2 ≤
          C * ∑ j ∈ Finset.range (ab.2 + 1), (G i (ab.1, j) y) ^ 2 :=
        le_trans hcs (mul_le_mul_of_nonneg_right hcoef hsum_nonneg)
      calc (∑ j ∈ Finset.range (ab.2 + 1),
              (Nat.choose ab.2 j : ℝ) * trig (n + (ab.2 - j)) (y 1) * G i (ab.1, j) y) ^ 2 *
            Real.exp (2 * δ * y 1)
          ≤ (C * ∑ j ∈ Finset.range (ab.2 + 1), (G i (ab.1, j) y) ^ 2) *
            Real.exp (2 * δ * y 1) :=
            mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
        _ = C * ∑ j ∈ Finset.range (ab.2 + 1),
              (G i (ab.1, j) y) ^ 2 * Real.exp (2 * δ * y 1) := by
            rw [mul_assoc]
            congr 1
            rw [Finset.sum_mul]
    have hterm : ∀ j ∈ Finset.range (ab.2 + 1),
        ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i (ab.1, j) y) ^ 2 * Real.exp (2 * δ * y 1)) < ⊤ := by
      intro j hj
      have hjb : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub := (ENNReal.sum_lt_top.1 hfin) i (Finset.mem_univ i)
      exact (ENNReal.sum_lt_top.1 hsub) (ab.1, j) (mem_multiIndices_iff.2 (by omega))
    have hle : (∫⁻ y in endPeriod N,
          ENNReal.ofReal ((trigTailJet n (G i) ab y) ^ 2 * Real.exp (2 * δ * y 1))) ≤
        ENNReal.ofReal C * ∑ j ∈ Finset.range (ab.2 + 1),
          ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i (ab.1, j) y) ^ 2 * Real.exp (2 * δ * y 1)) := by
      calc (∫⁻ y in endPeriod N,
            ENNReal.ofReal ((trigTailJet n (G i) ab y) ^ 2 * Real.exp (2 * δ * y 1)))
          ≤ ∫⁻ y in endPeriod N, ENNReal.ofReal C * ∑ j ∈ Finset.range (ab.2 + 1),
              ENNReal.ofReal ((G i (ab.1, j) y) ^ 2 * Real.exp (2 * δ * y 1)) :=
            lintegral_mono hpt
        _ = ENNReal.ofReal C * ∫⁻ y in endPeriod N, ∑ j ∈ Finset.range (ab.2 + 1),
              ENNReal.ofReal ((G i (ab.1, j) y) ^ 2 * Real.exp (2 * δ * y 1)) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal C * ∑ j ∈ Finset.range (ab.2 + 1),
              ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i (ab.1, j) y) ^ 2 * Real.exp (2 * δ * y 1)) := by
            congr 1
            refine lintegral_finset_sum' _ fun j hj => ?_
            have hjb : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hmeas := ((hG i (ab.1, j) (mem_multiIndices_iff.2 (by omega))).2.2.mono_measure
              (Seminorm.restrict_endPeriod_le N))
            have hexpc : Continuous (fun z : PlaneCoord => Real.exp (2 * δ * z 1)) :=
              Real.continuous_exp.comp (continuous_const.mul
                (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)
            exact ((hmeas.pow 2).mul hexpc.aestronglyMeasurable).aemeasurable.ennreal_ofReal
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.2 hterm))

/-! ### Carrier preservation and bounded linear multipliers on models -/

private theorem localSobolev_mulTrigAlong {X : FloerCylinderInput} {m : ℕ} (n : ℕ)
    {ξ : FloerAlong X} (hξ : X.IsLocalSobolev m ξ) :
    X.IsLocalSobolev m (mulTrigAlong n ξ) := by
  intro P
  let M : PlaneCoord → Matrix (Fin P.dim) (Fin P.dim) ℝ :=
    fun y => Matrix.diagonal (fun _ => trigWeight n y)
  have hM : ∀ r : ℕ, ContDiffOn ℝ r (fun y i j => M y i j) Set.univ := by
    intro r
    refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
    by_cases hij : i = j
    · subst hij
      simpa [M] using ((contDiff_trigWeight n).of_le (mod_cast le_top)).contDiffOn
    · simpa [M, hij] using (contDiffOn_const (c := (0 : ℝ)))
  have hrel : IsChartRelCompact P.region Set.univ := ⟨P.isCompact_closure, Set.subset_univ _⟩
  have hp : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩
  obtain ⟨_, _, hmul⟩ := ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.matrixMultiplier
    (Fin P.dim) Set.univ isOpen_univ M hM m 2 hp P.region P.isOpen_region hrel
  have hres := (hmul (P.expr ξ) (hξ P)).1
  have heq : (fun y => (M y).mulVec (P.expr ξ y)) = P.expr (mulTrigAlong n ξ) := by
    funext y i
    simp only [M, Matrix.mulVec_diagonal, FloerPatch.expr, mulTrigAlong, _root_.map_smul,
      Pi.smul_apply, smul_eq_mul]
  rwa [heq] at hres

private theorem mulTrigAlong_mem_sourceCarrier {x : FloerOperatorDatum}
    {c : FloerNormChoice x.raw} (hc : 2 ≤ c.cut) (n : ℕ)
    {ξ : PlaneCoord → x.raw.target.E} (hξ : ξ ∈ c.sourceCarrier) :
    mulTrigAlong n ξ ∈ c.sourceCarrier := by
  refine ⟨?_, localSobolev_mulTrigAlong n hξ.2.1, fun b => ?_⟩
  · filter_upwards [hξ.1] with y hy
    simp only [mulTrigAlong, trigWeight_periodic, hy]
  · have htail := isFloerTail_mul_trig n (hξ.2.2 b)
    obtain ⟨G, hG, hfin⟩ := htail
    refine ⟨G, fun i ab hab => ?_, hfin⟩
    have hagree : (fun y => trig n (y 1) * x.raw.tubeExpr b (c.tube b) ξ y i) =ᵐ[
        volume.restrict (endStrip c.cut)]
        fun y => x.raw.tubeExpr b (c.tube b) (mulTrigAlong n ξ) y i := by
      refine (ae_restrict_mem (Seminorm.isOpen_endStrip' c.cut).measurableSet).mono fun y hy => ?_
      have hy2 : 2 ≤ y 1 := le_trans hc hy.le
      simp only [FloerCylinderInput.tubeExpr, mulTrigAlong, _root_.map_smul, Pi.smul_apply,
        smul_eq_mul, trigWeight_reflectAt n b hy2]
      rfl
    refine ⟨?_, (hG i ab hab).2.1, (hG i ab hab).2.2⟩
    exact ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.word_congr_left
      hagree _ _ (hG i ab hab).1

private theorem mulTrigForms_mem_targetCarrier {x : FloerOperatorDatum}
    {c : FloerNormChoice x.raw} (hc : 2 ≤ c.cut) (n : ℕ)
    {η : PlaneCoord → (PlaneCoord →L[ℝ] x.raw.target.E)} (hη : η ∈ c.targetCarrier) :
    mulTrigForms n η ∈ c.targetCarrier := by
  refine ⟨?_, ?_, fun d => ?_⟩
  · filter_upwards [hη.1] with y hy
    simp only [mulTrigForms, trigWeight_periodic, hy]
  · filter_upwards [hη.2.1] with y hy v
    simp only [mulTrigForms, ContinuousLinearMap.smul_apply, hy v, _root_.map_smul, smul_neg]
  · refine ⟨localSobolev_mulTrigAlong n (hη.2.2 d).1, fun b => ?_⟩
    have htail := isFloerTail_mul_trig n ((hη.2.2 d).2 b)
    obtain ⟨G, hG, hfin⟩ := htail
    refine ⟨G, fun i ab hab => ?_, hfin⟩
    have hagree : (fun y => trig n (y 1) *
          x.raw.tubeExpr b (c.tube b) (fun y => η y (planeDir d)) y i) =ᵐ[
        volume.restrict (endStrip c.cut)]
        fun y => x.raw.tubeExpr b (c.tube b) (fun y => mulTrigForms n η y (planeDir d)) y i := by
      refine (ae_restrict_mem (Seminorm.isOpen_endStrip' c.cut).measurableSet).mono fun y hy => ?_
      have hy2 : 2 ≤ y 1 := le_trans hc hy.le
      simp only [FloerCylinderInput.tubeExpr, mulTrigForms, ContinuousLinearMap.smul_apply,
        _root_.map_smul, Pi.smul_apply, smul_eq_mul, trigWeight_reflectAt n b hy2]
      rfl
    refine ⟨?_, (hG i ab hab).2.1, (hG i ab hab).2.2⟩
    exact ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.word_congr_left
      hagree _ _ (hG i ab hab).1

private theorem eq_smul_of_tendsto_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℕ → E} {b c : E} {r : ℝ}
    (ha : Tendsto (fun j => a j - b) atTop (𝓝 0))
    (hb : Tendsto (fun j => r • a j - c) atTop (𝓝 0)) :
    r • b = c := by
  have h1 : Tendsto (fun j => r • (a j - b)) atTop (𝓝 0) := by
    simpa [smul_zero] using ha.const_smul r
  have h2 : Tendsto (fun j => r • (a j - b) - (r • a j - c)) atTop (𝓝 (0 - 0)) := h1.sub hb
  simp only [smul_sub, sub_sub_sub_cancel_left, sub_zero] at h2
  exact (sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h2)).symm

private theorem source_trig_continuous {x : FloerOperatorDatum}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (ms : FloerSourceModel x W) (n : ℕ) (T : W →ₗ[ℝ] W)
    (hT : ∀ w ξ, ms.rel w ξ → ms.rel (T w) (mulTrigAlong n ξ)) :
    Continuous T := by
  refine T.continuous_of_seq_closed_graph fun u w v hu hv => ?_
  choose ξs hξs using fun j => ms.isRealization.exists_rep (u j)
  obtain ⟨ξ, hξ⟩ := ms.isRealization.exists_rep w
  obtain ⟨ζ, hζ⟩ := ms.isRealization.exists_rep v
  have hts : Tendsto (fun j => ms.choice.sourceNorm (ξs j - ξ)) atTop (𝓝 0) := by
    have e : (fun j => ms.choice.sourceNorm (ξs j - ξ)) = fun j => ‖u j - w‖ := by
      funext j
      exact (ms.isRealization.norm_rep _ _ (FloerOperatorBound.source_sub ms (hξs j) hξ)).symm
    rw [e]; exact tendsto_iff_norm_sub_tendsto_zero.1 hu
  have htt : Tendsto (fun j => ms.choice.sourceNorm
      ((mulTrigAlong n (ξs j) : FloerAlong x.raw) - ζ)) atTop (𝓝 0) := by
    have e : (fun j => ms.choice.sourceNorm
        ((mulTrigAlong n (ξs j) : FloerAlong x.raw) - ζ)) = fun j => ‖T (u j) - v‖ := by
      funext j
      exact (ms.isRealization.norm_rep _ _
        (FloerOperatorBound.source_sub ms (hT _ _ (hξs j)) hζ)).symm
    rw [e]; exact tendsto_iff_norm_sub_tendsto_zero.1 hv
  have hev : ∀ j : ℕ, ∀ᶠ m in atTop,
      ms.choice.sourceNorm (ξs m - ξ) ≤ (1 / 2 : ℝ) ^ j ∧
      ms.choice.sourceNorm ((mulTrigAlong n (ξs m) : FloerAlong x.raw) - ζ) ≤ (1 / 2 : ℝ) ^ j := by
    intro j
    have hpos : (0 : ℝ) < (1 / 2) ^ j := by positivity
    filter_upwards [hts.eventually (Iic_mem_nhds hpos), htt.eventually (Iic_mem_nhds hpos)]
      with m a b
    exact ⟨a, b⟩
  obtain ⟨φ, _, hφ⟩ := extraction_forall_of_eventually hev
  have ha' := (Seminorm.alongSeminorm x ms.choice x.raw.k).2.2.2
    (fun j => ξs (φ j) - ξ)
    (fun j => ms.isRealization.rep_mem _ _ (FloerOperatorBound.source_sub ms (hξs (φ j)) hξ))
    (fun j => (hφ j).1)
  have hb' := (Seminorm.alongSeminorm x ms.choice x.raw.k).2.2.2
    (fun j => (mulTrigAlong n (ξs (φ j)) : FloerAlong x.raw) - ζ)
    (fun j => ms.isRealization.rep_mem _ _ (FloerOperatorBound.source_sub ms (hT _ _ (hξs (φ j))) hζ))
    (fun j => (hφ j).2)
  have hae : AEEqOnPlane (mulTrigAlong n ξ) ζ := by
    let ξs' : ℕ → PlaneCoord → x.raw.target.E := ξs
    let ξ' : PlaneCoord → x.raw.target.E := ξ
    let ζ' : PlaneCoord → x.raw.target.E := ζ
    filter_upwards [ha', hb'] with y hay hby
    change Tendsto (fun j => ξs' (φ j) y - ξ' y) atTop (𝓝 (0 : x.raw.target.E)) at hay
    change Tendsto (fun j => trigWeight n y • ξs' (φ j) y - ζ' y)
      atTop (𝓝 (0 : x.raw.target.E)) at hby
    exact eq_smul_of_tendsto_zero hay hby
  exact ms.isRealization.unique _ _ _ hζ
    (ms.ae_rep (T w) _ _ (hT _ _ hξ) hae (ms.isRealization.rep_mem _ _ hζ))

private theorem target_trig_continuous {x : FloerOperatorDatum}
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (mt : FloerTargetModel x Y) (n : ℕ) (T : Y →ₗ[ℝ] Y)
    (hT : ∀ w η, mt.rel w η → mt.rel (T w) (mulTrigForms n η)) :
    Continuous T := by
  refine T.continuous_of_seq_closed_graph fun u w v hu hv => ?_
  choose ηs hηs using fun j => mt.isRealization.exists_rep (u j)
  obtain ⟨η, hη⟩ := mt.isRealization.exists_rep w
  obtain ⟨ζ, hζ⟩ := mt.isRealization.exists_rep v
  let ζs : ℕ → FloerForms x.raw := fun j => (mulTrigForms n (ηs j) : FloerForms x.raw) - ζ
  have hts : Tendsto (fun j => mt.choice.targetNorm (ηs j - η)) atTop (𝓝 0) := by
    have e : (fun j => mt.choice.targetNorm (ηs j - η)) = fun j => ‖u j - w‖ := by
      funext j
      exact (mt.isRealization.norm_rep _ _ (FloerOperatorBound.target_sub mt (hηs j) hη)).symm
    rw [e]; exact tendsto_iff_norm_sub_tendsto_zero.1 hu
  have htt : Tendsto (fun j => mt.choice.targetNorm (ζs j)) atTop (𝓝 0) := by
    have e : (fun j => mt.choice.targetNorm (ζs j)) = fun j => ‖T (u j) - v‖ := by
      funext j
      exact (mt.isRealization.norm_rep _ _
        (FloerOperatorBound.target_sub mt (hT _ _ (hηs j)) hζ)).symm
    rw [e]; exact tendsto_iff_norm_sub_tendsto_zero.1 hv
  have hev : ∀ j : ℕ, ∀ᶠ m in atTop,
      mt.choice.targetNorm (ηs m - η) ≤ (1 / 2 : ℝ) ^ j ∧
      mt.choice.targetNorm (ζs m) ≤ (1 / 2 : ℝ) ^ j := by
    intro j
    have hpos : (0 : ℝ) < (1 / 2) ^ j := by positivity
    filter_upwards [hts.eventually (Iic_mem_nhds hpos), htt.eventually (Iic_mem_nhds hpos)]
      with m a b
    exact ⟨a, b⟩
  obtain ⟨φ, _, hφ⟩ := extraction_forall_of_eventually hev
  have hcomp_ae : ∀ d : Fin 2, ∀ᵐ y : PlaneCoord,
      (mulTrigForms n η) y (planeDir d) = ζ y (planeDir d) := by
    intro d
    have ha_mem : ∀ j, (ηs (φ j) - η) ∈ mt.choice.targetCarrier := fun j =>
      mt.isRealization.rep_mem _ _ (FloerOperatorBound.target_sub mt (hηs (φ j)) hη)
    have ha' := (Seminorm.alongSeminorm x mt.choice (x.raw.k - 1)).2.2.2
      (fun j y => (ηs (φ j) - η) y (planeDir d))
      (fun j => (FloerModels.mem_targetCarrier_iff.1 (ha_mem j)).2.2 d)
      (fun j => (FloerModels.targetNorm_component mt.choice (ηs (φ j) - η) d).trans (hφ j).1)
    have hb_mem : ∀ j, ζs (φ j) ∈ mt.choice.targetCarrier := fun j =>
      mt.isRealization.rep_mem _ _ (FloerOperatorBound.target_sub mt (hT _ _ (hηs (φ j))) hζ)
    have hb' := (Seminorm.alongSeminorm x mt.choice (x.raw.k - 1)).2.2.2
      (fun j y => ζs (φ j) y (planeDir d))
      (fun j => (FloerModels.mem_targetCarrier_iff.1 (hb_mem j)).2.2 d)
      (fun j => (FloerModels.targetNorm_component mt.choice (ζs (φ j)) d).trans (hφ j).2)
    filter_upwards [ha', hb'] with y hay hby
    exact eq_smul_of_tendsto_zero hay hby
  have hae : AEEqOnPlane (mulTrigForms n η) ζ := by
    filter_upwards [hcomp_ae 0, hcomp_ae 1] with y h0 h1
    refine ContinuousLinearMap.ext fun v => ?_
    have hv' : v = v 0 • planeDir 0 + v 1 • planeDir 1 := by
      ext i; fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply]
    rw [hv', map_add, map_add, _root_.map_smul, _root_.map_smul, _root_.map_smul, _root_.map_smul,
      h0, h1]
  exact mt.isRealization.unique _ _ _ hζ
    (mt.ae_rep (T w) _ _ (hT _ _ hη) hae (mt.isRealization.rep_mem _ _ hζ))

private theorem source_trig_clm_canon {x : FloerOperatorDatum}
    {c : FloerNormChoice x.raw} (hc : 2 ≤ c.cut) (n : ℕ)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (ms : FloerSourceModel x W) (hms : ms.choice = c) :
    ∃ M : W →L[ℝ] W, ∀ w ξ, ms.rel w ξ → ms.rel (M w) (mulTrigAlong n ξ) := by
  have fwd : ∀ w : W, ∃ v : W, ∃ ξ, ms.rel w ξ ∧ ms.rel v (mulTrigAlong n ξ) := by
    intro w
    obtain ⟨ξ, hξ⟩ := ms.isRealization.exists_rep w
    have hm : ξ ∈ c.sourceCarrier := hms ▸ ms.isRealization.rep_mem _ _ hξ
    have hm' : mulTrigAlong n ξ ∈ ms.choice.sourceCarrier :=
      hms ▸ mulTrigAlong_mem_sourceCarrier hc n hm
    obtain ⟨v, hv⟩ := ms.isRealization.surj _ hm'
    exact ⟨v, ξ, hξ, hv⟩
  choose f hf using fwd
  have hf_rep : ∀ w ξ, ms.rel w ξ → ms.rel (f w) (mulTrigAlong n ξ) := by
    intro w ξ hξ
    obtain ⟨ξ₀, hξ₀, hv₀⟩ := hf w
    have hae : ∀ᵐ y : PlaneCoord, ξ₀ y = ξ y := FloerOperatorBound.source_rep_ae ms hξ₀ hξ
    have hm' : mulTrigAlong n ξ ∈ ms.choice.sourceCarrier :=
      hms ▸ mulTrigAlong_mem_sourceCarrier hc n (hms ▸ ms.isRealization.rep_mem _ _ hξ)
    exact ms.ae_rep (f w) _ _ hv₀ (hae.mono fun y hy => by simp [mulTrigAlong, hy]) hm'
  let L : W →ₗ[ℝ] W :=
    { toFun := f
      map_add' := fun w w' => by
        obtain ⟨ξ, hξ⟩ := ms.isRealization.exists_rep w
        obtain ⟨ξ', hξ'⟩ := ms.isRealization.exists_rep w'
        have h1 := hf_rep _ _ (ms.isRealization.rel_add _ _ _ _ hξ hξ')
        have hlin : mulTrigAlong n (ξ + ξ') = mulTrigAlong n ξ + mulTrigAlong n ξ' := by
          funext y; simp [mulTrigAlong, smul_add]
        rw [hlin] at h1
        exact ms.isRealization.unique _ _ _ h1
          (ms.isRealization.rel_add _ _ _ _ (hf_rep _ _ hξ) (hf_rep _ _ hξ'))
      map_smul' := fun r w => by
        obtain ⟨ξ, hξ⟩ := ms.isRealization.exists_rep w
        have h1 := hf_rep _ _ (ms.isRealization.rel_smul r _ _ hξ)
        have hsm : mulTrigAlong n (r • ξ) = r • mulTrigAlong n ξ := by
          funext y; exact smul_comm (trigWeight n y) r (ξ y)
        rw [hsm] at h1
        exact ms.isRealization.unique _ _ _ h1
          (ms.isRealization.rel_smul r _ _ (hf_rep _ _ hξ)) }
  exact ⟨{ toLinearMap := L, cont := source_trig_continuous ms n L hf_rep }, hf_rep⟩

private theorem target_trig_clm_canon {x : FloerOperatorDatum}
    {c : FloerNormChoice x.raw} (hc : 2 ≤ c.cut) (n : ℕ)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (mt : FloerTargetModel x Y) (hmt : mt.choice = c) :
    ∃ N : Y →L[ℝ] Y, ∀ w η, mt.rel w η → mt.rel (N w) (mulTrigForms n η) := by
  have fwd : ∀ w : Y, ∃ v : Y, ∃ η, mt.rel w η ∧ mt.rel v (mulTrigForms n η) := by
    intro w
    obtain ⟨η, hη⟩ := mt.isRealization.exists_rep w
    have hm : η ∈ c.targetCarrier := hmt ▸ mt.isRealization.rep_mem _ _ hη
    have hm' : mulTrigForms n η ∈ mt.choice.targetCarrier :=
      hmt ▸ mulTrigForms_mem_targetCarrier hc n hm
    obtain ⟨v, hv⟩ := mt.isRealization.surj _ hm'
    exact ⟨v, η, hη, hv⟩
  choose f hf using fwd
  have hf_rep : ∀ w η, mt.rel w η → mt.rel (f w) (mulTrigForms n η) := by
    intro w η hη
    obtain ⟨η₀, hη₀, hv₀⟩ := hf w
    have hae : ∀ᵐ y : PlaneCoord, η₀ y = η y := FloerOperatorBound.target_rep_ae mt hη₀ hη
    have hm' : mulTrigForms n η ∈ mt.choice.targetCarrier :=
      hmt ▸ mulTrigForms_mem_targetCarrier hc n (hmt ▸ mt.isRealization.rep_mem _ _ hη)
    exact mt.ae_rep (f w) _ _ hv₀ (hae.mono fun y hy => by simp [mulTrigForms, hy]) hm'
  let L : Y →ₗ[ℝ] Y :=
    { toFun := f
      map_add' := fun w w' => by
        obtain ⟨η, hη⟩ := mt.isRealization.exists_rep w
        obtain ⟨η', hη'⟩ := mt.isRealization.exists_rep w'
        have h1 := hf_rep _ _ (mt.isRealization.rel_add _ _ _ _ hη hη')
        have hlin : mulTrigForms n (η + η') = mulTrigForms n η + mulTrigForms n η' := by
          funext y; simp [mulTrigForms, smul_add]
        rw [hlin] at h1
        exact mt.isRealization.unique _ _ _ h1
          (mt.isRealization.rel_add _ _ _ _ (hf_rep _ _ hη) (hf_rep _ _ hη'))
      map_smul' := fun r w => by
        obtain ⟨η, hη⟩ := mt.isRealization.exists_rep w
        have h1 := hf_rep _ _ (mt.isRealization.rel_smul r _ _ hη)
        have hsm : mulTrigForms n (r • η) = r • mulTrigForms n η := by
          funext y; exact smul_comm (trigWeight n y) r (η y)
        rw [hsm] at h1
        exact mt.isRealization.unique _ _ _ h1
          (mt.isRealization.rel_smul r _ _ (hf_rep _ _ hη)) }
  exact ⟨{ toLinearMap := L, cont := target_trig_continuous mt n L hf_rep }, hf_rep⟩

/-- Bounded linear endomorphism realizing pointwise multiplication by `trigWeight n` on any
complete source model. -/
theorem source_trig_clm {x : FloerOperatorDatum} (n : ℕ)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (ms : FloerSourceModel x W) :
    ∃ M : W →L[ℝ] W, ∀ w ξ, ms.rel w ξ → ms.rel (M w) (mulTrigAlong n ξ) := by
  obtain ⟨c, hc⟩ := exists_choice_ge_two x
  obtain ⟨W', instWg, instWs, hWc, ms', hms'⟩ := FloerModels.proved.1 x c
  letI := instWg; letI := instWs; letI := hWc
  obtain ⟨e, he, _⟩ := FloerModels.proved.2.2.1 x W W' ms ms'
  obtain ⟨e_inv, he_inv, _⟩ := FloerModels.proved.2.2.1 x W' W ms' ms
  obtain ⟨M', hM'⟩ := source_trig_clm_canon hc n ms' hms'
  refine ⟨e_inv.toContinuousLinearMap.comp (M'.comp e.toContinuousLinearMap), fun w ξ hξ => ?_⟩
  exact he_inv _ _ (hM' _ _ (he _ _ hξ))

/-- Bounded linear endomorphism realizing pointwise multiplication by `trigWeight n` on any
complete target model. -/
theorem target_trig_clm {x : FloerOperatorDatum} (n : ℕ)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (mt : FloerTargetModel x Y) :
    ∃ N : Y →L[ℝ] Y, ∀ w η, mt.rel w η → mt.rel (N w) (mulTrigForms n η) := by
  obtain ⟨c, hc⟩ := exists_choice_ge_two x
  obtain ⟨Y', instYg, instYs, hYc, mt', hmt'⟩ := FloerModels.proved.2.1 x c
  letI := instYg; letI := instYs; letI := hYc
  obtain ⟨e, he, _⟩ := FloerModels.proved.2.2.2 x Y Y' mt mt'
  obtain ⟨e_inv, he_inv, _⟩ := FloerModels.proved.2.2.2 x Y' Y mt' mt
  obtain ⟨N', hN'⟩ := target_trig_clm_canon hc n mt' hmt'
  refine ⟨e_inv.toContinuousLinearMap.comp (N'.comp e.toContinuousLinearMap), fun w η hη => ?_⟩
  exact he_inv _ _ (hN' _ _ (he _ _ hη))

/-! ### Exact weight-commutator identity via `trigWeight 0` and `trigWeight 1` -/

private theorem principalValue_smul_add {F : FloerCylinderInput} (C : FloerConnectionData F)
    (a : F.target.M) (z : ℝ × ℝ) (c : ℝ) (ξ : F.target.E)
    (D dD L : (ℝ × ℝ) →L[ℝ] F.target.E) (v : ℝ × ℝ) :
    floerPrincipalValue C .trajectory a z (c • ξ) D (c • dD + L) v =
      c • floerPrincipalValue C .trajectory a z ξ D dD v +
        cylinderProject (F.complexAt z.2 a (F.localMap a z)) L v := by
  have hten : ∀ w, floerPrincipalTensor C .trajectory a z (F.localMap a z) (c • ξ) D (c • dD + L) w =
      c • floerPrincipalTensor C .trajectory a z (F.localMap a z) ξ D dD w + L w := by
    intro w
    rw [floerPrincipalTensor_apply, floerPrincipalTensor_apply]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, _root_.map_smul,
      smul_add]
    rw [smul_comm (w.1) c, smul_comm (FloerHamiltonianConvention.trajectory.coeff) c]
    abel
  unfold floerPrincipalValue cylinderProject
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, hten, map_add, _root_.map_smul, smul_add]
  module

/-- Pointwise a.e. commutator formula expressing `mulForms (-α) (D (mulAlong α ξ))` in terms of
`D ξ`, `D (mulTrigAlong 0 ξ)`, and `D (mulTrigAlong 1 ξ)` for any `α : ℝ` (including `α = 0`). -/
theorem weakEquation_trig_commutator {X : FloerCylinderInput}
    (C : FloerConnectionData X) {ξ : FloerAlong X} {η η₀ η₁ η_α : FloerForms X} (α : ℝ)
    (h : FloerWeakEquation C .trajectory ξ η)
    (h0 : FloerWeakEquation C .trajectory (mulTrigAlong 0 ξ) η₀)
    (h1 : FloerWeakEquation C .trajectory (mulTrigAlong 1 ξ) η₁)
    (hα : FloerWeakEquation C .trajectory (mulAlong α ξ) η_α) :
    ∀ᵐ y : PlaneCoord,
      mulForms (-α) η_α y =
        η y + α • (trigWeight 1 y • (η₀ y - trigWeight 0 y • η y) -
          trigWeight 0 y • (η₁ y - trigWeight 1 y • η y)) := by
  have key : ∀ P : FloerPatch X, ∀ᵐ y : PlaneCoord, y ∈ P.region →
      mulForms (-α) η_α y =
        η y + α • (trigWeight 1 y • (η₀ y - trigWeight 0 y • η y) -
          trigWeight 0 y • (η₁ y - trigWeight 1 y • η y)) := by
    intro P
    obtain ⟨U, V, hj⟩ := (h P).1
    have hV_smooth : ∀ (a da : PlaneCoord → ℝ) (_ha : ContDiff ℝ ∞ a)
        (_hda : ∀ y d, fderiv ℝ a y (planeDir d) = if d = 1 then da y else 0),
        P.IsFirstJet (fun y => a y • ξ y) U
          (fun d y => a y • V d y + (if d = 1 then da y • P.vCoord ξ y else 0)) := by
      intro a da ha hda
      refine ⟨hj.1, fun d i => ?_⟩
      have hd := weakDeriv_mul_smooth P.isOpen_region ha (hj.2 d i)
      refine weakDeriv_congr_both P.isOpen_region
        (Eventually.of_forall fun y => by simp [FloerPatch.vCoord, _root_.map_smul])
        (Eventually.of_forall fun y => ?_) hd
      rw [hda y d]
      split_ifs with hd1 <;> simp [hd1, map_add, _root_.map_smul]
    have hda_exp : ∀ y d, fderiv ℝ (expWeight α) y (planeDir d) =
        if d = 1 then α * deriv absSmooth (y 1) * expWeight α y else 0 := by
      intro y d
      rw [(hasFDerivAt_expWeight α y).fderiv]
      fin_cases d <;> simp [planeDir, EuclideanSpace.single_apply]
    have hda_tr0 : ∀ y d, fderiv ℝ (trigWeight 0) y (planeDir d) =
        if d = 1 then deriv absSmooth (y 1) * trigWeight 1 y else 0 := by
      intro y d
      rw [(hasFDerivAt_trigWeight 0 y).fderiv]
      fin_cases d <;> simp [planeDir, EuclideanSpace.single_apply]
    have hda_tr1 : ∀ y d, fderiv ℝ (trigWeight 1) y (planeDir d) =
        if d = 1 then -(deriv absSmooth (y 1) * trigWeight 0 y) else 0 := by
      intro y d
      rw [(hasFDerivAt_trigWeight 1 y).fderiv]
      fin_cases d <;> simp [planeDir, EuclideanSpace.single_apply, trigWeight_two]
    have hf := (h P).2 U V hj
    have hf0 := (h0 P).2 U _ (hV_smooth (trigWeight 0) (fun y => deriv absSmooth (y 1) * trigWeight 1 y)
      (contDiff_trigWeight 0) hda_tr0)
    have hf1 := (h1 P).2 U _ (hV_smooth (trigWeight 1) (fun y => -(deriv absSmooth (y 1) * trigWeight 0 y))
      (contDiff_trigWeight 1) hda_tr1)
    have hfα := (hα P).2 U _ (hV_smooth (expWeight α)
      (fun y => α * deriv absSmooth (y 1) * expWeight α y) (contDiff_expWeight α) hda_exp)
    refine (ae_restrict_iff' P.isOpen_region.measurableSet).1 ?_
    filter_upwards [hf, hf0, hf1, hfα, ae_restrict_mem P.isOpen_region.measurableSet]
      with y hy hy0 hy1 hyα hyP
    have hm : X.liftMap y ∈ (chartAt X.target.B P.base).source := by
      have h' : X.liftMap y ∈ (extChartAt X.target.I P.base).source := P.inPatch (subset_closure hyP)
      rwa [extChartAt_source] at h'
    have inj := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.fromCoords_toCoords
      X P.base hm
    refine ContinuousLinearMap.ext fun v => ?_
    let S0 : (ℝ × ℝ) →L[ℝ] X.target.E :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv absSmooth (y 1) • P.vCoord ξ y)
    let Bv : X.target.E :=
      cylinderProject (X.complexAt (floerTS y).2 P.base (X.localMap P.base (floerTS y))) S0 (floerTS v)
    have hcyl_smul : ∀ c : ℝ,
        cylinderProject (X.complexAt (floerTS y).2 P.base (X.localMap P.base (floerTS y)))
          (c • S0) (floerTS v) = c • Bv := by
      intro c
      unfold Bv cylinderProject
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.comp_apply, _root_.map_smul, smul_add]
      module
    have hcol : ∀ (a c : ℝ) (fa : PlaneCoord → ℝ) (fc : PlaneCoord → ℝ),
        fa y = a → fc y = c * deriv absSmooth (y 1) →
        FloerColumns.atPoint (F := X)
          (fun d z => fa z • V d z + (if d = 1 then fc z • P.vCoord ξ z else 0)) y =
        a • FloerColumns.atPoint (F := X) V y + c • S0 := by
      intro a c fa fc hfa hfc
      refine ContinuousLinearMap.ext fun w => ?_
      simp only [FloerColumns.atPoint, S0, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, add_zero, hfa, hfc]
      module
    have heq0 : X.toCoords P.base (X.liftMap y) (η₀ y v) =
        trigWeight 0 y • X.toCoords P.base (X.liftMap y) (η y v) + trigWeight 1 y • Bv := by
      have hvc : P.vCoord (mulTrigAlong 0 ξ) y = trigWeight 0 y • P.vCoord ξ y := by
        simp [FloerPatch.vCoord, mulTrigAlong, _root_.map_smul]
      rw [hy0 v, hvc, hcol (trigWeight 0 y) (trigWeight 1 y) _ _ rfl (mul_comm _ _),
        principalValue_smul_add, ← hy v, hcyl_smul]
    have heq1 : X.toCoords P.base (X.liftMap y) (η₁ y v) =
        trigWeight 1 y • X.toCoords P.base (X.liftMap y) (η y v) + (-trigWeight 0 y) • Bv := by
      have hvc : P.vCoord (mulTrigAlong 1 ξ) y = trigWeight 1 y • P.vCoord ξ y := by
        simp [FloerPatch.vCoord, mulTrigAlong, _root_.map_smul]
      rw [hy1 v, hvc, hcol (trigWeight 1 y) (-trigWeight 0 y) _ _ rfl (by ring),
        principalValue_smul_add, ← hy v, hcyl_smul]
    have heqα : X.toCoords P.base (X.liftMap y) (mulForms (-α) η_α y v) =
        X.toCoords P.base (X.liftMap y) (η y v) + α • Bv := by
      have hvc : P.vCoord (mulAlong α ξ) y = expWeight α y • P.vCoord ξ y := by
        simp [FloerPatch.vCoord, mulAlong, _root_.map_smul]
      have h1' : X.toCoords P.base (X.liftMap y) (mulForms (-α) η_α y v) =
          expWeight (-α) y • X.toCoords P.base (X.liftMap y) (η_α y v) := by
        simp [mulForms, _root_.map_smul]
      rw [h1', hyα v, hvc, hcol (expWeight α y) (α * expWeight α y) _ _ rfl (by ring),
        principalValue_smul_add, ← hy v, hcyl_smul, smul_add, smul_smul, smul_smul]
      have hm1 : expWeight (-α) y * expWeight α y = 1 := by
        rw [mul_comm, expWeight_mul_neg]
      have hm2 : expWeight (-α) y * (α * expWeight α y) = α := by
        calc expWeight (-α) y * (α * expWeight α y)
            = α * (expWeight α y * expWeight (-α) y) := by ring
          _ = α * 1 := by rw [expWeight_mul_neg]
          _ = α := mul_one _
      rw [hm1, hm2, one_smul]
    have hto : X.toCoords P.base (X.liftMap y) (mulForms (-α) η_α y v) =
        X.toCoords P.base (X.liftMap y)
          ((η y + α • (trigWeight 1 y • (η₀ y - trigWeight 0 y • η y) -
            trigWeight 0 y • (η₁ y - trigWeight 1 y • η y))) v) := by
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sub_apply, map_add, _root_.map_smul, map_sub]
      rw [heqα, heq0, heq1]
      have hsub0 : trigWeight 0 y • X.toCoords P.base (X.liftMap y) (η y v) + trigWeight 1 y • Bv -
          trigWeight 0 y • X.toCoords P.base (X.liftMap y) (η y v) = trigWeight 1 y • Bv := by abel
      have hsub1 : trigWeight 1 y • X.toCoords P.base (X.liftMap y) (η y v) + (-trigWeight 0 y) • Bv -
          trigWeight 1 y • X.toCoords P.base (X.liftMap y) (η y v) = (-trigWeight 0 y) • Bv := by abel
      rw [hsub0, hsub1, smul_smul, smul_smul, mul_neg, neg_smul, sub_neg_eq_add, ← add_smul]
      have hcomb : trigWeight 1 y * trigWeight 1 y + trigWeight 0 y * trigWeight 0 y = 1 := by
        have hsq := trigWeight_sq_add y
        nlinarith [sq (trigWeight 0 y), sq (trigWeight 1 y)]
      rw [hcomb, one_smul]
    have e2 := congrArg (X.fromCoords P.base (extChartAt X.target.I P.base (X.liftMap y))) hto
    exact (inj _).symm.trans (e2.trans (inj _))
  choose Q hQ _ using FloerBridge.exists_patch X
  haveI : SecondCountableTopology PlaneCoord :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isInducing.secondCountableTopology
  obtain ⟨t, ht, htu⟩ := TopologicalSpace.isOpen_iUnion_countable (fun y => (Q y).region)
    (fun y => (Q y).isOpen_region)
  have h2' : ∀ᵐ z : PlaneCoord, ∀ y ∈ t, z ∈ (Q y).region →
      mulForms (-α) η_α z =
        η z + α • (trigWeight 1 z • (η₀ z - trigWeight 0 z • η z) -
          trigWeight 0 z • (η₁ z - trigWeight 1 z • η z)) :=
    (ae_ball_iff ht).2 fun y _ => key (Q y)
  filter_upwards [h2'] with z hz
  have hm : z ∈ ⋃ y ∈ t, (Q y).region := by
    rw [htu]
    exact mem_iUnion.2 ⟨z, hQ z⟩
  obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hm
  exact hz y hy hzy

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.WeightLower
end
