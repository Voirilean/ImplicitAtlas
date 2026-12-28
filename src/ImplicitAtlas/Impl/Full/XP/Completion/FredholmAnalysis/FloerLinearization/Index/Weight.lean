import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index.LocalConst
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.MatrixMultiplier.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Exponential weight invariance of the Floer Fredholm index

If `0 < δ₁ ≤ δ₂` and `P.admissible k δ₂` and `u.weighted k δ₂`, then the Floer linearizations
at weights `δ₁` and `δ₂` have the same Fredholm index.

## Proof via exact affine conjugation

Choose a smooth function `ρ : ℝ → ℝ` with `ρ s = s` for `s ≥ 2` and `ρ s = -s` for `s ≤ -2`,
and set `φ α y = exp (α * ρ (y 1))`.  On any `FloerNormChoice` with `cut ≥ 2`, multiplication
by `φ (t - δ₁)` maps the `δ = t` weighted source/target carriers bijectively onto the `δ = δ₁`
carriers (since `φ α (reflectAt b y) = exp (α * y 1)` for `y 1 ≥ 2`, so the 1D Leibniz rule
matches `e^{2 (t - δ₁) s} * e^{2 δ₁ s} = e^{2 t s}` on both ends).  By the closed graph theorem
this induces Banach isomorphisms `M_t : W_t ≃L[ℝ] W₁` and `N_t : Y_t ≃L[ℝ] Y₁`.

Conjugating `D_t` to `B_t = N_t ∘ D_t ∘ M_t⁻¹ : W₁ →L[ℝ] Y₁` yields an affine family in `t`:
`B_t = (1 - s) • D₁ + s • B_{δ₂}` where `s = (t - δ₁) / (δ₂ - δ₁)`.  Since `B_t` is conjugate
to the Fredholm operator `D_t` for every `t ∈ [δ₁, δ₂]`, local constancy of the Fredholm index
along `[0, 1]` gives `operatorIndex D₁ = operatorIndex B_{δ₂} = operatorIndex D₂`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped Manifold ContDiff ENNReal

/-! ### Smooth weight function `φ α y = exp (α * ρ (y 1))` -/

/-- A smooth function `ρ : ℝ → ℝ` agreeing with `|s|` for `|s| ≥ 2`. -/
def absSmooth (s : ℝ) : ℝ :=
  Real.smoothTransition (s - 1) * s + Real.smoothTransition (-s - 1) * (-s)

theorem contDiff_absSmooth : ContDiff ℝ ∞ absSmooth := by
  unfold absSmooth
  have h1 : ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition (s - 1)) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have h2 : ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition (-s - 1)) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.neg.sub contDiff_const)
  exact (h1.mul contDiff_id).add (h2.mul contDiff_id.neg)

theorem absSmooth_of_two_le {s : ℝ} (hs : 2 ≤ s) : absSmooth s = s := by
  unfold absSmooth
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem absSmooth_of_le_neg_two {s : ℝ} (hs : s ≤ -2) : absSmooth s = -s := by
  unfold absSmooth
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The exponential conjugation weight `φ α y = exp (α * ρ (y 1))`. -/
def expWeight (α : ℝ) (y : PlaneCoord) : ℝ :=
  Real.exp (α * absSmooth (y 1))

theorem contDiff_expWeight (α : ℝ) : ContDiff ℝ ∞ (expWeight α) := by
  unfold expWeight
  have h1 : ContDiff ℝ ∞ (fun y : PlaneCoord => y 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
  exact Real.contDiff_exp.comp (contDiff_const.mul (contDiff_absSmooth.comp h1))

theorem expWeight_periodic (α : ℝ) (y : PlaneCoord) :
    expWeight α (y + planeDir 0) = expWeight α y := by
  unfold expWeight
  have h1 : (y + planeDir 0) 1 = y 1 := by
    simp [planeDir, EuclideanSpace.single_apply]
  rw [h1]

theorem expWeight_mul_neg (α : ℝ) (y : PlaneCoord) :
    expWeight α y * expWeight (-α) y = 1 := by
  unfold expWeight
  rw [← Real.exp_add]
  have : α * absSmooth (y 1) + -α * absSmooth (y 1) = 0 := by ring
  rw [this, Real.exp_zero]

theorem expWeight_reflectAt (α : ℝ) (b : Bool) {y : PlaneCoord} (hy : 2 ≤ y 1) :
    expWeight α (reflectAt b y) = Real.exp (α * y 1) := by
  unfold expWeight
  cases b with
  | true =>
    change Real.exp (α * absSmooth (y 1)) = Real.exp (α * y 1)
    rw [absSmooth_of_two_le hy]
  | false =>
    rw [Seminorm.reflectAt_apply_one, absSmooth_of_le_neg_two (by linarith), neg_neg]

theorem hasFDerivAt_expWeight (α : ℝ) (y : PlaneCoord) :
    HasFDerivAt (expWeight α)
      ((α * deriv absSmooth (y 1) * expWeight α y) •
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ)) y := by
  have hρ : HasDerivAt absSmooth (deriv absSmooth (y 1)) (y 1) :=
    (contDiff_absSmooth.differentiable (by simp) (y 1)).hasDerivAt
  have h1 : HasFDerivAt (fun z : PlaneCoord => z 1)
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ) y :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).hasFDerivAt
  have hcomp : HasFDerivAt (fun z : PlaneCoord => α * absSmooth (z 1))
      ((α * deriv absSmooth (y 1)) • (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ)) y := by
    have := (hρ.const_mul α).hasFDerivAt.comp y h1
    convert this using 1
    ext v
    simp [mul_comm, mul_left_comm, mul_assoc]
  have hexp := (Real.hasDerivAt_exp (α * absSmooth (y 1))).hasFDerivAt.comp y hcomp
  convert hexp using 1
  ext v
  simp [expWeight, mul_comm, mul_left_comm, mul_assoc]

/-! ### Weak derivative product rule with a smooth function -/

private theorem locallyIntegrableOn_continuous_mul {U : Set PlaneCoord} {a f : PlaneCoord → ℝ}
    (ha : Continuous a) (hf : LocallyIntegrableOn f U volume) :
    LocallyIntegrableOn (fun y => a y * f y) U volume := by
  intro x hx
  obtain ⟨s, hs, hint⟩ := hf x hx
  let t : Set PlaneCoord := {y | ‖a y‖ ≤ ‖a x‖ + 1}
  have ht : t ∈ 𝓝 x := ha.continuousAt.norm.eventually (Iic_mem_nhds (lt_add_one _))
  refine ⟨s ∩ t, Filter.inter_mem hs (nhdsWithin_le_nhds ht), ?_⟩
  have hmeas : MeasurableSet t := isClosed_le ha.norm continuous_const |>.measurableSet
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
    rw [this]
    rfl
  have h0 : ∀ y, y ∉ tsupport φ → φ y = 0 := fun y hy => image_eq_zero_of_nmem_tsupport hy
  have i1 : IntegrableOn (fun y => (a y * f y) * fderiv ℝ φ y v) U volume :=
    Seminorm.integrableOn_mul_test hU hloc1 hdφc hφ.2.1 hφ.2.2 hd0
  have i2 : IntegrableOn (fun y => (fderiv ℝ a y v * f y) * φ y) U volume :=
    Seminorm.integrableOn_mul_test hU
      (locallyIntegrableOn_continuous_mul hda hfg.1)
      hφ1.continuous hφ.2.1 hφ.2.2 h0
  have i3 : IntegrableOn (fun y => (a y * g y) * φ y) U volume :=
    Seminorm.integrableOn_mul_test hU
      (locallyIntegrableOn_continuous_mul ha.continuous hfg.2.1)
      hφ1.continuous hφ.2.1 hφ.2.2 h0
  have hlhs : (∫ y in U, f y * fderiv ℝ (fun z => a z * φ z) y v) =
      (∫ y in U, (a y * f y) * fderiv ℝ φ y v) +
      (∫ y in U, (fderiv ℝ a y v * f y) * φ y) := by
    rw [← integral_add i1 i2]
    refine setIntegral_congr_fun hU.measurableSet fun y _ => ?_
    rw [hfderiv y]
    ring
  have hrhs : (∫ y in U, g y * (a y * φ y)) = ∫ y in U, (a y * g y) * φ y := by
    refine setIntegral_congr_fun hU.measurableSet fun y _ => ?_
    ring
  rw [hlhs, hrhs] at hstep
  have hadd : (∫ y in U, (a y * g y + fderiv ℝ a y v * f y) * φ y) =
      (∫ y in U, (a y * g y) * φ y) + (∫ y in U, (fderiv ℝ a y v * f y) * φ y) := by
    rw [← integral_add i3 i2]
    refine setIntegral_congr_fun hU.measurableSet fun y _ => ?_
    ring
  rw [hadd]
  linarith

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
  | empty =>
    simpa using Seminorm.weakDeriv_zero U v
  | insert ha ih =>
    rename_i a s
    simp only [Finset.sum_insert ha]
    exact Seminorm.weakDeriv_add hU (h a (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-! ### Exponential multiplication on weighted tails -/

private theorem fderiv_exp_axis (α : ℝ) (y : PlaneCoord) (d : Fin 2) :
    fderiv ℝ (fun z : PlaneCoord => Real.exp (α * z 1)) y (planeDir d) =
      if d = 1 then α * Real.exp (α * y 1) else 0 := by
  have h1 : HasFDerivAt (fun z : PlaneCoord => α * z 1)
      (α • (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ)) y :=
    ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).hasFDerivAt).const_mul α
  have hexp := (Real.hasDerivAt_exp (α * y 1)).hasFDerivAt.comp y h1
  change fderiv ℝ (Real.exp ∘ fun z : PlaneCoord => α * z 1) y (planeDir d) = _
  rw [hexp.fderiv]
  fin_cases d <;> simp [planeDir, EuclideanSpace.single_apply, mul_comm]

private theorem contDiff_exp_axis (α : ℝ) :
    ContDiff ℝ ∞ (fun z : PlaneCoord => Real.exp (α * z 1)) :=
  Real.contDiff_exp.comp (contDiff_const.mul
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff)

/-- Explicit 1D Leibniz jet for `exp (α * y 1) * f y` on `endStrip N`. -/
def expTailJet (α : ℝ) (G : ℕ × ℕ → PlaneCoord → ℝ) (ab : ℕ × ℕ) (y : PlaneCoord) : ℝ :=
  Real.exp (α * y 1) *
    ∑ j ∈ Finset.range (ab.2 + 1), (Nat.choose ab.2 j : ℝ) * α ^ (ab.2 - j) * G (ab.1, j) y

private theorem mem_multiIndices_iff {m : ℕ} {ab : ℕ × ℕ} :
    ab ∈ chartMultiIndices m ↔ ab.1 + ab.2 ≤ m := by
  simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

private theorem expTailJet_weak {m : ℕ} {N : ℝ} (α : ℝ)
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : ∀ ab ∈ chartMultiIndices m, chartWeakDerivMulti (endStrip N) ab f (G ab))
    {a b : ℕ} (hab : a + b ≤ m) :
    chartWeakDerivMulti (endStrip N) (a, b)
      (fun y => Real.exp (α * y 1) * f y) (expTailJet α G (a, b)) := by
  have hU : IsOpen (endStrip N) := Seminorm.isOpen_endStrip' N
  have hexp : ContDiff ℝ ∞ (fun z : PlaneCoord => Real.exp (α * z 1)) := contDiff_exp_axis α
  induction a with
  | zero =>
    induction b with
    | zero =>
      have h0 := hG (0, 0) (mem_multiIndices_iff.2 (by omega))
      change f =ᵐ[volume.restrict (endStrip N)] G (0, 0) at h0
      refine h0.mono fun y hy => ?_
      simp [expTailJet, hy]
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
            (fun y => ((Nat.choose b j : ℝ) * α ^ (b - j)) * (Real.exp (α * y 1) * G (0, j) y))
            (fun y => ((Nat.choose b j : ℝ) * α ^ (b - j)) *
              (Real.exp (α * y 1) * G (0, j + 1) y +
                (α * Real.exp (α * y 1)) * G (0, j) y)) := by
        intro j hj
        have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hd := weakDeriv_mul_smooth hU hexp (hstep j hjb)
        have hd' : chartWeakDeriv (endStrip N) (planeDir 1)
            (fun y => Real.exp (α * y 1) * G (0, j) y)
            (fun y => Real.exp (α * y 1) * G (0, j + 1) y +
              (α * Real.exp (α * y 1)) * G (0, j) y) :=
          weakDeriv_congr_both hU EventuallyEq.rfl
            (Eventually.of_forall fun y => by
              simp only [fderiv_exp_axis, ↓reduceIte]) hd
        exact Seminorm.weakDeriv_smul _ hd'
      have hsum := weakDeriv_finset_sum (Finset.range (b + 1)) hU hmul
      refine ⟨expTailJet α G (0, b), ih (by omega), ?_⟩
      refine weakDeriv_congr_both hU
        (Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_) hsum
      · simp only [expTailJet, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      · simp only [expTailJet, Finset.mul_sum]
        have hsplit :
            (∑ j ∈ Finset.range (b + 1),
              (Nat.choose b j : ℝ) * α ^ (b - j) *
                (Real.exp (α * y 1) * G (0, j + 1) y +
                  α * Real.exp (α * y 1) * G (0, j) y)) =
            (∑ j ∈ Finset.range (b + 1),
              Real.exp (α * y 1) * ((Nat.choose b j : ℝ) * α ^ (b - j) * G (0, j + 1) y)) +
            (∑ j ∈ Finset.range (b + 1),
              Real.exp (α * y 1) * ((Nat.choose b j : ℝ) * α ^ (b + 1 - j) * G (0, j) y)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hp : b + 1 - j = (b - j) + 1 := by omega
          rw [hp, pow_succ]
          ring
        rw [hsplit]
        rw [Finset.sum_range_succ' (f := fun j =>
          Real.exp (α * y 1) * ((Nat.choose (b + 1) j : ℝ) * α ^ (b + 1 - j) * G (0, j) y))]
        rw [Finset.sum_range_succ (f := fun j =>
          Real.exp (α * y 1) * ((Nat.choose b j : ℝ) * α ^ (b - j) * G (0, j + 1) y))]
        rw [Finset.sum_range_succ' (f := fun j =>
          Real.exp (α * y 1) * ((Nat.choose b j : ℝ) * α ^ (b + 1 - j) * G (0, j) y))]
        rw [Finset.sum_range_succ (f := fun j =>
          Real.exp (α * y 1) * ((Nat.choose (b + 1) (j + 1) : ℝ) *
            α ^ (b + 1 - (j + 1)) * G (0, j + 1) y))]
        have hcomb : ∀ k ∈ Finset.range b,
            Real.exp (α * y 1) * ((Nat.choose b k : ℝ) * α ^ (b - k) * G (0, k + 1) y) +
            Real.exp (α * y 1) * ((Nat.choose b (k + 1) : ℝ) * α ^ (b + 1 - (k + 1)) * G (0, k + 1) y) =
            Real.exp (α * y 1) * ((Nat.choose (b + 1) (k + 1) : ℝ) * α ^ (b + 1 - (k + 1)) * G (0, k + 1) y) := by
          intro k hk
          have hkb : k < b := Finset.mem_range.mp hk
          have he1 : b + 1 - (k + 1) = b - k := by omega
          rw [he1, Nat.choose_succ_succ, Nat.cast_add]
          ring
        have hmid :
            (∑ k ∈ Finset.range b,
              Real.exp (α * y 1) * ((Nat.choose b k : ℝ) * α ^ (b - k) * G (0, k + 1) y)) +
            (∑ k ∈ Finset.range b,
              Real.exp (α * y 1) * ((Nat.choose b (k + 1) : ℝ) * α ^ (b + 1 - (k + 1)) * G (0, k + 1) y)) =
            ∑ k ∈ Finset.range b,
              Real.exp (α * y 1) * ((Nat.choose (b + 1) (k + 1) : ℝ) * α ^ (b + 1 - (k + 1)) * G (0, k + 1) y) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl hcomb
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_self, pow_zero,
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
          (fun y => ((Nat.choose b j : ℝ) * α ^ (b - j)) * (Real.exp (α * y 1) * G (a, j) y))
          (fun y => ((Nat.choose b j : ℝ) * α ^ (b - j)) *
            (Real.exp (α * y 1) * G (a + 1, j) y)) := by
      intro j hj
      have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hd := weakDeriv_mul_smooth hU hexp (hstep j hjb)
      have hd' : chartWeakDeriv (endStrip N) (planeDir 0)
          (fun y => Real.exp (α * y 1) * G (a, j) y)
          (fun y => Real.exp (α * y 1) * G (a + 1, j) y) :=
        weakDeriv_congr_both hU EventuallyEq.rfl
          (Eventually.of_forall fun y => by
            simp only [fderiv_exp_axis, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, zero_mul, add_zero])
          hd
      exact Seminorm.weakDeriv_smul _ hd'
    have hsum := weakDeriv_finset_sum (Finset.range (b + 1)) hU hmul
    refine ⟨expTailJet α G (a, b), ih (by omega), ?_⟩
    refine weakDeriv_congr_both hU
      (Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_) hsum
    · simp only [expTailJet, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    · simp only [expTailJet, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring

/-- Multiplying a weighted tail of weight `δ` by `exp (α * y 1)` produces a weighted tail of
weight `δ - α` (since `e^{2α s} · e^{2(δ - α) s} = e^{2δ s}`). -/
theorem isFloerTail_mul_exp {n m : ℕ} {δ α N : ℝ} {f : PlaneCoord → Fin n → ℝ}
    (hf : IsFloerTail m δ N f) :
    IsFloerTail m (δ - α) N (fun y i => Real.exp (α * y 1) * f y i) := by
  obtain ⟨G, hG, hfin⟩ := hf
  refine ⟨fun i ab => expTailJet α (G i) ab, fun i ab hab => ?_, ?_⟩
  · have hmem : ab.1 + ab.2 ≤ m := mem_multiIndices_iff.1 hab
    refine ⟨expTailJet_weak α (fun cd hcd => (hG i cd hcd).1) hmem, ?_, ?_⟩
    · intro y
      dsimp only [expTailJet]
      have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
      rw [h1]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjb : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [(hG i (ab.1, j) (mem_multiIndices_iff.2 (by omega))).2.1 y]
    · unfold expTailJet
      have hexp_meas : AEStronglyMeasurable (fun y : PlaneCoord => Real.exp (α * y 1))
          (volume.restrict (endStrip N)) := (contDiff_exp_axis α).continuous.aestronglyMeasurable
      refine hexp_meas.mul (Finset.aestronglyMeasurable_sum _ fun j hj => ?_)
      have hjb : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact aestronglyMeasurable_const.mul
        (hG i (ab.1, j) (mem_multiIndices_iff.2 (by omega))).2.2
  · unfold floerTailJetPow at hfin ⊢
    refine ENNReal.sum_lt_top.2 fun i _ => ENNReal.sum_lt_top.2 fun ab hab => ?_
    have hmem : ab.1 + ab.2 ≤ m := mem_multiIndices_iff.1 hab
    set C : ℝ := ∑ j ∈ Finset.range (ab.2 + 1),
      ((Nat.choose ab.2 j : ℝ) * α ^ (ab.2 - j)) ^ 2 with hCdef
    have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hpt : ∀ y : PlaneCoord,
        ENNReal.ofReal ((expTailJet α (G i) ab y) ^ 2 * Real.exp (2 * (δ - α) * y 1)) ≤
          ENNReal.ofReal C * ∑ j ∈ Finset.range (ab.2 + 1),
            ENNReal.ofReal ((G i (ab.1, j) y) ^ 2 * Real.exp (2 * δ * y 1)) := by
      intro y
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le),
        ← ENNReal.ofReal_mul hC0]
      refine ENNReal.ofReal_le_ofReal ?_
      unfold expTailJet
      have hcs : (∑ j ∈ Finset.range (ab.2 + 1),
          ((Nat.choose ab.2 j : ℝ) * α ^ (ab.2 - j)) * G i (ab.1, j) y) ^ 2 ≤
          C * ∑ j ∈ Finset.range (ab.2 + 1), (G i (ab.1, j) y) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      have hexp_comb : (Real.exp (α * y 1)) ^ 2 * Real.exp (2 * (δ - α) * y 1) =
          Real.exp (2 * δ * y 1) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      calc (Real.exp (α * y 1) * ∑ j ∈ Finset.range (ab.2 + 1),
              (Nat.choose ab.2 j : ℝ) * α ^ (ab.2 - j) * G i (ab.1, j) y) ^ 2 *
            Real.exp (2 * (δ - α) * y 1)
          = (∑ j ∈ Finset.range (ab.2 + 1),
              ((Nat.choose ab.2 j : ℝ) * α ^ (ab.2 - j)) * G i (ab.1, j) y) ^ 2 *
            ((Real.exp (α * y 1)) ^ 2 * Real.exp (2 * (δ - α) * y 1)) := by ring
        _ = (∑ j ∈ Finset.range (ab.2 + 1),
              ((Nat.choose ab.2 j : ℝ) * α ^ (ab.2 - j)) * G i (ab.1, j) y) ^ 2 *
            Real.exp (2 * δ * y 1) := by rw [hexp_comb]
        _ ≤ (C * ∑ j ∈ Finset.range (ab.2 + 1), (G i (ab.1, j) y) ^ 2) *
            Real.exp (2 * δ * y 1) :=
            mul_le_mul_of_nonneg_right hcs (Real.exp_pos _).le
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
          ENNReal.ofReal ((expTailJet α (G i) ab y) ^ 2 * Real.exp (2 * (δ - α) * y 1))) ≤
        ENNReal.ofReal C * ∑ j ∈ Finset.range (ab.2 + 1),
          ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i (ab.1, j) y) ^ 2 * Real.exp (2 * δ * y 1)) := by
      calc (∫⁻ y in endPeriod N,
            ENNReal.ofReal ((expTailJet α (G i) ab y) ^ 2 * Real.exp (2 * (δ - α) * y 1)))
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
            exact ((hmeas.pow 2).mul (contDiff_exp_axis (2 * δ)).continuous.aestronglyMeasurable).aemeasurable.ennreal_ofReal
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.2 hterm))

/-! ### Constructing a `FloerNormChoice` with `cut ≥ 2` -/

/-- For any Floer datum, there exists a `FloerNormChoice` with `cut ≥ 2`. -/
theorem exists_choice_ge_two (x : FloerOperatorDatum) :
    ∃ c : FloerNormChoice x.raw, 2 ≤ c.cut := by
  choose A N hN0 hin _ using x.weighted.2
  let cut : ℝ := max (max (N true) (N false)) 2
  have hcut2 : 2 ≤ cut := le_max_right _ _
  have hcut0 : 0 ≤ cut := le_trans (by norm_num) hcut2
  have hin' : ∀ b : Bool, x.raw.map.inTube b (A b) cut := by
    intro b y hy
    refine hin b y (le_trans ?_ hy)
    cases b with
    | true => exact (le_max_left _ _).trans (le_max_left _ _)
    | false => exact (le_max_right _ _).trans (le_max_left _ _)
  let K : Set PlaneCoord := {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ cut}
  have hKc : IsCompact K := by
    let e2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm
    have hKeq : K = (fun p : ℝ × ℝ => e2 ![p.1, p.2]) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-cut) cut) := by
      ext y
      constructor
      · intro hy
        refine ⟨(y 0, y 1), ⟨⟨hy.1, hy.2.1⟩, abs_le.1 hy.2.2⟩, ?_⟩
        ext i; fin_cases i <;> rfl
      · rintro ⟨⟨a, s⟩, ⟨⟨ha0, ha1⟩, ⟨hs0, hs1⟩⟩, rfl⟩
        exact ⟨ha0, ha1, abs_le.2 ⟨hs0, hs1⟩⟩
    rw [hKeq]
    have hcont : Continuous (fun p : ℝ × ℝ => e2 ![p.1, p.2]) :=
      e2.continuous.comp (continuous_pi fun i => by
        fin_cases i
        · exact continuous_fst
        · exact continuous_snd)
    exact (isCompact_Icc.prod isCompact_Icc).image hcont
  choose Q hQ _ using FloerBridge.exists_patch x.raw
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover (fun y : PlaneCoord => (Q y).region)
    (fun y => (Q y).isOpen_region) (fun y _ => Set.mem_iUnion.2 ⟨y, hQ y⟩)
  let e : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  refine ⟨⟨cut, hcut0, A, hin', t.card, fun j => Q (e j).1, ?_⟩, hcut2⟩
  intro y hy
  obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.1 (ht hy)
  exact Set.mem_iUnion.2 ⟨e.symm ⟨z, hz⟩, by simpa using hyz⟩

/-! ### Changing weight inside `FloerCylinderInput` / `FloerOperatorDatum` -/

/-- Replace the exponential weight `δ` of a `FloerCylinderInput` by `δ' ≤ δ` (`0 < δ'`). -/
@[reducible] def withWeightInput (X : FloerCylinderInput) {δ' : ℝ} (hδ' : 0 < δ') (hle : δ' ≤ X.δ) :
    FloerCylinderInput where
  target := X.target
  p := X.p
  q := X.q
  path := X.path
  map := X.map
  k := X.k
  δ := δ'
  small := X.path.shrink X.small hδ' hle

/-- Replace the exponential weight `δ` of a `FloerOperatorDatum` by `δ' ≤ δ` (`0 < δ'`). -/
@[reducible] def withWeightDatum (x : FloerOperatorDatum) {δ' : ℝ} (hδ' : 0 < δ') (hle : δ' ≤ x.raw.δ) :
    FloerOperatorDatum :=
  ⟨withWeightInput x.raw hδ' hle, weighted_shrink x.weighted hle⟩

private def transportConn {X : FloerCylinderInput}
    {δ₁ δ₂ : ℝ} (h₁ : 0 < δ₁) (hl₁ : δ₁ ≤ X.δ) (h₂ : 0 < δ₂) (hl₂ : δ₂ ≤ X.δ)
    (C : FloerConnectionData (withWeightInput X h₁ hl₁)) :
    FloerConnectionData (withWeightInput X h₂ hl₂) where
  lc := C.lc
  smooth := C.smooth
  changes := C.changes
  symmetric := C.symmetric
  metric := C.metric

private theorem weakEquation_of_transportConn {X : FloerCylinderInput}
    {δ₁ δ₂ : ℝ} {h₁ : 0 < δ₁} {hl₁ : δ₁ ≤ X.δ} {h₂ : 0 < δ₂} {hl₂ : δ₂ ≤ X.δ}
    {C : FloerConnectionData (withWeightInput X h₁ hl₁)}
    {mode : FloerHamiltonianConvention} {ξ : FloerAlong X} {η : FloerForms X}
    (h : FloerWeakEquation (transportConn h₁ hl₁ h₂ hl₂ C) mode ξ η) :
    FloerWeakEquation C mode ξ η := fun P =>
  h ⟨P.base, P.dim, P.frame, P.region, P.isOpen_region, P.isCompact_closure, P.inPatch⟩

/-- Transport a `FloerPatch` to a different weight (none of the fields depend on `δ`). -/
def transportPatch {X : FloerCylinderInput} {δ' : ℝ} {hδ' : 0 < δ'} {hle : δ' ≤ X.δ}
    (P : FloerPatch X) : FloerPatch (withWeightInput X hδ' hle) where
  base := P.base
  dim := P.dim
  frame := P.frame
  region := P.region
  isOpen_region := P.isOpen_region
  isCompact_closure := P.isCompact_closure
  inPatch := P.inPatch

/-- Transport a `FloerNormChoice` to a different weight (none of the fields depend on `δ`). -/
def transportChoice {X : FloerCylinderInput} {δ' : ℝ} {hδ' : 0 < δ'} {hle : δ' ≤ X.δ}
    (c : FloerNormChoice X) : FloerNormChoice (withWeightInput X hδ' hle) where
  cut := c.cut
  zero_le_cut := c.zero_le_cut
  tube := c.tube
  inTube := c.inTube
  m := c.m
  patch := fun j => transportPatch (c.patch j)
  covers := c.covers

/-! ### Multiplication by `expWeight α` on sections and forms -/

def mulAlong {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (ξ : PlaneCoord → E) : PlaneCoord → E :=
  fun y => expWeight α y • ξ y

def mulForms {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (η : PlaneCoord → (PlaneCoord →L[ℝ] E)) : PlaneCoord → (PlaneCoord →L[ℝ] E) :=
  fun y => expWeight α y • η y

private theorem localSobolev_mulAlong {X : FloerCylinderInput} {m : ℕ} (α : ℝ)
    {ξ : FloerAlong X} (hξ : X.IsLocalSobolev m ξ) :
    X.IsLocalSobolev m (mulAlong α ξ) := by
  intro P
  let M : PlaneCoord → Matrix (Fin P.dim) (Fin P.dim) ℝ :=
    fun y => Matrix.diagonal (fun _ => expWeight α y)
  have hM : ∀ r : ℕ, ContDiffOn ℝ r (fun y i j => M y i j) Set.univ := by
    intro r
    refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
    by_cases hij : i = j
    · subst hij
      simpa [M] using ((contDiff_expWeight α).of_le (mod_cast le_top)).contDiffOn
    · simpa [M, hij] using (contDiffOn_const (c := (0 : ℝ)))
  have hrel : IsChartRelCompact P.region Set.univ := ⟨P.isCompact_closure, Set.subset_univ _⟩
  have hp : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩
  obtain ⟨_, _, hmul⟩ := ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.matrixMultiplier
    (Fin P.dim) Set.univ isOpen_univ M hM m 2 hp P.region P.isOpen_region hrel
  have hres := (hmul (P.expr ξ) (hξ P)).1
  have heq : (fun y => (M y).mulVec (P.expr ξ y)) = P.expr (mulAlong α ξ) := by
    funext y i
    simp only [M, Matrix.mulVec_diagonal, FloerPatch.expr, mulAlong, _root_.map_smul,
      Pi.smul_apply, smul_eq_mul]
  rwa [heq] at hres

private theorem isLocalSobolev_weight_congr {X : FloerCylinderInput}
    {δ₁ δ₂ : ℝ} {hδ₁ : 0 < δ₁} {h1 : δ₁ ≤ X.δ} {hδ₂ : 0 < δ₂} {h2 : δ₂ ≤ X.δ}
    {m : ℕ} {ξ : PlaneCoord → X.target.E}
    (hξ : (withWeightInput X hδ₂ h2).IsLocalSobolev m ξ) :
    (withWeightInput X hδ₁ h1).IsLocalSobolev m ξ := by
  intro P
  exact hξ ⟨P.base, P.dim, P.frame, P.region, P.isOpen_region, P.isCompact_closure, P.inPatch⟩

private theorem mulAlong_mem_sourceCarrier {x : FloerOperatorDatum}
    {δ₁ δ₂ : ℝ} {hδ₁ : 0 < δ₁} {h1 : δ₁ ≤ x.raw.δ} {hδ₂ : 0 < δ₂} {h2 : δ₂ ≤ x.raw.δ}
    {c : FloerNormChoice x.raw} (hc : 2 ≤ c.cut) (α : ℝ) (hα : δ₁ = δ₂ - α)
    {ξ : PlaneCoord → x.raw.target.E}
    (hξ : ξ ∈ (transportChoice (hδ' := hδ₂) (hle := h2) c).sourceCarrier) :
    mulAlong α ξ ∈ (transportChoice (hδ' := hδ₁) (hle := h1) c).sourceCarrier := by
  refine ⟨?_, localSobolev_mulAlong α (isLocalSobolev_weight_congr hξ.2.1), fun b => ?_⟩
  · filter_upwards [hξ.1] with y hy
    simp only [mulAlong, expWeight_periodic, hy]
  · have htail : IsFloerTail x.raw.k (δ₂ - α) c.cut
        (fun y i => Real.exp (α * y 1) * x.raw.tubeExpr b (c.tube b) ξ y i) :=
      isFloerTail_mul_exp (α := α) (hξ.2.2 b)
    rw [← hα] at htail
    obtain ⟨G, hG, hfin⟩ := htail
    refine ⟨G, fun i ab hab => ?_, hfin⟩
    have hagree : (fun y => Real.exp (α * y 1) * x.raw.tubeExpr b (c.tube b) ξ y i) =ᵐ[
        volume.restrict (endStrip c.cut)]
        fun y => x.raw.tubeExpr b (c.tube b) (mulAlong α ξ) y i := by
      refine (ae_restrict_mem (Seminorm.isOpen_endStrip' c.cut).measurableSet).mono fun y hy => ?_
      have hy2 : 2 ≤ y 1 := le_trans hc hy.le
      simp only [FloerCylinderInput.tubeExpr, mulAlong, _root_.map_smul, Pi.smul_apply, smul_eq_mul,
        expWeight_reflectAt α b hy2]
      rfl
    refine ⟨?_, (hG i ab hab).2.1, (hG i ab hab).2.2⟩
    have hw := (hG i ab hab).1
    exact ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.word_congr_left
      hagree _ _ hw

private theorem mulForms_mem_targetCarrier {x : FloerOperatorDatum}
    {δ₁ δ₂ : ℝ} {hδ₁ : 0 < δ₁} {h1 : δ₁ ≤ x.raw.δ} {hδ₂ : 0 < δ₂} {h2 : δ₂ ≤ x.raw.δ}
    {c : FloerNormChoice x.raw} (hc : 2 ≤ c.cut) (α : ℝ) (hα : δ₁ = δ₂ - α)
    {η : PlaneCoord → (PlaneCoord →L[ℝ] x.raw.target.E)}
    (hη : η ∈ (transportChoice (hδ' := hδ₂) (hle := h2) c).targetCarrier) :
    mulForms α η ∈ (transportChoice (hδ' := hδ₁) (hle := h1) c).targetCarrier := by
  refine ⟨?_, ?_, fun d => ?_⟩
  · filter_upwards [hη.1] with y hy
    simp only [mulForms, expWeight_periodic, hy]
  · filter_upwards [hη.2.1] with y hy v
    simp only [withWeightInput, FloerCylinderInput.liftMap] at hy
    simp only [withWeightInput, FloerCylinderInput.liftMap, mulForms,
      ContinuousLinearMap.smul_apply, hy v, _root_.map_smul, smul_neg]
  · refine ⟨localSobolev_mulAlong α (isLocalSobolev_weight_congr (hη.2.2 d).1), fun b => ?_⟩
    have htail : IsFloerTail (x.raw.k - 1) (δ₂ - α) c.cut
        (fun y i => Real.exp (α * y 1) * x.raw.tubeExpr b (c.tube b) (fun y => η y (planeDir d)) y i) :=
      isFloerTail_mul_exp (α := α) ((hη.2.2 d).2 b)
    rw [← hα] at htail
    obtain ⟨G, hG, hfin⟩ := htail
    refine ⟨G, fun i ab hab => ?_, hfin⟩
    have hagree : (fun y => Real.exp (α * y 1) *
          x.raw.tubeExpr b (c.tube b) (fun y => η y (planeDir d)) y i) =ᵐ[
        volume.restrict (endStrip c.cut)]
        fun y => x.raw.tubeExpr b (c.tube b) (fun y => mulForms α η y (planeDir d)) y i := by
      refine (ae_restrict_mem (Seminorm.isOpen_endStrip' c.cut).measurableSet).mono fun y hy => ?_
      have hy2 : 2 ≤ y 1 := le_trans hc hy.le
      simp only [FloerCylinderInput.tubeExpr, mulForms, ContinuousLinearMap.smul_apply,
        _root_.map_smul, Pi.smul_apply, smul_eq_mul, expWeight_reflectAt α b hy2]
      rfl
    refine ⟨?_, (hG i ab hab).2.1, (hG i ab hab).2.2⟩
    exact ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.word_congr_left
      hagree _ _ (hG i ab hab).1

/-! ### Induced Banach isomorphisms via the Closed Graph Theorem -/

private theorem eq_smul_of_tendsto_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℕ → E} {b c : E} {r : ℝ}
    (ha : Tendsto (fun j => a j - b) atTop (𝓝 0))
    (hb : Tendsto (fun j => r • a j - c) atTop (𝓝 0)) :
    r • b = c := by
  have h1 : Tendsto (fun j => r • (a j - b)) atTop (𝓝 0) := by
    simpa [smul_zero] using ha.const_smul r
  have h2 : Tendsto (fun j => r • (a j - b) - (r • a j - c)) atTop (𝓝 (0 - 0)) :=
    h1.sub hb
  simp only [smul_sub, sub_sub_sub_cancel_left, sub_zero] at h2
  exact (sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h2)).symm

private theorem source_mul_iso {x : FloerOperatorDatum}
    {δ₁ δ₂ : ℝ} {hδ₁ : 0 < δ₁} {h1 : δ₁ ≤ x.raw.δ} {hδ₂ : 0 < δ₂} {h2 : δ₂ ≤ x.raw.δ}
    {c : FloerNormChoice x.raw} (hc : 2 ≤ c.cut)
    {W₁ W₂ : Type} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [CompleteSpace W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [CompleteSpace W₂]
    (ms₁ : FloerSourceModel (withWeightDatum x hδ₁ h1) W₁)
    (ms₂ : FloerSourceModel (withWeightDatum x hδ₂ h2) W₂)
    (hc₁ : ms₁.choice = transportChoice (hδ' := hδ₁) (hle := h1) c)
    (hc₂ : ms₂.choice = transportChoice (hδ' := hδ₂) (hle := h2) c) :
    ∃ e : W₂ ≃L[ℝ] W₁, ∀ w ξ, ms₂.rel w ξ → ms₁.rel (e w) (mulAlong (δ₂ - δ₁) ξ) := by
  have fwd : ∀ w : W₂, ∃ v : W₁, ∃ ξ, ms₂.rel w ξ ∧ ms₁.rel v (mulAlong (δ₂ - δ₁) ξ) := by
    intro w
    obtain ⟨ξ, hξ⟩ := ms₂.isRealization.exists_rep w
    have hm : ξ ∈ (transportChoice (hδ' := hδ₂) (hle := h2) c).sourceCarrier := by
      rw [← hc₂]; exact ms₂.isRealization.rep_mem _ _ hξ
    have hm' : mulAlong (δ₂ - δ₁) ξ ∈ ms₁.choice.sourceCarrier := by
      rw [hc₁]; exact mulAlong_mem_sourceCarrier hc (δ₂ - δ₁) (by ring) hm
    obtain ⟨v, hv⟩ := ms₁.isRealization.surj _ hm'
    exact ⟨v, ξ, hξ, hv⟩
  have bwd : ∀ v : W₁, ∃ w : W₂, ∃ ξ, ms₁.rel v ξ ∧ ms₂.rel w (mulAlong (δ₁ - δ₂) ξ) := by
    intro v
    obtain ⟨ξ, hξ⟩ := ms₁.isRealization.exists_rep v
    have hm : ξ ∈ (transportChoice (hδ' := hδ₁) (hle := h1) c).sourceCarrier := by
      rw [← hc₁]; exact ms₁.isRealization.rep_mem _ _ hξ
    have hm' : mulAlong (δ₁ - δ₂) ξ ∈ ms₂.choice.sourceCarrier := by
      rw [hc₂]; exact mulAlong_mem_sourceCarrier hc (δ₁ - δ₂) (by ring) hm
    obtain ⟨w, hw⟩ := ms₂.isRealization.surj _ hm'
    exact ⟨w, ξ, hξ, hw⟩
  choose f hf using fwd
  choose g hg using bwd
  have hf_rep : ∀ w ξ, ms₂.rel w ξ → ms₁.rel (f w) (mulAlong (δ₂ - δ₁) ξ) := by
    intro w ξ hξ
    obtain ⟨ξ₀, hξ₀, hv₀⟩ := hf w
    have hae : ∀ᵐ y : PlaneCoord, ξ₀ y = ξ y := FloerOperatorBound.source_rep_ae ms₂ hξ₀ hξ
    have hm' : mulAlong (δ₂ - δ₁) ξ ∈ ms₁.choice.sourceCarrier := by
      rw [hc₁]
      exact mulAlong_mem_sourceCarrier hc (δ₂ - δ₁) (by ring)
        (hc₂ ▸ ms₂.isRealization.rep_mem _ _ hξ)
    exact ms₁.ae_rep (f w) _ _ hv₀ (hae.mono fun y hy => by simp [mulAlong, hy]) hm'
  have hg_rep : ∀ v ξ, ms₁.rel v ξ → ms₂.rel (g v) (mulAlong (δ₁ - δ₂) ξ) := by
    intro v ξ hξ
    obtain ⟨ξ₀, hξ₀, hw₀⟩ := hg v
    have hae : ∀ᵐ y : PlaneCoord, ξ₀ y = ξ y := FloerOperatorBound.source_rep_ae ms₁ hξ₀ hξ
    have hm' : mulAlong (δ₁ - δ₂) ξ ∈ ms₂.choice.sourceCarrier := by
      rw [hc₂]
      exact mulAlong_mem_sourceCarrier hc (δ₁ - δ₂) (by ring)
        (hc₁ ▸ ms₁.isRealization.rep_mem _ _ hξ)
    exact ms₂.ae_rep (g v) _ _ hw₀ (hae.mono fun y hy => by simp [mulAlong, hy]) hm'
  have hmul_cancel : ∀ (α : ℝ) (ξ : PlaneCoord → x.raw.target.E), mulAlong (-α) (mulAlong α ξ) = ξ := by
    intro α ξ
    funext y
    simp only [mulAlong, smul_smul, mul_comm (expWeight (-α) y), expWeight_mul_neg, one_smul]
  have hlin : ∀ (α : ℝ) (ξ₁ ξ₂ : PlaneCoord → x.raw.target.E),
      mulAlong α (ξ₁ + ξ₂) = mulAlong α ξ₁ + mulAlong α ξ₂ := fun _ _ _ => by
    funext y; simp [mulAlong, smul_add]
  have hsmul : ∀ (α r : ℝ) (ξ : PlaneCoord → x.raw.target.E),
      mulAlong α (r • ξ) = r • mulAlong α ξ := fun α r ξ => by
    funext y; exact smul_comm (expWeight α y) r (ξ y)
  let L : W₂ →ₗ[ℝ] W₁ :=
    { toFun := f
      map_add' := fun w w' => by
        obtain ⟨ξ, hξ⟩ := ms₂.isRealization.exists_rep w
        obtain ⟨ξ', hξ'⟩ := ms₂.isRealization.exists_rep w'
        have h1 := hf_rep _ _ (ms₂.isRealization.rel_add _ _ _ _ hξ hξ')
        rw [hlin] at h1
        exact ms₁.isRealization.unique _ _ _ h1
          (ms₁.isRealization.rel_add _ _ _ _ (hf_rep _ _ hξ) (hf_rep _ _ hξ'))
      map_smul' := fun r w => by
        obtain ⟨ξ, hξ⟩ := ms₂.isRealization.exists_rep w
        have h1 := hf_rep _ _ (ms₂.isRealization.rel_smul r _ _ hξ)
        rw [hsmul] at h1
        exact ms₁.isRealization.unique _ _ _ h1
          (ms₁.isRealization.rel_smul r _ _ (hf_rep _ _ hξ)) }
  let L' : W₁ →ₗ[ℝ] W₂ :=
    { toFun := g
      map_add' := fun v v' => by
        obtain ⟨ξ, hξ⟩ := ms₁.isRealization.exists_rep v
        obtain ⟨ξ', hξ'⟩ := ms₁.isRealization.exists_rep v'
        have h1 := hg_rep _ _ (ms₁.isRealization.rel_add _ _ _ _ hξ hξ')
        rw [hlin] at h1
        exact ms₂.isRealization.unique _ _ _ h1
          (ms₂.isRealization.rel_add _ _ _ _ (hg_rep _ _ hξ) (hg_rep _ _ hξ'))
      map_smul' := fun r v => by
        obtain ⟨ξ, hξ⟩ := ms₁.isRealization.exists_rep v
        have h1 := hg_rep _ _ (ms₁.isRealization.rel_smul r _ _ hξ)
        rw [hsmul] at h1
        exact ms₂.isRealization.unique _ _ _ h1
          (ms₂.isRealization.rel_smul r _ _ (hg_rep _ _ hξ)) }
  have hgf : ∀ w : W₂, g (f w) = w := by
    intro w
    obtain ⟨ξ, hξ⟩ := ms₂.isRealization.exists_rep w
    have h1 := hg_rep _ _ (hf_rep _ _ hξ)
    have : δ₁ - δ₂ = -(δ₂ - δ₁) := by ring
    rw [this, hmul_cancel] at h1
    exact ms₂.isRealization.unique _ _ _ h1 hξ
  have hfg : ∀ v : W₁, f (g v) = v := by
    intro v
    obtain ⟨ξ, hξ⟩ := ms₁.isRealization.exists_rep v
    have h1 := hf_rep _ _ (hg_rep _ _ hξ)
    have : δ₂ - δ₁ = -(δ₁ - δ₂) := by ring
    rw [this, hmul_cancel] at h1
    exact ms₁.isRealization.unique _ _ _ h1 hξ
  have hcontL : Continuous L := by
    refine L.continuous_of_seq_closed_graph fun u w v hu hv => ?_
    choose ξs hξs using fun n => ms₂.isRealization.exists_rep (u n)
    obtain ⟨ξ, hξ⟩ := ms₂.isRealization.exists_rep w
    obtain ⟨ζ, hζ⟩ := ms₁.isRealization.exists_rep v
    have hts : Tendsto (fun n => ms₂.choice.sourceNorm (ξs n - ξ)) atTop (𝓝 0) := by
      have e : (fun n => ms₂.choice.sourceNorm (ξs n - ξ)) = fun n => ‖u n - w‖ := by
        funext n
        exact (ms₂.isRealization.norm_rep _ _ (FloerOperatorBound.source_sub ms₂ (hξs n) hξ)).symm
      rw [e]; exact tendsto_iff_norm_sub_tendsto_zero.1 hu
    have htt : Tendsto (fun n => ms₁.choice.sourceNorm
        ((mulAlong (δ₂ - δ₁) (ξs n) : FloerAlong (withWeightDatum x hδ₁ h1).raw) - ζ)) atTop (𝓝 0) := by
      have e : (fun n => ms₁.choice.sourceNorm
          ((mulAlong (δ₂ - δ₁) (ξs n) : FloerAlong (withWeightDatum x hδ₁ h1).raw) - ζ)) =
          fun n => ‖f (u n) - v‖ := by
        funext n
        exact (ms₁.isRealization.norm_rep _ _
          (FloerOperatorBound.source_sub ms₁ (hf_rep _ _ (hξs n)) hζ)).symm
      rw [e]; exact tendsto_iff_norm_sub_tendsto_zero.1 hv
    have hev : ∀ j : ℕ, ∀ᶠ n in atTop,
        ms₂.choice.sourceNorm (ξs n - ξ) ≤ (1 / 2 : ℝ) ^ j ∧
        ms₁.choice.sourceNorm
          ((mulAlong (δ₂ - δ₁) (ξs n) : FloerAlong (withWeightDatum x hδ₁ h1).raw) - ζ) ≤ (1 / 2 : ℝ) ^ j := by
      intro j
      have hpos : (0 : ℝ) < (1 / 2) ^ j := by positivity
      filter_upwards [hts.eventually (Iic_mem_nhds hpos), htt.eventually (Iic_mem_nhds hpos)]
        with n a b
      exact ⟨a, b⟩
    obtain ⟨φ, _, hφ⟩ := extraction_forall_of_eventually hev
    have ha := (Seminorm.alongSeminorm (withWeightDatum x hδ₂ h2) ms₂.choice x.raw.k).2.2.2
      (fun j => ξs (φ j) - ξ)
      (fun j => ms₂.isRealization.rep_mem _ _ (FloerOperatorBound.source_sub ms₂ (hξs (φ j)) hξ))
      (fun j => (hφ j).1)
    have hb := (Seminorm.alongSeminorm (withWeightDatum x hδ₁ h1) ms₁.choice x.raw.k).2.2.2
      (fun j => (mulAlong (δ₂ - δ₁) (ξs (φ j)) : FloerAlong (withWeightDatum x hδ₁ h1).raw) - ζ)
      (fun j => ms₁.isRealization.rep_mem _ _
        (FloerOperatorBound.source_sub ms₁ (hf_rep _ _ (hξs (φ j))) hζ))
      (fun j => (hφ j).2)
    have hae : AEEqOnPlane (mulAlong (δ₂ - δ₁) ξ) ζ := by
      let ξs' : ℕ → PlaneCoord → x.raw.target.E := ξs
      let ξ' : PlaneCoord → x.raw.target.E := ξ
      let ζ' : PlaneCoord → x.raw.target.E := ζ
      filter_upwards [ha, hb] with y hay hby
      change Tendsto (fun j => ξs' (φ j) y - ξ' y) atTop (𝓝 (0 : x.raw.target.E)) at hay
      change Tendsto (fun j => expWeight (δ₂ - δ₁) y • ξs' (φ j) y - ζ' y)
        atTop (𝓝 (0 : x.raw.target.E)) at hby
      exact eq_smul_of_tendsto_zero hay hby
    exact ms₁.isRealization.unique _ _ _ hζ
      (ms₁.ae_rep (f w) _ _ (hf_rep _ _ hξ) hae (ms₁.isRealization.rep_mem _ _ hζ))
  have hcontL' : Continuous L' := by
    refine L'.continuous_of_seq_closed_graph fun u v w hu hw => ?_
    choose ξs hξs using fun n => ms₁.isRealization.exists_rep (u n)
    obtain ⟨ξ, hξ⟩ := ms₁.isRealization.exists_rep v
    obtain ⟨ζ, hζ⟩ := ms₂.isRealization.exists_rep w
    have hts : Tendsto (fun n => ms₁.choice.sourceNorm (ξs n - ξ)) atTop (𝓝 0) := by
      have e : (fun n => ms₁.choice.sourceNorm (ξs n - ξ)) = fun n => ‖u n - v‖ := by
        funext n
        exact (ms₁.isRealization.norm_rep _ _ (FloerOperatorBound.source_sub ms₁ (hξs n) hξ)).symm
      rw [e]; exact tendsto_iff_norm_sub_tendsto_zero.1 hu
    have htt : Tendsto (fun n => ms₂.choice.sourceNorm
        ((mulAlong (δ₁ - δ₂) (ξs n) : FloerAlong (withWeightDatum x hδ₂ h2).raw) - ζ)) atTop (𝓝 0) := by
      have e : (fun n => ms₂.choice.sourceNorm
          ((mulAlong (δ₁ - δ₂) (ξs n) : FloerAlong (withWeightDatum x hδ₂ h2).raw) - ζ)) =
          fun n => ‖g (u n) - w‖ := by
        funext n
        exact (ms₂.isRealization.norm_rep _ _
          (FloerOperatorBound.source_sub ms₂ (hg_rep _ _ (hξs n)) hζ)).symm
      rw [e]; exact tendsto_iff_norm_sub_tendsto_zero.1 hw
    have hev : ∀ j : ℕ, ∀ᶠ n in atTop,
        ms₁.choice.sourceNorm (ξs n - ξ) ≤ (1 / 2 : ℝ) ^ j ∧
        ms₂.choice.sourceNorm
          ((mulAlong (δ₁ - δ₂) (ξs n) : FloerAlong (withWeightDatum x hδ₂ h2).raw) - ζ) ≤ (1 / 2 : ℝ) ^ j := by
      intro j
      have hpos : (0 : ℝ) < (1 / 2) ^ j := by positivity
      filter_upwards [hts.eventually (Iic_mem_nhds hpos), htt.eventually (Iic_mem_nhds hpos)]
        with n a b
      exact ⟨a, b⟩
    obtain ⟨φ, _, hφ⟩ := extraction_forall_of_eventually hev
    have ha := (Seminorm.alongSeminorm (withWeightDatum x hδ₁ h1) ms₁.choice x.raw.k).2.2.2
      (fun j => ξs (φ j) - ξ)
      (fun j => ms₁.isRealization.rep_mem _ _ (FloerOperatorBound.source_sub ms₁ (hξs (φ j)) hξ))
      (fun j => (hφ j).1)
    have hb := (Seminorm.alongSeminorm (withWeightDatum x hδ₂ h2) ms₂.choice x.raw.k).2.2.2
      (fun j => (mulAlong (δ₁ - δ₂) (ξs (φ j)) : FloerAlong (withWeightDatum x hδ₂ h2).raw) - ζ)
      (fun j => ms₂.isRealization.rep_mem _ _
        (FloerOperatorBound.source_sub ms₂ (hg_rep _ _ (hξs (φ j))) hζ))
      (fun j => (hφ j).2)
    have hae : AEEqOnPlane (mulAlong (δ₁ - δ₂) ξ) ζ := by
      let ξs' : ℕ → PlaneCoord → x.raw.target.E := ξs
      let ξ' : PlaneCoord → x.raw.target.E := ξ
      let ζ' : PlaneCoord → x.raw.target.E := ζ
      filter_upwards [ha, hb] with y hay hby
      change Tendsto (fun j => ξs' (φ j) y - ξ' y) atTop (𝓝 (0 : x.raw.target.E)) at hay
      change Tendsto (fun j => expWeight (δ₁ - δ₂) y • ξs' (φ j) y - ζ' y)
        atTop (𝓝 (0 : x.raw.target.E)) at hby
      exact eq_smul_of_tendsto_zero hay hby
    exact ms₂.isRealization.unique _ _ _ hζ
      (ms₂.ae_rep (g v) _ _ (hg_rep _ _ hξ) hae (ms₂.isRealization.rep_mem _ _ hζ))
  exact ⟨{ toLinearEquiv := LinearEquiv.ofLinear L L' (LinearMap.ext hfg) (LinearMap.ext hgf)
           continuous_toFun := hcontL
           continuous_invFun := hcontL' }, hf_rep⟩

private theorem target_mul_continuous {x : FloerOperatorDatum}
    {δa δb : ℝ} {ha : 0 < δa} {hal : δa ≤ x.raw.δ}
    {hb : 0 < δb} {hbl : δb ≤ x.raw.δ}
    {Ya Yb : Type} [NormedAddCommGroup Ya] [NormedSpace ℝ Ya] [CompleteSpace Ya]
    [NormedAddCommGroup Yb] [NormedSpace ℝ Yb] [CompleteSpace Yb]
    (mta : FloerTargetModel (withWeightDatum x ha hal) Ya)
    (mtb : FloerTargetModel (withWeightDatum x hb hbl) Yb)
    (T : Ya →ₗ[ℝ] Yb)
    (hT : ∀ w η, mta.rel w η → mtb.rel (T w) (mulForms (δa - δb) η)) :
    Continuous T := by
  refine T.continuous_of_seq_closed_graph fun u w v hu hv => ?_
  choose ηs hηs using fun n => mta.isRealization.exists_rep (u n)
  obtain ⟨η, hη⟩ := mta.isRealization.exists_rep w
  obtain ⟨ζ, hζ⟩ := mtb.isRealization.exists_rep v
  let ζs : ℕ → FloerForms (withWeightDatum x hb hbl).raw :=
    fun n => (mulForms (δa - δb) (ηs n) : FloerForms (withWeightDatum x hb hbl).raw) - ζ
  have hts : Tendsto (fun n => mta.choice.targetNorm (ηs n - η)) atTop (𝓝 0) := by
    have e : (fun n => mta.choice.targetNorm (ηs n - η)) = fun n => ‖u n - w‖ := by
      funext n
      exact (mta.isRealization.norm_rep _ _ (FloerOperatorBound.target_sub mta (hηs n) hη)).symm
    rw [e]; exact tendsto_iff_norm_sub_tendsto_zero.1 hu
  have htt : Tendsto (fun n => mtb.choice.targetNorm (ζs n)) atTop (𝓝 0) := by
    have e : (fun n => mtb.choice.targetNorm (ζs n)) = fun n => ‖T (u n) - v‖ := by
      funext n
      exact (mtb.isRealization.norm_rep _ _
        (FloerOperatorBound.target_sub mtb (hT _ _ (hηs n)) hζ)).symm
    rw [e]; exact tendsto_iff_norm_sub_tendsto_zero.1 hv
  have hev : ∀ j : ℕ, ∀ᶠ n in atTop,
      mta.choice.targetNorm (ηs n - η) ≤ (1 / 2 : ℝ) ^ j ∧
      mtb.choice.targetNorm (ζs n) ≤ (1 / 2 : ℝ) ^ j := by
    intro j
    have hpos : (0 : ℝ) < (1 / 2) ^ j := by positivity
    filter_upwards [hts.eventually (Iic_mem_nhds hpos), htt.eventually (Iic_mem_nhds hpos)]
      with n a b
    exact ⟨a, b⟩
  obtain ⟨φ, _, hφ⟩ := extraction_forall_of_eventually hev
  have hcomp_ae : ∀ d : Fin 2, ∀ᵐ y : PlaneCoord,
      (mulForms (δa - δb) η) y (planeDir d) = ζ y (planeDir d) := by
    intro d
    have ha_mem : ∀ j, (ηs (φ j) - η) ∈ mta.choice.targetCarrier := fun j =>
      mta.isRealization.rep_mem _ _ (FloerOperatorBound.target_sub mta (hηs (φ j)) hη)
    have ha' := (Seminorm.alongSeminorm (withWeightDatum x ha hal) mta.choice (x.raw.k - 1)).2.2.2
      (fun j y => (ηs (φ j) - η) y (planeDir d))
      (fun j => (FloerModels.mem_targetCarrier_iff.1 (ha_mem j)).2.2 d)
      (fun j => (FloerModels.targetNorm_component mta.choice (ηs (φ j) - η) d).trans (hφ j).1)
    have hb_mem : ∀ j, ζs (φ j) ∈ mtb.choice.targetCarrier := fun j =>
      mtb.isRealization.rep_mem _ _ (FloerOperatorBound.target_sub mtb (hT _ _ (hηs (φ j))) hζ)
    have hb' := (Seminorm.alongSeminorm (withWeightDatum x hb hbl) mtb.choice (x.raw.k - 1)).2.2.2
      (fun j y => ζs (φ j) y (planeDir d))
      (fun j => (FloerModels.mem_targetCarrier_iff.1 (hb_mem j)).2.2 d)
      (fun j => (FloerModels.targetNorm_component mtb.choice (ζs (φ j)) d).trans (hφ j).2)
    filter_upwards [ha', hb'] with y hay hby
    exact eq_smul_of_tendsto_zero hay hby
  have hae : AEEqOnPlane (mulForms (δa - δb) η) ζ := by
    filter_upwards [hcomp_ae 0, hcomp_ae 1] with y h0 h1
    refine ContinuousLinearMap.ext fun v => ?_
    have hv' : v = v 0 • planeDir 0 + v 1 • planeDir 1 := by
      ext i; fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply]
    rw [hv', map_add, map_add, _root_.map_smul, _root_.map_smul, _root_.map_smul, _root_.map_smul,
      h0, h1]
  exact mtb.isRealization.unique _ _ _ hζ
    (mtb.ae_rep (T w) _ _ (hT _ _ hη) hae (mtb.isRealization.rep_mem _ _ hζ))

private theorem target_mul_iso {x : FloerOperatorDatum}
    {δ₁ δ₂ : ℝ} {hδ₁ : 0 < δ₁} {h1 : δ₁ ≤ x.raw.δ} {hδ₂ : 0 < δ₂} {h2 : δ₂ ≤ x.raw.δ}
    {c : FloerNormChoice x.raw} (hc : 2 ≤ c.cut)
    {Y₁ Y₂ : Type} [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂]
    (mt₁ : FloerTargetModel (withWeightDatum x hδ₁ h1) Y₁)
    (mt₂ : FloerTargetModel (withWeightDatum x hδ₂ h2) Y₂)
    (hc₁ : mt₁.choice = transportChoice (hδ' := hδ₁) (hle := h1) c)
    (hc₂ : mt₂.choice = transportChoice (hδ' := hδ₂) (hle := h2) c) :
    ∃ e : Y₂ ≃L[ℝ] Y₁, ∀ w η, mt₂.rel w η → mt₁.rel (e w) (mulForms (δ₂ - δ₁) η) := by
  have fwd : ∀ w : Y₂, ∃ v : Y₁, ∃ η, mt₂.rel w η ∧ mt₁.rel v (mulForms (δ₂ - δ₁) η) := by
    intro w
    obtain ⟨η, hη⟩ := mt₂.isRealization.exists_rep w
    have hm : η ∈ (transportChoice (hδ' := hδ₂) (hle := h2) c).targetCarrier := by
      rw [← hc₂]; exact mt₂.isRealization.rep_mem _ _ hη
    have hm' : mulForms (δ₂ - δ₁) η ∈ mt₁.choice.targetCarrier := by
      rw [hc₁]; exact mulForms_mem_targetCarrier hc (δ₂ - δ₁) (by ring) hm
    obtain ⟨v, hv⟩ := mt₁.isRealization.surj _ hm'
    exact ⟨v, η, hη, hv⟩
  have bwd : ∀ v : Y₁, ∃ w : Y₂, ∃ η, mt₁.rel v η ∧ mt₂.rel w (mulForms (δ₁ - δ₂) η) := by
    intro v
    obtain ⟨η, hη⟩ := mt₁.isRealization.exists_rep v
    have hm : η ∈ (transportChoice (hδ' := hδ₁) (hle := h1) c).targetCarrier := by
      rw [← hc₁]; exact mt₁.isRealization.rep_mem _ _ hη
    have hm' : mulForms (δ₁ - δ₂) η ∈ mt₂.choice.targetCarrier := by
      rw [hc₂]; exact mulForms_mem_targetCarrier hc (δ₁ - δ₂) (by ring) hm
    obtain ⟨w, hw⟩ := mt₂.isRealization.surj _ hm'
    exact ⟨w, η, hη, hw⟩
  choose f hf using fwd
  choose g hg using bwd
  have hf_rep : ∀ w η, mt₂.rel w η → mt₁.rel (f w) (mulForms (δ₂ - δ₁) η) := by
    intro w η hη
    obtain ⟨η₀, hη₀, hv₀⟩ := hf w
    have hae : ∀ᵐ y : PlaneCoord, η₀ y = η y := FloerOperatorBound.target_rep_ae mt₂ hη₀ hη
    have hm' : mulForms (δ₂ - δ₁) η ∈ mt₁.choice.targetCarrier := by
      rw [hc₁]
      exact mulForms_mem_targetCarrier hc (δ₂ - δ₁) (by ring)
        (hc₂ ▸ mt₂.isRealization.rep_mem _ _ hη)
    exact mt₁.ae_rep (f w) _ _ hv₀ (hae.mono fun y hy => by simp [mulForms, hy]) hm'
  have hg_rep : ∀ v η, mt₁.rel v η → mt₂.rel (g v) (mulForms (δ₁ - δ₂) η) := by
    intro v η hη
    obtain ⟨η₀, hη₀, hw₀⟩ := hg v
    have hae : ∀ᵐ y : PlaneCoord, η₀ y = η y := FloerOperatorBound.target_rep_ae mt₁ hη₀ hη
    have hm' : mulForms (δ₁ - δ₂) η ∈ mt₂.choice.targetCarrier := by
      rw [hc₂]
      exact mulForms_mem_targetCarrier hc (δ₁ - δ₂) (by ring)
        (hc₁ ▸ mt₁.isRealization.rep_mem _ _ hη)
    exact mt₂.ae_rep (g v) _ _ hw₀ (hae.mono fun y hy => by simp [mulForms, hy]) hm'
  have hmul_cancel : ∀ (α : ℝ) (η : PlaneCoord → (PlaneCoord →L[ℝ] x.raw.target.E)),
      mulForms (-α) (mulForms α η) = η := by
    intro α η
    funext y
    simp only [mulForms, smul_smul, mul_comm (expWeight (-α) y), expWeight_mul_neg, one_smul]
  have hlin : ∀ (α : ℝ) (η₁ η₂ : PlaneCoord → (PlaneCoord →L[ℝ] x.raw.target.E)),
      mulForms α (η₁ + η₂) = mulForms α η₁ + mulForms α η₂ := fun _ _ _ => by
    funext y; simp [mulForms, smul_add]
  have hsmul : ∀ (α r : ℝ) (η : PlaneCoord → (PlaneCoord →L[ℝ] x.raw.target.E)),
      mulForms α (r • η) = r • mulForms α η := fun α r η => by
    funext y; exact smul_comm (expWeight α y) r (η y)
  let L : Y₂ →ₗ[ℝ] Y₁ :=
    { toFun := f
      map_add' := fun w w' => by
        obtain ⟨η, hη⟩ := mt₂.isRealization.exists_rep w
        obtain ⟨η', hη'⟩ := mt₂.isRealization.exists_rep w'
        have h1 := hf_rep _ _ (mt₂.isRealization.rel_add _ _ _ _ hη hη')
        rw [hlin] at h1
        exact mt₁.isRealization.unique _ _ _ h1
          (mt₁.isRealization.rel_add _ _ _ _ (hf_rep _ _ hη) (hf_rep _ _ hη'))
      map_smul' := fun r w => by
        obtain ⟨η, hη⟩ := mt₂.isRealization.exists_rep w
        have h1 := hf_rep _ _ (mt₂.isRealization.rel_smul r _ _ hη)
        rw [hsmul] at h1
        exact mt₁.isRealization.unique _ _ _ h1
          (mt₁.isRealization.rel_smul r _ _ (hf_rep _ _ hη)) }
  let L' : Y₁ →ₗ[ℝ] Y₂ :=
    { toFun := g
      map_add' := fun v v' => by
        obtain ⟨η, hη⟩ := mt₁.isRealization.exists_rep v
        obtain ⟨η', hη'⟩ := mt₁.isRealization.exists_rep v'
        have h1 := hg_rep _ _ (mt₁.isRealization.rel_add _ _ _ _ hη hη')
        rw [hlin] at h1
        exact mt₂.isRealization.unique _ _ _ h1
          (mt₂.isRealization.rel_add _ _ _ _ (hg_rep _ _ hη) (hg_rep _ _ hη'))
      map_smul' := fun r v => by
        obtain ⟨η, hη⟩ := mt₁.isRealization.exists_rep v
        have h1 := hg_rep _ _ (mt₁.isRealization.rel_smul r _ _ hη)
        rw [hsmul] at h1
        exact mt₂.isRealization.unique _ _ _ h1
          (mt₂.isRealization.rel_smul r _ _ (hg_rep _ _ hη)) }
  have hgf : ∀ w : Y₂, g (f w) = w := by
    intro w
    obtain ⟨η, hη⟩ := mt₂.isRealization.exists_rep w
    have h1 := hg_rep _ _ (hf_rep _ _ hη)
    have : δ₁ - δ₂ = -(δ₂ - δ₁) := by ring
    rw [this, hmul_cancel] at h1
    exact mt₂.isRealization.unique _ _ _ h1 hη
  have hfg : ∀ v : Y₁, f (g v) = v := by
    intro v
    obtain ⟨η, hη⟩ := mt₁.isRealization.exists_rep v
    have h1 := hf_rep _ _ (hg_rep _ _ hη)
    have : δ₂ - δ₁ = -(δ₁ - δ₂) := by ring
    rw [this, hmul_cancel] at h1
    exact mt₁.isRealization.unique _ _ _ h1 hη
  exact ⟨{ toLinearEquiv := LinearEquiv.ofLinear L L' (LinearMap.ext hfg) (LinearMap.ext hgf)
           continuous_toFun := target_mul_continuous mt₂ mt₁ L hf_rep
           continuous_invFun := target_mul_continuous mt₁ mt₂ L' hg_rep }, hf_rep⟩

/-! ### Exact affine conjugation identity on patches -/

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

/-- On any patch `P`, conjugating the weak Floer equation by `expWeight α` adds an `α`-linear
zeroth-order term. -/
private theorem weakEquation_mulWeight_affine {X : FloerCylinderInput}
    (C : FloerConnectionData X) {ξ : FloerAlong X} {η₁ η₂ η_α : FloerForms X}
    (α β : ℝ) (hβ : β ≠ 0)
    (h1 : FloerWeakEquation C .trajectory ξ η₁)
    (h2 : FloerWeakEquation C .trajectory (mulAlong (-β) ξ) η₂)
    (hα : FloerWeakEquation C .trajectory (mulAlong (-α) ξ) η_α) :
    ∀ᵐ y : PlaneCoord,
      mulForms α η_α y = η₁ y + (α / β) • (mulForms β η₂ y - η₁ y) := by
  have key : ∀ P : FloerPatch X, ∀ᵐ y : PlaneCoord, y ∈ P.region →
      mulForms α η_α y = η₁ y + (α / β) • (mulForms β η₂ y - η₁ y) := by
    intro P
    obtain ⟨U, V, hj1⟩ := (h1 P).1
    have hVmul : ∀ γ : ℝ, P.IsFirstJet (mulAlong (-γ) ξ) U
        (fun d y => expWeight (-γ) y • V d y +
          (if d = 1 then (-γ * deriv absSmooth (y 1) * expWeight (-γ) y) • P.vCoord ξ y else 0)) := by
      intro γ
      refine ⟨hj1.1, fun d i => ?_⟩
      have hd := weakDeriv_mul_smooth P.isOpen_region (contDiff_expWeight (-γ)) (hj1.2 d i)
      refine weakDeriv_congr_both P.isOpen_region
        (Eventually.of_forall fun y => by
          simp [FloerPatch.vCoord, mulAlong, _root_.map_smul])
        (Eventually.of_forall fun y => ?_) hd
      have hfd : fderiv ℝ (expWeight (-γ)) y (planeDir d) =
          if d = 1 then -γ * deriv absSmooth (y 1) * expWeight (-γ) y else 0 := by
        rw [(hasFDerivAt_expWeight (-γ) y).fderiv]
        fin_cases d <;> simp [planeDir, EuclideanSpace.single_apply]
      rw [hfd]
      split_ifs with hd1 <;> simp [hd1, map_add, _root_.map_smul]
    have hf1 := (h1 P).2 U V hj1
    have hf2 := (h2 P).2 U _ (hVmul β)
    have hfα := (hα P).2 U _ (hVmul α)
    refine (ae_restrict_iff' P.isOpen_region.measurableSet).1 ?_
    filter_upwards [hf1, hf2, hfα, ae_restrict_mem P.isOpen_region.measurableSet]
      with y hy1 hy2 hyα hyP
    have hm : X.liftMap y ∈ (chartAt X.target.B P.base).source := by
      have h' : X.liftMap y ∈ (extChartAt X.target.I P.base).source := P.inPatch (subset_closure hyP)
      rwa [extChartAt_source] at h'
    have inj := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.fromCoords_toCoords
      X P.base hm
    refine ContinuousLinearMap.ext fun v => ?_
    let S0 : (ℝ × ℝ) →L[ℝ] X.target.E :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv absSmooth (y 1) • P.vCoord ξ y)
    have hVeq : ∀ γ : ℝ,
        FloerColumns.atPoint (F := X)
          (fun d z => expWeight (-γ) z • V d z +
            (if d = 1 then (-γ * deriv absSmooth (z 1) * expWeight (-γ) z) • P.vCoord ξ z else 0)) y =
        expWeight (-γ) y • FloerColumns.atPoint (F := X) V y +
          (-γ * expWeight (-γ) y) • S0 := by
      intro γ
      refine ContinuousLinearMap.ext fun w => ?_
      simp only [FloerColumns.atPoint, S0, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, add_zero]
      module
    have hcoord : ∀ γ : ℝ, ∀ η : FloerForms X,
        (∀ w : PlaneCoord, X.toCoords P.base (X.liftMap y) (η y w) =
          floerPrincipalValue C .trajectory P.base (floerTS y) (P.vCoord (mulAlong (-γ) ξ) y)
            (FloerColumns.atPoint (F := X) U y)
            (FloerColumns.atPoint (F := X)
              (fun d z => expWeight (-γ) z • V d z +
                (if d = 1 then (-γ * deriv absSmooth (z 1) * expWeight (-γ) z) • P.vCoord ξ z else 0)) y)
            (floerTS w)) →
        X.toCoords P.base (X.liftMap y) (mulForms γ η y v) =
          X.toCoords P.base (X.liftMap y) (η₁ y v) -
            γ • cylinderProject (X.complexAt (floerTS y).2 P.base (X.localMap P.base (floerTS y)))
              S0 (floerTS v) := by
      intro γ η hηy
      have hvc : P.vCoord (mulAlong (-γ) ξ) y = expWeight (-γ) y • P.vCoord ξ y := by
        simp [FloerPatch.vCoord, mulAlong, _root_.map_smul]
      have h1' : X.toCoords P.base (X.liftMap y) (mulForms γ η y v) =
          expWeight γ y • X.toCoords P.base (X.liftMap y) (η y v) := by
        simp [mulForms, _root_.map_smul]
      rw [h1', hηy v, hvc, hVeq γ, principalValue_smul_add, ← hy1 v]
      have hcp : cylinderProject (X.complexAt (floerTS y).2 P.base (X.localMap P.base (floerTS y)))
          ((-γ * expWeight (-γ) y) • S0) (floerTS v) =
          (-γ * expWeight (-γ) y) •
            cylinderProject (X.complexAt (floerTS y).2 P.base (X.localMap P.base (floerTS y)))
              S0 (floerTS v) := by
        unfold cylinderProject
        simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.comp_apply, _root_.map_smul, smul_add]
        module
      rw [hcp, smul_add, smul_smul, expWeight_mul_neg, one_smul, smul_smul]
      have hmul : expWeight γ y * (-γ * expWeight (-γ) y) = -γ := by
        calc expWeight γ y * (-γ * expWeight (-γ) y)
            = -γ * (expWeight γ y * expWeight (-γ) y) := by ring
          _ = -γ * 1 := by rw [expWeight_mul_neg]
          _ = -γ := mul_one _
      rw [hmul, neg_smul, sub_eq_add_neg]
    have eqβ := hcoord β η₂ hy2
    have eqα := hcoord α η_α hyα
    have hto : X.toCoords P.base (X.liftMap y) (mulForms α η_α y v) =
        X.toCoords P.base (X.liftMap y)
          ((η₁ y + (α / β) • (mulForms β η₂ y - η₁ y)) v) := by
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sub_apply, map_add, _root_.map_smul, map_sub]
      rw [eqα, eqβ]
      have hdiv : (α / β) * β = α := div_mul_cancel₀ α hβ
      rw [show (X.toCoords P.base (X.liftMap y) (η₁ y v) -
            β • cylinderProject (X.complexAt (floerTS y).2 P.base (X.localMap P.base (floerTS y)))
              S0 (floerTS v)) - X.toCoords P.base (X.liftMap y) (η₁ y v) =
          -(β • cylinderProject (X.complexAt (floerTS y).2 P.base (X.localMap P.base (floerTS y)))
              S0 (floerTS v)) by abel,
        smul_neg, smul_smul, hdiv, sub_eq_add_neg]
    have e2 := congrArg (X.fromCoords P.base (extChartAt X.target.I P.base (X.liftMap y))) hto
    exact (inj _).symm.trans (e2.trans (inj _))
  choose Q hQ _ using FloerBridge.exists_patch X
  haveI : SecondCountableTopology PlaneCoord :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isInducing.secondCountableTopology
  obtain ⟨t, ht, htu⟩ := TopologicalSpace.isOpen_iUnion_countable (fun y => (Q y).region)
    (fun y => (Q y).isOpen_region)
  have h2' : ∀ᵐ z : PlaneCoord, ∀ y ∈ t, z ∈ (Q y).region →
      mulForms α η_α z = η₁ z + (α / β) • (mulForms β η₂ z - η₁ z) :=
    (ae_ball_iff ht).2 fun y _ => key (Q y)
  filter_upwards [h2'] with z hz
  have hm : z ∈ ⋃ y ∈ t, (Q y).region := by
    rw [htu]
    exact mem_iUnion.2 ⟨z, hQ z⟩
  obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hm
  exact hz y hy hzy

private theorem fredholmCondition_of_conj {W Y W' Y' : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    {A : W →L[ℝ] Y} (hA : fredholmCondition A) (e : W' ≃L[ℝ] W) (f : Y ≃L[ℝ] Y') :
    fredholmCondition ((f : Y →L[ℝ] Y').comp (A.comp (e : W' →L[ℝ] W))) := by
  let B : W' →L[ℝ] Y' := (f : Y →L[ℝ] Y').comp (A.comp (e : W' →L[ℝ] W))
  haveI : FiniteDimensional ℝ ↥(LinearMap.ker A.toLinearMap) := hA.2.1
  haveI : FiniteDimensional ℝ (Y ⧸ LinearMap.range A.toLinearMap) := hA.2.2
  refine ⟨?_, ?_, ?_⟩
  · have hr : Set.range B = f '' Set.range A := by
      ext y'
      constructor
      · rintro ⟨w', rfl⟩
        exact ⟨A (e w'), ⟨e w', rfl⟩, rfl⟩
      · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
        exact ⟨e.symm w, by simp [B]⟩
    rw [hr]
    exact f.toHomeomorph.isClosed_image.mpr hA.1
  · have hcomm : ∀ w' : W', A ((e : W' →L[ℝ] W) w') = (f.symm : Y' →L[ℝ] Y) (B w') := by
      intro w'; simp [B]
    have hinj : Function.Injective (squareKernelMap B A (e : W' →L[ℝ] W) (f.symm : Y' →L[ℝ] Y) hcomm) := by
      rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ h
      exact Subtype.ext (e.injective (congrArg Subtype.val h))
    exact FiniteDimensional.of_injective _ hinj
  · have hcomm : ∀ w : W, B ((e.symm : W →L[ℝ] W') w) = (f : Y →L[ℝ] Y') (A w) := by
      intro w; simp [B]
    have hsurj : Function.Surjective (squareCokernelMap A B (e.symm : W →L[ℝ] W') (f : Y →L[ℝ] Y') hcomm) := by
      intro q
      obtain ⟨y', rfl⟩ := Submodule.Quotient.mk_surjective _ q
      refine ⟨Submodule.Quotient.mk (f.symm y'), ?_⟩
      change Submodule.Quotient.mk (f (f.symm y')) = Submodule.Quotient.mk y'
      rw [f.apply_symm_apply]
    exact Module.Finite.of_surjective _ hsurj

/-! ### Main weight-invariance theorem -/

/-- Shrinking the exponential weight `δ` from `δ₂` to `δ₁` (`0 < δ₁ ≤ δ₂`) does not change
the Fredholm index of the Floer linearization. -/
theorem operatorIndex_eq_of_le_weight (x : FloerOperatorDatum) {δ₁ : ℝ}
    (hδ₁ : 0 < δ₁) (h12 : δ₁ ≤ x.raw.δ)
    {W₁ Y₁ W₂ Y₂ : Type}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    {D₁ : W₁ →L[ℝ] Y₁} {D₂ : W₂ →L[ℝ] Y₂}
    (hD₁ : IsFloerLinearization (withWeightDatum x hδ₁ h12) D₁)
    (hD₂ : IsFloerLinearization x D₂) :
    operatorIndex D₁ = operatorIndex D₂ := by
  rcases h12.eq_or_lt with hEq | hlt
  · have hx : withWeightDatum x hδ₁ h12 = x := by
      rcases x with ⟨⟨T, p, q, P, u, k, δ, hs⟩, hw⟩
      simp only [withWeightDatum, withWeightInput] at hEq ⊢
      subst hEq
      rfl
    rw [hx] at hD₁
    exact operatorIndex_eq_of_same_datum hD₁ hD₂
  · obtain ⟨c, hc⟩ := exists_choice_ge_two x
    -- Build canonical models at δ₁ and δ₂ = x.raw.δ with choice `c`
    let x₁ := withWeightDatum x hδ₁ h12
    let x₂ := withWeightDatum x x.raw.small.2.1 le_rfl
    have hx₂ : x₂ = x := by
      rcases x with ⟨⟨T, p, q, P, u, k, δ, hs⟩, hw⟩
      rfl
    obtain ⟨W₀, instW₀g, instW₀s, hW₀c, ms₁, hms₁c⟩ :=
      FloerModels.proved.1 x₁ (transportChoice (hδ' := hδ₁) (hle := h12) c)
    obtain ⟨Y₀, instY₀g, instY₀s, hY₀c, mt₁, hmt₁c⟩ :=
      FloerModels.proved.2.1 x₁ (transportChoice (hδ' := hδ₁) (hle := h12) c)
    letI := instW₀g; letI := instW₀s; letI := hW₀c
    letI := instY₀g; letI := instY₀s; letI := hY₀c
    obtain ⟨A₁, hA₁⟩ := FloerOperatorBound.proved x₁ W₀ Y₀ ms₁ mt₁
    obtain ⟨W₂', instW₂g, instW₂s, hW₂c, ms₂, hms₂c⟩ :=
      FloerModels.proved.1 x₂ (transportChoice (hδ' := x.raw.small.2.1) (hle := le_rfl) c)
    obtain ⟨Y₂', instY₂g, instY₂s, hY₂c, mt₂, hmt₂c⟩ :=
      FloerModels.proved.2.1 x₂ (transportChoice (hδ' := x.raw.small.2.1) (hle := le_rfl) c)
    letI := instW₂g; letI := instW₂s; letI := hW₂c
    letI := instY₂g; letI := instY₂s; letI := hY₂c
    obtain ⟨A₂, hA₂⟩ := FloerOperatorBound.proved x₂ W₂' Y₂' ms₂ mt₂
    obtain ⟨M₂, hM₂⟩ := source_mul_iso hc ms₁ ms₂ hms₁c hms₂c
    obtain ⟨N₂, hN₂⟩ := target_mul_iso hc mt₁ mt₂ hmt₁c hmt₂c
    let B₂ : W₀ →L[ℝ] Y₀ :=
      (N₂ : Y₂' →L[ℝ] Y₀).comp (A₂.comp (M₂.symm : W₀ →L[ℝ] W₂'))
    let B : Set.Icc (0 : ℝ) 1 → W₀ →L[ℝ] Y₀ :=
      fun s => A₁ + (s : ℝ) • (B₂ - A₁)
    have hBcont : Continuous B :=
      continuous_const.add (continuous_subtype_val.smul continuous_const)
    have hBfred : ∀ s : Set.Icc (0 : ℝ) 1, fredholmCondition (B s) := by
      intro s
      let δs : ℝ := δ₁ + (s : ℝ) * (x.raw.δ - δ₁)
      have hδs_pos : 0 < δs := by
        have hs0 : 0 ≤ (s : ℝ) := s.2.1
        have hdiff : 0 < x.raw.δ - δ₁ := sub_pos.mpr hlt
        dsimp only [δs]; nlinarith
      have hδs_le : δs ≤ x.raw.δ := by
        have hs1 : (s : ℝ) ≤ 1 := s.2.2
        have hdiff : 0 < x.raw.δ - δ₁ := sub_pos.mpr hlt
        dsimp only [δs]; nlinarith
      let xs := withWeightDatum x hδs_pos hδs_le
      obtain ⟨Ws, instWsg, instWss, hWsc, mss, hmssc⟩ :=
        FloerModels.proved.1 xs (transportChoice (hδ' := hδs_pos) (hle := hδs_le) c)
      obtain ⟨Ys, instYsg, instYss, hYsc, mts, hmtssc⟩ :=
        FloerModels.proved.2.1 xs (transportChoice (hδ' := hδs_pos) (hle := hδs_le) c)
      letI := instWsg; letI := instWss; letI := hWsc
      letI := instYsg; letI := instYss; letI := hYsc
      obtain ⟨As, hAs⟩ := FloerOperatorBound.proved xs Ws Ys mss mts
      obtain ⟨Ms, hMs⟩ := source_mul_iso hc ms₁ mss hms₁c hmssc
      obtain ⟨Ns, hNs⟩ := target_mul_iso hc mt₁ mts hmt₁c hmtssc
      have hBs_eq : B s = (Ns : Ys →L[ℝ] Y₀).comp (As.comp (Ms.symm : W₀ →L[ℝ] Ws)) := by
        ext w
        obtain ⟨C⟩ := hA₁.1
        obtain ⟨ξ, hξ⟩ := ms₁.isRealization.exists_rep w
        obtain ⟨η₁, hη₁⟩ := mt₁.isRealization.exists_rep (A₁ w)
        obtain ⟨η₂, hη₂⟩ := mt₂.isRealization.exists_rep (A₂ (M₂.symm w))
        obtain ⟨ηs, hηs⟩ := mts.isRealization.exists_rep (As (Ms.symm w))
        have hmul_cancel : ∀ (γ : ℝ), mulAlong (-γ) (mulAlong γ ξ) = ξ := by
          intro γ; funext y
          simp only [mulAlong, smul_smul, mul_comm (expWeight (-γ) y), expWeight_mul_neg, one_smul]
        have hξ₂ : ms₂.rel (M₂.symm w) (mulAlong (-(x.raw.δ - δ₁)) ξ) := by
          obtain ⟨ζ, hζ⟩ := ms₂.isRealization.exists_rep (M₂.symm w)
          have h1 := hM₂ _ _ hζ
          rw [M₂.apply_symm_apply] at h1
          have hae := FloerOperatorBound.source_rep_ae ms₁ h1 hξ
          have hm' : mulAlong (-(x.raw.δ - δ₁)) ξ ∈ ms₂.choice.sourceCarrier := by
            rw [hms₂c]
            exact mulAlong_mem_sourceCarrier hc (-(x.raw.δ - δ₁)) (by ring)
              (hms₁c ▸ ms₁.isRealization.rep_mem _ _ hξ)
          refine ms₂.ae_rep _ ζ _ hζ ?_ hm'
          filter_upwards [hae] with y hy
          have hcancel := congrArg (fun v => expWeight (-(x.raw.δ - δ₁)) y • v) hy
          simp only [mulAlong, smul_smul, mul_comm (expWeight (-(x.raw.δ - δ₁)) y),
            expWeight_mul_neg, one_smul] at hcancel
          exact hcancel
        have hξs : mss.rel (Ms.symm w) (mulAlong (-(δs - δ₁)) ξ) := by
          obtain ⟨ζ, hζ⟩ := mss.isRealization.exists_rep (Ms.symm w)
          have h1 := hMs _ _ hζ
          rw [Ms.apply_symm_apply] at h1
          have hae := FloerOperatorBound.source_rep_ae ms₁ h1 hξ
          have hm' : mulAlong (-(δs - δ₁)) ξ ∈ mss.choice.sourceCarrier := by
            rw [hmssc]
            exact mulAlong_mem_sourceCarrier hc (-(δs - δ₁)) (by ring)
              (hms₁c ▸ ms₁.isRealization.rep_mem _ _ hξ)
          refine mss.ae_rep _ ζ _ hζ ?_ hm'
          filter_upwards [hae] with y hy
          have hcancel := congrArg (fun v => expWeight (-(δs - δ₁)) y • v) hy
          simp only [mulAlong, smul_smul, mul_comm (expWeight (-(δs - δ₁)) y),
            expWeight_mul_neg, one_smul] at hcancel
          exact hcancel
        have heq1 : FloerWeakEquation C .trajectory ξ η₁ := hA₁.weak C hξ hη₁
        have heq2 : FloerWeakEquation C .trajectory (mulAlong (-(x.raw.δ - δ₁)) ξ) η₂ :=
          weakEquation_of_transportConn (hA₂.weak (transportConn hδ₁ h12 x.raw.small.2.1 le_rfl C) hξ₂ hη₂)
        have heqs : FloerWeakEquation C .trajectory (mulAlong (-(δs - δ₁)) ξ) ηs :=
          weakEquation_of_transportConn (hAs.weak (transportConn hδ₁ h12 hδs_pos hδs_le C) hξs hηs)
        have haff := weakEquation_mulWeight_affine C (δs - δ₁) (x.raw.δ - δ₁)
          (sub_ne_zero.mpr hlt.ne') heq1 heq2 heqs
        have hsdiv : (δs - δ₁) / (x.raw.δ - δ₁) = (s : ℝ) := by
          dsimp only [δs]
          rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hlt.ne')]
        have hrel_lhs : mt₁.rel (B s w)
            (η₁ + (s : ℝ) • ((mulForms (x.raw.δ - δ₁) η₂ : FloerForms x₁.raw) - η₁)) := by
          have hB₂w : mt₁.rel (B₂ w) (mulForms (x.raw.δ - δ₁) η₂) := hN₂ _ _ hη₂
          have hsub := FloerOperatorBound.target_sub mt₁ hB₂w hη₁
          have hsm := mt₁.isRealization.rel_smul (s : ℝ) _ _ hsub
          exact mt₁.isRealization.rel_add _ _ _ _ hη₁ hsm
        have hrel_rhs : mt₁.rel (Ns (As (Ms.symm w))) (mulForms (δs - δ₁) ηs) := hNs _ _ hηs
        have hae' : AEEqOnPlane (mulForms (δs - δ₁) ηs)
            (η₁ + (s : ℝ) • ((mulForms (x.raw.δ - δ₁) η₂ : FloerForms x₁.raw) - η₁)) := by
          filter_upwards [haff] with y hy
          rw [hsdiv] at hy
          exact hy
        exact mt₁.isRealization.unique _ _ _ hrel_lhs
          (mt₁.ae_rep _ _ _ hrel_rhs hae' (mt₁.isRealization.rep_mem _ _ hrel_lhs))
      rw [hBs_eq]
      have hAs_fred : fredholmCondition As := FloerOperatorFredholm.proved xs Ws Ys mss mts As hAs
      exact fredholmCondition_of_conj hAs_fred Ms.symm Ns
    have hidx := operatorIndex_eq_of_continuous_family hBcont hBfred
    have hB0 : B ⟨0, left_mem_Icc.mpr zero_le_one⟩ = A₁ := by
      ext w; simp [B]
    have hB1 : B ⟨1, right_mem_Icc.mpr zero_le_one⟩ = B₂ := by
      ext w; simp [B]
    rw [hB0, hB1] at hidx
    have h1eq : operatorIndex D₁ = operatorIndex A₁ :=
      operatorIndex_eq_of_same_datum hD₁ ⟨hW₀c, hY₀c, ms₁, mt₁, hA₁⟩
    have h2eq : operatorIndex B₂ = operatorIndex A₂ := by
      refine operatorIndex_eq_of_conj B₂ A₂ M₂.symm N₂.symm fun w => ?_
      change N₂.symm (N₂ (A₂ (M₂.symm w))) = A₂ (M₂.symm w)
      exact N₂.symm_apply_apply _
    have h3eq : operatorIndex A₂ = operatorIndex D₂ := by
      have hA₂' : IsFloerLinearization x A₂ := by
        rw [← hx₂]; exact ⟨hW₂c, hY₂c, ms₂, mt₂, hA₂⟩
      exact operatorIndex_eq_of_same_datum hA₂' hD₂
    exact h1eq.trans (hidx.trans (h2eq.trans h3eq))

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index
