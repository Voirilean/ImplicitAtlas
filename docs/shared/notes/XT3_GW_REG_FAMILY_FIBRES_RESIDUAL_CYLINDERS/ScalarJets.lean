import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders.WeakProduct
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders.WeightedL2

/-!
# Cylindrical Period Measures and Scalar Weak Jets

Establishes:
1. `measurableSet_period`, `restrict_period_le_strip`, `ae_period_of_ae_strip`, `period_ae_mem_strip`.
2. `HasScalarJet`: scalar wrapper around `HasCovJet U 0 n` with `step`, `nil`, `mono`, `of_step`,
   and `congr_fun`.
3. `partialWord` algebra for `ContDiffOn ℝ (m : WithTop ℕ∞)` (`contDiffOn_nat`, `congr_open`,
   `add_nat`, `const_mul_nat`, `mul_nat`).
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders

set_option maxHeartbeats 2000000

section PeriodVsStrip

lemma measurableSet_period (r : CylinderRegion) : MeasurableSet r.period := by
  have h0 : Continuous (fun y : PlaneCoord => y 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous (fun y : PlaneCoord => y 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
  cases r with
  | positive a =>
    exact (isClosed_le continuous_const h0).measurableSet.inter
      ((isOpen_lt h0 continuous_const).measurableSet.inter
        (isClosed_le continuous_const h1).measurableSet)
  | negative a =>
    exact (isClosed_le continuous_const h0).measurableSet.inter
      ((isOpen_lt h0 continuous_const).measurableSet.inter
        (isClosed_le h1 continuous_const).measurableSet)
  | finite a b =>
    exact (isClosed_le continuous_const h0).measurableSet.inter
      ((isOpen_lt h0 continuous_const).measurableSet.inter
        ((isClosed_le continuous_const h1).measurableSet.inter
          (isClosed_le h1 continuous_const).measurableSet))

lemma volume_coord_one_eq_zero (c : ℝ) :
    volume {y : PlaneCoord | y 1 = c} = 0 := by
  have hpre : {y : PlaneCoord | y 1 = c} =
      planeCoordMeasurableEquiv ⁻¹' (Set.univ ×ˢ ({c} : Set ℝ)) := by
    ext y
    simp only [mem_setOf_eq, mem_preimage, mem_prod, mem_univ, mem_singleton_iff, true_and]
    rfl
  rw [hpre, volume_preserving_planeCoordMeasurableEquiv.measure_preimage
    (MeasurableSet.univ.prod (measurableSet_singleton c)).nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

lemma restrict_period_le_strip (r : CylinderRegion) :
    volume.restrict r.period ≤ volume.restrict r.strip := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
  have hdiff : s ∩ r.period ⊆ (s ∩ r.strip) ∪ (r.period \ r.strip) := fun y hy => by
    by_cases h : y ∈ r.strip
    · exact Or.inl ⟨hy.1, h⟩
    · exact Or.inr ⟨hy.2, h⟩
  have hzero : volume (r.period \ r.strip) = 0 := by
    cases r with
    | positive a =>
      have hsub : (CylinderRegion.positive a).period \ (CylinderRegion.positive a).strip ⊆
          {y : PlaneCoord | y 1 = a} := by
        rintro y ⟨hy1, hy2⟩
        exact le_antisymm (not_lt.mp hy2) hy1.2.2
      exact measure_mono_null hsub (volume_coord_one_eq_zero a)
    | negative a =>
      have hsub : (CylinderRegion.negative a).period \ (CylinderRegion.negative a).strip ⊆
          {y : PlaneCoord | y 1 = a} := by
        rintro y ⟨hy1, hy2⟩
        exact le_antisymm hy1.2.2 (not_lt.mp hy2)
      exact measure_mono_null hsub (volume_coord_one_eq_zero a)
    | finite a b =>
      have hsub : (CylinderRegion.finite a b).period \ (CylinderRegion.finite a b).strip ⊆
          {y : PlaneCoord | y 1 = a} ∪ {y : PlaneCoord | y 1 = b} := by
        rintro y ⟨hy1, hy2⟩
        have hbounds : a ≤ y 1 ∧ y 1 ≤ b := hy1.2.2
        have hnot : ¬ (a < y 1 ∧ y 1 < b) := hy2
        by_cases h1 : a < y 1
        · right
          have : ¬ y 1 < b := fun h2 => hnot ⟨h1, h2⟩
          exact le_antisymm hbounds.2 (not_lt.mp this)
        · left
          exact le_antisymm (not_lt.mp h1) hbounds.1
      exact measure_mono_null hsub
        (measure_union_null (volume_coord_one_eq_zero a) (volume_coord_one_eq_zero b))
  calc volume (s ∩ r.period)
      ≤ volume ((s ∩ r.strip) ∪ (r.period \ r.strip)) := measure_mono hdiff
    _ ≤ volume (s ∩ r.strip) + volume (r.period \ r.strip) := measure_union_le _ _
    _ = volume (s ∩ r.strip) := by rw [hzero, add_zero]

lemma ae_period_of_ae_strip {r : CylinderRegion} {p : PlaneCoord → Prop}
    (h : ∀ᵐ y ∂(volume.restrict r.strip), p y) :
    ∀ᵐ y ∂(volume.restrict r.period), p y :=
  ae_mono (restrict_period_le_strip r) h

lemma period_ae_mem_strip (r : CylinderRegion) :
    ∀ᵐ y ∂(volume.restrict r.period), y ∈ r.strip :=
  ae_period_of_ae_strip (ae_restrict_mem r.isOpen_strip.measurableSet)

end PeriodVsStrip

section ScalarJets

/-- Scalar `HasCovJet` wrapper using `Unit` as the index type. -/
def HasScalarJet (U : Set PlaneCoord) (n : ℕ) (f : PlaneCoord → ℝ)
    (J : List (Fin 2) → PlaneCoord → ℝ) : Prop :=
  HasCovJet U 0 n (fun y (_ : Unit) => f y) (fun w y _ => J w y)

lemma hasScalarJet_step {U : Set PlaneCoord} (hU : IsOpen U) {n : ℕ}
    {f : PlaneCoord → ℝ} {J : List (Fin 2) → PlaneCoord → ℝ}
    (hJ : HasScalarJet U n f J) {d : Fin 2} {w : List (Fin 2)} (hw : w.length + 1 ≤ n) :
    chartWeakDeriv U (planeDir d) (J w) (J (d :: w)) :=
  hasCovJet_step hU hJ hw ()

lemma hasScalarJet_nil {U : Set PlaneCoord} {n : ℕ}
    {f : PlaneCoord → ℝ} {J : List (Fin 2) → PlaneCoord → ℝ}
    (hJ : HasScalarJet U n f J) : f =ᵐ[volume.restrict U] J [] :=
  (hJ [] (Nat.zero_le n)).mono fun _ h => congrFun h ()

lemma hasScalarJet_mono {U : Set PlaneCoord} {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂)
    {f : PlaneCoord → ℝ} {J : List (Fin 2) → PlaneCoord → ℝ}
    (hJ : HasScalarJet U n₂ f J) : HasScalarJet U n₁ f J :=
  fun w hw => hJ w (hw.trans hle)

lemma hasScalarJet_of_step {U : Set PlaneCoord} {n : ℕ} {f : PlaneCoord → ℝ}
    {J : List (Fin 2) → PlaneCoord → ℝ}
    (h0 : f =ᵐ[volume.restrict U] J [])
    (hstep : ∀ (d : Fin 2) (w : List (Fin 2)), w.length + 1 ≤ n →
      chartWeakDeriv U (planeDir d) (J w) (J (d :: w))) :
    HasScalarJet U n f J := by
  intro w hw
  induction w with
  | nil => exact h0.mono fun _ h => funext fun _ => h
  | cons d w ih =>
    refine ⟨fun y _ => J w y, ih (Nat.le_of_succ_le hw), ?_⟩
    rw [chartWeakCovDeriv_zero_iff]
    intro _
    exact hstep d w hw

lemma hasScalarJet_congr_fun {U : Set PlaneCoord} (hU : IsOpen U) {n : ℕ}
    {f g : PlaneCoord → ℝ} {J : List (Fin 2) → PlaneCoord → ℝ}
    (hfg : EqOn f g U) (hJ : HasScalarJet U n f J) :
    HasScalarJet U n g J := by
  refine hasScalarJet_of_step ?_ (fun d w hw => hasScalarJet_step hU hJ hw)
  have h1 : g =ᵐ[volume.restrict U] f :=
    (ae_restrict_mem hU.measurableSet).mono fun y hy => (hfg hy).symm
  exact h1.trans (hasScalarJet_nil hJ)

lemma partialWord_contDiffOn_nat {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ}
    {f : PlaneCoord → ℝ} (hf : ContDiffOn ℝ (m : WithTop ℕ∞) f U) :
    ∀ w : List (Fin 2), w.length ≤ m →
      ContDiffOn ℝ ((m - w.length : ℕ) : WithTop ℕ∞) (partialWord w f) U
  | [], _ => by simpa using hf
  | d :: w, hw => by
    have hw' : w.length ≤ m := Nat.le_of_succ_le hw
    have ih := partialWord_contDiffOn_nat hU hf w hw'
    have hsplit : ((m - w.length : ℕ) : WithTop ℕ∞) =
        ((m - (d :: w).length : ℕ) : WithTop ℕ∞) + 1 := by
      have heq : m - w.length = (m - (w.length + 1)) + 1 := by simp at hw; omega
      simp only [List.length_cons, heq, Nat.cast_add, Nat.cast_one]
    rw [hsplit] at ih
    exact (ih.fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const

lemma partialWord_congr_open {U : Set PlaneCoord} (hU : IsOpen U) {f g : PlaneCoord → ℝ}
    (hfg : EqOn f g U) : ∀ w : List (Fin 2), EqOn (partialWord w f) (partialWord w g) U
  | [] => hfg
  | d :: w => fun y hy => by
    have ih := partialWord_congr_open hU hfg w
    have hev : partialWord w f =ᶠ[𝓝 y] partialWord w g :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hy, ih⟩
    simp only [partialWord, hev.fderiv_eq]

lemma partialWord_add_nat {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ}
    {f₁ f₂ : PlaneCoord → ℝ} (h₁ : ContDiffOn ℝ (m : WithTop ℕ∞) f₁ U)
    (h₂ : ContDiffOn ℝ (m : WithTop ℕ∞) f₂ U) :
    ∀ w : List (Fin 2), w.length ≤ m →
      EqOn (partialWord w (fun y => f₁ y + f₂ y))
        (fun y => partialWord w f₁ y + partialWord w f₂ y) U
  | [], _ => fun _ _ => rfl
  | d :: w, hw => fun y hy => by
    have ih := partialWord_add_nat hU h₁ h₂ w (Nat.le_of_succ_le hw)
    have hcd1 := partialWord_contDiffOn_nat hU h₁ w (Nat.le_of_succ_le hw)
    have hcd2 := partialWord_contDiffOn_nat hU h₂ w (Nat.le_of_succ_le hw)
    have h1ge : (1 : WithTop ℕ∞) ≤ ((m - w.length : ℕ) : WithTop ℕ∞) := by
      have : 1 ≤ m - w.length := by simp at hw; omega
      exact_mod_cast this
    have hd1 : DifferentiableAt ℝ (partialWord w f₁) y :=
      ((hcd1.of_le h1ge).contDiffAt (hU.mem_nhds hy)).differentiableAt le_rfl
    have hd2 : DifferentiableAt ℝ (partialWord w f₂) y :=
      ((hcd2.of_le h1ge).contDiffAt (hU.mem_nhds hy)).differentiableAt le_rfl
    have hev : partialWord w (fun x => f₁ x + f₂ x) =ᶠ[𝓝 y]
        fun x => partialWord w f₁ x + partialWord w f₂ x :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hy, ih⟩
    simp only [partialWord, hev.fderiv_eq, (hd1.hasFDerivAt.add hd2.hasFDerivAt).fderiv,
      ContinuousLinearMap.add_apply]

lemma partialWord_const_mul_nat {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ} (c : ℝ)
    {f : PlaneCoord → ℝ} (hf : ContDiffOn ℝ (m : WithTop ℕ∞) f U) :
    ∀ w : List (Fin 2), w.length ≤ m →
      EqOn (partialWord w (fun y => c * f y)) (fun y => c * partialWord w f y) U
  | [], _ => fun _ _ => rfl
  | d :: w, hw => fun y hy => by
    have ih := partialWord_const_mul_nat hU c hf w (Nat.le_of_succ_le hw)
    have hcd := partialWord_contDiffOn_nat hU hf w (Nat.le_of_succ_le hw)
    have h1ge : (1 : WithTop ℕ∞) ≤ ((m - w.length : ℕ) : WithTop ℕ∞) := by
      have : 1 ≤ m - w.length := by simp at hw; omega
      exact_mod_cast this
    have hd : DifferentiableAt ℝ (partialWord w f) y :=
      ((hcd.of_le h1ge).contDiffAt (hU.mem_nhds hy)).differentiableAt le_rfl
    have hev : partialWord w (fun x => c * f x) =ᶠ[𝓝 y] fun x => c * partialWord w f x :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hy, ih⟩
    simp only [partialWord, hev.fderiv_eq, (hd.hasFDerivAt.const_mul c).fderiv,
      ContinuousLinearMap.smul_apply, smul_eq_mul]

private lemma list_hasFDerivAt_sum {α : Type*} (L : List α) (f : α → PlaneCoord → ℝ)
    (df : α → PlaneCoord →L[ℝ] ℝ) (y : PlaneCoord)
    (hL : ∀ a ∈ L, HasFDerivAt (f a) (df a) y) :
    HasFDerivAt (fun x => (L.map (fun a => f a x)).sum) ((L.map df).sum) y := by
  induction L with
  | nil => simpa using hasFDerivAt_const (0 : ℝ) y
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hL a (by simp)).add (ih fun b hb => hL b (by simp [hb]))

private lemma list_map_sum_apply {α : Type*} (L : List α) (df : α → PlaneCoord →L[ℝ] ℝ)
    (v : PlaneCoord) : ((L.map df).sum) v = (L.map (fun a => df a v)).sum := by
  induction L with
  | nil => simp
  | cons a l ih => simp [ih]

private lemma list_map_add_sum {α : Type*} (L : List α) (g₁ g₂ : α → ℝ) :
    (L.map (fun a => g₁ a + g₂ a)).sum = (L.map g₁).sum + (L.map g₂).sum := by
  induction L with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma partialWord_mul_nat {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ}
    {f₁ f₂ : PlaneCoord → ℝ} (h₁ : ContDiffOn ℝ (m : WithTop ℕ∞) f₁ U)
    (h₂ : ContDiffOn ℝ (m : WithTop ℕ∞) f₂ U) :
    ∀ w : List (Fin 2), w.length ≤ m →
      EqOn (partialWord w (fun y => f₁ y * f₂ y))
        (fun y => ((leibnizTerms w).map (fun p => partialWord p.1 f₁ y * partialWord p.2 f₂ y)).sum) U
  | [], _ => fun _ _ => by simp [partialWord, leibnizTerms]
  | d :: w, hw => fun y hy => by
    have ih := partialWord_mul_nat hU h₁ h₂ w (Nat.le_of_succ_le hw)
    have hev : partialWord w (fun x => f₁ x * f₂ x) =ᶠ[𝓝 y]
        fun x => ((leibnizTerms w).map (fun p => partialWord p.1 f₁ x * partialWord p.2 f₂ x)).sum :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hy, ih⟩
    let df : List (Fin 2) × List (Fin 2) → PlaneCoord →L[ℝ] ℝ := fun p =>
      partialWord p.1 f₁ y • fderiv ℝ (partialWord p.2 f₂) y +
        partialWord p.2 f₂ y • fderiv ℝ (partialWord p.1 f₁) y
    have hterm : ∀ p ∈ leibnizTerms w,
        HasFDerivAt (fun x => partialWord p.1 f₁ x * partialWord p.2 f₂ x) (df p) y := by
      intro p hp
      have hlen := leibnizTerms_mem_length hp
      have h1_le : (1 : WithTop ℕ∞) ≤ ((m - p.1.length : ℕ) : WithTop ℕ∞) := by
        have : 1 ≤ m - p.1.length := by simp at hw; omega
        exact_mod_cast this
      have h2_le : (1 : WithTop ℕ∞) ≤ ((m - p.2.length : ℕ) : WithTop ℕ∞) := by
        have : 1 ≤ m - p.2.length := by simp at hw; omega
        exact_mod_cast this
      have hd1 : DifferentiableAt ℝ (partialWord p.1 f₁) y :=
        (((partialWord_contDiffOn_nat hU h₁ p.1 (by simp at hw; omega)).of_le h1_le).contDiffAt
          (hU.mem_nhds hy)).differentiableAt le_rfl
      have hd2 : DifferentiableAt ℝ (partialWord p.2 f₂) y :=
        (((partialWord_contDiffOn_nat hU h₂ p.2 (by simp at hw; omega)).of_le h2_le).contDiffAt
          (hU.mem_nhds hy)).differentiableAt le_rfl
      exact hd1.hasFDerivAt.mul hd2.hasFDerivAt
    have hsum := list_hasFDerivAt_sum (leibnizTerms w)
      (fun p x => partialWord p.1 f₁ x * partialWord p.2 f₂ x) df y hterm
    simp only [partialWord, hev.fderiv_eq, hsum.fderiv, list_map_sum_apply, leibnizTerms,
      List.map_append, List.sum_append, List.map_map]
    have hpt : (leibnizTerms w).map (fun p => df p (planeDir d)) =
        (leibnizTerms w).map (fun p => partialWord (d :: p.1) f₁ y * partialWord p.2 f₂ y +
          partialWord p.1 f₁ y * partialWord (d :: p.2) f₂ y) := by
      refine List.map_congr_left fun p _ => ?_
      simp only [df, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
        partialWord]
      ring
    rw [hpt, list_map_add_sum]
    rfl

end ScalarJets

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders
