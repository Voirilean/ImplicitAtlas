import ImplicitAtlas.Specs.Full.AN.WeightedSobolev

/-!
# Weighted `L²` Bounds on Cylindrical Periods

Defines `WeightedL2 r δ f L` for scalar functions on `r.period` with exponential weight
`e^{2 δ r.distance}`, and proves algebraic closure under `congr_ae`, `mono`, `zero`, `const_mul`,
`mul_bound`, `add`, `list_sum`, and `finset_sum`.
-/

noncomputable section

open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders

set_option maxHeartbeats 1200000

/-- Scalar weighted `L²` bound on `r.period` with weight `e^{2 δ r.distance}`. -/
def WeightedL2 (r : CylinderRegion) (δ : ℝ) (f : PlaneCoord → ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧
  AEStronglyMeasurable f (volume.restrict r.period) ∧
  Integrable (fun y => (f y) ^ 2 * Real.exp (2 * δ * r.distance y)) (volume.restrict r.period) ∧
  ∫ y in r.period, (f y) ^ 2 * Real.exp (2 * δ * r.distance y) ≤ L ^ 2

lemma WeightedL2.congr_ae {r : CylinderRegion} {δ L : ℝ} {f g : PlaneCoord → ℝ}
    (h : WeightedL2 r δ f L) (hfg : f =ᵐ[volume.restrict r.period] g) :
    WeightedL2 r δ g L := by
  have hsq : (fun y => (f y) ^ 2 * Real.exp (2 * δ * r.distance y)) =ᵐ[volume.restrict r.period]
      (fun y => (g y) ^ 2 * Real.exp (2 * δ * r.distance y)) :=
    hfg.mono fun y hy => by simp [hy]
  exact ⟨h.1, h.2.1.congr hfg, h.2.2.1.congr hsq, (integral_congr_ae hsq.symm).trans_le h.2.2.2⟩

lemma WeightedL2.mono {r : CylinderRegion} {δ L₁ L₂ : ℝ} {f : PlaneCoord → ℝ}
    (h : WeightedL2 r δ f L₁) (hle : L₁ ≤ L₂) : WeightedL2 r δ f L₂ :=
  ⟨h.1.trans hle, h.2.1, h.2.2.1,
    h.2.2.2.trans ((sq_le_sq₀ h.1 (h.1.trans hle)).mpr hle)⟩

lemma WeightedL2.zero (r : CylinderRegion) (δ : ℝ) :
    WeightedL2 r δ (fun _ => 0) 0 := by
  refine ⟨le_rfl, aestronglyMeasurable_const, ?_, ?_⟩
  · simp [integrable_zero]
  · simp

lemma WeightedL2.const_mul {r : CylinderRegion} {δ L : ℝ} {f : PlaneCoord → ℝ} (c : ℝ)
    (h : WeightedL2 r δ f L) :
    WeightedL2 r δ (fun y => c * f y) (|c| * L) := by
  have heq : (fun y => (c * f y) ^ 2 * Real.exp (2 * δ * r.distance y)) =
      fun y => c ^ 2 * ((f y) ^ 2 * Real.exp (2 * δ * r.distance y)) := by
    ext y; ring
  refine ⟨mul_nonneg (abs_nonneg c) h.1, h.2.1.const_mul c, ?_, ?_⟩
  · rw [heq]; exact h.2.2.1.const_mul (c ^ 2)
  · rw [heq, integral_mul_left, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_left h.2.2.2 (sq_nonneg c)

lemma WeightedL2.mul_bound {r : CylinderRegion} {δ M L : ℝ} {a f : PlaneCoord → ℝ}
    (hM : 0 ≤ M) (ha_meas : AEStronglyMeasurable a (volume.restrict r.period))
    (ha : ∀ᵐ y ∂(volume.restrict r.period), |a y| ≤ M)
    (hf : WeightedL2 r δ f L) :
    WeightedL2 r δ (fun y => a y * f y) (M * L) := by
  have hmeas : AEStronglyMeasurable (fun y => a y * f y) (volume.restrict r.period) :=
    ha_meas.mul hf.2.1
  have hpt : ∀ᵐ y ∂(volume.restrict r.period),
      (a y * f y) ^ 2 * Real.exp (2 * δ * r.distance y) ≤
        M ^ 2 * ((f y) ^ 2 * Real.exp (2 * δ * r.distance y)) := by
    filter_upwards [ha] with y hy
    have hsq : (a y) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (a y)]; exact (sq_le_sq₀ (abs_nonneg _) hM).mpr hy
    have h1 : (a y * f y) ^ 2 ≤ M ^ 2 * (f y) ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    calc (a y * f y) ^ 2 * Real.exp (2 * δ * r.distance y)
        ≤ M ^ 2 * (f y) ^ 2 * Real.exp (2 * δ * r.distance y) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = M ^ 2 * ((f y) ^ 2 * Real.exp (2 * δ * r.distance y)) := by ring
  have hint : Integrable (fun y => (a y * f y) ^ 2 * Real.exp (2 * δ * r.distance y))
      (volume.restrict r.period) := by
    refine (hf.2.2.1.const_mul (M ^ 2)).mono' ?_ ?_
    · exact (hmeas.pow 2).mul
        (Real.continuous_exp.comp (continuous_const.mul r.continuous_distance)).aestronglyMeasurable
    · filter_upwards [hpt] with y hy
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      exact hy
  refine ⟨mul_nonneg hM hf.1, hmeas, hint, ?_⟩
  calc ∫ y in r.period, (a y * f y) ^ 2 * Real.exp (2 * δ * r.distance y)
      ≤ ∫ y in r.period, M ^ 2 * ((f y) ^ 2 * Real.exp (2 * δ * r.distance y)) :=
        integral_mono_ae hint (hf.2.2.1.const_mul (M ^ 2)) hpt
    _ = M ^ 2 * ∫ y in r.period, (f y) ^ 2 * Real.exp (2 * δ * r.distance y) := integral_mul_left _ _
    _ ≤ M ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_left hf.2.2.2 (sq_nonneg M)
    _ = (M * L) ^ 2 := (mul_pow M L 2).symm

lemma WeightedL2.add {r : CylinderRegion} {δ L₁ L₂ : ℝ} {f₁ f₂ : PlaneCoord → ℝ}
    (h₁ : WeightedL2 r δ f₁ L₁) (h₂ : WeightedL2 r δ f₂ L₂) :
    WeightedL2 r δ (fun y => f₁ y + f₂ y) (Real.sqrt 2 * (L₁ + L₂)) := by
  have hmeas : AEStronglyMeasurable (fun y => f₁ y + f₂ y) (volume.restrict r.period) :=
    h₁.2.1.add h₂.2.1
  have hpt : ∀ y : PlaneCoord,
      (f₁ y + f₂ y) ^ 2 * Real.exp (2 * δ * r.distance y) ≤
        2 * ((f₁ y) ^ 2 * Real.exp (2 * δ * r.distance y)) +
        2 * ((f₂ y) ^ 2 * Real.exp (2 * δ * r.distance y)) := fun y => by
    have hsq : (f₁ y + f₂ y) ^ 2 ≤ 2 * (f₁ y) ^ 2 + 2 * (f₂ y) ^ 2 := by
      nlinarith [sq_nonneg (f₁ y - f₂ y)]
    calc (f₁ y + f₂ y) ^ 2 * Real.exp (2 * δ * r.distance y)
        ≤ (2 * (f₁ y) ^ 2 + 2 * (f₂ y) ^ 2) * Real.exp (2 * δ * r.distance y) :=
          mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
      _ = 2 * ((f₁ y) ^ 2 * Real.exp (2 * δ * r.distance y)) +
          2 * ((f₂ y) ^ 2 * Real.exp (2 * δ * r.distance y)) := by ring
  have hdom : Integrable (fun y =>
      2 * ((f₁ y) ^ 2 * Real.exp (2 * δ * r.distance y)) +
      2 * ((f₂ y) ^ 2 * Real.exp (2 * δ * r.distance y))) (volume.restrict r.period) :=
    (h₁.2.2.1.const_mul 2).add (h₂.2.2.1.const_mul 2)
  have hint : Integrable (fun y => (f₁ y + f₂ y) ^ 2 * Real.exp (2 * δ * r.distance y))
      (volume.restrict r.period) := by
    refine hdom.mono' ?_ (Eventually.of_forall fun y => ?_)
    · exact (hmeas.pow 2).mul
        (Real.continuous_exp.comp (continuous_const.mul r.continuous_distance)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      exact hpt y
  refine ⟨mul_nonneg (Real.sqrt_nonneg 2) (add_nonneg h₁.1 h₂.1), hmeas, hint, ?_⟩
  calc ∫ y in r.period, (f₁ y + f₂ y) ^ 2 * Real.exp (2 * δ * r.distance y)
      ≤ ∫ y in r.period, (2 * ((f₁ y) ^ 2 * Real.exp (2 * δ * r.distance y)) +
          2 * ((f₂ y) ^ 2 * Real.exp (2 * δ * r.distance y))) :=
        integral_mono hint hdom hpt
    _ = 2 * (∫ y in r.period, (f₁ y) ^ 2 * Real.exp (2 * δ * r.distance y)) +
        2 * (∫ y in r.period, (f₂ y) ^ 2 * Real.exp (2 * δ * r.distance y)) := by
        rw [integral_add (h₁.2.2.1.const_mul 2) (h₂.2.2.1.const_mul 2),
          integral_mul_left, integral_mul_left]
    _ ≤ 2 * L₁ ^ 2 + 2 * L₂ ^ 2 := by linarith [h₁.2.2.2, h₂.2.2.2]
    _ ≤ 2 * (L₁ + L₂) ^ 2 := by nlinarith [h₁.1, h₂.1]
    _ = (Real.sqrt 2 * (L₁ + L₂)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma list_sum_nonneg {α : Type*} (L : List α) (g : α → ℝ)
    (hg : ∀ a ∈ L, 0 ≤ g a) : 0 ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (hg a (by simp)) (ih fun b hb => hg b (by simp [hb]))

private lemma list_sum_sq_le_sq_sum {α : Type*} (L : List α) (g : α → ℝ)
    (hg : ∀ a ∈ L, 0 ≤ g a) : (L.map (fun a => (g a) ^ 2)).sum ≤ ((L.map g).sum) ^ 2 := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha : 0 ≤ g a := hg a (by simp)
    have hl : 0 ≤ (l.map g).sum := list_sum_nonneg l g fun b hb => hg b (by simp [hb])
    have ihl := ih fun b hb => hg b (by simp [hb])
    nlinarith

private lemma list_sq_sum_le {α : Type*} (L : List α) (g : α → ℝ) :
    ((L.map g).sum) ^ 2 ≤ (L.length : ℝ) * (L.map (fun a => (g a) ^ 2)).sum := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rcases l with _ | ⟨b, l'⟩
    · simp
    · set m : ℝ := ((b :: l').length : ℝ)
      set S : ℝ := ((b :: l').map g).sum
      have hm : 0 < m := by simp [m]; positivity
      have hcs : 2 * g a * S ≤ m * (g a) ^ 2 + (1 / m) * S ^ 2 := by
        have hsq : 0 ≤ (m * g a - S) ^ 2 / m := div_nonneg (sq_nonneg _) hm.le
        have heq : (m * g a - S) ^ 2 / m = m * (g a) ^ 2 + (1 / m) * S ^ 2 - 2 * g a * S := by
          field_simp; ring
        linarith
      have h1 : (g a + S) ^ 2 ≤ (1 + m) * (g a) ^ 2 + (1 + 1 / m) * S ^ 2 := by nlinarith
      have h2 : (1 + 1 / m) * S ^ 2 ≤ (m + 1) * ((b :: l').map (fun x => (g x) ^ 2)).sum := by
        calc (1 + 1 / m) * S ^ 2
            ≤ (1 + 1 / m) * (m * ((b :: l').map (fun x => (g x) ^ 2)).sum) :=
              mul_le_mul_of_nonneg_left ih (by positivity)
          _ = (m + 1) * ((b :: l').map (fun x => (g x) ^ 2)).sum := by field_simp; ring
      linarith

private lemma list_integrable_sum {α : Type*} {μ : Measure PlaneCoord}
    (L : List α) (g : α → PlaneCoord → ℝ) (hg : ∀ a ∈ L, Integrable (g a) μ) :
    Integrable (fun y => (L.map (fun a => g a y)).sum) μ := by
  induction L with
  | nil => simp [integrable_zero]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hg a (by simp)).add (ih fun b hb => hg b (by simp [hb]))

private lemma list_integral_sum {α : Type*} {μ : Measure PlaneCoord}
    (L : List α) (g : α → PlaneCoord → ℝ) (hg : ∀ a ∈ L, Integrable (g a) μ) :
    (∫ y, (L.map (fun a => g a y)).sum ∂μ) = (L.map (fun a => ∫ y, g a y ∂μ)).sum := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [integral_add (hg a (by simp)) (list_integrable_sum l g fun b hb => hg b (by simp [hb])),
      ih fun b hb => hg b (by simp [hb])]

lemma WeightedL2.list_sum {α : Type*} {r : CylinderRegion} {δ : ℝ}
    (L : List α) (f : α → PlaneCoord → ℝ) (B : α → ℝ)
    (h : ∀ a ∈ L, WeightedL2 r δ (f a) (B a)) :
    WeightedL2 r δ (fun y => (L.map (fun a => f a y)).sum)
      (Real.sqrt (L.length : ℝ) * (L.map B).sum) := by
  have hmeas : AEStronglyMeasurable (fun y => (L.map (fun a => f a y)).sum)
      (volume.restrict r.period) := by
    induction L with
    | nil => simp; exact aestronglyMeasurable_const
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (h a (by simp)).2.1.add (ih fun b hb => h b (by simp [hb]))
  have hsum_nn : 0 ≤ (L.map B).sum := list_sum_nonneg L B fun a ha => (h a ha).1
  have hint_sum := list_integrable_sum L
    (fun a y => (f a y) ^ 2 * Real.exp (2 * δ * r.distance y)) fun a ha => (h a ha).2.2.1
  have hpt : ∀ y : PlaneCoord,
      ((L.map (fun a => f a y)).sum) ^ 2 * Real.exp (2 * δ * r.distance y) ≤
        (L.length : ℝ) * (L.map (fun a => (f a y) ^ 2 * Real.exp (2 * δ * r.distance y))).sum := fun y => by
    have hmul : (L.map (fun a => (f a y) ^ 2 * Real.exp (2 * δ * r.distance y))).sum =
        (L.map (fun a => (f a y) ^ 2)).sum * Real.exp (2 * δ * r.distance y) := by
      clear h hmeas hsum_nn hint_sum
      induction L with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [hmul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (list_sq_sum_le L (fun a => f a y)) (Real.exp_pos _).le
  have hint : Integrable (fun y =>
      ((L.map (fun a => f a y)).sum) ^ 2 * Real.exp (2 * δ * r.distance y))
      (volume.restrict r.period) := by
    refine (hint_sum.const_mul (L.length : ℝ)).mono' ?_ (Eventually.of_forall fun y => ?_)
    · exact (hmeas.pow 2).mul
        (Real.continuous_exp.comp (continuous_const.mul r.continuous_distance)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      exact hpt y
  have hle_int : (L.map (fun a => ∫ y in r.period, (f a y) ^ 2 * Real.exp (2 * δ * r.distance y))).sum ≤
      (L.map (fun a => (B a) ^ 2)).sum := by
    clear hmeas hsum_nn hint_sum hpt hint
    induction L with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (h a (by simp)).2.2.2 (ih fun b hb => h b (by simp [hb]))
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) hsum_nn, hmeas, hint, ?_⟩
  calc ∫ y in r.period, ((L.map (fun a => f a y)).sum) ^ 2 * Real.exp (2 * δ * r.distance y)
      ≤ ∫ y in r.period, (L.length : ℝ) *
          (L.map (fun a => (f a y) ^ 2 * Real.exp (2 * δ * r.distance y))).sum :=
        integral_mono hint (hint_sum.const_mul _) hpt
    _ = (L.length : ℝ) * ∫ y in r.period,
          (L.map (fun a => (f a y) ^ 2 * Real.exp (2 * δ * r.distance y))).sum := integral_mul_left _ _
    _ = (L.length : ℝ) * (L.map (fun a => ∫ y in r.period,
          (f a y) ^ 2 * Real.exp (2 * δ * r.distance y))).sum := by
        rw [list_integral_sum L _ fun a ha => (h a ha).2.2.1]
    _ ≤ (L.length : ℝ) * (L.map (fun a => (B a) ^ 2)).sum :=
        mul_le_mul_of_nonneg_left hle_int (Nat.cast_nonneg _)
    _ ≤ (L.length : ℝ) * ((L.map B).sum) ^ 2 :=
        mul_le_mul_of_nonneg_left (list_sum_sq_le_sq_sum L B fun a ha => (h a ha).1)
          (Nat.cast_nonneg _)
    _ = (Real.sqrt (L.length : ℝ) * (L.map B).sum) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

lemma WeightedL2.finset_sum {ι : Type*} [Fintype ι] {r : CylinderRegion} {δ : ℝ}
    (f : ι → PlaneCoord → ℝ) (B : ι → ℝ)
    (h : ∀ i : ι, WeightedL2 r δ (f i) (B i)) :
    WeightedL2 r δ (fun y => ∑ i : ι, f i y)
      (Real.sqrt (Fintype.card ι : ℝ) * ∑ i : ι, B i) := by
  have hmeas : AEStronglyMeasurable (fun y => ∑ i : ι, f i y) (volume.restrict r.period) :=
    Finset.aestronglyMeasurable_sum Finset.univ fun i _ => (h i).2.1
  have hsum_nn : 0 ≤ ∑ i : ι, B i := Finset.sum_nonneg fun i _ => (h i).1
  have hint_sum : Integrable (fun y =>
      ∑ i : ι, (f i y) ^ 2 * Real.exp (2 * δ * r.distance y)) (volume.restrict r.period) :=
    integrable_finset_sum Finset.univ fun i _ => (h i).2.2.1
  have hpt : ∀ y : PlaneCoord,
      (∑ i : ι, f i y) ^ 2 * Real.exp (2 * δ * r.distance y) ≤
        (Fintype.card ι : ℝ) * ∑ i : ι, (f i y) ^ 2 * Real.exp (2 * δ * r.distance y) := fun y => by
    rw [← Finset.sum_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := fun i => f i y))
      (Real.exp_pos _).le
  have hint : Integrable (fun y =>
      (∑ i : ι, f i y) ^ 2 * Real.exp (2 * δ * r.distance y)) (volume.restrict r.period) := by
    refine (hint_sum.const_mul (Fintype.card ι : ℝ)).mono' ?_ (Eventually.of_forall fun y => ?_)
    · exact (hmeas.pow 2).mul
        (Real.continuous_exp.comp (continuous_const.mul r.continuous_distance)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      exact hpt y
  have hsq_le : ∑ i : ι, (B i) ^ 2 ≤ (∑ i : ι, B i) ^ 2 := by
    have hsub : 0 ≤ (∑ i : ι, B i) ^ 2 - ∑ i : ι, (B i) ^ 2 := by
      rw [sq, Finset.sum_mul]
      have hle : ∑ i : ι, (B i) ^ 2 ≤ ∑ i : ι, B i * ∑ j : ι, B j := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ => (h j).1) (Finset.mem_univ i)) (h i).1
      linarith
    linarith
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) hsum_nn, hmeas, hint, ?_⟩
  calc ∫ y in r.period, (∑ i : ι, f i y) ^ 2 * Real.exp (2 * δ * r.distance y)
      ≤ ∫ y in r.period, (Fintype.card ι : ℝ) *
          ∑ i : ι, (f i y) ^ 2 * Real.exp (2 * δ * r.distance y) :=
        integral_mono hint (hint_sum.const_mul _) hpt
    _ = (Fintype.card ι : ℝ) * ∫ y in r.period,
          ∑ i : ι, (f i y) ^ 2 * Real.exp (2 * δ * r.distance y) := integral_mul_left _ _
    _ = (Fintype.card ι : ℝ) * ∑ i : ι,
          ∫ y in r.period, (f i y) ^ 2 * Real.exp (2 * δ * r.distance y) := by
        rw [integral_finset_sum _ fun i _ => (h i).2.2.1]
    _ ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (B i) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (h i).2.2.2) (Nat.cast_nonneg _)
    _ ≤ (Fintype.card ι : ℝ) * (∑ i : ι, B i) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le (Nat.cast_nonneg _)
    _ = (Real.sqrt (Fintype.card ι : ℝ) * ∑ i : ι, B i) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders
