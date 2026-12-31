import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.StripGlue
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.DiscSmoothHelpers

/-!
# Weighted `L²_δ` Integral Splitting and Uniform Leibniz Bounds (`WeightedSplit`)

Provides:
1. `planeProdEquiv`: measure-preserving equivalence `PlaneCoord ≃ᵐ ℝ × ℝ`, nullity of lines
   `{y | y 0 = c}` and `{y | y 1 = c}`, and integrability of `e^{-2(1-δ) y₁}` on `P₀`.
2. `integrableOn_and_integral_reflect`: for a `1`-periodic function `g`, integrating
   `g (plane (6*S) θ - y)` over `[0, 1) × [3S, 6S]` equals integrating `g` over `[0, 1) × [0, 3S]`.
3. `frameNormSq_leibniz_add_le`: pointwise bound on `frameNormSq (leibnizJet A G w y + partialWord w B y)`.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW.AtlasFamily
open MeasureTheory Set Topology Filter
open scoped ContDiff

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small

/-- Measure-preserving equivalence `PlaneCoord ≃ᵐ ℝ × ℝ`, sending `y ↦ (y 0, y 1)`. -/
def planeProdEquiv : PlaneCoord ≃ᵐ ℝ × ℝ :=
  (EuclideanSpace.measurableEquiv (Fin 2)).trans (MeasurableEquiv.finTwoArrow)

lemma planeProdEquiv_apply (y : PlaneCoord) : planeProdEquiv y = (y 0, y 1) := rfl

lemma planeProdEquiv_mp : MeasurePreserving planeProdEquiv volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (EuclideanSpace.volume_preserving_measurableEquiv (Fin 2))

lemma volume_coord0_eq (c : ℝ) : volume {y : PlaneCoord | y 0 = c} = 0 := by
  have hpre : {y : PlaneCoord | y 0 = c} = planeProdEquiv ⁻¹' ({c} ×ˢ Set.univ) := by
    ext y; simp [planeProdEquiv_apply, eq_comm]
  rw [hpre, planeProdEquiv_mp.measure_preimage
    ((measurableSet_singleton c).prod MeasurableSet.univ).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

lemma volume_coord1_eq (c : ℝ) : volume {y : PlaneCoord | y 1 = c} = 0 := by
  have hpre : {y : PlaneCoord | y 1 = c} = planeProdEquiv ⁻¹' (Set.univ ×ˢ {c}) := by
    ext y; simp [planeProdEquiv_apply, eq_comm]
  rw [hpre, planeProdEquiv_mp.measure_preimage
    (MeasurableSet.univ.prod (measurableSet_singleton c)).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

lemma measurableSet_period_finite (a b : ℝ) :
    MeasurableSet (CylinderRegion.finite a b).period := by
  have hpre : (CylinderRegion.finite a b).period = planeProdEquiv ⁻¹' (Ico 0 1 ×ˢ Icc a b) := by
    ext y; simp only [CylinderRegion.period, mem_preimage, mem_prod, mem_Ico, mem_Icc,
      mem_setOf_eq, planeProdEquiv_apply]; tauto
  rw [hpre]
  exact (measurableSet_Ico.prod measurableSet_Icc).preimage planeProdEquiv.measurable

lemma measurableSet_period_pos (a : ℝ) :
    MeasurableSet (CylinderRegion.positive a).period := by
  have hpre : (CylinderRegion.positive a).period = planeProdEquiv ⁻¹' (Ico 0 1 ×ˢ Ici a) := by
    ext y; simp only [CylinderRegion.period, mem_preimage, mem_prod, mem_Ico, mem_Ici,
      mem_setOf_eq, planeProdEquiv_apply]; tauto
  rw [hpre]
  exact (measurableSet_Ico.prod measurableSet_Ici).preimage planeProdEquiv.measurable

/-- `y ↦ exp (-2 * (1 - δ) * y 1)` is integrable on `(CylinderRegion.positive 0).period`
for `δ < 1`. -/
lemma integrableOn_exp_period {δ : ℝ} (hδ : δ < 1) :
    IntegrableOn (fun y : PlaneCoord => Real.exp (-2 * (1 - δ) * y 1))
      (CylinderRegion.positive 0).period volume := by
  have hpre : (CylinderRegion.positive 0).period = planeProdEquiv ⁻¹' (Ico 0 1 ×ˢ Ici 0) := by
    ext y; simp only [CylinderRegion.period, mem_preimage, mem_prod, mem_Ico, mem_Ici,
      mem_setOf_eq, planeProdEquiv_apply]; tauto
  rw [hpre]
  have hmp := planeProdEquiv_mp.integrableOn_comp_preimage planeProdEquiv.measurableEmbedding
    (f := fun p : ℝ × ℝ => Real.exp (-2 * (1 - δ) * p.2)) (s := Ico 0 1 ×ˢ Ici 0)
  rw [show (fun y : PlaneCoord => Real.exp (-2 * (1 - δ) * y 1)) =
    (fun p : ℝ × ℝ => Real.exp (-2 * (1 - δ) * p.2)) ∘ planeProdEquiv from rfl]
  refine hmp.mpr ?_
  have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ico (0 : ℝ) 1) volume :=
    integrableOn_const.mpr (Or.inr (by simp))
  have hc : 0 < 2 * (1 - δ) := by linarith
  have h2 : IntegrableOn (fun s : ℝ => Real.exp (-2 * (1 - δ) * s)) (Ici (0 : ℝ)) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hderiv : ∀ x : ℝ, HasDerivAt (fun s => -(1 / (2 * (1 - δ))) * Real.exp (-2 * (1 - δ) * s))
        (Real.exp (-2 * (1 - δ) * x)) x := by
      intro x
      have hd1 : HasDerivAt (fun s => -2 * (1 - δ) * s) (-2 * (1 - δ)) x := by
        simpa using (hasDerivAt_id x).const_mul (-2 * (1 - δ))
      have hd2 := (Real.hasDerivAt_exp _).comp x hd1
      have hd3 := hd2.const_mul (-(1 / (2 * (1 - δ))))
      convert hd3 using 1; field_simp [hc.ne']
    have hlim : Tendsto (fun s => -(1 / (2 * (1 - δ))) * Real.exp (-2 * (1 - δ) * s)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ => -2 * (1 - δ) * s) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      have h2 := Real.tendsto_exp_atBot.comp h1
      simpa using h2.const_mul (-(1 / (2 * (1 - δ))))
    exact integrableOn_Ioi_deriv_of_nonneg
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousWithinAt
      (fun x _ => hderiv x) (fun x _ => Real.exp_nonneg _) hlim
  have hprod : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * Real.exp (-2 * (1 - δ) * p.2))
      ((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Ici (0 : ℝ)))) :=
    h1.prod_mul h2
  rw [Measure.prod_restrict] at hprod
  simpa [IntegrableOn, Measure.volume_eq_prod] using hprod

/-- Shifting the angular period `[0, 1)` to `(θ - 1, θ]` preserves integrability and integral
for `1`-periodic functions. -/
lemma integrableOn_and_integral_period_shift {g : PlaneCoord → ℝ}
    (hper : ∀ y : PlaneCoord, g (y + planeDir 0) = g y) {a b : ℝ} (θ : ℝ)
    (hg : IntegrableOn g (CylinderRegion.finite a b).period volume) :
    IntegrableOn g {y : PlaneCoord | θ - 1 < y 0 ∧ y 0 ≤ θ ∧ a ≤ y 1 ∧ y 1 ≤ b} volume ∧
    (∫ y in {y : PlaneCoord | θ - 1 < y 0 ∧ y 0 ≤ θ ∧ a ≤ y 1 ∧ y 1 ≤ b}, g y) =
      ∫ y in (CylinderRegion.finite a b).period, g y := by
  have hper_int : ∀ (n : ℤ) (y : PlaneCoord), g (y + (n : ℝ) • planeDir 0) = g y := by
    intro n; induction n using Int.induction_on with
    | hz => intro y; simp
    | hp n ih =>
      intro y
      have h1 : y + (((n : ℤ) + 1 : ℤ) : ℝ) • planeDir 0 =
          (y + ((n : ℤ) : ℝ) • planeDir 0) + planeDir 0 := by
        push_cast; rw [add_smul, one_smul, add_assoc]
      rw [h1, hper, ih]
    | hn n ih =>
      intro y
      have h1 : (y + ((-(n : ℤ) - 1 : ℤ) : ℝ) • planeDir 0) + planeDir 0 =
          y + ((-(n : ℤ) : ℤ) : ℝ) • planeDir 0 := by
        push_cast; rw [sub_smul, one_smul, add_assoc, sub_add_cancel]
      rw [← hper, h1, ih]
  let S_oc : Set PlaneCoord := {y | θ - 1 < y 0 ∧ y 0 ≤ θ ∧ a ≤ y 1 ∧ y 1 ≤ b}
  let S_co : Set PlaneCoord := {y | θ - 1 ≤ y 0 ∧ y 0 < θ ∧ a ≤ y 1 ∧ y 1 ≤ b}
  have hS_ae : S_oc =ᵐ[volume] S_co := by
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · exact measure_mono_null (fun y ⟨h1, h2⟩ => by
        by_contra hne; exact h2 ⟨h1.1.le, lt_of_le_of_ne h1.2.1 hne, h1.2.2⟩) (volume_coord0_eq θ)
    · exact measure_mono_null (fun y ⟨h1, h2⟩ => by
        by_contra hne; exact h2 ⟨lt_of_le_of_ne h1.1 (Ne.symm hne), h1.2.1.le, h1.2.2⟩) (volume_coord0_eq (θ - 1))
  let m : ℤ := ⌊θ⌋
  have hm_le : (m : ℝ) ≤ θ := Int.floor_le θ
  have hθ_lt : θ < (m : ℝ) + 1 := Int.lt_floor_add_one θ
  let A₁ : Set PlaneCoord := {y | θ - 1 ≤ y 0 ∧ y 0 < (m : ℝ) ∧ a ≤ y 1 ∧ y 1 ≤ b}
  let A₂ : Set PlaneCoord := {y | (m : ℝ) ≤ y 0 ∧ y 0 < θ ∧ a ≤ y 1 ∧ y 1 ≤ b}
  let B₁ : Set PlaneCoord := {y | θ - (m : ℝ) ≤ y 0 ∧ y 0 < 1 ∧ a ≤ y 1 ∧ y 1 ≤ b}
  let B₂ : Set PlaneCoord := {y | 0 ≤ y 0 ∧ y 0 < θ - (m : ℝ) ∧ a ≤ y 1 ∧ y 1 ≤ b}
  have hS_eq : S_co = A₁ ∪ A₂ := by
    ext y; simp only [S_co, A₁, A₂, mem_union, mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      by_cases hy : y 0 < (m : ℝ)
      · exact Or.inl ⟨h1, hy, h3, h4⟩
      · exact Or.inr ⟨not_lt.mp hy, h2, h3, h4⟩
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
      · exact ⟨h1, lt_of_lt_of_le h2 hm_le, h3, h4⟩
      · exact ⟨by linarith, h2, h3, h4⟩
  have hP_eq : (CylinderRegion.finite a b).period = B₂ ∪ B₁ := by
    ext y; simp only [CylinderRegion.period, B₁, B₂, mem_union, mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      by_cases hy : y 0 < θ - (m : ℝ)
      · exact Or.inl ⟨h1, hy, h3, h4⟩
      · exact Or.inr ⟨not_lt.mp hy, h2, h3, h4⟩
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
      · exact ⟨h1, by linarith, h3, h4⟩
      · exact ⟨by linarith, h2, h3, h4⟩
  have hA_disj : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun y h1 h2 => not_lt.mpr h2.1 h1.2.1
  have hB_disj : Disjoint B₂ B₁ := Set.disjoint_left.mpr fun y h1 h2 => not_lt.mpr h2.1 h1.2.1
  have hmeas_rect : ∀ (u v : ℝ), MeasurableSet {y : PlaneCoord | u ≤ y 0 ∧ y 0 < v ∧ a ≤ y 1 ∧ y 1 ≤ b} := by
    intro u v
    have hpre : {y : PlaneCoord | u ≤ y 0 ∧ y 0 < v ∧ a ≤ y 1 ∧ y 1 ≤ b} =
        planeProdEquiv ⁻¹' (Ico u v ×ˢ Icc a b) := by
      ext y; simp only [mem_preimage, mem_prod, mem_Ico, mem_Icc, mem_setOf_eq, planeProdEquiv_apply]; tauto
    rw [hpre]; exact (measurableSet_Ico.prod measurableSet_Icc).preimage planeProdEquiv.measurable
  have hB₁_meas : MeasurableSet B₁ := hmeas_rect (θ - (m : ℝ)) 1
  have hA₂_meas : MeasurableSet A₂ := hmeas_rect (m : ℝ) θ
  have hshift : ∀ (n : ℤ) (A B : Set PlaneCoord),
      (∀ y, y ∈ A ↔ y + (n : ℝ) • planeDir 0 ∈ B) →
      IntegrableOn g B volume →
      IntegrableOn g A volume ∧ (∫ y in A, g y) = ∫ y in B, g y := by
    intro n A B hAB hB
    let φ : PlaneCoord ≃ᵐ PlaneCoord := MeasurableEquiv.addRight ((n : ℝ) • planeDir 0)
    have hmp : MeasurePreserving φ volume volume :=
      measurePreserving_add_right volume ((n : ℝ) • planeDir 0)
    have hpre : A = φ ⁻¹' B := by ext y; exact hAB y
    have hcomp : (fun y => g (φ y)) = g := by funext y; exact hper_int n y
    refine ⟨?_, ?_⟩
    · have h1 := (hmp.integrableOn_comp_preimage φ.measurableEmbedding (f := g) (s := B)).mpr hB
      rw [← hpre] at h1; exact h1.congr (Eventually.of_forall fun y => congrFun hcomp y)
    · have h1 := hmp.setIntegral_preimage_emb φ.measurableEmbedding g B
      rw [← hpre] at h1; rwa [hcomp] at h1
  have hB₁_int : IntegrableOn g B₁ volume := hg.mono_set (by rw [hP_eq]; exact subset_union_right)
  have hB₂_int : IntegrableOn g B₂ volume := hg.mono_set (by rw [hP_eq]; exact subset_union_left)
  have h1 := hshift (1 - m) A₁ B₁ (fun y => by
    simp only [A₁, B₁, mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planeDir,
      EuclideanSpace.single_apply, ↓reduceIte, mul_one, show (1 : Fin 2) ≠ 0 by decide, mul_zero,
      add_zero, Int.cast_sub, Int.cast_one]
    constructor <;> intro ⟨h1, h2, h3, h4⟩ <;> exact ⟨by linarith, by linarith, h3, h4⟩) hB₁_int
  have h2 := hshift (-m) A₂ B₂ (fun y => by
    simp only [A₂, B₂, mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planeDir,
      EuclideanSpace.single_apply, ↓reduceIte, mul_one, show (1 : Fin 2) ≠ 0 by decide, mul_zero,
      add_zero, Int.cast_neg]
    constructor <;> intro ⟨h1, h2, h3, h4⟩ <;> exact ⟨by linarith, by linarith, h3, h4⟩) hB₂_int
  have hSco_int : IntegrableOn g S_co volume := by rw [hS_eq]; exact h1.1.union h2.1
  refine ⟨hSco_int.congr_set_ae hS_ae, ?_⟩
  rw [setIntegral_congr_set hS_ae, hS_eq, setIntegral_union hA_disj hA₂_meas h1.1 h2.1,
    h1.2, h2.2, hP_eq, setIntegral_union hB_disj hB₁_meas hB₂_int hB₁_int, add_comm]

/-- Reflecting `y ↦ plane (6*S) θ - y` maps `[0, 1) × [3S, 6S]` to `(θ - 1, θ] × [0, 3S]`
preserving integrals of `1`-periodic functions. -/
lemma integrableOn_and_integral_reflect {g : PlaneCoord → ℝ}
    (hper : ∀ y : PlaneCoord, g (y + planeDir 0) = g y) {S θ : ℝ}
    (hg : IntegrableOn g (CylinderRegion.finite 0 (3 * S)).period volume) :
    IntegrableOn (fun y => g (plane (6 * S) θ - y))
      (CylinderRegion.finite (3 * S) (6 * S)).period volume ∧
    (∫ y in (CylinderRegion.finite (3 * S) (6 * S)).period, g (plane (6 * S) θ - y)) =
      ∫ y in (CylinderRegion.finite 0 (3 * S)).period, g y := by
  let c : PlaneCoord := plane (6 * S) θ
  let φ : PlaneCoord ≃ᵐ PlaneCoord := MeasurableEquiv.subLeft c
  have hmp : MeasurePreserving φ volume volume := Measure.measurePreserving_sub_left volume c
  let T : Set PlaneCoord := {y | θ - 1 < y 0 ∧ y 0 ≤ θ ∧ 0 ≤ y 1 ∧ y 1 ≤ 3 * S}
  have hpre : (CylinderRegion.finite (3 * S) (6 * S)).period = φ ⁻¹' T := by
    ext y
    change (0 ≤ y 0 ∧ y 0 < 1 ∧ 3 * S ≤ y 1 ∧ y 1 ≤ 6 * S) ↔
      (θ - 1 < (c - y) 0 ∧ (c - y) 0 ≤ θ ∧ 0 ≤ (c - y) 1 ∧ (c - y) 1 ≤ 3 * S)
    simp only [PiLp.sub_apply, c, plane_apply_zero, plane_apply_one]
    constructor <;> intro ⟨h1, h2, h3, h4⟩ <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨hT_int, hT_eq⟩ := integrableOn_and_integral_period_shift hper θ hg
  refine ⟨?_, ?_⟩
  · have := (hmp.integrableOn_comp_preimage φ.measurableEmbedding (f := g) (s := T)).mpr hT_int
    rwa [← hpre] at this
  · have h1 := hmp.setIntegral_preimage_emb φ.measurableEmbedding g T
    rw [← hpre] at h1
    exact h1.trans hT_eq

/-- Pointwise bound on `frameNormSq (leibnizJet A G w y + partialWord w B y)` in terms of
`∑ j ≤ k, (pieceJets 0 f₀ G y j)^2` and `exp (-2 * y 1)`. -/
lemma frameNormSq_leibniz_add_le {ι : Type} [Fintype ι] {k : ℕ}
    {A : PlaneCoord → ι → ι → ℝ} {f₀ B : PlaneCoord → ι → ℝ}
    {G : List (Fin 2) → PlaneCoord → ι → ℝ} {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    {y : PlaneCoord} (hf0 : f₀ y = G [] y)
    (hA : ∀ i l (u : List (Fin 2)), u.length ≤ k → |partialWord u (fun z => A z i l) y| ≤ M)
    (hB : ∀ (u : List (Fin 2)), u.length ≤ k → ∀ i, |partialWord u B y i| ≤ K * Real.exp (-y 1))
    {w : List (Fin 2)} (hw : w.length ≤ k) :
    frameNormSq (leibnizJet A G w y + partialWord w B y) ≤
      (2 * (Fintype.card ι : ℝ) ^ 2 * ((leibnizTerms w).length : ℝ) ^ 2 * M ^ 2) *
        (∑ j ∈ Finset.range (k + 1), (pieceJets 0 f₀ G y j) ^ 2) +
      2 * (Fintype.card ι : ℝ) * K ^ 2 * Real.exp (-2 * y 1) := by
  have hG_le : ∀ u : List (Fin 2), u.length ≤ k →
      frameNormSq (G u y) ≤ ∑ j ∈ Finset.range (k + 1), (pieceJets 0 f₀ G y j) ^ 2 := by
    intro u hu
    have hnn : ∀ j ∈ Finset.range (k + 1), 0 ≤ (pieceJets 0 f₀ G y j) ^ 2 := fun _ _ => sq_nonneg _
    have hmem : u.length ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hu)
    refine le_trans ?_ (Finset.single_le_sum hnn hmem)
    cases hlen : u.length with
    | zero =>
      have hu0 : u = [] := List.eq_nil_of_length_eq_zero hlen
      rw [hu0, ← hf0]
      simp only [pieceJets, sub_zero]
      rw [Real.sq_sqrt (show 0 ≤ frameNormSq (f₀ y) from Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    | succ m =>
      simp only [pieceJets]
      rw [Real.sq_sqrt (show 0 ≤ covTensorNormSq G (m + 1) y from
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      let fn : Fin (m + 1) → Fin 2 := fun r => u.get (r.cast hlen.symm)
      have hof : List.ofFn fn = u := List.ext_getElem (by simp [hlen]) fun r h1 h2 => by
        rw [List.getElem_ofFn]; rfl
      rw [← hof]
      exact Finset.single_le_sum (f := fun v : Fin (m + 1) → Fin 2 => frameNormSq (G (List.ofFn v) y))
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ fn)
  have hterm : ∀ i : ι, (leibnizJet A G w y i + partialWord w B y i) ^ 2 ≤
      2 * ((Fintype.card ι : ℝ) * ((leibnizTerms w).length : ℝ) ^ 2 * M ^ 2 *
        (∑ j ∈ Finset.range (k + 1), (pieceJets 0 f₀ G y j) ^ 2)) +
      2 * K ^ 2 * Real.exp (-2 * y 1) := by
    intro i
    have hsplit : (leibnizJet A G w y i + partialWord w B y i) ^ 2 ≤
        2 * (leibnizJet A G w y i) ^ 2 + 2 * (partialWord w B y i) ^ 2 := by
      nlinarith [sq_nonneg (leibnizJet A G w y i - partialWord w B y i)]
    have hB2 : (partialWord w B y i) ^ 2 ≤ K ^ 2 * Real.exp (-2 * y 1) := by
      have h1 := hB w hw i
      have hnnK : 0 ≤ K * Real.exp (-y 1) := mul_nonneg hK (Real.exp_nonneg (-y 1))
      have h2 : (partialWord w B y i) ^ 2 ≤ (K * Real.exp (-y 1)) ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (partialWord w B y i)]) h1
      calc (partialWord w B y i) ^ 2 ≤ (K * Real.exp (-y 1)) ^ 2 := h2
        _ = K ^ 2 * (Real.exp (-y 1) * Real.exp (-y 1)) := by ring
        _ = K ^ 2 * Real.exp (-2 * y 1) := by rw [← Real.exp_add]; ring_nf
    have hL2 : (leibnizJet A G w y i) ^ 2 ≤
        (Fintype.card ι : ℝ) * ((leibnizTerms w).length : ℝ) ^ 2 * M ^ 2 *
          (∑ j ∈ Finset.range (k + 1), (pieceJets 0 f₀ G y j) ^ 2) := by
      have hlist_sq : ∀ (L : List ℝ), L.sum ^ 2 ≤ (L.length : ℝ) * (L.map (· ^ 2)).sum := by
        intro L; induction L with
        | nil => simp
        | cons a ls ih =>
          simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons]
          have hcs : 2 * a * ls.sum ≤ (ls.length : ℝ) * a ^ 2 + (ls.map (· ^ 2)).sum := by
            have h1 : ∀ (xs : List ℝ), 2 * a * xs.sum ≤ (xs.length : ℝ) * a ^ 2 + (xs.map (· ^ 2)).sum := by
              intro xs; induction xs with
              | nil => simp
              | cons b bs ihb =>
                simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons]
                nlinarith [sq_nonneg (a - b)]
            exact h1 ls
          nlinarith
      have h1 := hlist_sq ((leibnizTerms w).map fun p =>
        ∑ l : ι, partialWord p.1 (fun z => A z i l) y * G p.2 y l)
      rw [List.length_map, List.map_map] at h1
      have h2 : (((leibnizTerms w).map (fun p =>
          (∑ l : ι, partialWord p.1 (fun z => A z i l) y * G p.2 y l) ^ 2)).sum) ≤
          ((leibnizTerms w).length : ℝ) * ((Fintype.card ι : ℝ) * M ^ 2 *
            (∑ j ∈ Finset.range (k + 1), (pieceJets 0 f₀ G y j) ^ 2)) := by
        have hle_each : ∀ p ∈ leibnizTerms w,
            (∑ l : ι, partialWord p.1 (fun z => A z i l) y * G p.2 y l) ^ 2 ≤
              (Fintype.card ι : ℝ) * M ^ 2 *
                (∑ j ∈ Finset.range (k + 1), (pieceJets 0 f₀ G y j) ^ 2) := by
          intro p hp
          have hpl := leibnizTerms_lengths w p hp
          have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι))
            (f := fun l => partialWord p.1 (fun z => A z i l) y * G p.2 y l)
          refine hcs.trans ?_
          rw [Finset.card_univ]
          have hsum_le : ∑ l : ι, (partialWord p.1 (fun z => A z i l) y * G p.2 y l) ^ 2 ≤
              M ^ 2 * frameNormSq (G p.2 y) := by
            rw [frameNormSq, Finset.mul_sum]
            refine Finset.sum_le_sum fun l _ => ?_
            rw [mul_pow]
            have ha : (partialWord p.1 (fun z => A z i l) y) ^ 2 ≤ M ^ 2 := by
              rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (partialWord p.1 (fun z => A z i l) y)])
                (hA i l p.1 (by omega))
            exact mul_le_mul_of_nonneg_right ha (sq_nonneg _)
          have hG := hG_le p.2 (by omega)
          calc (Fintype.card ι : ℝ) * ∑ l : ι, (partialWord p.1 (fun z => A z i l) y * G p.2 y l) ^ 2
              ≤ (Fintype.card ι : ℝ) * (M ^ 2 * frameNormSq (G p.2 y)) :=
                mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
            _ ≤ (Fintype.card ι : ℝ) * (M ^ 2 * ∑ j ∈ Finset.range (k + 1), (pieceJets 0 f₀ G y j) ^ 2) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG (sq_nonneg M)) (Nat.cast_nonneg _)
            _ = (Fintype.card ι : ℝ) * M ^ 2 * ∑ j ∈ Finset.range (k + 1), (pieceJets 0 f₀ G y j) ^ 2 := by ring
        have hsum_list : ∀ (L : List (List (Fin 2) × List (Fin 2))) (C : ℝ),
            (∀ p ∈ L, (∑ l : ι, partialWord p.1 (fun z => A z i l) y * G p.2 y l) ^ 2 ≤ C) →
            (L.map fun p => (∑ l : ι, partialWord p.1 (fun z => A z i l) y * G p.2 y l) ^ 2).sum ≤
              (L.length : ℝ) * C := by
          intro L C hL; induction L with
          | nil => simp
          | cons a ls ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
            linarith [hL a (by simp), ih fun p hp => hL p (by simp [hp])]
        exact hsum_list (leibnizTerms w) _ hle_each
      calc (leibnizJet A G w y i) ^ 2
          ≤ ((leibnizTerms w).length : ℝ) *
            ((leibnizTerms w).map fun p =>
              (∑ l : ι, partialWord p.1 (fun z => A z i l) y * G p.2 y l) ^ 2).sum := by
            simpa [leibnizJet, Function.comp] using h1
        _ ≤ ((leibnizTerms w).length : ℝ) *
            (((leibnizTerms w).length : ℝ) * ((Fintype.card ι : ℝ) * M ^ 2 *
              (∑ j ∈ Finset.range (k + 1), (pieceJets 0 f₀ G y j) ^ 2))) :=
            mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
        _ = (Fintype.card ι : ℝ) * ((leibnizTerms w).length : ℝ) ^ 2 * M ^ 2 *
              (∑ j ∈ Finset.range (k + 1), (pieceJets 0 f₀ G y j) ^ 2) := by ring
    linarith
  calc frameNormSq (leibnizJet A G w y + partialWord w B y)
      = ∑ i : ι, (leibnizJet A G w y i + partialWord w B y i) ^ 2 := rfl
    _ ≤ ∑ _i : ι, (2 * ((Fintype.card ι : ℝ) * ((leibnizTerms w).length : ℝ) ^ 2 * M ^ 2 *
          (∑ j ∈ Finset.range (k + 1), (pieceJets 0 f₀ G y j) ^ 2)) +
        2 * K ^ 2 * Real.exp (-2 * y 1)) := Finset.sum_le_sum fun i _ => hterm i
    _ = (2 * (Fintype.card ι : ℝ) ^ 2 * ((leibnizTerms w).length : ℝ) ^ 2 * M ^ 2) *
          (∑ j ∈ Finset.range (k + 1), (pieceJets 0 f₀ G y j) ^ 2) +
        2 * (Fintype.card ι : ℝ) * K ^ 2 * Real.exp (-2 * y 1) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
