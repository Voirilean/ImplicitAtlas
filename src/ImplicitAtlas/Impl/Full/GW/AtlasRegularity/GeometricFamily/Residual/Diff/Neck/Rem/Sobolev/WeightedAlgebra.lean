import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Sobolev.WeakFdb
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist.WeightedL2

/-!
# Quantitative Weighted `L²_δ(E)` Bounds for `fdbJet` and `mulJet` (`WeightedAlgebra`)

Provides:
1. `WeightedL2On r δ E f B`: a.e.-strong measurability on `E`, integrability of
   `f^2 · exp(2δ · r.distance)` on `E`, and integral bound `≤ B^2` (`0 ≤ B`).
2. Closure under a.e. congruence, scalar multiplication, bounded multipliers, finite/list sums,
   and measurable unions `E₁ ∪ E₂`.
3. `fdbJet_weightedL2On_bound`: quantitative `L^∞` (`0 ≤ |w| ≤ k - 3`) and `WeightedL2On`
   (`1 ≤ |w| ≤ k - 1`) bounds for `fdbJet F z Jz` when `6 ≤ k`.
4. `mulJet_weightedL2On_bound`: quantitative `L^∞` and `WeightedL2On` bounds for `mulJet JA JB`
   when `6 ≤ k`, allowing the left factor `A` to have only `L^∞` bounds at orders `≤ k - 3`.
5. `hasPieceNormSq_bound_of_weightedL2On`: quantitative `HasPieceNormSq` assembly.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
open Set MeasureTheory Filter
open scoped Topology ContDiff Classical BigOperators

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Sobolev

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4000

/-! ### 1. `WeightedL2On` definition and basic combinators -/

/-- Quantitative weighted `L²_δ` membership on a set `E ⊆ PlaneCoord`. -/
def WeightedL2On (r : CylinderRegion) (δ : ℝ) (E : Set PlaneCoord)
    (f : PlaneCoord → ℝ) (B : ℝ) : Prop :=
  0 ≤ B ∧
  AEStronglyMeasurable f (volume.restrict E) ∧
  IntegrableOn (fun y => (f y) ^ 2 * Real.exp (2 * δ * r.distance y)) E volume ∧
  (∫ y in E, (f y) ^ 2 * Real.exp (2 * δ * r.distance y)) ≤ B ^ 2

private lemma weight_aestronglyMeasurable (r : CylinderRegion) (δ : ℝ) (E : Set PlaneCoord) :
    AEStronglyMeasurable (fun y => Real.exp (2 * δ * r.distance y)) (volume.restrict E) :=
  (Real.continuous_exp.comp (continuous_const.mul r.continuous_distance)).aestronglyMeasurable

lemma weightedL2On_mono {r : CylinderRegion} {δ : ℝ} {E : Set PlaneCoord} {f : PlaneCoord → ℝ}
    {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) (h : WeightedL2On r δ E f B₁) : WeightedL2On r δ E f B₂ :=
  ⟨h.1.trans hB, h.2.1, h.2.2.1, h.2.2.2.trans (pow_le_pow_left₀ h.1 hB 2)⟩

lemma weightedL2On_congr_ae {r : CylinderRegion} {δ : ℝ} {E : Set PlaneCoord}
    {f g : PlaneCoord → ℝ} {B : ℝ} (hfg : f =ᵐ[volume.restrict E] g)
    (hf : WeightedL2On r δ E f B) : WeightedL2On r δ E g B := by
  have hsq : (fun y => (f y) ^ 2 * Real.exp (2 * δ * r.distance y)) =ᵐ[volume.restrict E]
      (fun y => (g y) ^ 2 * Real.exp (2 * δ * r.distance y)) := by
    filter_upwards [hfg] with y hy; rw [hy]
  refine ⟨hf.1, hf.2.1.congr hfg, hf.2.2.1.congr hsq, ?_⟩
  rw [← integral_congr_ae hsq]
  exact hf.2.2.2

lemma weightedL2On_mono_set {r : CylinderRegion} {δ : ℝ} {E₁ E₂ : Set PlaneCoord}
    (hsub : E₁ ⊆ E₂) {f : PlaneCoord → ℝ} {B : ℝ} (hf : WeightedL2On r δ E₂ f B) :
    WeightedL2On r δ E₁ f B := by
  refine ⟨hf.1, hf.2.1.mono_measure (Measure.restrict_mono hsub le_rfl),
    hf.2.2.1.mono_set hsub, ?_⟩
  exact (setIntegral_mono_set hf.2.2.1
    (Eventually.of_forall fun y => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    (Eventually.of_forall hsub)).trans hf.2.2.2

lemma weightedL2On_zero (r : CylinderRegion) (δ : ℝ) (E : Set PlaneCoord) :
    WeightedL2On r δ E (fun _ => 0) 0 :=
  ⟨le_rfl, aestronglyMeasurable_const, by simp, by simp⟩

lemma weightedL2On_const_mul {r : CylinderRegion} {δ : ℝ} {E : Set PlaneCoord}
    {f : PlaneCoord → ℝ} {B : ℝ} (c : ℝ) (hf : WeightedL2On r δ E f B) :
    WeightedL2On r δ E (fun y => c * f y) (|c| * B) := by
  have hmeas : AEStronglyMeasurable (fun y => c * f y) (volume.restrict E) :=
    aestronglyMeasurable_const.mul hf.2.1
  have heq : (fun y => (c * f y) ^ 2 * Real.exp (2 * δ * r.distance y)) =
      fun y => c ^ 2 * ((f y) ^ 2 * Real.exp (2 * δ * r.distance y)) := by
    funext y; ring
  refine ⟨mul_nonneg (abs_nonneg c) hf.1, hmeas, ?_, ?_⟩
  · rw [heq]; exact hf.2.2.1.const_mul (c ^ 2)
  · rw [heq, integral_mul_left]
    calc c ^ 2 * ∫ y in E, (f y) ^ 2 * Real.exp (2 * δ * r.distance y)
        ≤ c ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_left hf.2.2.2 (sq_nonneg c)
      _ = (|c| * B) ^ 2 := by rw [mul_pow, sq_abs]

lemma weightedL2On_mul_bdd_left {r : CylinderRegion} {δ : ℝ} {E : Set PlaneCoord}
    {a g : PlaneCoord → ℝ} {M B : ℝ} (hM : 0 ≤ M)
    (ha_m : AEStronglyMeasurable a (volume.restrict E))
    (ha_b : ∀ᵐ y ∂(volume.restrict E), ‖a y‖ ≤ M)
    (hg : WeightedL2On r δ E g B) :
    WeightedL2On r δ E (fun y => a y * g y) (M * B) := by
  have hmeas := ha_m.mul hg.2.1
  have hdom := hg.2.2.1.const_mul (M ^ 2)
  have hle_ae : ∀ᵐ y ∂(volume.restrict E),
      (a y * g y) ^ 2 * Real.exp (2 * δ * r.distance y) ≤
        M ^ 2 * ((g y) ^ 2 * Real.exp (2 * δ * r.distance y)) := by
    filter_upwards [ha_b] with y hy
    have ha2 : (a y) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs, ← Real.norm_eq_abs]
      exact sq_le_sq' (by linarith [norm_nonneg (a y)]) hy
    calc (a y * g y) ^ 2 * Real.exp (2 * δ * r.distance y)
        = (a y) ^ 2 * ((g y) ^ 2 * Real.exp (2 * δ * r.distance y)) := by ring
      _ ≤ M ^ 2 * ((g y) ^ 2 * Real.exp (2 * δ * r.distance y)) :=
          mul_le_mul_of_nonneg_right ha2 (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  have hint : IntegrableOn (fun y => (a y * g y) ^ 2 * Real.exp (2 * δ * r.distance y)) E volume := by
    refine hdom.mono' ((hmeas.pow 2).mul (weight_aestronglyMeasurable r δ E)) ?_
    filter_upwards [hle_ae] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    exact hy
  refine ⟨mul_nonneg hM hg.1, hmeas, hint, ?_⟩
  calc (∫ y in E, (a y * g y) ^ 2 * Real.exp (2 * δ * r.distance y))
      ≤ ∫ y in E, M ^ 2 * ((g y) ^ 2 * Real.exp (2 * δ * r.distance y)) :=
        integral_mono_ae hint hdom hle_ae
    _ = M ^ 2 * ∫ y in E, (g y) ^ 2 * Real.exp (2 * δ * r.distance y) := integral_mul_left _ _
    _ ≤ M ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_left hg.2.2.2 (sq_nonneg M)
    _ = (M * B) ^ 2 := by ring

lemma weightedL2On_add {r : CylinderRegion} {δ : ℝ} {E : Set PlaneCoord}
    {f g : PlaneCoord → ℝ} {B₁ B₂ : ℝ}
    (hf : WeightedL2On r δ E f B₁) (hg : WeightedL2On r δ E g B₂) :
    WeightedL2On r δ E (fun y => f y + g y) (Real.sqrt 2 * (B₁ + B₂)) := by
  have hmeas := hf.2.1.add hg.2.1
  have hdom : IntegrableOn (fun y =>
      2 * ((f y) ^ 2 * Real.exp (2 * δ * r.distance y)) +
      2 * ((g y) ^ 2 * Real.exp (2 * δ * r.distance y))) E volume :=
    (hf.2.2.1.const_mul 2).add (hg.2.2.1.const_mul 2)
  have hle : ∀ y : PlaneCoord, (f y + g y) ^ 2 * Real.exp (2 * δ * r.distance y) ≤
      2 * ((f y) ^ 2 * Real.exp (2 * δ * r.distance y)) +
      2 * ((g y) ^ 2 * Real.exp (2 * δ * r.distance y)) := fun y => by
    have hsq : (f y + g y) ^ 2 ≤ 2 * (f y) ^ 2 + 2 * (g y) ^ 2 := by nlinarith [sq_nonneg (f y - g y)]
    calc (f y + g y) ^ 2 * Real.exp (2 * δ * r.distance y)
        ≤ (2 * (f y) ^ 2 + 2 * (g y) ^ 2) * Real.exp (2 * δ * r.distance y) :=
          mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
      _ = _ := by ring
  have hint : IntegrableOn (fun y => (f y + g y) ^ 2 * Real.exp (2 * δ * r.distance y)) E volume :=
    hdom.mono' ((hmeas.pow 2).mul (weight_aestronglyMeasurable r δ E))
      (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]; exact hle y)
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hf.1 hg.1), hmeas, hint, ?_⟩
  calc (∫ y in E, (f y + g y) ^ 2 * Real.exp (2 * δ * r.distance y))
      ≤ ∫ y in E, (2 * ((f y) ^ 2 * Real.exp (2 * δ * r.distance y)) +
          2 * ((g y) ^ 2 * Real.exp (2 * δ * r.distance y))) :=
        integral_mono hint hdom hle
    _ = 2 * (∫ y in E, (f y) ^ 2 * Real.exp (2 * δ * r.distance y)) +
        2 * (∫ y in E, (g y) ^ 2 * Real.exp (2 * δ * r.distance y)) := by
          rw [integral_add (hf.2.2.1.const_mul 2) (hg.2.2.1.const_mul 2),
            integral_mul_left, integral_mul_left]
    _ ≤ 2 * B₁ ^ 2 + 2 * B₂ ^ 2 := by linarith [hf.2.2.2, hg.2.2.2]
    _ ≤ 2 * (B₁ + B₂) ^ 2 := by nlinarith [hf.1, hg.1]
    _ = (Real.sqrt 2 * (B₁ + B₂)) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]

lemma weightedL2On_finset_sum {α : Type*} {r : CylinderRegion} {δ : ℝ} {E : Set PlaneCoord}
    (s : Finset α) (f : α → PlaneCoord → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ a ∈ s, WeightedL2On r δ E (f a) B) :
    WeightedL2On r δ E (fun y => ∑ a ∈ s, f a y) ((s.card : ℝ) * B) := by
  have hmeas : AEStronglyMeasurable (fun y => ∑ a ∈ s, f a y) (volume.restrict E) :=
    Finset.aestronglyMeasurable_sum s fun a ha => (h a ha).2.1
  have hdom : IntegrableOn (fun y =>
      (s.card : ℝ) * ∑ a ∈ s, ((f a y) ^ 2 * Real.exp (2 * δ * r.distance y))) E volume :=
    (MeasureTheory.integrable_finset_sum s fun a ha => (h a ha).2.2.1).const_mul (s.card : ℝ)
  have hle : ∀ y : PlaneCoord,
      (∑ a ∈ s, f a y) ^ 2 * Real.exp (2 * δ * r.distance y) ≤
        (s.card : ℝ) * ∑ a ∈ s, ((f a y) ^ 2 * Real.exp (2 * δ * r.distance y)) := fun y => by
    rw [← Finset.sum_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (sq_sum_le_card_mul_sum_sq) (Real.exp_pos _).le
  have hint : IntegrableOn (fun y => (∑ a ∈ s, f a y) ^ 2 * Real.exp (2 * δ * r.distance y)) E volume :=
    hdom.mono' ((hmeas.pow 2).mul (weight_aestronglyMeasurable r δ E))
      (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]; exact hle y)
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hB, hmeas, hint, ?_⟩
  calc (∫ y in E, (∑ a ∈ s, f a y) ^ 2 * Real.exp (2 * δ * r.distance y))
      ≤ ∫ y in E, (s.card : ℝ) * ∑ a ∈ s, ((f a y) ^ 2 * Real.exp (2 * δ * r.distance y)) :=
        integral_mono hint hdom hle
    _ = (s.card : ℝ) * ∑ a ∈ s, ∫ y in E, (f a y) ^ 2 * Real.exp (2 * δ * r.distance y) := by
        rw [integral_mul_left, integral_finset_sum s fun a ha => (h a ha).2.2.1]
    _ ≤ (s.card : ℝ) * ∑ _a ∈ s, B ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha => (h a ha).2.2.2) (Nat.cast_nonneg _)
    _ = ((s.card : ℝ) * B) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring

lemma weightedL2On_list_sum {α : Type*} {r : CylinderRegion} {δ : ℝ} {E : Set PlaneCoord}
    (L : List α) (f : α → PlaneCoord → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ a ∈ L, WeightedL2On r δ E (f a) B) :
    WeightedL2On r δ E (fun y => (L.map fun a => f a y).sum) ((L.length : ℝ) * B) := by
  have hsum_eq : (fun y => (L.map fun a => f a y).sum) =
      fun y => ∑ i : Fin L.length, f (L.get i) y := by
    funext y
    rw [← List.sum_ofFn]; congr 1
    exact List.ext_get (by simp) (fun i h1 h2 => by simp)
  rw [hsum_eq]
  simpa using weightedL2On_finset_sum (Finset.univ : Finset (Fin L.length))
    (fun i => f (L.get i)) hB (fun i _ => h (L.get i) (List.get_mem L i))

lemma weightedL2On_union {r : CylinderRegion} {δ : ℝ} {E₁ E₂ : Set PlaneCoord}
    (_hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) (hdisj : Disjoint E₁ E₂)
    {f : PlaneCoord → ℝ} {B₁ B₂ : ℝ}
    (h1 : WeightedL2On r δ E₁ f B₁) (h2 : WeightedL2On r δ E₂ f B₂) :
    WeightedL2On r δ (E₁ ∪ E₂) f (B₁ + B₂) := by
  have hmeas : AEStronglyMeasurable f (volume.restrict (E₁ ∪ E₂)) := by
    rw [Measure.restrict_union hdisj hE₂]
    exact aestronglyMeasurable_add_measure_iff.mpr ⟨h1.2.1, h2.2.1⟩
  have hint : IntegrableOn (fun y => (f y) ^ 2 * Real.exp (2 * δ * r.distance y)) (E₁ ∪ E₂) volume :=
    h1.2.2.1.union h2.2.2.1
  refine ⟨add_nonneg h1.1 h2.1, hmeas, hint, ?_⟩
  rw [setIntegral_union hdisj hE₂ h1.2.2.1 h2.2.2.1]
  have hle : B₁ ^ 2 + B₂ ^ 2 ≤ (B₁ + B₂) ^ 2 := by nlinarith [h1.1, h2.1]
  linarith [h1.2.2.2, h2.2.2.2]

lemma weightedL2On_of_ae_bound_unit {r : CylinderRegion} {δ : ℝ} {E : Set PlaneCoord}
    {f : PlaneCoord → ℝ} {M W V : ℝ} (hM : 0 ≤ M) (hW : 0 ≤ W) (hV : 0 ≤ V)
    (hunit : IntegrableOn (fun _ : PlaneCoord => (1 : ℝ)) E volume)
    (hvol : (∫ _ in E, (1 : ℝ)) ≤ V)
    (hf_m : AEStronglyMeasurable f (volume.restrict E))
    (hf_b : ∀ᵐ y ∂(volume.restrict E), ‖f y‖ ≤ M)
    (hw_b : ∀ᵐ y ∂(volume.restrict E), Real.exp (2 * δ * r.distance y) ≤ W) :
    WeightedL2On r δ E f (M * Real.sqrt (W * V)) := by
  have hdom : IntegrableOn (fun _ : PlaneCoord => M ^ 2 * W * (1 : ℝ)) E volume :=
    hunit.const_mul (M ^ 2 * W)
  have hle_ae : ∀ᵐ y ∂(volume.restrict E),
      (f y) ^ 2 * Real.exp (2 * δ * r.distance y) ≤ M ^ 2 * W * 1 := by
    filter_upwards [hf_b, hw_b] with y hyf hyw
    have hf2 : (f y) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs, ← Real.norm_eq_abs]
      exact sq_le_sq' (by linarith [norm_nonneg (f y)]) hyf
    rw [mul_one]
    exact mul_le_mul hf2 hyw (Real.exp_pos _).le (sq_nonneg M)
  have hint : IntegrableOn (fun y => (f y) ^ 2 * Real.exp (2 * δ * r.distance y)) E volume := by
    refine hdom.mono' ((hf_m.pow 2).mul (weight_aestronglyMeasurable r δ E)) ?_
    filter_upwards [hle_ae] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    exact hy
  refine ⟨mul_nonneg hM (Real.sqrt_nonneg _), hf_m, hint, ?_⟩
  calc (∫ y in E, (f y) ^ 2 * Real.exp (2 * δ * r.distance y))
      ≤ ∫ y in E, M ^ 2 * W * (1 : ℝ) := integral_mono_ae hint hdom hle_ae
    _ = M ^ 2 * W * ∫ _ in E, (1 : ℝ) := integral_mul_left _ _
    _ ≤ M ^ 2 * W * V := mul_le_mul_of_nonneg_left hvol (by positivity)
    _ = (M * Real.sqrt (W * V)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hW hV)]; ring

/-! ### 2. Quantitative `fdbJet` bounds (`6 ≤ k`) -/

private lemma aestronglyMeasurable_cmm_apply {κ : Type} [Fintype κ] {E : Set PlaneCoord}
    (m : ℕ)
    {M : PlaneCoord → ContinuousMultilinearMap ℝ (fun _ : Fin m => κ → ℝ) ℝ}
    {v : Fin m → PlaneCoord → κ → ℝ}
    (hM : AEStronglyMeasurable M (volume.restrict E))
    (hv : ∀ r : Fin m, AEStronglyMeasurable (v r) (volume.restrict E)) :
    AEStronglyMeasurable (fun y => M y (fun r => v r y)) (volume.restrict E) := by
  induction m with
  | zero =>
    have h0 := (continuousMultilinearCurryFin0 ℝ (κ → ℝ) ℝ).continuous.comp_aestronglyMeasurable hM
    refine h0.congr (Eventually.of_forall fun y => ?_)
    change M y 0 = M y (fun r => v r y)
    congr 1; ext r; exact Fin.elim0 r
  | succ m ih =>
    let G := ContinuousMultilinearMap ℝ (fun _ : Fin m => κ → ℝ) ℝ
    let e0 := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => κ → ℝ) ℝ
    have hM0 : AEStronglyMeasurable (fun y => e0 (M y)) (volume.restrict E) :=
      e0.continuous.comp_aestronglyMeasurable hM
    have hbil : Continuous (fun p : ((κ → ℝ) →L[ℝ] G) × (κ → ℝ) => p.1 p.2) :=
      isBoundedBilinearMap_apply.continuous
    have hM1 : AEStronglyMeasurable (fun y => e0 (M y) (v 0 y)) (volume.restrict E) :=
      hbil.comp_aestronglyMeasurable (hM0.prod_mk (hv 0))
    refine (ih hM1 fun r => hv r.succ).congr (Eventually.of_forall fun y => ?_)
    have hcons : (fun r : Fin (m + 1) => v r y) = Fin.cons (v 0 y) (fun r : Fin m => v r.succ y) := by
      ext r; refine Fin.cases rfl (fun _ => rfl) r
    dsimp only; rw [hcons]; rfl

private lemma aestronglyMeasurable_of_coords {κ : Type} [Fintype κ] {E : Set PlaneCoord}
    {f : PlaneCoord → κ → ℝ}
    (hf : ∀ a : κ, AEStronglyMeasurable (fun y => f y a) (volume.restrict E)) :
    AEStronglyMeasurable f (volume.restrict E) := by
  classical
  let e : κ → (κ → ℝ) := fun a => Pi.single a (1 : ℝ)
  have hsum : f = fun y => ∑ a : κ, f y a • e a := by
    funext y b; simp [e, Finset.sum_apply, Pi.single_apply]
  rw [hsum]
  exact Finset.aestronglyMeasurable_sum Finset.univ fun a _ => (hf a).smul_const (e a)

private lemma weightedL2On_pi_norm {κ : Type} [Fintype κ] {r : CylinderRegion} {δ : ℝ}
    {E : Set PlaneCoord} {f : PlaneCoord → κ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ a : κ, WeightedL2On r δ E (fun y => f y a) L) :
    WeightedL2On r δ E (fun y => ‖f y‖) ((Fintype.card κ : ℝ) * L) := by
  have hmeas_f : AEStronglyMeasurable f (volume.restrict E) :=
    aestronglyMeasurable_of_coords fun a => (h a).2.1
  have hmeas : AEStronglyMeasurable (fun y => ‖f y‖) (volume.restrict E) := hmeas_f.norm
  have hdom : IntegrableOn (fun y =>
      ∑ a : κ, ((f y a) ^ 2 * Real.exp (2 * δ * r.distance y))) E volume :=
    MeasureTheory.integrable_finset_sum Finset.univ fun a _ => (h a).2.2.1
  have hle : ∀ y : PlaneCoord,
      ‖f y‖ ^ 2 * Real.exp (2 * δ * r.distance y) ≤
        ∑ a : κ, ((f y a) ^ 2 * Real.exp (2 * δ * r.distance y)) := fun y => by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    by_cases hne : (Finset.univ : Finset κ).Nonempty
    · rw [Pi.norm_def]
      obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun a : κ => ‖f y a‖₊)
      rw [ha₀, coe_nnnorm, Real.norm_eq_abs, sq_abs]
      exact Finset.single_le_sum (f := fun a : κ => (f y a) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ a₀)
    · haveI : IsEmpty κ := ⟨fun a => hne ⟨a, Finset.mem_univ a⟩⟩
      have hf0 : f y = 0 := Subsingleton.elim _ _
      simp [hf0]
  have hint : IntegrableOn (fun y => ‖f y‖ ^ 2 * Real.exp (2 * δ * r.distance y)) E volume :=
    hdom.mono' ((hmeas.pow 2).mul (weight_aestronglyMeasurable r δ E))
      (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]; exact hle y)
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hL, hmeas, hint, ?_⟩
  calc (∫ y in E, ‖f y‖ ^ 2 * Real.exp (2 * δ * r.distance y))
      ≤ ∫ y in E, ∑ a : κ, ((f y a) ^ 2 * Real.exp (2 * δ * r.distance y)) :=
        integral_mono hint hdom hle
    _ = ∑ a : κ, ∫ y in E, (f y a) ^ 2 * Real.exp (2 * δ * r.distance y) :=
        integral_finset_sum Finset.univ fun a _ => (h a).2.2.1
    _ ≤ ∑ _a : κ, L ^ 2 := Finset.sum_le_sum fun a _ => (h a).2.2.2
    _ = (Fintype.card κ : ℝ) * L ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Fintype.card κ : ℝ) * L) ^ 2 := by
        rw [mul_pow]
        by_cases hc : Fintype.card κ = 0
        · simp [hc]
        · have h1 : (1 : ℝ) ≤ (Fintype.card κ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hc
          have hsq : (Fintype.card κ : ℝ) ≤ (Fintype.card κ : ℝ) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right hsq (sq_nonneg L)

/-- Quantitative `L^∞` (`0 ≤ |w| ≤ k - 3`) and `WeightedL2On` (`1 ≤ |w| ≤ k - 1`) bounds for
`fdbJet F z Jz` when `6 ≤ k`. -/
theorem fdbJet_weightedL2On_bound {κ : Type} [Fintype κ] {r : CylinderRegion} {δ : ℝ}
    {E U : Set PlaneCoord} (hU : IsOpen U) (haeE : ∀ᵐ y ∂(volume.restrict E), y ∈ U)
    {Ω K₀ : Set (κ → ℝ)} (hΩ : IsOpen Ω) (hK₀Ω : K₀ ⊆ Ω)
    {F : (κ → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F Ω)
    {k : ℕ} (hk : 6 ≤ k) {z : PlaneCoord → κ → ℝ} {Jz : List (Fin 2) → PlaneCoord → κ → ℝ}
    (hz : ContDiffOn ℝ 1 z U) (hzK : ∀ y ∈ U, z y ∈ K₀)
    {M_F M_z L_z : ℝ} (hMF : 0 ≤ M_F) (_hMz : 0 ≤ M_z) (hLz : 0 ≤ L_z)
    (hF_bd : ∀ m ≤ k - 1, ∀ x ∈ K₀, ‖iteratedFDeriv ℝ m F x‖ ≤ M_F)
    (hJz_inf : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ k - 3 →
      ∀ᵐ y ∂(volume.restrict E), ‖Jz u y‖ ≤ M_z)
    (hJz_l2 : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ k - 1 → ∀ a : κ,
      WeightedL2On r δ E (fun y => Jz u y a) L_z) :
    (∀ w : List (Fin 2), w.length ≤ k - 3 →
      AEStronglyMeasurable (fun y => fdbJet F z Jz w y 0) (volume.restrict E) ∧
      ∀ᵐ y ∂(volume.restrict E),
        ‖fdbJet F z Jz w y 0‖ ≤ ((fdbTerms w).length : ℝ) * M_F * (max M_z 1) ^ (k - 1)) ∧
    (∀ w : List (Fin 2), 1 ≤ w.length → w.length ≤ k - 1 →
      WeightedL2On r δ E (fun y => fdbJet F z Jz w y 0)
        (((fdbTerms w).length : ℝ) * (M_F * (max M_z 1) ^ (k - 1) * ((Fintype.card κ : ℝ) * L_z)))) := by
  have hM_meas : ∀ m : ℕ, AEStronglyMeasurable (fun y => iteratedFDeriv ℝ m F (z y)) (volume.restrict E) := by
    intro m
    have hcont : ContinuousOn (fun y => iteratedFDeriv ℝ m F (z y)) U :=
      (contDiffOn_iteratedFDeriv_infty hΩ hF m).continuousOn.comp hz.continuousOn
        (fun y hy => hK₀Ω (hzK y hy))
    have hind : AEStronglyMeasurable (U.indicator (fun y => iteratedFDeriv ℝ m F (z y))) volume :=
      (aestronglyMeasurable_indicator_iff hU.measurableSet).mpr (hcont.aestronglyMeasurable hU.measurableSet)
    refine (hind.mono_measure Measure.restrict_le_self).congr ?_
    filter_upwards [haeE] with y hy using Set.indicator_of_mem hy _
  have hJz_meas : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ k - 1 →
      AEStronglyMeasurable (Jz u) (volume.restrict E) := fun u hu1 huk =>
    aestronglyMeasurable_of_coords fun a => (hJz_l2 u hu1 huk a).2.1
  have heval_meas : ∀ (w : List (Fin 2)), w.length ≤ k - 1 → ∀ ws ∈ fdbTerms w,
      AEStronglyMeasurable (fdbEval F z Jz ws) (volume.restrict E) := by
    intro w hw ws hws
    refine aestronglyMeasurable_cmm_apply ws.length (hM_meas ws.length) fun idx => ?_
    have hmem := List.get_mem ws idx
    have hne := fdbTerms_nonempty w ws hws _ hmem
    have hle := fdbTerms_mem_length_le hws hmem
    exact hJz_meas (ws.get idx) (List.length_pos.mpr hne) (hle.trans hw)
  constructor
  · intro w hw
    have hw_k1 : w.length ≤ k - 1 := by omega
    have hmeas_sum : AEStronglyMeasurable (fun y => fdbJet F z Jz w y 0) (volume.restrict E) := by
      have heq : (fun y => fdbJet F z Jz w y 0) =
          fun y => ∑ idx : Fin (fdbTerms w).length, fdbEval F z Jz ((fdbTerms w).get idx) y := by
        funext y
        simp only [fdbJet]
        rw [← List.sum_ofFn]; congr 1
        exact List.ext_get (by simp) (fun i h1 h2 => by simp)
      rw [heq]
      exact Finset.aestronglyMeasurable_sum Finset.univ fun idx _ =>
        heval_meas w hw_k1 _ (List.get_mem _ idx)
    refine ⟨hmeas_sum, ?_⟩
    have hterm_bd : ∀ ws ∈ fdbTerms w, ∀ᵐ y ∂(volume.restrict E),
        ‖fdbEval F z Jz ws y‖ ≤ M_F * (max M_z 1) ^ (k - 1) := by
      intro ws hws
      have hall_u : ∀ᵐ y ∂(volume.restrict E), ∀ idx : Fin ws.length, ‖Jz (ws.get idx) y‖ ≤ M_z := by
        refine ae_all_iff.mpr fun idx => ?_
        have hmem := List.get_mem ws idx
        have hne := fdbTerms_nonempty w ws hws _ hmem
        have hle := fdbTerms_mem_length_le hws hmem
        exact hJz_inf (ws.get idx) (List.length_pos.mpr hne) (hle.trans hw)
      filter_upwards [haeE, hall_u] with y hyU hyu
      have hws_len : ws.length ≤ k - 1 := (fdbTerms_length_le hws).trans hw_k1
      calc ‖fdbEval F z Jz ws y‖
          ≤ ‖iteratedFDeriv ℝ ws.length F (z y)‖ * ∏ idx : Fin ws.length, ‖Jz (ws.get idx) y‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ ≤ M_F * ∏ _idx : Fin ws.length, max M_z 1 := by
            refine mul_le_mul (hF_bd ws.length hws_len (z y) (hzK y hyU)) ?_
              (Finset.prod_nonneg fun _ _ => norm_nonneg _) hMF
            exact Finset.prod_le_prod (fun _ _ => norm_nonneg _)
              fun idx _ => (hyu idx).trans (le_max_left _ _)
        _ = M_F * (max M_z 1) ^ ws.length := by simp [Finset.prod_const]
        _ ≤ M_F * (max M_z 1) ^ (k - 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_right _ _) hws_len) hMF
    have hall_ws : ∀ᵐ y ∂(volume.restrict E), ∀ idx : Fin (fdbTerms w).length,
        ‖fdbEval F z Jz ((fdbTerms w).get idx) y‖ ≤ M_F * (max M_z 1) ^ (k - 1) :=
      ae_all_iff.mpr fun idx => hterm_bd _ (List.get_mem _ idx)
    filter_upwards [hall_ws] with y hy
    have heq : fdbJet F z Jz w y 0 =
        ∑ idx : Fin (fdbTerms w).length, fdbEval F z Jz ((fdbTerms w).get idx) y := by
      simp only [fdbJet]; rw [← List.sum_ofFn]; congr 1
      exact List.ext_get (by simp) (fun i h1 h2 => by simp)
    rw [heq]
    calc ‖∑ idx : Fin (fdbTerms w).length, fdbEval F z Jz ((fdbTerms w).get idx) y‖
        ≤ ∑ idx : Fin (fdbTerms w).length, ‖fdbEval F z Jz ((fdbTerms w).get idx) y‖ := norm_sum_le _ _
      _ ≤ ∑ _idx : Fin (fdbTerms w).length, M_F * (max M_z 1) ^ (k - 1) :=
          Finset.sum_le_sum fun idx _ => hy idx
      _ = ((fdbTerms w).length : ℝ) * M_F * (max M_z 1) ^ (k - 1) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  · intro w hw1 hwk
    have hne_w : w ≠ [] := List.ne_nil_of_length_pos (by omega)
    refine weightedL2On_list_sum (fdbTerms w) (fdbEval F z Jz) (by positivity) fun ws hws => ?_
    have hws_ne : ws ≠ [] := fdbTerms_ne_nil_of_ne_nil hne_w hws
    have hws_pos : 0 < ws.length := List.length_pos.mpr hws_ne
    -- Pick the unique index `r₀` with length ≥ k - 2 if one exists, else `⟨0, hws_pos⟩`
    have hex_r0 : ∃ r₀ : Fin ws.length, ∀ idx : Fin ws.length, idx ≠ r₀ → (ws.get idx).length ≤ k - 3 := by
      by_cases hlong : ∃ r₀ : Fin ws.length, k - 2 ≤ (ws.get r₀).length
      · rcases hlong with ⟨r₀, hr₀⟩
        refine ⟨r₀, fun idx hne => ?_⟩
        by_contra hlt; push_neg at hlt
        exact hne (fdbTerms_unique_ge hk hwk hws (by omega) hr₀)
      · push_neg at hlong
        exact ⟨⟨0, hws_pos⟩, fun idx _ => by have := hlong idx; omega⟩
    rcases hex_r0 with ⟨r₀, hr₀_other⟩
    have hr0_mem := List.get_mem ws r₀
    have hr0_1 : 1 ≤ (ws.get r₀).length := List.length_pos.mpr (fdbTerms_nonempty w ws hws _ hr0_mem)
    have hr0_k : (ws.get r₀).length ≤ k - 1 := (fdbTerms_mem_length_le hws hr0_mem).trans hwk
    have hnorm_l2 := weightedL2On_pi_norm hLz (hJz_l2 (ws.get r₀) hr0_1 hr0_k)
    have hother_ae : ∀ᵐ y ∂(volume.restrict E),
        ∀ idx : Fin ws.length, idx ≠ r₀ → ‖Jz (ws.get idx) y‖ ≤ M_z := by
      refine ae_all_iff.mpr fun idx => ?_
      by_cases hne : idx = r₀
      · exact Eventually.of_forall fun _ h => absurd hne h
      · have hmem := List.get_mem ws idx
        exact (hJz_inf (ws.get idx) (List.length_pos.mpr (fdbTerms_nonempty w ws hws _ hmem))
          (hr₀_other idx hne)).mono fun _ hy _ => hy
    have hC_nn : 0 ≤ M_F * (max M_z 1) ^ (k - 1) := by positivity
    have hdom := hnorm_l2.2.2.1.const_mul ((M_F * (max M_z 1) ^ (k - 1)) ^ 2)
    have hpt_ae : ∀ᵐ y ∂(volume.restrict E),
        ‖fdbEval F z Jz ws y‖ ≤ (M_F * (max M_z 1) ^ (k - 1)) * ‖Jz (ws.get r₀) y‖ := by
      filter_upwards [haeE, hother_ae] with y hyU hyother
      have hws_len : ws.length ≤ k - 1 := (fdbTerms_length_le hws).trans hwk
      calc ‖fdbEval F z Jz ws y‖
          ≤ ‖iteratedFDeriv ℝ ws.length F (z y)‖ * ∏ idx : Fin ws.length, ‖Jz (ws.get idx) y‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ ws.length F (z y)‖ *
            ((∏ idx ∈ Finset.univ.erase r₀, ‖Jz (ws.get idx) y‖) * ‖Jz (ws.get r₀) y‖) := by
            rw [← Finset.mul_prod_erase Finset.univ (fun idx => ‖Jz (ws.get idx) y‖) (Finset.mem_univ r₀),
              mul_comm (‖Jz (ws.get r₀) y‖)]
        _ ≤ M_F * ((∏ _idx ∈ Finset.univ.erase r₀, max M_z 1) * ‖Jz (ws.get r₀) y‖) := by
            refine mul_le_mul (hF_bd ws.length hws_len (z y) (hzK y hyU)) ?_
              (mul_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)) hMF
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun idx hidx =>
              (hyother idx (Finset.mem_erase.mp hidx).1).trans (le_max_left _ _)
        _ = (M_F * (max M_z 1) ^ (ws.length - 1)) * ‖Jz (ws.get r₀) y‖ := by
            simp [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ r₀), mul_assoc]
        _ ≤ (M_F * (max M_z 1) ^ (k - 1)) * ‖Jz (ws.get r₀) y‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_right _ _) (by omega)) hMF)
              (norm_nonneg _)
    have hsq_ae : ∀ᵐ y ∂(volume.restrict E),
        (fdbEval F z Jz ws y) ^ 2 * Real.exp (2 * δ * r.distance y) ≤
          (M_F * (max M_z 1) ^ (k - 1)) ^ 2 * (‖Jz (ws.get r₀) y‖ ^ 2 * Real.exp (2 * δ * r.distance y)) := by
      filter_upwards [hpt_ae] with y hy
      have hsq : (fdbEval F z Jz ws y) ^ 2 ≤ ((M_F * (max M_z 1) ^ (k - 1)) * ‖Jz (ws.get r₀) y‖) ^ 2 := by
        rw [← sq_abs, ← Real.norm_eq_abs]
        exact sq_le_sq' (by linarith [norm_nonneg (fdbEval F z Jz ws y)]) hy
      calc (fdbEval F z Jz ws y) ^ 2 * Real.exp (2 * δ * r.distance y)
          ≤ ((M_F * (max M_z 1) ^ (k - 1)) * ‖Jz (ws.get r₀) y‖) ^ 2 * Real.exp (2 * δ * r.distance y) :=
            mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
        _ = _ := by ring
    have hmeas_ws := heval_meas w hwk ws hws
    have hint_ws : IntegrableOn (fun y => (fdbEval F z Jz ws y) ^ 2 * Real.exp (2 * δ * r.distance y)) E volume := by
      refine hdom.mono' ((hmeas_ws.pow 2).mul (weight_aestronglyMeasurable r δ E)) ?_
      filter_upwards [hsq_ae] with y hy
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      exact hy
    refine ⟨by positivity, hmeas_ws, hint_ws, ?_⟩
    calc (∫ y in E, (fdbEval F z Jz ws y) ^ 2 * Real.exp (2 * δ * r.distance y))
        ≤ ∫ y in E, (M_F * (max M_z 1) ^ (k - 1)) ^ 2 *
            (‖Jz (ws.get r₀) y‖ ^ 2 * Real.exp (2 * δ * r.distance y)) :=
          integral_mono_ae hint_ws hdom hsq_ae
      _ = (M_F * (max M_z 1) ^ (k - 1)) ^ 2 *
            ∫ y in E, ‖Jz (ws.get r₀) y‖ ^ 2 * Real.exp (2 * δ * r.distance y) := integral_mul_left _ _
      _ ≤ (M_F * (max M_z 1) ^ (k - 1)) ^ 2 * ((Fintype.card κ : ℝ) * L_z) ^ 2 :=
          mul_le_mul_of_nonneg_left hnorm_l2.2.2.2 (sq_nonneg _)
      _ = _ := by ring

/-! ### 3. Quantitative `mulJet` bounds (`6 ≤ k`) -/

private lemma leibnizTerms_len (w : List (Fin 2)) : (leibnizTerms w).length = 2 ^ w.length := by
  induction w with
  | nil => rfl
  | cons d w ih => simp [leibnizTerms, ih, pow_succ]; ring

/-- Quantitative `L^∞` and `WeightedL2On` bounds for `mulJet JA JB` when `6 ≤ k`. -/
theorem mulJet_weightedL2On_bound {r : CylinderRegion} {δ : ℝ} {E : Set PlaneCoord}
    {k : ℕ} (hk : 6 ≤ k)
    {JA JB : List (Fin 2) → PlaneCoord → Fin 1 → ℝ}
    {M_A L_A M_B L_B : ℝ} (hMA : 0 ≤ M_A) (hLA : 0 ≤ L_A) (hMB : 0 ≤ M_B) (hLB : 0 ≤ L_B)
    (hJA_inf : ∀ u : List (Fin 2), u.length ≤ k - 3 →
      AEStronglyMeasurable (fun y => JA u y 0) (volume.restrict E) ∧
      ∀ᵐ y ∂(volume.restrict E), ‖JA u y 0‖ ≤ M_A)
    (hJA_l2 : ∀ u : List (Fin 2), k - 2 ≤ u.length → u.length ≤ k - 1 →
      WeightedL2On r δ E (fun y => JA u y 0) L_A)
    (hJB_inf : ∀ v : List (Fin 2), v.length ≤ k - 3 →
      AEStronglyMeasurable (fun y => JB v y 0) (volume.restrict E) ∧
      ∀ᵐ y ∂(volume.restrict E), ‖JB v y 0‖ ≤ M_B)
    (hJB_l2 : ∀ v : List (Fin 2), v.length ≤ k - 1 →
      WeightedL2On r δ E (fun y => JB v y 0) L_B) :
    (∀ w : List (Fin 2), w.length ≤ k - 3 →
      AEStronglyMeasurable (fun y => mulJet JA JB w y 0) (volume.restrict E) ∧
      ∀ᵐ y ∂(volume.restrict E), ‖mulJet JA JB w y 0‖ ≤ (2 : ℝ) ^ (k - 1) * M_A * M_B) ∧
    (∀ w : List (Fin 2), w.length ≤ k - 1 →
      WeightedL2On r δ E (fun y => mulJet JA JB w y 0)
        ((2 : ℝ) ^ (k - 1) * (M_A * L_B + L_A * M_B))) := by
  constructor
  · intro w hw
    have hmeas : AEStronglyMeasurable (fun y => mulJet JA JB w y 0) (volume.restrict E) := by
      have heq : (fun y => mulJet JA JB w y 0) =
          fun y => ∑ idx : Fin (leibnizTerms w).length,
            JA ((leibnizTerms w).get idx).1 y 0 * JB ((leibnizTerms w).get idx).2 y 0 := by
        funext y; simp only [mulJet]; rw [← List.sum_ofFn]; congr 1
        exact List.ext_get (by simp) (fun i h1 h2 => by simp)
      rw [heq]
      refine Finset.aestronglyMeasurable_sum Finset.univ fun idx _ => ?_
      have hpl := leibnizTerms_lengths w _ (List.get_mem _ idx)
      exact (hJA_inf _ (by omega)).1.mul (hJB_inf _ (by omega)).1
    refine ⟨hmeas, ?_⟩
    have hall : ∀ᵐ y ∂(volume.restrict E), ∀ idx : Fin (leibnizTerms w).length,
        ‖JA ((leibnizTerms w).get idx).1 y 0 * JB ((leibnizTerms w).get idx).2 y 0‖ ≤ M_A * M_B := by
      refine ae_all_iff.mpr fun idx => ?_
      have hpl := leibnizTerms_lengths w _ (List.get_mem _ idx)
      filter_upwards [(hJA_inf ((leibnizTerms w).get idx).1 (by omega)).2,
        (hJB_inf ((leibnizTerms w).get idx).2 (by omega)).2] with y hyA hyB
      rw [norm_mul]; exact mul_le_mul hyA hyB (norm_nonneg _) hMA
    filter_upwards [hall] with y hy
    have heq : mulJet JA JB w y 0 =
        ∑ idx : Fin (leibnizTerms w).length,
          JA ((leibnizTerms w).get idx).1 y 0 * JB ((leibnizTerms w).get idx).2 y 0 := by
      simp only [mulJet]; rw [← List.sum_ofFn]; congr 1
      exact List.ext_get (by simp) (fun i h1 h2 => by simp)
    rw [heq]
    have hlen : ((leibnizTerms w).length : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
      rw [leibnizTerms_len, Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc ‖∑ idx : Fin (leibnizTerms w).length,
            JA ((leibnizTerms w).get idx).1 y 0 * JB ((leibnizTerms w).get idx).2 y 0‖
        ≤ ∑ idx : Fin (leibnizTerms w).length,
            ‖JA ((leibnizTerms w).get idx).1 y 0 * JB ((leibnizTerms w).get idx).2 y 0‖ := norm_sum_le _ _
      _ ≤ ∑ _idx : Fin (leibnizTerms w).length, M_A * M_B := Finset.sum_le_sum fun idx _ => hy idx
      _ = ((leibnizTerms w).length : ℝ) * (M_A * M_B) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (k - 1) * (M_A * M_B) := mul_le_mul_of_nonneg_right hlen (mul_nonneg hMA hMB)
      _ = (2 : ℝ) ^ (k - 1) * M_A * M_B := by ring
  · intro w hw
    have hsum := weightedL2On_list_sum (leibnizTerms w)
      (fun p y => JA p.1 y 0 * JB p.2 y 0) (B := M_A * L_B + L_A * M_B) (by positivity) fun p hp => by
      have hpl := leibnizTerms_lengths w p hp
      by_cases hp1 : p.1.length ≤ k - 3
      · have h1 := weightedL2On_mul_bdd_left hMA (hJA_inf p.1 hp1).1 (hJA_inf p.1 hp1).2
          (hJB_l2 p.2 (by omega))
        exact weightedL2On_mono (le_add_of_nonneg_right (mul_nonneg hLA hMB)) h1
      · have hp1_ge : k - 2 ≤ p.1.length := by omega
        have hp2_le : p.2.length ≤ k - 3 := by omega
        have hcomm : (fun y => JA p.1 y 0 * JB p.2 y 0) = fun y => JB p.2 y 0 * JA p.1 y 0 := by
          funext y; ring
        dsimp only
        rw [hcomm]
        have h1 := weightedL2On_mul_bdd_left hMB (hJB_inf p.2 hp2_le).1 (hJB_inf p.2 hp2_le).2
          (hJA_l2 p.1 hp1_ge (by omega))
        exact weightedL2On_mono (by nlinarith [mul_nonneg hMA hLB]) h1
    have hlen : ((leibnizTerms w).length : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
      rw [leibnizTerms_len, Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) hw
    exact weightedL2On_mono (mul_le_mul_of_nonneg_right hlen (by positivity)) hsum

/-! ### 4. Quantitative `HasPieceNormSq` assembly -/

/-- Assemble `HasPieceNormSq r 0 m δ 0 f s` with quantitative bound `s ≤ (m + 1) * 2^m * |ι| * B^2`. -/
theorem hasPieceNormSq_bound_of_weightedL2On {ι : Type} [Fintype ι]
    {r : CylinderRegion} {m : ℕ} {δ B : ℝ} (_hB : 0 ≤ B)
    {f : PlaneCoord → ι → ℝ} {J : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hJ : HasCovJet r.strip 0 m f J)
    (hae : ∀ᵐ y ∂(volume.restrict r.period), y ∈ r.strip)
    (hl2 : ∀ w : List (Fin 2), w.length ≤ m → ∀ i : ι, WeightedL2On r δ r.period (fun y => J w y i) B) :
    ∃ s : ℝ, HasPieceNormSq r 0 m δ 0 f s ∧
      s ≤ (m + 1 : ℝ) * (2 : ℝ) ^ m * (Fintype.card ι : ℝ) * B ^ 2 := by
  have hl2' : ∀ w : List (Fin 2), w.length ≤ m → ∀ i : ι, InWeightedL2 r δ (fun y => J w y i) :=
    fun w hw i => ⟨(hl2 w hw i).2.1, (hl2 w hw i).2.2.1⟩
  have hf_ae : f =ᵐ[volume.restrict r.period] J [] := by
    have h0 : ∀ᵐ y ∂(volume.restrict r.strip), f y = J [] y := hJ [] (Nat.zero_le m)
    rw [ae_restrict_iff' r.isOpen_strip.measurableSet] at h0
    filter_upwards [hae, ae_restrict_of_ae h0] with y hy hpy using hpy hy
  have hint_j : ∀ j ∈ Finset.range (m + 1),
      IntegrableOn (fun y => (pieceJets (0 : ι → ℝ) f J y j) ^ 2 *
        Real.exp (2 * δ * r.distance y)) r.period volume ∧
      (∫ y in r.period, (pieceJets (0 : ι → ℝ) f J y j) ^ 2 *
        Real.exp (2 * δ * r.distance y)) ≤ (2 : ℝ) ^ m * (Fintype.card ι : ℝ) * B ^ 2 := by
    intro j hj
    have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    cases j with
    | zero =>
      have hsq : ∀ y : PlaneCoord, (pieceJets (0 : ι → ℝ) f J y 0) ^ 2 *
          Real.exp (2 * δ * r.distance y) =
          ∑ i : ι, (f y i) ^ 2 * Real.exp (2 * δ * r.distance y) := fun y => by
        simp only [pieceJets, Pi.zero_apply, sub_zero, frameNormSq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.sum_mul]
      simp_rw [hsq]
      have hint_i : ∀ i : ι, WeightedL2On r δ r.period (fun y => f y i) B := fun i =>
        weightedL2On_congr_ae (hf_ae.symm.mono fun y hy => congrFun hy i) (hl2 [] (Nat.zero_le m) i)
      refine ⟨MeasureTheory.integrable_finset_sum Finset.univ fun i _ => (hint_i i).2.2.1, ?_⟩
      rw [integral_finset_sum Finset.univ fun i _ => (hint_i i).2.2.1]
      calc (∑ i : ι, ∫ y in r.period, (f y i) ^ 2 * Real.exp (2 * δ * r.distance y))
          ≤ ∑ _i : ι, B ^ 2 := Finset.sum_le_sum fun i _ => (hint_i i).2.2.2
        _ = (Fintype.card ι : ℝ) * B ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ m * (Fintype.card ι : ℝ) * B ^ 2 := by
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
            have hnn : 0 ≤ (Fintype.card ι : ℝ) * B ^ 2 := by positivity
            nlinarith
    | succ l =>
      have hsq : ∀ y : PlaneCoord, (pieceJets (0 : ι → ℝ) f J y (l + 1)) ^ 2 *
          Real.exp (2 * δ * r.distance y) =
          ∑ w : Fin (l + 1) → Fin 2, ∑ i : ι,
            (J (List.ofFn w) y i) ^ 2 * Real.exp (2 * δ * r.distance y) := fun y => by
        simp only [pieceJets, covTensorNormSq, frameNormSq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Finset.sum_mul]
      simp_rw [hsq]
      have hint_wi : ∀ (w : Fin (l + 1) → Fin 2) (i : ι),
          WeightedL2On r δ r.period (fun y => J (List.ofFn w) y i) B := fun w i =>
        hl2 (List.ofFn w) (by rw [List.length_ofFn]; exact hjle) i
      refine ⟨MeasureTheory.integrable_finset_sum Finset.univ fun w _ =>
        MeasureTheory.integrable_finset_sum Finset.univ fun i _ => (hint_wi w i).2.2.1, ?_⟩
      rw [integral_finset_sum Finset.univ fun w _ =>
        MeasureTheory.integrable_finset_sum Finset.univ fun i _ => (hint_wi w i).2.2.1]
      calc (∑ w : Fin (l + 1) → Fin 2, ∫ y in r.period,
              ∑ i : ι, (J (List.ofFn w) y i) ^ 2 * Real.exp (2 * δ * r.distance y))
          = ∑ w : Fin (l + 1) → Fin 2, ∑ i : ι,
              ∫ y in r.period, (J (List.ofFn w) y i) ^ 2 * Real.exp (2 * δ * r.distance y) :=
            Finset.sum_congr rfl fun w _ =>
              integral_finset_sum Finset.univ fun i _ => (hint_wi w i).2.2.1
        _ ≤ ∑ _w : Fin (l + 1) → Fin 2, ∑ _i : ι, B ^ 2 :=
            Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun i _ => (hint_wi w i).2.2.2
        _ = (2 : ℝ) ^ (l + 1) * (Fintype.card ι : ℝ) * B ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin, mul_assoc]
        _ ≤ (2 : ℝ) ^ m * (Fintype.card ι : ℝ) * B ^ 2 := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hjle) (Nat.cast_nonneg _))
              (sq_nonneg B)
  have htot : IntegrableOn (fun y => (∑ j ∈ Finset.range (m + 1),
      (pieceJets (0 : ι → ℝ) f J y j) ^ 2) * Real.exp (2 * δ * r.distance y)) r.period volume := by
    simp_rw [Finset.sum_mul]
    exact MeasureTheory.integrable_finset_sum _ fun j hj => (hint_j j hj).1
  refine ⟨weightedIntegral (volume.restrict r.period) m δ r.distance (pieceJets 0 f J),
    ⟨J, hJ, htot, by simp [frameNormSq]⟩, ?_⟩
  unfold weightedIntegral
  simp_rw [Finset.sum_mul]
  rw [integral_finset_sum _ fun j hj => (hint_j j hj).1]
  calc (∑ j ∈ Finset.range (m + 1),
          ∫ y in r.period, (pieceJets (0 : ι → ℝ) f J y j) ^ 2 * Real.exp (2 * δ * r.distance y))
      ≤ ∑ _j ∈ Finset.range (m + 1), (2 : ℝ) ^ m * (Fintype.card ι : ℝ) * B ^ 2 :=
        Finset.sum_le_sum fun j hj => (hint_j j hj).2
    _ = (m + 1 : ℝ) * (2 : ℝ) ^ m * (Fintype.card ι : ℝ) * B ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Sobolev
