import ImplicitAtlas.Specs.Full.HA.HomotopyTensor

/-!
# Components of the flag sum and of its differential
-/

noncomputable section

open CategoryTheory
open scoped DirectSum Classical

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Full.FA.AugBoundaryStratum

open ImplicitAtlas.Full.HA

variable {R : Type} [CommRing R] {S : Type} [PartialOrder S] [Fintype S] (F : Diagram R S)

noncomputable local instance (p : ℕ) : Fintype (BarFlag S p) :=
  @Fintype.ofFinite _ (Finite.of_injective (fun σ : BarFlag S p => (σ : Fin (p + 1) → S))
    DFunLike.coe_injective)

/-- The component of a cochain on the flag `τ`. -/
def flagComp (q : ℤ) {k : ℕ} (τ : BarFlag S k) :
    flagSum F q →ₗ[R] (flagValue F τ).X (q + (k : ℤ)) :=
  (DirectSum.component R (BarFlag S k) (fun σ => (flagValue F σ).X (q + (k : ℤ))) τ).comp
    (DirectSum.component R ℕ (fun p => flagColumn F p (q + (p : ℤ))) k)

/-- The generator of the flag sum on `τ`. -/
abbrev flagGen (q : ℤ) {k : ℕ} (τ : BarFlag S k) (x : (flagValue F τ).X (q + (k : ℤ))) :
    flagSum F q :=
  flagSumIn F k q (flagIn F k (q + (k : ℤ)) τ x)

theorem flagComp_gen_self (q : ℤ) {k : ℕ} (τ : BarFlag S k)
    (x : (flagValue F τ).X (q + (k : ℤ))) : flagComp F q τ (flagGen F q τ x) = x := by
  rw [flagComp, LinearMap.comp_apply, flagGen, flagSumIn, DirectSum.component.lof_self, flagIn,
    DirectSum.component.lof_self]

theorem flagComp_gen_ne (q : ℤ) {k : ℕ} (τ σ : BarFlag S k) (h : σ ≠ τ)
    (x : (flagValue F σ).X (q + (k : ℤ))) : flagComp F q τ (flagGen F q σ x) = 0 := by
  rw [flagComp, LinearMap.comp_apply, flagGen, flagSumIn, DirectSum.component.lof_self, flagIn,
    DirectSum.component.of, dif_neg h]

theorem flagComp_gen_length (q : ℤ) {k p : ℕ} (τ : BarFlag S k) (σ : BarFlag S p) (h : p ≠ k)
    (x : (flagValue F σ).X (q + (p : ℤ))) : flagComp F q τ (flagGen F q σ x) = 0 := by
  rw [flagComp, LinearMap.comp_apply, flagGen, flagSumIn, DirectSum.component.of, dif_neg h,
    map_zero]

theorem flagSum_gen_induction {q : ℤ} {motive : flagSum F q → Prop} (zero : motive 0)
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (gen : ∀ (p : ℕ) (σ : BarFlag S p) (x : (flagValue F σ).X (q + (p : ℤ))),
      motive (flagGen F q σ x)) (z : flagSum F q) : motive z := by
  induction z using DirectSum.induction_on with
  | H_zero => exact zero
  | H_basic p y =>
    induction y using DirectSum.induction_on with
    | H_zero =>
      rw [map_zero]
      exact zero
    | H_basic σ x => exact gen p σ x
    | H_plus a b ha hb =>
      rw [map_add]
      exact add _ _ ha hb
  | H_plus a b ha hb => exact add _ _ ha hb

theorem flagSum_ext {q : ℤ} {z w : flagSum F q}
    (h : ∀ (k : ℕ) (τ : BarFlag S k), flagComp F q τ z = flagComp F q τ w) : z = w :=
  DirectSum.ext_component R fun k => DirectSum.ext_component R fun τ => h k τ

theorem flagComp_flagVer (q : ℤ) {k : ℕ} (τ : BarFlag S k) (z : flagSum F q) :
    flagComp F (q + 1) τ (flagVer F q z) =
      ((-1 : R) ^ k) • (flagValue F τ).d (q + (k : ℤ)) (q + 1 + (k : ℤ)) (flagComp F q τ z) := by
  induction z using flagSum_gen_induction with
  | zero => simp only [map_zero, smul_zero]
  | add a b ha hb => simp only [map_add, smul_add, ha, hb]
  | gen p σ x =>
    have e : flagVer F q (flagGen F q σ x) =
        flagGen F (q + 1) σ (((-1 : R) ^ p) •
          (flagValue F σ).d (q + (p : ℤ)) (q + 1 + (p : ℤ)) x) := by
      rw [flagGen, flagVer, flagSumIn, DirectSum.toModule_lof, flagVerComp, LinearMap.comp_apply,
        LinearMap.smul_apply, flagInternal_in, flagGen, map_smul, map_smul, map_smul]
    rw [e]
    by_cases hp : p = k
    · subst hp
      by_cases hs : σ = τ
      · subst hs
        rw [flagComp_gen_self, flagComp_gen_self]
      · rw [flagComp_gen_ne F _ _ _ hs, flagComp_gen_ne F _ _ _ hs, map_zero, smul_zero]
    · rw [flagComp_gen_length F _ _ _ hp, flagComp_gen_length F _ _ _ hp, map_zero, smul_zero]

/-- The horizontal step on a generator, with its identification of internal degrees. -/
theorem flagHStep_in (p : ℕ) {a b : ℤ} (e : a = b) (σ : BarFlag S (p + 1))
    (x : (flagValue F σ).X a) :
    flagHStep F p e (flagIn F (p + 1) a σ x) =
      ∑ i : Fin (p + 2), ((-1 : R) ^ i.val) •
        flagIn F p b (flagFace σ i)
          (((flagValue F (flagFace σ i)).XIsoOfEq e).hom ((flagFaceMap F σ i).f a x)) := by
  subst e
  rw [flagHStep_apply, cast_eq, flagHorizontal_in]
  rfl

/-- The horizontal part of the component of the differential. -/
theorem flagComp_flagHor (q : ℤ) {k : ℕ} (τ : BarFlag S k) (z : flagSum F q) :
    flagComp F (q + 1) τ (flagHor F q z) =
      ∑ σ : BarFlag S (k + 1), ∑ i : Fin (k + 2), ((-1 : R) ^ i.val) •
        flagComp F (q + 1) τ (flagGen F (q + 1) (flagFace σ i)
          (((flagValue F (flagFace σ i)).XIsoOfEq (flag_succ_eq q k)).hom
            ((flagFaceMap F σ i).f (q + ((k + 1 : ℕ) : ℤ)) (flagComp F q σ z)))) := by
  induction z using flagSum_gen_induction with
  | zero =>
    simp only [map_zero, flagGen, smul_zero, Finset.sum_const_zero]
  | add a b ha hb =>
    simp only [map_add, flagGen, smul_add, Finset.sum_add_distrib, ha, hb]
  | gen p σ₀ x =>
    have zero_of : p ≠ k + 1 →
        (∑ σ : BarFlag S (k + 1), ∑ i : Fin (k + 2), ((-1 : R) ^ i.val) •
          flagComp F (q + 1) τ (flagGen F (q + 1) (flagFace σ i)
            (((flagValue F (flagFace σ i)).XIsoOfEq (flag_succ_eq q k)).hom
              ((flagFaceMap F σ i).f (q + ((k + 1 : ℕ) : ℤ))
                (flagComp F q σ (flagGen F q σ₀ x)))))) = 0 := by
      intro hp
      refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun i _ => ?_
      rw [flagComp_gen_length F _ _ _ hp]
      simp only [map_zero, flagGen, smul_zero]
    cases p with
    | zero =>
      rw [zero_of (by omega)]
      rw [flagGen, flagHor_in_zero, map_zero]
    | succ p =>
      rw [flagGen, flagHor_in_succ]
      by_cases hp : p = k
      · subst hp
        rw [Finset.sum_eq_single σ₀]
        · rw [flagComp_gen_self, flagHStep_in, map_sum, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, map_smul]
        · intro σ _ hσ
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [flagComp_gen_ne F _ _ _ (Ne.symm hσ)]
          simp only [map_zero, flagGen, smul_zero]
        · exact fun h => absurd (Finset.mem_univ _) h
      · rw [← flagGen, zero_of (by omega), flagHStep_in, map_sum, map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_smul, map_smul, ← flagGen, flagComp_gen_length F _ _ _ hp, smul_zero]

theorem flagD_apply (q : ℤ) (z : flagSum F q) : flagD F q z = flagHor F q z + flagVer F q z :=
  LinearMap.add_apply _ _ _

end ImplicitAtlas.Full.FA.AugBoundaryStratum

end
