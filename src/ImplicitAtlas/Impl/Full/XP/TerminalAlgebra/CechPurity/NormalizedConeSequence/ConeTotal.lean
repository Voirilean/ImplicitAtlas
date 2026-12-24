import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedConeSequence.ConeExtra
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedConeSequence.ConeHomology

/-!
# The total complex of an objectwise cone

The isomorphism `compactTotal C (kCone u) ≅ cone (cechCoeffMap C u)` and its compatibility
with `kConeIncl`, `kConeProj` and `shiftKArrow`, together with the identification of the total
complex of an objectwise shift with the shifted total complex.
-/

open CategoryTheory ImplicitAtlas ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.CompactCech
open scoped Classical

noncomputable section
namespace ImplicitAtlas.Full.HA.CompactCech.NormConeSeq

variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {n : ℕ} {F G : KComplex R X} {u : KArrow F G}

theorem coeffCol_castL (C : CompactCover X n) (u : KArrow F G) (p : ℕ) {i j : ℤ} (e : i = j)
    (y : CechColumn C F p i) :
    coeffCol C u p j (castL C F p e y) = castL C G p e (coeffCol C u p i y) := by
  rw [castL_apply, castL_apply]
  exact coeffCol_cast C u p e y


variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {n : ℕ} {F G : KComplex R X} (C : CompactCover X n) (u : KArrow F G)

theorem first_zero (i : ℤ) (x : CechGraded C (kCone u) i)
    (S : { S : Finset (Fin n) // S.card = 0 + 1 }) :
    ((coneD (cechCoeffMap C u) i) (coneGradedTo C u i x)).1 0 S =
      ((coneGradedTo C u (i + 1)) (cechD C (kCone u) i x)).1 0 S := by
  -- rewrite the left side as minus a `cechD`
  have hL1 : ((coneD (cechCoeffMap C u) i) (coneGradedTo C u i x)).1 0 S =
      - (cechD C F (i + 1) ((coneGradedTo C u i x).1) 0 S) := by
    rw [show (coneGradedTo C u i x) =
      ((coneGradedTo C u i x).1, (coneGradedTo C u i x).2) from rfl]
    rw [coneD_apply]
    simp only [Pi.smul_apply, shiftSign_one, neg_one_smul, Pi.neg_apply,
      ModuleCat.comp_apply, ModuleCat.hom_ofHom, cechTotal_d]
    rw [Pi.neg_apply, Pi.neg_apply]
    rfl
  have hL2 : - (cechD C F (i + 1) ((coneGradedTo C u i x).1) 0 S) =
      - (dcol C F 0 (i + 1 - ((0 : ℕ) : ℤ)) (i + 1 + 1 - ((0 : ℕ) : ℤ))
          (((coneGradedTo C u i x).1) 0) S) := by
    rw [cechD_zero' C F (i + 1) ((coneGradedTo C u i x).1)]
  have hL3 : - (dcol C F 0 (i + 1 - ((0 : ℕ) : ℤ)) (i + 1 + 1 - ((0 : ℕ) : ℤ))
          (((coneGradedTo C u i x).1) 0) S) =
      - (dcol C F 0 ((i - ((0 : ℕ) : ℤ)) + 1) (((i + 1) + 1) - ((0 : ℕ) : ℤ))
          (coneColFirst (C := C) (u := u) (x 0)) S) := by
    rw [coneGradedTo_fst]
    rw [pow_zero, one_smul]
    rw [dcol_castL C F 0 (show (i - ((0 : ℕ) : ℤ)) + 1 = i + 1 - ((0 : ℕ) : ℤ) by omega)]
  -- rewrite the right side
  have hR : ((coneGradedTo C u (i + 1)) (cechD C (kCone u) i x)).1 0 S =
      - (dcol C F 0 ((i - ((0 : ℕ) : ℤ)) + 1) (((i + 1) + 1) - ((0 : ℕ) : ℤ))
          (coneColFirst (C := C) (u := u) (x 0)) S) := by
    rw [coneGradedTo_fst]
    rw [pow_zero, one_smul]
    rw [cechD_kCone_first_zero C u i x]
    rw [castL_castL C F 0
    (show ((i - ((0 : ℕ) : ℤ)) + 1) + 1 = (i + 1 - ((0 : ℕ) : ℤ)) + 1 by omega)
    (show ((i + 1) - ((0 : ℕ) : ℤ)) + 1 = ((i + 1) + 1) - ((0 : ℕ) : ℤ) by omega)]
    rw [map_neg]
    rw [castL_dcol]
    rw [Pi.neg_apply]
  rw [hL1, hL2, hL3, hR]


variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {n : ℕ} {F G : KComplex R X} (C : CompactCover X n) (u : KArrow F G)

theorem first_succ (i : ℤ) (x : CechGraded C (kCone u) i) (p : ℕ)
    (S : { S : Finset (Fin n) // S.card = p + 1 + 1 }) :
    ((coneD (cechCoeffMap C u) i) (coneGradedTo C u i x)).1 (p + 1) S =
      ((coneGradedTo C u (i + 1)) (cechD C (kCone u) i x)).1 (p + 1) S := by
  -- left side: reduce to minus `cechD`
  have hL1 : ((coneD (cechCoeffMap C u) i) (coneGradedTo C u i x)).1 (p + 1) S =
      - (cechD C F (i + 1) ((coneGradedTo C u i x).1) (p + 1) S) := by
    rw [show (coneGradedTo C u i x) =
      ((coneGradedTo C u i x).1, (coneGradedTo C u i x).2) from rfl]
    rw [coneD_apply]
    simp only [Pi.smul_apply, shiftSign_one, neg_one_smul, Pi.neg_apply,
      ModuleCat.comp_apply, ModuleCat.hom_ofHom, cechTotal_d]
    rw [Pi.neg_apply, Pi.neg_apply]
    rfl
  -- expand `cechD` on `F`
  have hL2 : - (cechD C F (i + 1) ((coneGradedTo C u i x).1) (p + 1) S) =
      - ((castL C F (p + 1) (show (i + 1) - (p : ℤ) = (i + 1 + 1) - ((p + 1 : ℕ) : ℤ) by omega)
          (cechHorizontal C F p ((i + 1) - (p : ℤ)) (((coneGradedTo C u i x).1) p)) +
        ((-1 : R) ^ (p + 1)) • dcol C F (p + 1) ((i + 1) - ((p + 1 : ℕ) : ℤ))
          ((i + 1 + 1) - ((p + 1 : ℕ) : ℤ))
          (((coneGradedTo C u i x).1) (p + 1))) S) := by
    rw [cechD_succ' C F (i + 1) ((coneGradedTo C u i x).1) p]
  -- horizontal term of the left side
  have hH : cechHorizontal C F p ((i + 1) - (p : ℤ)) (((coneGradedTo C u i x).1) p) =
      ((-1 : R) ^ p) • castL C F (p + 1) (show (i - (p : ℤ)) + 1 = (i + 1) - (p : ℤ) by omega)
        (cechHorizontal C F p ((i - (p : ℤ)) + 1) (coneColFirst (C := C) (u := u) (x p))) := by
    rw [coneGradedTo_fst, map_smul]
    rw [horiz_castL C F p (show (i - (p : ℤ)) + 1 = (i + 1) - (p : ℤ) by omega)]
  -- vertical term of the left side
  have hV : dcol C F (p + 1) ((i + 1) - ((p + 1 : ℕ) : ℤ))
        ((i + 1 + 1) - ((p + 1 : ℕ) : ℤ)) (((coneGradedTo C u i x).1) (p + 1)) =
      ((-1 : R) ^ (p + 1)) • dcol C F (p + 1) ((i - ((p + 1 : ℕ) : ℤ)) + 1)
        ((i + 1 + 1) - ((p + 1 : ℕ) : ℤ))
        (coneColFirst (C := C) (u := u) (x (p + 1))) := by
    rw [coneGradedTo_fst, map_smul]
    rw [dcol_castL C F (p + 1)
      (show (i - ((p + 1 : ℕ) : ℤ)) + 1 = (i + 1) - ((p + 1 : ℕ) : ℤ) by omega)]
  -- right side
  have hR1 : ((coneGradedTo C u (i + 1)) (cechD C (kCone u) i x)).1 (p + 1) S =
      ((-1 : R) ^ (p + 1)) • ((castL C F (p + 1)
        (show ((i + 1) - ((p + 1 : ℕ) : ℤ)) + 1 = ((i + 1 + 1) - ((p + 1 : ℕ) : ℤ)) by omega))
        (coneColFirst (C := C) (u := u) ((cechD C (kCone u) i x) (p + 1)))) S := by
    rw [coneGradedTo_fst, Pi.smul_apply]
  -- `coneColFirst` of `cechD` on the cone
  have hy : coneColFirst (C := C) (u := u) ((cechD C (kCone u) i x) (p + 1)) =
      castL C F (p + 1)
        (show (i - (p : ℤ)) + 1 = ((i + 1) - ((p + 1 : ℕ) : ℤ)) + 1 by omega)
        (cechHorizontal C F p ((i - (p : ℤ)) + 1) (coneColFirst (C := C) (u := u) (x p))) +
      ((-1 : R) ^ (p + 1)) • castL C F (p + 1)
        (show ((i - ((p + 1 : ℕ) : ℤ)) + 1) + 1 =
          ((i + 1) - ((p + 1 : ℕ) : ℤ)) + 1 by omega)
        (- dcol C F (p + 1) ((i - ((p + 1 : ℕ) : ℤ)) + 1)
          (((i - ((p + 1 : ℕ) : ℤ)) + 1) + 1)
          (coneColFirst (C := C) (u := u) (x (p + 1)))) := by
    rw [cechD_succ' C (kCone u) i x p]
    rw [coneColFirst_add, coneColFirst_smul]
    congr 1
    · rw [coneColFirst_castL C u (p + 1)
        (show i - (p : ℤ) = (i + 1) - ((p + 1 : ℕ) : ℤ) by omega)]
      rw [cechHorizontal_kCone]
      rfl
    · rw [dcol_kCone_first' C u (p + 1) (i - ((p + 1 : ℕ) : ℤ))
        ((i + 1) - ((p + 1 : ℕ) : ℤ)) (by omega) (x (p + 1))]
  rw [hL1, hL2, hH, hV, hR1, hy]
  simp only [map_add, map_smul, map_neg, castL_castL, castL_self, smul_smul,
    neg_one_pow_mul_self, one_smul, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, neg_add,
    castL_dcol, neg_neg_one_pow]
  rw [show (-1 : R) ^ (p + 1) = -((-1 : R) ^ p) from (neg_neg_one_pow p).symm]
  simp only [smul_add, smul_smul, smul_neg, neg_smul, neg_one_pow_mul_self, one_smul,
    neg_add, neg_neg]
  rw [show -((-1 : R) ^ p) * (-1 : R) ^ p = -1 from by
    rw [neg_mul, neg_one_pow_mul_self]]
  simp only [neg_one_smul]


variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {n : ℕ} {F G : KComplex R X} (C : CompactCover X n) (u : KArrow F G)

theorem second_zero (i : ℤ) (x : CechGraded C (kCone u) i) :
    ((cechCoeffMap C u).f (i + 1) (coneGradedTo C u i x).1 +
        (compactTotal C G).d i (i + 1) (coneGradedTo C u i x).2) 0 =
      coneColSecond (C := C) (u := u) ((cechD C (kCone u) i x) 0) := by
  simp only [cechTotal_d, ModuleCat.hom_ofHom]
  have h1 : ((cechCoeffMap C u).f (i + 1) (coneGradedTo C u i x).1) 0 =
      castL C G 0 (show (i - ((0 : ℕ) : ℤ)) + 1 = (i + 1) - ((0 : ℕ) : ℤ) by omega)
        (coeffCol C u 0 ((i - ((0 : ℕ) : ℤ)) + 1)
          (coneColFirst (C := C) (u := u) (x 0))) := by
    rw [show ((cechCoeffMap C u).f (i + 1) (coneGradedTo C u i x).1) 0 =
        coeffCol C u 0 ((i + 1) - ((0 : ℕ) : ℤ)) (((coneGradedTo C u i x).1) 0) from rfl]
    rw [coneGradedTo_fst]
    rw [map_smul]
    rw [pow_zero, one_smul]
    rw [coeffCol_castL C u 0
      (show (i - ((0 : ℕ) : ℤ)) + 1 = (i + 1) - ((0 : ℕ) : ℤ) by omega)]
  have h2 : (cechD C G i (coneGradedTo C u i x).2) 0 =
      castL C G 0 (show (i - ((0 : ℕ) : ℤ)) + 1 = (i + 1) - ((0 : ℕ) : ℤ) by omega)
        (dcol C G 0 (i - ((0 : ℕ) : ℤ)) ((i - ((0 : ℕ) : ℤ)) + 1)
          (coneColSecond (C := C) (u := u) (x 0))) := by
    rw [cechD_zero', coneGradedTo_snd]
    rw [← castL_dcol C G 0
      (show (i - ((0 : ℕ) : ℤ)) + 1 = (i + 1) - ((0 : ℕ) : ℤ) by omega)]
  have hR : coneColSecond (C := C) (u := u) ((cechD C (kCone u) i x) 0) =
      castL C G 0 (show (i - ((0 : ℕ) : ℤ)) + 1 = (i + 1) - ((0 : ℕ) : ℤ) by omega)
        (coeffCol C u 0 ((i - ((0 : ℕ) : ℤ)) + 1)
            (coneColFirst (C := C) (u := u) (x 0)) +
          dcol C G 0 (i - ((0 : ℕ) : ℤ)) ((i - ((0 : ℕ) : ℤ)) + 1)
            (coneColSecond (C := C) (u := u) (x 0))) := by
    rw [cechD_zero']
    rw [dcol_kCone_second' C u 0 (i - ((0 : ℕ) : ℤ)) (i + 1 - ((0 : ℕ) : ℤ)) (by omega) (x 0)]
    rfl
  rw [Pi.add_apply, h1]
  have e0 : (i - ((0 : ℕ) : ℤ)) + 1 = (i + 1) - ((0 : ℕ) : ℤ) := by omega
  have hR2 : coneColSecond (C := C) (u := u) ((cechD C (kCone u) i x) 0) =
      (castL C G 0 e0 (coeffCol C u 0 ((i - ((0 : ℕ) : ℤ)) + 1)
        (coneColFirst (C := C) (u := u) (x 0)))) +
      (castL C G 0 e0 (dcol C G 0 (i - ((0 : ℕ) : ℤ)) ((i - ((0 : ℕ) : ℤ)) + 1)
        (coneColSecond (C := C) (u := u) (x 0)))) := by
    rw [hR, map_add]
  have step : (castL C G 0 e0 (coeffCol C u 0 ((i - ((0 : ℕ) : ℤ)) + 1)
        (coneColFirst (C := C) (u := u) (x 0)))) +
        ((cechD C G i) ((coneGradedTo C u i x).2) 0) =
      (castL C G 0 e0 (coeffCol C u 0 ((i - ((0 : ℕ) : ℤ)) + 1)
        (coneColFirst (C := C) (u := u) (x 0)))) +
      (castL C G 0 e0 (dcol C G 0 (i - ((0 : ℕ) : ℤ)) ((i - ((0 : ℕ) : ℤ)) + 1)
        (coneColSecond (C := C) (u := u) (x 0)))) :=
    congrArg (fun z => (castL C G 0 e0 (coeffCol C u 0 ((i - ((0 : ℕ) : ℤ)) + 1)
        (coneColFirst (C := C) (u := u) (x 0)))) + z) h2
  exact step.trans hR2.symm


variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {n : ℕ} {F G : KComplex R X} (C : CompactCover X n) (u : KArrow F G)

theorem second_succ (i : ℤ) (x : CechGraded C (kCone u) i) (p : ℕ) :
    ((cechCoeffMap C u).f (i + 1) (coneGradedTo C u i x).1 +
        (compactTotal C G).d i (i + 1) (coneGradedTo C u i x).2) (p + 1) =
      coneColSecond (C := C) (u := u) ((cechD C (kCone u) i x) (p + 1)) := by
  simp only [cechTotal_d, ModuleCat.hom_ofHom]
  rw [Pi.add_apply]
  have ea : (i - ((p + 1 : ℕ) : ℤ)) + 1 = (i + 1) - ((p + 1 : ℕ) : ℤ) := by omega
  have eG : i - (p : ℤ) = (i + 1) - ((p + 1 : ℕ) : ℤ) := by omega
  -- first summand
  have h1 : ((cechCoeffMap C u).f (i + 1) (coneGradedTo C u i x).1) (p + 1) =
      ((-1 : R) ^ (p + 1)) • castL C G (p + 1) ea
        (coeffCol C u (p + 1) ((i - ((p + 1 : ℕ) : ℤ)) + 1)
          (coneColFirst (C := C) (u := u) (x (p + 1)))) := by
    rw [show ((cechCoeffMap C u).f (i + 1) (coneGradedTo C u i x).1) (p + 1) =
        coeffCol C u (p + 1) ((i + 1) - ((p + 1 : ℕ) : ℤ))
          (((coneGradedTo C u i x).1) (p + 1)) from rfl]
    rw [coneGradedTo_fst]
    rw [map_smul]
    rw [coeffCol_castL C u (p + 1) ea]
  -- second summand
  have h2 : (cechD C G i (coneGradedTo C u i x).2) (p + 1) =
      castL C G (p + 1) eG (cechHorizontal C G p (i - (p : ℤ)) (coneColSecond (x p))) +
      ((-1 : R) ^ (p + 1)) • dcol C G (p + 1) (i - ((p + 1 : ℕ) : ℤ))
        ((i + 1) - ((p + 1 : ℕ) : ℤ)) (coneColSecond (x (p + 1))) := by
    rw [cechD_succ' C G i (coneGradedTo C u i x).2 p]
    simp only [coneGradedTo_snd]
  -- right hand side
  have hR : coneColSecond (C := C) (u := u) ((cechD C (kCone u) i x) (p + 1)) =
      castL C G (p + 1) eG (cechHorizontal C G p (i - (p : ℤ)) (coneColSecond (x p))) +
      ((-1 : R) ^ (p + 1)) • castL C G (p + 1) ea
        (coeffCol C u (p + 1) ((i - ((p + 1 : ℕ) : ℤ)) + 1)
            (coneColFirst (C := C) (u := u) (x (p + 1))) +
          dcol C G (p + 1) (i - ((p + 1 : ℕ) : ℤ)) ((i - ((p + 1 : ℕ) : ℤ)) + 1)
            (coneColSecond (C := C) (u := u) (x (p + 1)))) := by
    rw [cechD_succ' C (kCone u) i x p]
    rw [coneColSecond_add, coneColSecond_smul]
    congr 1
    · rw [coneColSecond_castL C u (p + 1) (show i - (p : ℤ) = (i + 1) - ((p + 1 : ℕ) : ℤ) by omega)]
      rw [cechHorizontal_kCone]
      rfl
    · rw [dcol_kCone_second' C u (p + 1) (i - ((p + 1 : ℕ) : ℤ))
        ((i + 1) - ((p + 1 : ℕ) : ℤ)) (by omega) (x (p + 1))]
      rfl
  have hA : (cechD C G i (coneGradedTo C u i x).2) (p + 1) =
      (castL C G (p + 1) eG (cechHorizontal C G p (i - (p : ℤ)) (coneColSecond (x p)))) +
      ((-1 : R) ^ (p + 1)) • dcol C G (p + 1) (i - ((p + 1 : ℕ) : ℤ))
        ((i + 1) - ((p + 1 : ℕ) : ℤ)) (coneColSecond (x (p + 1))) := h2
  have hV : dcol C G (p + 1) (i - ((p + 1 : ℕ) : ℤ)) ((i + 1) - ((p + 1 : ℕ) : ℤ))
        (coneColSecond (x (p + 1))) =
      castL C G (p + 1) ea
        (dcol C G (p + 1) (i - ((p + 1 : ℕ) : ℤ)) ((i - ((p + 1 : ℕ) : ℤ)) + 1)
          (coneColSecond (x (p + 1)))) := by
    rw [castL_dcol C G (p + 1) ea]
  have hR2 : coneColSecond (C := C) (u := u) ((cechD C (kCone u) i x) (p + 1)) =
      (castL C G (p + 1) eG (cechHorizontal C G p (i - (p : ℤ)) (coneColSecond (x p)))) +
        (((-1 : R) ^ (p + 1)) • castL C G (p + 1) ea
          (coeffCol C u (p + 1) ((i - ((p + 1 : ℕ) : ℤ)) + 1)
            (coneColFirst (C := C) (u := u) (x (p + 1)))) +
        ((-1 : R) ^ (p + 1)) • castL C G (p + 1) ea
          (dcol C G (p + 1) (i - ((p + 1 : ℕ) : ℤ)) ((i - ((p + 1 : ℕ) : ℤ)) + 1)
            (coneColSecond (C := C) (u := u) (x (p + 1))))) := by
    rw [hR, map_add, smul_add]
  have step1 :
      (((-1 : R) ^ (p + 1)) • castL C G (p + 1) ea
          (coeffCol C u (p + 1) ((i - ((p + 1 : ℕ) : ℤ)) + 1)
            (coneColFirst (C := C) (u := u) (x (p + 1))))) +
        ((cechD C G i) ((coneGradedTo C u i x).2) (p + 1)) =
      (((-1 : R) ^ (p + 1)) • castL C G (p + 1) ea
          (coeffCol C u (p + 1) ((i - ((p + 1 : ℕ) : ℤ)) + 1)
            (coneColFirst (C := C) (u := u) (x (p + 1))))) +
        ((castL C G (p + 1) eG (cechHorizontal C G p (i - (p : ℤ)) (coneColSecond (x p)))) +
          ((-1 : R) ^ (p + 1)) • dcol C G (p + 1) (i - ((p + 1 : ℕ) : ℤ))
            ((i + 1) - ((p + 1 : ℕ) : ℤ)) (coneColSecond (x (p + 1)))) :=
    congrArg (fun z => (((-1 : R) ^ (p + 1)) • castL C G (p + 1) ea
          (coeffCol C u (p + 1) ((i - ((p + 1 : ℕ) : ℤ)) + 1)
            (coneColFirst (C := C) (u := u) (x (p + 1))))) + z) h2
  have step2 :
      (((-1 : R) ^ (p + 1)) • castL C G (p + 1) ea
          (coeffCol C u (p + 1) ((i - ((p + 1 : ℕ) : ℤ)) + 1)
            (coneColFirst (C := C) (u := u) (x (p + 1))))) +
        ((castL C G (p + 1) eG (cechHorizontal C G p (i - (p : ℤ)) (coneColSecond (x p)))) +
          ((-1 : R) ^ (p + 1)) • dcol C G (p + 1) (i - ((p + 1 : ℕ) : ℤ))
            ((i + 1) - ((p + 1 : ℕ) : ℤ)) (coneColSecond (x (p + 1)))) =
      (castL C G (p + 1) eG (cechHorizontal C G p (i - (p : ℤ)) (coneColSecond (x p)))) +
        (((-1 : R) ^ (p + 1)) • castL C G (p + 1) ea
          (coeffCol C u (p + 1) ((i - ((p + 1 : ℕ) : ℤ)) + 1)
            (coneColFirst (C := C) (u := u) (x (p + 1)))) +
        ((-1 : R) ^ (p + 1)) • castL C G (p + 1) ea
          (dcol C G (p + 1) (i - ((p + 1 : ℕ) : ℤ)) ((i - ((p + 1 : ℕ) : ℤ)) + 1)
            (coneColSecond (C := C) (u := u) (x (p + 1))))) := by
    rw [hV]
    abel
  rw [h1]
  exact step1.trans (step2.trans hR2.symm)

def shiftGradedTo (C : CompactCover X n) (F : KComplex R X) (q : ℤ) :
    CechGraded C (objectwiseShift F 1) q →ₗ[R] CechGraded C F (q + 1) where
  toFun x := fun p S => ((-1 : R) ^ p) •
    ((castL C F p (show (q - (p : ℤ)) + 1 = (q + 1) - (p : ℤ) by omega)) (x p) S)
  map_add' x y := by
    funext p S
    change ((-1 : R) ^ p) •
        ((castL C F p (show (q - (p : ℤ)) + 1 = (q + 1) - (p : ℤ) by omega))
          (x p + y p) S) =
      ((-1 : R) ^ p) •
          ((castL C F p (show (q - (p : ℤ)) + 1 = (q + 1) - (p : ℤ) by omega)) (x p) S) +
        ((-1 : R) ^ p) •
          ((castL C F p (show (q - (p : ℤ)) + 1 = (q + 1) - (p : ℤ) by omega)) (y p) S)
    rw [map_add]
    simp only [Pi.add_apply, smul_add]
  map_smul' c x := by
    funext p S
    change ((-1 : R) ^ p) •
        ((castL C F p (show (q - (p : ℤ)) + 1 = (q + 1) - (p : ℤ) by omega))
          (c • x p) S) =
      c • (((-1 : R) ^ p) •
        ((castL C F p (show (q - (p : ℤ)) + 1 = (q + 1) - (p : ℤ) by omega)) (x p) S))
    rw [map_smul]
    simp only [Pi.smul_apply, smul_smul, smul_smul, mul_comm]

def shiftGradedFrom (C : CompactCover X n) (F : KComplex R X) (q : ℤ) :
    CechGraded C F (q + 1) →ₗ[R] CechGraded C (objectwiseShift F 1) q where
  toFun y := fun p S => ((-1 : R) ^ p) •
    ((castL C F p (show (q + 1) - (p : ℤ) = (q - (p : ℤ)) + 1 by omega)) (y p) S)
  map_add' y z := by
    funext p S
    change ((-1 : R) ^ p) •
        ((castL C F p (show (q + 1) - (p : ℤ) = (q - (p : ℤ)) + 1 by omega))
          (y p + z p) S) =
      ((-1 : R) ^ p) •
          ((castL C F p (show (q + 1) - (p : ℤ) = (q - (p : ℤ)) + 1 by omega)) (y p) S) +
        ((-1 : R) ^ p) •
          ((castL C F p (show (q + 1) - (p : ℤ) = (q - (p : ℤ)) + 1 by omega)) (z p) S)
    rw [map_add]
    simp only [Pi.add_apply, smul_add]
  map_smul' c y := by
    funext p S
    change ((-1 : R) ^ p) •
        ((castL C F p (show (q + 1) - (p : ℤ) = (q - (p : ℤ)) + 1 by omega))
          (c • y p) S) =
      c • (((-1 : R) ^ p) •
        ((castL C F p (show (q + 1) - (p : ℤ) = (q - (p : ℤ)) + 1 by omega)) (y p) S))
    rw [map_smul]
    simp only [Pi.smul_apply, smul_smul, smul_smul, mul_comm]

theorem shiftGraded_left_inv (C : CompactCover X n) (F : KComplex R X) (q : ℤ)
    (x : CechGraded C (objectwiseShift F 1) q) :
    shiftGradedFrom C F q (shiftGradedTo C F q x) = x := by
  funext p S
  have e1 : (q - (p : ℤ)) + 1 = (q + 1) - (p : ℤ) := by omega
  have e2 : (q + 1) - (p : ℤ) = (q - (p : ℤ)) + 1 := by omega
  change ((-1 : R) ^ p) • ((castL C F p e2
      (((-1 : R) ^ p) • ((castL C F p e1) (x p)))) S) =
    x p S
  have hm : (castL C F p e2) (((-1 : R) ^ p) • (castL C F p e1 (x p))) =
      ((-1 : R) ^ p) • ((castL C F p e2) (castL C F p e1 (x p))) :=
    map_smul (castL C F p e2) ((-1 : R) ^ p) (castL C F p e1 (x p))
  rw [hm]
  have hp : (((-1 : R) ^ p) • ((castL C F p e2) (castL C F p e1 (x p)))) S =
      ((-1 : R) ^ p) • (((castL C F p e2) (castL C F p e1 (x p))) S) :=
    Pi.smul_apply ((-1 : R) ^ p) _ S
  rw [hp, smul_smul, neg_one_pow_mul_self, one_smul, castL_castL, castL_self]

theorem shiftGraded_right_inv (C : CompactCover X n) (F : KComplex R X) (q : ℤ)
    (y : CechGraded C F (q + 1)) :
    shiftGradedTo C F q (shiftGradedFrom C F q y) = y := by
  funext p S
  have e1 : (q + 1) - (p : ℤ) = (q - (p : ℤ)) + 1 := by omega
  have e2 : (q - (p : ℤ)) + 1 = (q + 1) - (p : ℤ) := by omega
  change ((-1 : R) ^ p) • ((castL C F p e2
      (((-1 : R) ^ p) • ((castL C F p e1) (y p)))) S) =
    y p S
  have hm : (castL C F p e2) (((-1 : R) ^ p) • (castL C F p e1 (y p))) =
      ((-1 : R) ^ p) • ((castL C F p e2) (castL C F p e1 (y p))) :=
    map_smul (castL C F p e2) ((-1 : R) ^ p) (castL C F p e1 (y p))
  rw [hm]
  have hp : (((-1 : R) ^ p) • ((castL C F p e2) (castL C F p e1 (y p)))) S =
      ((-1 : R) ^ p) • (((castL C F p e2) (castL C F p e1 (y p))) S) :=
    Pi.smul_apply ((-1 : R) ^ p) _ S
  rw [hp, smul_smul, neg_one_pow_mul_self, one_smul, castL_castL, castL_self]

def shiftGradedEquiv (C : CompactCover X n) (F : KComplex R X) (q : ℤ) :
    CechGraded C (objectwiseShift F 1) q ≃ₗ[R] CechGraded C F (q + 1) :=
  LinearEquiv.ofLinear (shiftGradedTo C F q) (shiftGradedFrom C F q)
    (LinearMap.ext fun y => shiftGraded_right_inv C F q y)
    (LinearMap.ext fun x => shiftGraded_left_inv C F q x)


theorem shiftHorizontal (C : CompactCover X n) (F : KComplex R X) (p : ℕ) (i : ℤ)
    (x : CechColumn C (objectwiseShift F 1) p i) :
    cechHorizontal C (objectwiseShift F 1) p i x =
      cechHorizontal C F p (i + 1) x := by
  funext T
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1

theorem dcol_shift (C : CompactCover X n) (F : KComplex R X) (p : ℕ) (i : ℤ)
    (x : CechColumn C (objectwiseShift F 1) p i) :
    dcol C (objectwiseShift F 1) p i (i + 1) x =
      - dcol C F p (i + 1) (i + 1 + 1) x := by
  funext S
  exact shiftComplex_d_one_apply (F.obj (C.overlap S.val)) i (x S)

theorem castL_shift (C : CompactCover X n) (F : KComplex R X) (p : ℕ) {i j : ℤ} (e : i = j)
    (x : CechColumn C (objectwiseShift F 1) p i) :
    castL C (objectwiseShift F 1) p e x =
      castL C F p (show i + 1 = j + 1 by omega) x := by
  subst e
  rw [castL_self, castL_self]

theorem dcol_shift_any (C : CompactCover X n) (F : KComplex R X) (p : ℕ) (i j : ℤ)
    (hj : j = i + 1) (x : CechColumn C (objectwiseShift F 1) p i) :
    dcol C (objectwiseShift F 1) p i j x = - dcol C F p (i + 1) (j + 1) x := by
  subst hj
  exact dcol_shift C F p i x

theorem shift_comm_zero (C : CompactCover X n) (F : KComplex R X) (i : ℤ)
    (x : CechGraded C (objectwiseShift F 1) i) :
    (- (cechD C F (i + 1) (shiftGradedTo C F i x))) 0 =
      shiftGradedTo C F (i + 1) (cechD C (objectwiseShift F 1) i x) 0 := by
  funext S
  have hy : (shiftGradedTo C F i x) 0 = castL C F 0
      (show (i - (0 : ℕ)) + 1 = (i + 1) - (0 : ℕ) by omega) (x 0) := by
    funext T
    show (-1 : R) ^ 0 • (castL C F 0 _ (x 0) T) = _
    simp
  have hL1 : (- (cechD C F (i + 1) (shiftGradedTo C F i x))) 0 S =
      - (dcol C F 0 ((i + 1) - ((0 : ℕ) : ℤ)) ((i + 1 + 1) - ((0 : ℕ) : ℤ))
          ((shiftGradedTo C F i x) 0)) S := by
    rw [Pi.neg_apply, cechD_zero']
    rw [Pi.neg_apply]
  have hL2 : - (dcol C F 0 ((i + 1) - ((0 : ℕ) : ℤ)) ((i + 1 + 1) - ((0 : ℕ) : ℤ))
          ((shiftGradedTo C F i x) 0)) S =
      - (dcol C F 0 ((i - ((0 : ℕ) : ℤ)) + 1) ((i + 1 + 1) - ((0 : ℕ) : ℤ))
          (x 0)) S := by
    rw [hy]
    rw [dcol_castL C F 0 (show (i - ((0 : ℕ) : ℤ)) + 1 = (i + 1) - ((0 : ℕ) : ℤ) by omega)]
  have hR : shiftGradedTo C F (i + 1) (cechD C (objectwiseShift F 1) i x) 0 S =
      - (dcol C F 0 ((i - ((0 : ℕ) : ℤ)) + 1) ((i + 1 + 1) - ((0 : ℕ) : ℤ))
          (x 0)) S := by
    have h0 : shiftGradedTo C F (i + 1) (cechD C (objectwiseShift F 1) i x) 0 =
        castL C F 0 (show ((i + 1) - ((0 : ℕ) : ℤ)) + 1 = ((i + 1 + 1) - ((0 : ℕ) : ℤ)) by omega)
          ((cechD C (objectwiseShift F 1) i x) 0) := by
      funext T
      show (-1 : R) ^ 0 • (castL C F 0 _ ((cechD C (objectwiseShift F 1) i x) 0) T) = _
      simp
    rw [h0]
    rw [cechD_zero' C (objectwiseShift F 1) i x]
    rw [dcol_shift_any C F 0 (i - ((0 : ℕ) : ℤ)) (i + 1 - ((0 : ℕ) : ℤ)) (by omega) (x 0)]
    rw [map_neg, castL_dcol]
    rw [Pi.neg_apply]
  rw [hL1, hL2, hR]


theorem shift_comm_succ (C : CompactCover X n) (F : KComplex R X) (i : ℤ)
    (x : CechGraded C (objectwiseShift F 1) i) (p : ℕ)
    (S : { S : Finset (Fin n) // S.card = p + 1 + 1 }) :
    (- (cechD C F (i + 1) (shiftGradedTo C F i x))) (p + 1) S =
      shiftGradedTo C F (i + 1) (cechD C (objectwiseShift F 1) i x) (p + 1) S := by
  have hL1 : (- (cechD C F (i + 1) (shiftGradedTo C F i x))) (p + 1) S =
      - (cechD C F (i + 1) (shiftGradedTo C F i x) (p + 1) S) := by
    rw [Pi.neg_apply, Pi.neg_apply]
  have hL2 : - (cechD C F (i + 1) (shiftGradedTo C F i x) (p + 1) S) =
      - ((castL C F (p + 1)
            (show i + 1 - (p : ℤ) = i + 1 + 1 - ((p + 1 : ℕ) : ℤ) by omega)
            (cechHorizontal C F p (i + 1 - (p : ℤ))
              ((shiftGradedTo C F i x) p)) +
          ((-1 : R) ^ (p + 1)) • dcol C F (p + 1) (i + 1 - ((p + 1 : ℕ) : ℤ))
            (i + 1 + 1 - ((p + 1 : ℕ) : ℤ))
            ((shiftGradedTo C F i x) (p + 1))) S) := by
    rw [cechD_succ' C F (i + 1) (shiftGradedTo C F i x) p]
  have hH : cechHorizontal C F p (i + 1 - (p : ℤ)) ((shiftGradedTo C F i x) p) =
      ((-1 : R) ^ p) • castL C F (p + 1)
        (show (i - (p : ℤ)) + 1 = i + 1 - (p : ℤ) by omega)
        (cechHorizontal C F p ((i - (p : ℤ)) + 1) (x p)) := by
    rw [show (shiftGradedTo C F i x) p =
        ((-1 : R) ^ p) • castL C F p (show (i - (p : ℤ)) + 1 = i + 1 - (p : ℤ) by omega)
          (x p) from by
      funext T
      show (-1 : R) ^ p • (castL C F p _ (x p) T) = _
      rfl]
    rw [map_smul]
    rw [horiz_castL C F p (show (i - (p : ℤ)) + 1 = i + 1 - (p : ℤ) by omega)]
  have hV : dcol C F (p + 1) (i + 1 - ((p + 1 : ℕ) : ℤ))
        (i + 1 + 1 - ((p + 1 : ℕ) : ℤ)) ((shiftGradedTo C F i x) (p + 1)) =
      ((-1 : R) ^ (p + 1)) • dcol C F (p + 1) ((i - ((p + 1 : ℕ) : ℤ)) + 1)
        (i + 1 + 1 - ((p + 1 : ℕ) : ℤ)) (x (p + 1)) := by
    rw [show (shiftGradedTo C F i x) (p + 1) =
        ((-1 : R) ^ (p + 1)) • castL C F (p + 1)
          (show (i - ((p + 1 : ℕ) : ℤ)) + 1 = i + 1 - ((p + 1 : ℕ) : ℤ) by omega)
          (x (p + 1)) from by
      funext T
      show (-1 : R) ^ (p + 1) • (castL C F (p + 1) _ (x (p + 1)) T) = _
      rfl]
    rw [map_smul]
    rw [dcol_castL C F (p + 1)
      (show (i - ((p + 1 : ℕ) : ℤ)) + 1 = i + 1 - ((p + 1 : ℕ) : ℤ) by omega)]
  have hR1 : shiftGradedTo C F (i + 1) (cechD C (objectwiseShift F 1) i x) (p + 1) S =
      ((-1 : R) ^ (p + 1)) • ((castL C F (p + 1)
        (show ((i + 1) - ((p + 1 : ℕ) : ℤ)) + 1 =
          ((i + 1 + 1) - ((p + 1 : ℕ) : ℤ)) by omega))
        ((cechD C (objectwiseShift F 1) i x) (p + 1))) S := by
    have h0 : shiftGradedTo C F (i + 1) (cechD C (objectwiseShift F 1) i x) (p + 1) =
        ((-1 : R) ^ (p + 1)) • castL C F (p + 1)
          (show ((i + 1) - ((p + 1 : ℕ) : ℤ)) + 1 =
            ((i + 1 + 1) - ((p + 1 : ℕ) : ℤ)) by omega)
          ((cechD C (objectwiseShift F 1) i x) (p + 1)) := by
      funext T
      show (-1 : R) ^ (p + 1) • (castL C F (p + 1) _ ((cechD C (objectwiseShift F 1) i x) (p + 1)) T) = _
      rfl
    rw [h0]
    rw [Pi.smul_apply]
  have hy : (cechD C (objectwiseShift F 1) i x) (p + 1) =
      castL C F (p + 1)
        (show (i - (p : ℤ)) + 1 = ((i + 1) - ((p + 1 : ℕ) : ℤ)) + 1 by omega)
        (cechHorizontal C F p ((i - (p : ℤ)) + 1) (x p)) +
      ((-1 : R) ^ (p + 1)) • (- dcol C F (p + 1) ((i - ((p + 1 : ℕ) : ℤ)) + 1)
        (((i + 1) - ((p + 1 : ℕ) : ℤ)) + 1) (x (p + 1))) := by
    rw [cechD_succ' C (objectwiseShift F 1) i x p]
    rw [shiftHorizontal]
    rw [castL_shift C F (p + 1) (show i - (p : ℤ) = (i + 1) - ((p + 1 : ℕ) : ℤ) by omega)]
    rw [dcol_shift_any C F (p + 1) (i - ((p + 1 : ℕ) : ℤ))
      ((i + 1) - ((p + 1 : ℕ) : ℤ)) (by omega) (x (p + 1))]
  rw [hL1, hL2, hH, hV, hR1, hy]
  simp only [map_add, map_smul, map_neg, castL_castL, castL_self, smul_smul,
    neg_one_pow_mul_self, one_smul, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, neg_add,
    castL_dcol, neg_neg_one_pow]
  rw [show (-1 : R) ^ (p + 1) = -((-1 : R) ^ p) from (neg_neg_one_pow p).symm]
  simp only [smul_add, smul_smul, smul_neg, neg_smul, neg_one_pow_mul_self, one_smul,
    neg_add, neg_neg]
  rw [show -((-1 : R) ^ p) * (-1 : R) ^ p = -1 from by
    rw [neg_mul, neg_one_pow_mul_self]]
  simp only [neg_one_smul]


/-! ## The chain isomorphism `compactTotal C (kCone u) ≅ cone (cechCoeffMap C u)` -/

theorem coneTotalTo_comm (C : CompactCover X n) (u : KArrow F G) (i : ℤ)
    (x : CechGraded C (kCone u) i) :
    coneD (cechCoeffMap C u) i (coneGradedTo C u i x) =
      coneGradedTo C u (i + 1) (cechD C (kCone u) i x) := by
  apply Prod.ext
  · funext p
    cases p with
    | zero => funext S; exact first_zero C u i x S
    | succ p => funext S; exact first_succ C u i x p S
  · funext p
    have hcd : (coneD (cechCoeffMap C u) i (coneGradedTo C u i x)).2 =
        ((cechCoeffMap C u).f (i + 1) (coneGradedTo C u i x).1 +
          (compactTotal C G).d i (i + 1) (coneGradedTo C u i x).2) := by
      rw [show coneGradedTo C u i x =
        ((coneGradedTo C u i x).1, (coneGradedTo C u i x).2) from rfl, coneD_apply]
    change (coneD (cechCoeffMap C u) i (coneGradedTo C u i x)).2 p =
      ((coneGradedTo C u (i + 1)) (cechD C (kCone u) i x)).2 p
    rw [hcd, coneGradedTo_snd]
    cases p with
    | zero => funext S; exact congrFun (second_zero C u i x) S
    | succ p => funext S; exact congrFun (second_succ C u i x p) S

def coneTotalTo (C : CompactCover X n) (u : KArrow F G) :
    compactTotal C (kCone u) ⟶ cone (cechCoeffMap C u) :=
  HomologicalComplex.Hom.mk
    (fun q => ModuleCat.ofHom (coneGradedTo C u q :
      CechGraded C (kCone u) q →ₗ[R] (CechGraded C F (q + 1) × CechGraded C G q)))
    (by
      intro i j hij
      rw [ComplexShape.up_Rel] at hij
      subst hij
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      simp only [cone_d, cechTotal_d, ModuleCat.comp_apply, ModuleCat.hom_ofHom]
      exact coneTotalTo_comm C u i x)

theorem coneTotalFrom_comm (C : CompactCover X n) (u : KArrow F G) (i : ℤ)
    (x : (cone (cechCoeffMap C u)).X i) :
    cechD C (kCone u) i (coneGradedFrom C u i x) =
      coneGradedFrom C u (i + 1) (coneD (cechCoeffMap C u) i x) := by
  have h := coneTotalTo_comm C u i (coneGradedFrom C u i x)
  have hL : coneGradedTo C u i (coneGradedFrom C u i x) = x := coneGraded_right_inv C u i x
  rw [hL] at h
  have h2 := congrArg (coneGradedFrom C u (i + 1)) h
  rw [coneGraded_left_inv] at h2
  exact h2.symm

def coneTotalFrom (C : CompactCover X n) (u : KArrow F G) :
    cone (cechCoeffMap C u) ⟶ compactTotal C (kCone u) :=
  HomologicalComplex.Hom.mk
    (fun q => ModuleCat.ofHom ((coneGradedEquiv C u q).symm :
      (CechGraded C F (q + 1) × CechGraded C G q) →ₗ[R] CechGraded C (kCone u) q))
    (by
      intro i j hij
      rw [ComplexShape.up_Rel] at hij
      subst hij
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      simp only [cone_d, cechTotal_d, ModuleCat.comp_apply, ModuleCat.hom_ofHom]
      change cechD C (kCone u) i (coneGradedFrom C u i x) =
        coneGradedFrom C u (i + 1) (coneD (cechCoeffMap C u) i x)
      exact coneTotalFrom_comm C u i x)

def coneTotalIso (C : CompactCover X n) (u : KArrow F G) :
    compactTotal C (kCone u) ≅ cone (cechCoeffMap C u) where
  hom := coneTotalTo C u
  inv := coneTotalFrom C u
  hom_inv_id := by
    apply HomologicalComplex.hom_ext
    intro q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply, ModuleCat.hom_ofHom,
      HomologicalComplex.id_f, ModuleCat.hom_id]
    change (coneGradedFrom C u q) (coneGradedTo C u q x) = x
    exact coneGraded_left_inv C u q x
  inv_hom_id := by
    apply HomologicalComplex.hom_ext
    intro q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply, ModuleCat.hom_ofHom,
      HomologicalComplex.id_f, ModuleCat.hom_id]
    change (coneGradedTo C u q) (coneGradedFrom C u q x) = x
    exact coneGraded_right_inv C u q x

/-! ## The shift chain isomorphism -/

theorem shiftTotalTo_comm (C : CompactCover X n) (F : KComplex R X) (i : ℤ)
    (x : CechGraded C (objectwiseShift F 1) i) :
    (shiftComplex (compactTotal C F) 1).d i (i + 1) (shiftGradedTo C F i x) =
      shiftGradedTo C F (i + 1) (cechD C (objectwiseShift F 1) i x) := by
  have hL : (shiftComplex (compactTotal C F) 1).d i (i + 1)
        (shiftGradedTo C F i x) =
      - cechD C F (i + 1) (shiftGradedTo C F i x) := by
    rw [shiftComplex_d]
    show scalarHom (shiftSign R 1) ((compactTotal C F).X (i + 1 + 1))
        ((compactTotal C F).d (i + 1) (i + 1 + 1) (shiftGradedTo C F i x)) = _
    rw [shiftSign_one, scalarHom_apply]
    simp only [cechTotal_d, ModuleCat.hom_ofHom]
    rw [neg_one_smul]
    rfl
  rw [hL]
  funext p
  cases p with
  | zero => exact shift_comm_zero C F i x
  | succ p => funext S; exact shift_comm_succ C F i x p S

def shiftTotalTo (C : CompactCover X n) (F : KComplex R X) :
    compactTotal C (objectwiseShift F 1) ⟶ shiftComplex (compactTotal C F) 1 :=
  HomologicalComplex.Hom.mk
    (fun q => ModuleCat.ofHom (shiftGradedTo C F q :
      CechGraded C (objectwiseShift F 1) q →ₗ[R] CechGraded C F (q + 1)))
    (by
      intro i j hij
      rw [ComplexShape.up_Rel] at hij
      subst hij
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply, ModuleCat.hom_ofHom,
        cechTotal_d]
      exact shiftTotalTo_comm C F i x)

theorem shiftTotalFrom_comm (C : CompactCover X n) (F : KComplex R X) (i : ℤ)
    (x : (shiftComplex (compactTotal C F) 1).X i) :
    cechD C (objectwiseShift F 1) i (shiftGradedFrom C F i x) =
      shiftGradedFrom C F (i + 1)
        ((shiftComplex (compactTotal C F) 1).d i (i + 1) x) := by
  have h := shiftTotalTo_comm C F i (shiftGradedFrom C F i x)
  have hL : shiftGradedTo C F i (shiftGradedFrom C F i x) = x :=
    shiftGraded_right_inv C F i x
  rw [hL] at h
  have h2 := congrArg (shiftGradedFrom C F (i + 1)) h
  rw [shiftGraded_left_inv] at h2
  exact h2.symm

def shiftTotalFrom (C : CompactCover X n) (F : KComplex R X) :
    shiftComplex (compactTotal C F) 1 ⟶ compactTotal C (objectwiseShift F 1) :=
  HomologicalComplex.Hom.mk
    (fun q => ModuleCat.ofHom ((shiftGradedEquiv C F q).symm :
      CechGraded C F (q + 1) →ₗ[R] CechGraded C (objectwiseShift F 1) q))
    (by
      intro i j hij
      rw [ComplexShape.up_Rel] at hij
      subst hij
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply, ModuleCat.hom_ofHom,
        cechTotal_d]
      exact shiftTotalFrom_comm C F i x)

def shiftTotalIso (C : CompactCover X n) (F : KComplex R X) :
    compactTotal C (objectwiseShift F 1) ≅ shiftComplex (compactTotal C F) 1 where
  hom := shiftTotalTo C F
  inv := shiftTotalFrom C F
  hom_inv_id := by
    apply HomologicalComplex.hom_ext
    intro q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply, ModuleCat.hom_ofHom,
      HomologicalComplex.id_f, ModuleCat.hom_id]
    change (shiftGradedFrom C F q) (shiftGradedTo C F q x) = x
    exact shiftGraded_left_inv C F q x
  inv_hom_id := by
    apply HomologicalComplex.hom_ext
    intro q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply, ModuleCat.hom_ofHom,
      HomologicalComplex.id_f, ModuleCat.hom_id]
    change (shiftGradedTo C F q) (shiftGradedFrom C F q x) = x
    exact shiftGraded_right_inv C F q x

end ImplicitAtlas.Full.HA.CompactCech.NormConeSeq
end
