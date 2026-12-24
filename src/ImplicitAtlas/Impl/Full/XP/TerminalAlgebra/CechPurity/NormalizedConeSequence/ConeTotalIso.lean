import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedConeSequence.RefineHomotopy

/-!
# The Čech total complex of an objectwise mapping cone

For a morphism `u : F ⟶ G` of complexes of K-presheaves and a finite compact cover `C`,
the total complex `compactTotal C (kCone u)` is canonically isomorphic to the mapping cone of
`cechCoeffMap C u : compactTotal C F ⟶ compactTotal C G`.
-/

open CategoryTheory ImplicitAtlas ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.CompactCech
open scoped Classical

noncomputable section
namespace ImplicitAtlas.Full.HA.CompactCech.NormConeSeq

variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {n : ℕ} {F G : KComplex R X}

/-! ## The graded module identification -/

/-- First component of a cone-valued Čech column. -/
def coneColFirst {u : KArrow F G} {p : ℕ} {i : ℤ}
    (x : CechColumn C (kCone u) p i) : CechColumn C F p (i + 1) :=
  fun S => (x S).1

/-- Second component of a cone-valued Čech column. -/
def coneColSecond {u : KArrow F G} {p : ℕ} {i : ℤ}
    (x : CechColumn C (kCone u) p i) : CechColumn C G p i :=
  fun S => (x S).2

theorem coneCol_ext {u : KArrow F G} {p : ℕ} {i : ℤ}
    {x y : CechColumn C (kCone u) p i}
    (h1 : coneColFirst x = coneColFirst y) (h2 : coneColSecond x = coneColSecond y) :
    x = y := by
  funext S
  have h1' := congrFun h1 S
  have h2' := congrFun h2 S
  exact Prod.ext h1' h2'

/-- linear extraction of the first component of a cone column -/
def coneColFirstLM (C : CompactCover X n) (u : KArrow F G) (p : ℕ) (i : ℤ) :
    CechColumn C (kCone u) p i →ₗ[R] CechColumn C F p (i + 1) where
  toFun := coneColFirst
  map_add' x y := by funext S; exact Prod.fst_add (x S) (y S)
  map_smul' c x := by funext S; exact Prod.smul_fst c (x S)

/-- linear extraction of the second component of a cone column -/
def coneColSecondLM (C : CompactCover X n) (u : KArrow F G) (p : ℕ) (i : ℤ) :
    CechColumn C (kCone u) p i →ₗ[R] CechColumn C G p i where
  toFun := coneColSecond
  map_add' x y := by funext S; exact Prod.snd_add (x S) (y S)
  map_smul' c x := by funext S; exact Prod.smul_snd c (x S)

theorem neg_one_pow_mul_self (p : ℕ) : ((-1 : R) ^ p) * ((-1 : R) ^ p) = 1 := by
  rw [← pow_add]
  have h : p + p = 2 * p := by omega
  rw [h, pow_mul]
  norm_num

/-- The linear identification of the graded terms of the cone total complex with a product. -/
def coneGradedTo (C : CompactCover X n) (u : KArrow F G) (q : ℤ) :
    CechGraded C (kCone u) q →ₗ[R] (CechGraded C F (q + 1) × CechGraded C G q) where
  toFun x :=
    (fun p => ((-1 : R) ^ p) • castL C F p (show (q - (p : ℤ)) + 1 = (q + 1) - (p : ℤ) by omega)
        (coneColFirstLM C u p (q - (p : ℤ)) (x p)),
     fun p => coneColSecondLM C u p (q - (p : ℤ)) (x p))
  map_add' x y := by
    apply Prod.ext <;> funext p
    · show ((-1 : R) ^ p) • castL C F p _ (coneColFirstLM C u p (q - (p : ℤ)) (x p + y p)) =
        ((-1 : R) ^ p) • castL C F p _ (coneColFirstLM C u p (q - (p : ℤ)) (x p)) +
          ((-1 : R) ^ p) • castL C F p _ (coneColFirstLM C u p (q - (p : ℤ)) (y p))
      simp only [map_add, smul_add]
    · exact map_add (coneColSecondLM C u p (q - (p : ℤ))) (x p) (y p)
  map_smul' c x := by
    apply Prod.ext <;> funext p
    · show ((-1 : R) ^ p) • castL C F p _ (coneColFirstLM C u p (q - (p : ℤ)) (c • x p)) =
        c • ((-1 : R) ^ p) • castL C F p _ (coneColFirstLM C u p (q - (p : ℤ)) (x p))
      simp only [map_smul, smul_smul, mul_comm]
    · exact map_smul (coneColSecondLM C u p (q - (p : ℤ))) c (x p)

theorem coneGradedTo_fst (C : CompactCover X n) (u : KArrow F G) (q : ℤ)
    (x : CechGraded C (kCone u) q) (p : ℕ) :
    (coneGradedTo C u q x).1 p =
      ((-1 : R) ^ p) • castL C F p (show (q - (p : ℤ)) + 1 = (q + 1) - (p : ℤ) by omega)
        (coneColFirst (C := C) (u := u) (x p)) := rfl

theorem coneGradedTo_snd (C : CompactCover X n) (u : KArrow F G) (q : ℤ)
    (x : CechGraded C (kCone u) q) (p : ℕ) :
    (coneGradedTo C u q x).2 p = coneColSecond (C := C) (u := u) (x p) := rfl

/-- Inverse of `coneGradedTo`. -/
def coneGradedFrom (C : CompactCover X n) (u : KArrow F G) (q : ℤ) :
    (CechGraded C F (q + 1) × CechGraded C G q) →ₗ[R] CechGraded C (kCone u) q where
  toFun y := fun p S =>
    (((-1 : R) ^ p) •
      ((castL C F p (show (q + 1) - (p : ℤ) = (q - (p : ℤ)) + 1 by omega)) (y.1 p) S),
     y.2 p S)
  map_add' y z := by
    funext p S
    have hyz : (y + z).1 p = y.1 p + z.1 p := by
      rw [Prod.fst_add]; rfl
    have hyz2 : (y + z).2 p = y.2 p + z.2 p := by
      rw [Prod.snd_add]; rfl
    apply Prod.ext
    · show ((-1 : R) ^ p) • (castL C F p (show (q + 1) - (p : ℤ) = (q - (p : ℤ)) + 1 by omega)
          ((y + z).1 p) S) =
        ((-1 : R) ^ p) • (castL C F p (show (q + 1) - (p : ℤ) = (q - (p : ℤ)) + 1 by omega)
          (y.1 p) S) +
          ((-1 : R) ^ p) • (castL C F p (show (q + 1) - (p : ℤ) = (q - (p : ℤ)) + 1 by omega)
            (z.1 p) S)
      rw [hyz]
      have h1 : (castL C F p (show (q + 1) - (p : ℤ) = (q - (p : ℤ)) + 1 by omega)
          (y.1 p + z.1 p)) S =
          (castL C F p (show (q + 1) - (p : ℤ) = (q - (p : ℤ)) + 1 by omega) (y.1 p)) S +
            (castL C F p (show (q + 1) - (p : ℤ) = (q - (p : ℤ)) + 1 by omega) (z.1 p)) S := by
        have hm := map_add (castL C F p
          (show (q + 1) - (p : ℤ) = (q - (p : ℤ)) + 1 by omega)) (y.1 p) (z.1 p)
        exact congrArg (fun f => f S) hm |>.trans (Pi.add_apply _ _ S)
      rw [h1, smul_add]
    · show (y + z).2 p S = y.2 p S + z.2 p S
      rw [hyz2]
      rfl
  map_smul' c y := by
    funext p S
    have hyc : (c • y).1 p = c • (y.1 p) := by
      rw [Prod.smul_fst]; rfl
    have hyc2 : (c • y).2 p = c • (y.2 p) := by
      rw [Prod.smul_snd]; rfl
    apply Prod.ext
    · show ((-1 : R) ^ p) • (castL C F p (show (q + 1) - (p : ℤ) = (q - (p : ℤ)) + 1 by omega)
          ((c • y).1 p) S) =
        c • (((-1 : R) ^ p) • (castL C F p (show (q + 1) - (p : ℤ) = (q - (p : ℤ)) + 1 by omega)
          (y.1 p) S))
      rw [hyc]
      have h1 : (castL C F p (show (q + 1) - (p : ℤ) = (q - (p : ℤ)) + 1 by omega)
          (c • (y.1 p))) S =
          c • ((castL C F p (show (q + 1) - (p : ℤ) = (q - (p : ℤ)) + 1 by omega)
            (y.1 p)) S) := by
        have hm := map_smul (castL C F p
          (show (q + 1) - (p : ℤ) = (q - (p : ℤ)) + 1 by omega)) c (y.1 p)
        exact congrArg (fun f => f S) hm |>.trans (Pi.smul_apply c _ S)
      rw [h1, smul_smul, smul_smul]
      rw [mul_comm]
    · show (c • y).2 p S = c • (y.2 p S)
      rw [hyc2]
      rfl

theorem coneGraded_left_inv (C : CompactCover X n) (u : KArrow F G) (q : ℤ)
    (x : CechGraded C (kCone u) q) :
    coneGradedFrom C u q (coneGradedTo C u q x) = x := by
  funext p S
  have e1 : (q - (p : ℤ)) + 1 = (q + 1) - (p : ℤ) := by omega
  have e2 : (q + 1) - (p : ℤ) = (q - (p : ℤ)) + 1 := by omega
  change (((-1 : R) ^ p) • (((castL C F p e2) (((-1 : R) ^ p) •
      (castL C F p e1 (coneColFirst (x p))))) S), coneColSecond (x p) S) = x p S
  have h1 : (castL C F p e2) (((-1 : R) ^ p) • (castL C F p e1 (coneColFirst (x p)))) =
      ((-1 : R) ^ p) • ((castL C F p e2) (castL C F p e1 (coneColFirst (x p)))) :=
    map_smul (castL C F p e2) ((-1 : R) ^ p) (castL C F p e1 (coneColFirst (x p)))
  rw [h1]
  have h2 : (((-1 : R) ^ p) •
      ((castL C F p e2) (castL C F p e1 (coneColFirst (x p))))) S =
      ((-1 : R) ^ p) • (((castL C F p e2) (castL C F p e1 (coneColFirst (x p)))) S) :=
    Pi.smul_apply ((-1 : R) ^ p) _ S
  rw [h2, smul_smul, neg_one_pow_mul_self, one_smul, castL_castL, castL_self]
  rfl

theorem coneGraded_right_inv (C : CompactCover X n) (u : KArrow F G) (q : ℤ)
    (y : CechGraded C F (q + 1) × CechGraded C G q) :
    coneGradedTo C u q (coneGradedFrom C u q y) = y := by
  apply Prod.ext
  · funext p S
    have e1 : (q + 1) - (p : ℤ) = (q - (p : ℤ)) + 1 := by omega
    have e2 : (q - (p : ℤ)) + 1 = (q + 1) - (p : ℤ) := by omega
    change (((-1 : R) ^ p) • (((castL C F p e2) (((-1 : R) ^ p) •
      (castL C F p e1) (y.1 p))) S)) = y.1 p S
    have h1 : (castL C F p e2) (((-1 : R) ^ p) • (castL C F p e1 (y.1 p))) =
        ((-1 : R) ^ p) • ((castL C F p e2) (castL C F p e1 (y.1 p))) :=
      map_smul (castL C F p e2) ((-1 : R) ^ p) (castL C F p e1 (y.1 p))
    rw [h1]
    have h2 : (((-1 : R) ^ p) •
        ((castL C F p e2) (castL C F p e1 (y.1 p)))) S =
        ((-1 : R) ^ p) • (((castL C F p e2) (castL C F p e1 (y.1 p))) S) :=
      Pi.smul_apply ((-1 : R) ^ p) _ S
    rw [h2, smul_smul, neg_one_pow_mul_self, one_smul, castL_castL, castL_self]
  · funext p S
    rfl

/-- The graded linear equivalence `compactTotal C (kCone u) ≃ cone (cechCoeffMap C u)`. -/
def coneGradedEquiv (C : CompactCover X n) (u : KArrow F G) (q : ℤ) :
    CechGraded C (kCone u) q ≃ₗ[R] (CechGraded C F (q + 1) × CechGraded C G q) :=
  LinearEquiv.ofLinear (coneGradedTo C u q) (coneGradedFrom C u q)
    (LinearMap.ext fun y => congrArg id (coneGraded_right_inv C u q y))
    (LinearMap.ext fun x => congrArg id (coneGraded_left_inv C u q x))

end ImplicitAtlas.Full.HA.CompactCech.NormConeSeq
end
