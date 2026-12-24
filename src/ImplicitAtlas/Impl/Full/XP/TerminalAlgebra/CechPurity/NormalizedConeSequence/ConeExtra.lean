import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedConeSequence.ConeTotalIso
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SignsAndCones.Proof
open CategoryTheory ImplicitAtlas ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.CompactCech
open scoped Classical
noncomputable section
namespace ImplicitAtlas.Full.HA.CompactCech.NormConeSeq
variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {n : ℕ} {F G : KComplex R X} {u : KArrow F G}

/-- A local copy of the face sign `(-1)^{# {b ∈ T | b < a}}`. -/
def faceSign' (R : Type) [CommRing R] {n : ℕ} (T : Finset (Fin n)) (a : Fin n) : R :=
  (-1 : R) ^ (T.filter (fun b => b < a)).card

/-- Restriction of a cone-valued section is componentwise. -/
theorem compactFaceRes_kCone_apply (C : CompactCover X n) (u : KArrow F G)
    (S T : Finset (Fin n)) (h : S ⊆ T) (i : ℤ)
    (a : (F.obj (C.overlap S)).X (i + 1)) (b : (G.obj (C.overlap S)).X i) :
    (compactFaceRes C (kCone u) S T h).f i (a, b) =
      ((compactFaceRes C F S T h).f (i + 1) a, (compactFaceRes C G S T h).f i b) := rfl

/-- First component of restriction of a cone-valued section. -/
theorem compactFaceRes_kCone_fst (C : CompactCover X n) (u : KArrow F G)
    (S T : Finset (Fin n)) (h : S ⊆ T) (i : ℤ)
    (z : (cone (u.app (C.overlap S))).X i) :
    ((compactFaceRes C (kCone u) S T h).f i z).1 =
      (compactFaceRes C F S T h).f (i + 1) z.1 := by
  obtain ⟨a, b⟩ := z
  rfl

/-- Second component of restriction of a cone-valued section. -/
theorem compactFaceRes_kCone_snd (C : CompactCover X n) (u : KArrow F G)
    (S T : Finset (Fin n)) (h : S ⊆ T) (i : ℤ)
    (z : (cone (u.app (C.overlap S))).X i) :
    ((compactFaceRes C (kCone u) S T h).f i z).2 =
      (compactFaceRes C G S T h).f i z.2 := by
  obtain ⟨a, b⟩ := z
  rfl

/-- The Čech horizontal differential of a cone-valued column is componentwise. -/
theorem cechHorizontal_kCone (C : CompactCover X n) (u : KArrow F G) (p : ℕ) (i : ℤ)
    (x : CechColumn C (kCone u) p i) :
    cechHorizontal C (kCone u) p i x =
      fun T => (cechHorizontal C F p (i + 1) (coneColFirst (C := C) (u := u) x) T,
        cechHorizontal C G p i (coneColSecond (C := C) (u := u) x) T) := by
  funext T
  apply Prod.ext
  · change (∑ a : ↥T.val, faceSign' R T.val a.val •
      (ConcreteCategory.hom ((compactFaceRes C (kCone u) (T.val.erase a.val) T.val _).f i))
        (x ⟨T.val.erase a.val, _⟩)).1 = _
    rw [Prod.fst_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Prod.smul_fst, compactFaceRes_kCone_fst]
    rfl
  · change (∑ a : ↥T.val, faceSign' R T.val a.val •
      (ConcreteCategory.hom ((compactFaceRes C (kCone u) (T.val.erase a.val) T.val _).f i))
        (x ⟨T.val.erase a.val, _⟩)).2 = _
    rw [Prod.snd_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Prod.smul_snd, compactFaceRes_kCone_snd]
    rfl

/-- First component of the internal differential of a cone column. -/
theorem dcol_kCone_first (C : CompactCover X n) (u : KArrow F G)
    (p : ℕ) (i : ℤ) (x : CechColumn C (kCone u) p i) :
    coneColFirst (C := C) (u := u) (dcol C (kCone u) p i (i + 1) x) =
      - dcol C F p (i + 1) (i + 1 + 1) (coneColFirst (C := C) (u := u) x) := by
  funext S
  have h := cone_d_pair (u.app (C.overlap S.val)) i (x S).1 (x S).2
  exact congrArg Prod.fst h

/-- Second component of the internal differential of a cone column. -/
theorem dcol_kCone_second (C : CompactCover X n) (u : KArrow F G)
    (p : ℕ) (i : ℤ) (x : CechColumn C (kCone u) p i) :
    coneColSecond (C := C) (u := u) (dcol C (kCone u) p i (i + 1) x) =
      (fun S => (u.app (C.overlap S.val)).f (i + 1)
          (coneColFirst (C := C) (u := u) x S)) +
        dcol C G p i (i + 1) (coneColSecond (C := C) (u := u) x) := by
  funext S
  have h := cone_d_pair (u.app (C.overlap S.val)) i (x S).1 (x S).2
  exact congrArg Prod.snd h

theorem neg_neg_one_pow (p : ℕ) : -((-1 : R) ^ p) = (-1 : R) ^ (p + 1) := by
  rw [pow_succ]
  ring

theorem coneColSecond_add (C : CompactCover X n) (u : KArrow F G) (p : ℕ) (i : ℤ)
    (a b : CechColumn C (kCone u) p i) :
    coneColSecond (C := C) (u := u) (a + b) =
      coneColSecond (C := C) (u := u) a + coneColSecond (C := C) (u := u) b :=
  map_add (coneColSecondLM C u p i) a b

theorem coneColSecond_smul (C : CompactCover X n) (u : KArrow F G) (p : ℕ) (i : ℤ)
    (c : R) (a : CechColumn C (kCone u) p i) :
    coneColSecond (C := C) (u := u) (c • a) =
      c • coneColSecond (C := C) (u := u) a :=
  map_smul (coneColSecondLM C u p i) c a

theorem coneColFirst_add (C : CompactCover X n) (u : KArrow F G) (p : ℕ) (i : ℤ)
    (a b : CechColumn C (kCone u) p i) :
    coneColFirst (C := C) (u := u) (a + b) =
      coneColFirst (C := C) (u := u) a + coneColFirst (C := C) (u := u) b :=
  map_add (coneColFirstLM C u p i) a b

theorem coneColFirst_smul (C : CompactCover X n) (u : KArrow F G) (p : ℕ) (i : ℤ)
    (c : R) (a : CechColumn C (kCone u) p i) :
    coneColFirst (C := C) (u := u) (c • a) =
      c • coneColFirst (C := C) (u := u) a :=
  map_smul (coneColFirstLM C u p i) c a

theorem coneColFirst_castL (C : CompactCover X n) (u : KArrow F G) (p : ℕ) {i j : ℤ}
    (e : i = j) (x : CechColumn C (kCone u) p i) :
    coneColFirst (castL C (kCone u) p e x) =
      castL C F p (show i + 1 = j + 1 by omega) (coneColFirst (C := C) (u := u) x) := by
  subst e
  rw [castL_self, castL_self]

theorem coneColSecond_castL (C : CompactCover X n) (u : KArrow F G) (p : ℕ) {i j : ℤ}
    (e : i = j) (x : CechColumn C (kCone u) p i) :
    coneColSecond (castL C (kCone u) p e x) =
      castL C G p e (coneColSecond (C := C) (u := u) x) := by
  subst e
  rw [castL_self, castL_self]

theorem dcol_kCone_first' (C : CompactCover X n) (u : KArrow F G)
    (p : ℕ) (i j : ℤ) (h : j = i + 1) (x : CechColumn C (kCone u) p i) :
    coneColFirst (dcol C (kCone u) p i j x) =
      castL C F p (show i + 1 + 1 = j + 1 by omega)
        (- dcol C F p (i + 1) (i + 1 + 1) (coneColFirst (C := C) (u := u) x)) := by
  subst h
  rw [castL_self]
  exact dcol_kCone_first C u p i x

theorem dcol_kCone_second' (C : CompactCover X n) (u : KArrow F G)
    (p : ℕ) (i j : ℤ) (h : j = i + 1) (x : CechColumn C (kCone u) p i) :
    coneColSecond (dcol C (kCone u) p i j x) =
      castL C G p (show i + 1 = j by omega) ((fun S => (u.app (C.overlap S.val)).f (i + 1)
          (coneColFirst (C := C) (u := u) x S)) +
        dcol C G p i (i + 1) (coneColSecond (C := C) (u := u) x)) := by
  subst h
  rw [castL_self]
  exact dcol_kCone_second C u p i x

/-- First component of `cechD` of a cone-valued total column at column `0`. -/
theorem cechD_kCone_first_zero (C : CompactCover X n) (u : KArrow F G)
    (i : ℤ) (x : CechGraded C (kCone u) i) :
    coneColFirst (C := C) (u := u) (cechD C (kCone u) i x 0) =
      castL C F 0 (show ((i - ((0 : ℕ) : ℤ)) + 1) + 1 =
          ((i + 1) - ((0 : ℕ) : ℤ)) + 1 by omega)
        (- dcol C F 0 ((i - ((0 : ℕ) : ℤ)) + 1) (((i - ((0 : ℕ) : ℤ)) + 1) + 1)
          (coneColFirst (C := C) (u := u) (x 0))) := by
  rw [cechD_zero']
  exact dcol_kCone_first' C u 0 (i - ((0 : ℕ) : ℤ)) (i + 1 - ((0 : ℕ) : ℤ)) (by omega) (x 0)

/-- Second component of `cechD` of a cone-valued total column at column `0`. -/
theorem cechD_kCone_second_zero (C : CompactCover X n) (u : KArrow F G)
    (i : ℤ) (x : CechGraded C (kCone u) i) :
    coneColSecond (C := C) (u := u) (cechD C (kCone u) i x 0) =
      castL C G 0 (show i - ((0 : ℕ) : ℤ) + 1 = i + 1 - ((0 : ℕ) : ℤ) by omega)
        ((fun S => (u.app (C.overlap S.val)).f ((i - ((0 : ℕ) : ℤ)) + 1)
            (coneColFirst (C := C) (u := u) (x 0) S)) +
          dcol C G 0 (i - ((0 : ℕ) : ℤ)) ((i - ((0 : ℕ) : ℤ)) + 1)
            (coneColSecond (C := C) (u := u) (x 0))) := by
  rw [cechD_zero']
  exact dcol_kCone_second' C u 0 (i - ((0 : ℕ) : ℤ)) (i + 1 - ((0 : ℕ) : ℤ)) (by omega) (x 0)

end ImplicitAtlas.Full.HA.CompactCech.NormConeSeq
