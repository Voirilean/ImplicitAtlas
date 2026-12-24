import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedSelfComparison.Exact
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedSelfComparison.Homology

/-!
# The compact Čech total complex and the augmentation

The Čech total complex of the specification is identified with the part of the cube complex of the
cover supported away from the empty simplex.  Exactness of the cube complex then shows that the
augmentation is a quasi-isomorphism for a homotopy K-sheaf, and a direct-limit argument gives the
bijectivity of the canonical map `H^q F(X) → Ȟ^q(X; F)` (Pardon, Proposition A.4.14).
-/

noncomputable section
open CategoryTheory
open scoped Classical DirectSum
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.CompactCech

namespace ImplicitAtlas.Full.HA.CompactCech.SelfProof

variable {R X : Type} [CommRing R] [TopologicalSpace X] (F : KComplex R X)

theorem tr_rr (K L : KSet X) (h : L.1 ⊆ K.1) {i j : ℤ} (e : i = j) (z : (F.obj K).X i) :
    tr (F.obj L) e (rr F K L h i z) = rr F K L h j (tr (F.obj K) e z) := by
  subst e
  rfl

theorem tr_d {C : ComplexOf R} {i j : ℤ} (e : i = j) (k : ℤ) (z : C.X i) :
    C.d j k (tr C e z) = C.d i k z := by
  subst e
  rfl

variable [CompactSpace X] [T2Space X] {n : ℕ} (C : CompactCover X n)

theorem overlap_anti (S T : Finset (Fin n)) (h : S ⊆ T) : (C.overlap T).1 ⊆ (C.overlap S).1 :=
  C.overlap_antitone h

/-- The cube differential of a cover. -/
abbrev Dc : E F C.overlap →ₗ[R] E F C.overlap := D F C.overlap (overlap_anti C)

theorem cover_exact (hE : emptyDescent F) (hM : mvDescent F) :
    Exact F C.overlap (overlap_anti C) := by
  refine cube_exact F hE hM n C.piece ⟨Set.univ, isCompact_univ⟩ C.overlap (overlap_anti C)
    (fun T x => ?_) (fun x _ => C.cover x)
  exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩

theorem d_congr (T : Finset (Fin n)) (x : E F C.overlap) {i i' : ℤ} (e : i = i') (j : ℤ) :
    dF F (C.overlap T) i j (x T i) = dF F (C.overlap T) i' j (x T i') := by
  subst e
  rfl

theorem tr_val (T : Finset (Fin n)) (x : E F C.overlap) {i j : ℤ} (e : i = j) :
    tr (F.obj (C.overlap T)) e (x T i) = x T j := by
  subst e
  rfl

theorem cast_col {p : ℕ} {i j : ℤ} (e : i = j) (f : CechColumn C F p i)
    (T : {T : Finset (Fin n) // T.card = p + 1}) :
    (cast (congrArg (CechColumn C F p) e) f) T = tr (F.obj (C.overlap T.val)) e (f T) := by
  subst e
  rfl

/-! ## The two maps between the total complex and the cube complex -/

/-- A total cochain as a cube cochain; its total degree goes up by one. -/
def toE (q : ℤ) (z : CechGraded C F q) : E F C.overlap := fun S i =>
  if h : S.card ≠ 0 ∧ q + 1 = i + (S.card : ℤ) then
    (-1 : R) ^ S.card • tr (F.obj (C.overlap S))
      (show q - ((S.card - 1 : ℕ) : ℤ) = i by omega)
      (z (S.card - 1) ⟨S, by omega⟩)
  else 0

theorem toE_apply (q : ℤ) (z : CechGraded C F q) (p : ℕ)
    (S : {S : Finset (Fin n) // S.card = p + 1}) (i : ℤ) (hi : q - (p : ℤ) = i) :
    toE F C q z S.val i = (-1 : R) ^ (p+1) • tr (F.obj (C.overlap S.val)) hi (z p S) := by
  obtain ⟨S, hS⟩ := S
  have hS' : S.card = p + 1 := hS
  have h1 : S.card ≠ 0 := by omega
  obtain rfl : p = S.card - 1 := by omega
  unfold toE
  dsimp only
  rw [dif_pos ⟨h1, by omega⟩]
  congr 2

theorem toE_zero (q : ℤ) (z : CechGraded C F q) (S : Finset (Fin n)) (i : ℤ)
    (h : ¬ (S.card ≠ 0 ∧ q + 1 = i + (S.card : ℤ))) : toE F C q z S i = 0 := dif_neg h

/-- A cube cochain as a total cochain. -/
def fromE (r : ℤ) (x : E F C.overlap) : CechGraded C F r :=
  fun p S => (-1 : R) ^ (p+1) • x S.val (r - (p : ℤ))

theorem fromE_toE (q : ℤ) (z : CechGraded C F q) : fromE F C q (toE F C q z) = z := by
  funext p S
  unfold fromE
  rw [toE_apply F C q z p S _ rfl, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  rfl

/-- The cube differential of a total cochain is its total differential, up to sign. -/
theorem D_toE (q : ℤ) (z : CechGraded C F q) (p : ℕ)
    (T : {T : Finset (Fin n) // T.card = p + 1}) :
    Dc F C (toE F C q z) T.val (q + 1 - (p : ℤ)) = (-1 : R) ^ p • cechD C F q z p T := by
  have hT := T.property
  have h2 : toE F C q z T.val (q + 1 - (p : ℤ) - 1) =
      (-1 : R) ^ (p+1) • tr (F.obj (C.overlap T.val)) (by omega) (z p T) :=
    toE_apply F C q z p T _ (by omega)
  change Dval F C.overlap (overlap_anti C) (toE F C q z) T.val (q + 1 - (p : ℤ)) = _
  unfold Dval
  rw [h2, map_smul, smul_smul, hT, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  have h3 : dF F (C.overlap T.val) (q + 1 - (p : ℤ) - 1) (q + 1 - (p : ℤ))
      (tr (F.obj (C.overlap T.val)) (show q - (p : ℤ) = q + 1 - (p : ℤ) - 1 by omega) (z p T)) =
      (F.obj (C.overlap T.val)).d (q - (p : ℤ)) (q + 1 - (p : ℤ)) (z p T) :=
    tr_d (C := F.obj (C.overlap T.val)) _ _ _
  rw [h3]
  cases p with
  | zero =>
    rw [pow_zero, one_smul, cechD_zero]
    refine add_left_eq_self.mpr (Finset.sum_eq_zero fun a ha => ?_)
    have h0 : (T.val.erase a).card = 0 := by
      rw [Finset.card_erase_of_mem ha, hT]
    rw [toE_zero F C q z _ _ (fun h => h.1 h0), map_zero, smul_zero]
  | succ k =>
    have ek : q - (k : ℤ) = q + 1 - ((k+1 : ℕ) : ℤ) := by omega
    rw [cechD_succ, Pi.add_apply, cast_col F C ek, cechHorizontal_apply', smul_add, smul_smul,
      ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
    congr 1
    have htr : ∀ {i j : ℤ} (e : i = j)
        (f : ↥T.val → (F.obj (C.overlap T.val)).X i),
        tr (F.obj (C.overlap T.val)) e (∑ a, f a) =
          ∑ a, tr (F.obj (C.overlap T.val)) e (f a) := by
      intro i j e f
      subst e
      rfl
    have htrs : ∀ {i j : ℤ} (e : i = j) (c : R) (y : (F.obj (C.overlap T.val)).X i),
        tr (F.obj (C.overlap T.val)) e (c • y) = c • tr (F.obj (C.overlap T.val)) e y := by
      intro i j e c y
      subst e
      rfl
    rw [← Finset.sum_coe_sort T.val, htr ek, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hc : (T.val.erase a.val).card = k + 1 := by
      rw [Finset.card_erase_of_mem a.property, hT]
      rfl
    rw [toE_apply F C q z k ⟨T.val.erase a.val, hc⟩ (q + 1 - ((k+1 : ℕ) : ℤ)) (by omega), htrs ek,
      map_smul, smul_comm (sgn R T.val a.val)]
    refine congrArg (fun w => (-1 : R) ^ (k+1) • sgn R T.val a.val • w) ?_
    exact (tr_rr F (C.overlap (T.val.erase a.val)) (C.overlap T.val)
      (overlap_anti C _ _ (Finset.erase_subset _ _))
      (show q - (k : ℤ) = q + 1 - ((k+1 : ℕ) : ℤ) by omega)
      (z k ⟨T.val.erase a.val, hc⟩)).symm

theorem D_toE_of_ne (q : ℤ) (z : CechGraded C F q) (p : ℕ)
    (T : {T : Finset (Fin n) // T.card = p + 1}) (i : ℤ) (hi : i ≠ q + 1 - (p : ℤ)) :
    Dc F C (toE F C q z) T.val i = 0 := by
  have hT := T.property
  change Dval F C.overlap (overlap_anti C) (toE F C q z) T.val i = 0
  unfold Dval
  rw [toE_zero F C q z T.val (i-1) (fun h => hi (by omega)), map_zero, smul_zero, add_zero]
  refine Finset.sum_eq_zero fun a ha => ?_
  have h0 : (T.val.erase a).card = p := by
    rw [Finset.card_erase_of_mem ha, hT]
    rfl
  rw [toE_zero F C q z _ _ (fun h => hi (by omega)), map_zero, smul_zero]

theorem D_toE_empty (q : ℤ) (z : CechGraded C F q) (i : ℤ) : Dc F C (toE F C q z) ∅ i = 0 := by
  rw [D_empty, toE_zero F C q z ∅ _ (fun h => h.1 Finset.card_empty), map_zero]

/-- A total cocycle is a cube cocycle. -/
theorem D_toE_cocycle (q : ℤ) (z : CechGraded C F q) (hz : cechD C F q z = 0) :
    Dc F C (toE F C q z) = 0 := by
  funext T i
  by_cases hT : T.card = 0
  · rw [Finset.card_eq_zero] at hT
    subst hT
    exact D_toE_empty F C q z i
  · obtain ⟨p, hp⟩ : ∃ p, T.card = p + 1 := ⟨T.card - 1, by omega⟩
    by_cases hi : i = q + 1 - (p : ℤ)
    · subst hi
      rw [D_toE F C q z p ⟨T, hp⟩, hz]
      exact smul_zero _
    · exact D_toE_of_ne F C q z p ⟨T, hp⟩ i hi

/-! ## The augmentation -/

/-- A global cochain as a value at the empty simplex. -/
abbrev up0 (q : ℤ) (a : (F.obj ⟨Set.univ, isCompact_univ⟩).X q) : (F.obj (C.overlap ∅)).X q :=
  rr F ⟨Set.univ, isCompact_univ⟩ (C.overlap ∅) (Set.subset_univ _) q a

/-- A value at the empty simplex as a global cochain. -/
abbrev down0 (q : ℤ) (a : (F.obj (C.overlap ∅)).X q) : (F.obj ⟨Set.univ, isCompact_univ⟩).X q :=
  rr F (C.overlap ∅) ⟨Set.univ, isCompact_univ⟩ (fun _ _ i hi => absurd hi (Finset.not_mem_empty i))
    q a

theorem up0_down0 (q : ℤ) (a : (F.obj (C.overlap ∅)).X q) : up0 F C q (down0 F C q a) = a := by
  unfold up0 down0
  rw [rr_rr, rr_self]

theorem down0_up0 (q : ℤ) (a : (F.obj ⟨Set.univ, isCompact_univ⟩).X q) :
    down0 F C q (up0 F C q a) = a := by
  unfold up0 down0
  rw [rr_rr, rr_self]

theorem aug_zero (q : ℤ) (a : (F.obj ⟨Set.univ, isCompact_univ⟩).X q)
    (T : {T : Finset (Fin n) // T.card = 0 + 1}) :
    (cechAugmentation C F).f q a 0 T =
      tr (F.obj (C.overlap T.val)) (show q = q - ((0 : ℕ) : ℤ) by omega)
        (rr F ⟨Set.univ, isCompact_univ⟩ (C.overlap T.val) (Set.subset_univ _) q a) := by
  rw [cechAugmentation_zero, cast_col]
  rfl

theorem aug_succ (q : ℤ) (a : (F.obj ⟨Set.univ, isCompact_univ⟩).X q) (p : ℕ)
    (T : {T : Finset (Fin n) // T.card = (p+1) + 1}) :
    (cechAugmentation C F).f q a (p+1) T = 0 := by
  rw [cechAugmentation_succ]
  rfl

/-- The total differential of a cube cochain, read through `fromE`. -/
theorem fromE_D (r : ℤ) (y : E F C.overlap) :
    fromE F C (r+1) (Dc F C y) = -(cechD C F r (fromE F C r y))
      - (show CechGraded C F (r+1) from
        (cechAugmentation C F).f (r+1) (down0 F C (r+1) (y ∅ (r+1)))) := by
  have key : ∀ (p : ℕ) (T : {T : Finset (Fin n) // T.card = p + 1}),
      fromE F C (r+1) (Dc F C y) p T = -(cechD C F r (fromE F C r y) p T)
        - (cechAugmentation C F).f (r+1) (down0 F C (r+1) (y ∅ (r+1))) p T := by
    intro p T
    have hT := T.property
    change (-1 : R) ^ (p+1) • Dval F C.overlap (overlap_anti C) y T.val (r + 1 - (p : ℤ)) = _
    unfold Dval
    rw [hT]
    cases p with
    | zero =>
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (show T.val.card = 1 from hT)
      have hsum : (∑ a ∈ T.val, sgn R T.val a • rr F (C.overlap (T.val.erase a))
            (C.overlap T.val) (overlap_anti C _ _ (Finset.erase_subset _ _))
            (r + 1 - ((0 : ℕ) : ℤ)) (y (T.val.erase a) (r + 1 - ((0 : ℕ) : ℤ)))) =
          rr F (C.overlap ∅) (C.overlap T.val) (overlap_anti C _ _ (Finset.empty_subset _))
            (r + 1 - ((0 : ℕ) : ℤ)) (y ∅ (r + 1 - ((0 : ℕ) : ℤ))) := by
        have hs : sgn R T.val b = 1 := by
          unfold sgn
          rw [hb, Finset.filter_singleton, if_neg (lt_irrefl b), Finset.card_empty, pow_zero]
        have he : T.val.erase b = ∅ := by
          rw [hb, Finset.erase_singleton]
        have h1 : ∑ a ∈ T.val, sgn R T.val a • rr F (C.overlap (T.val.erase a))
              (C.overlap T.val) (overlap_anti C _ _ (Finset.erase_subset _ _))
              (r + 1 - ((0 : ℕ) : ℤ)) (y (T.val.erase a) (r + 1 - ((0 : ℕ) : ℤ))) =
            sgn R T.val b • rr F (C.overlap (T.val.erase b))
              (C.overlap T.val) (overlap_anti C _ _ (Finset.erase_subset _ _))
              (r + 1 - ((0 : ℕ) : ℤ)) (y (T.val.erase b) (r + 1 - ((0 : ℕ) : ℤ))) := by
          refine Finset.sum_eq_single_of_mem b (by rw [hb]; exact Finset.mem_singleton_self b)
            fun a ha hne => ?_
          rw [hb] at ha
          exact absurd (Finset.mem_singleton.mp ha) hne
        rw [h1, hs, one_smul]
        exact rr_congr F C.overlap y he (C.overlap T.val) _ _ _
      rw [hsum, cechD_zero, aug_zero]
      have h1 : (F.obj (C.overlap T.val)).d (r - ((0 : ℕ) : ℤ)) (r + 1 - ((0 : ℕ) : ℤ))
            (fromE F C r y 0 T) =
          -(dF F (C.overlap T.val) (r + 1 - ((0 : ℕ) : ℤ) - 1) (r + 1 - ((0 : ℕ) : ℤ))
            (y T.val (r + 1 - ((0 : ℕ) : ℤ) - 1))) := by
        have e : ((-1 : R)) ^ (0+1) = -1 := by rw [zero_add, pow_one]
        have hf : fromE F C r y 0 T = -(y T.val (r - ((0 : ℕ) : ℤ))) := by
          unfold fromE
          rw [e, neg_one_smul]
        rw [hf, map_neg,
          d_congr F C T.val y (show r + 1 - ((0 : ℕ) : ℤ) - 1 = r - ((0 : ℕ) : ℤ) by omega)]
        rfl
      have h2 : tr (F.obj (C.overlap T.val)) (show r + 1 = r + 1 - ((0 : ℕ) : ℤ) by omega)
            (rr F ⟨Set.univ, isCompact_univ⟩ (C.overlap T.val) (Set.subset_univ _) (r+1)
              (down0 F C (r+1) (y ∅ (r+1)))) =
          rr F (C.overlap ∅) (C.overlap T.val) (overlap_anti C _ _ (Finset.empty_subset _))
            (r + 1 - ((0 : ℕ) : ℤ)) (y ∅ (r + 1 - ((0 : ℕ) : ℤ))) := by
        unfold down0
        rw [rr_rr, tr_rr, tr_val]
      have e : ((-1 : R)) ^ (0+1) = -1 := by rw [zero_add, pow_one]
      rw [h1, h2, e, neg_neg]
      simp only [neg_one_smul]
      abel
    | succ k =>
      have ek : r - (k : ℤ) = r + 1 - ((k+1 : ℕ) : ℤ) := by omega
      rw [cechD_succ, Pi.add_apply, cast_col F C ek, cechHorizontal_apply', aug_succ, sub_zero]
      have htr : ∀ {i j : ℤ} (e : i = j)
          (f : ↥T.val → (F.obj (C.overlap T.val)).X i),
          tr (F.obj (C.overlap T.val)) e (∑ a, f a) =
            ∑ a, tr (F.obj (C.overlap T.val)) e (f a) := by
        intro i j e f
        subst e
        rfl
      have hh : tr (F.obj (C.overlap T.val))
            (show r - (k : ℤ) = r + 1 - ((k+1 : ℕ) : ℤ) by omega)
            (∑ a : ↥T.val, ((-1 : R) ^ (T.val.filter (fun b => b < a.val)).card) •
              (compactFaceRes C F (T.val.erase a.val) T.val (Finset.erase_subset _ _)).f
                (r - (k : ℤ)) (fromE F C r y k ⟨T.val.erase a.val, by
                  rw [Finset.card_erase_of_mem a.property, hT]; rfl⟩)) =
          (-1 : R) ^ (k+1) • ∑ a ∈ T.val, sgn R T.val a • rr F (C.overlap (T.val.erase a))
            (C.overlap T.val) (overlap_anti C _ _ (Finset.erase_subset _ _))
            (r + 1 - ((k+1 : ℕ) : ℤ)) (y (T.val.erase a) (r + 1 - ((k+1 : ℕ) : ℤ))) := by
        rw [htr, ← Finset.sum_coe_sort T.val, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have h1 : (compactFaceRes C F (T.val.erase a.val) T.val (Finset.erase_subset _ _)).f
              (r - (k : ℤ)) (fromE F C r y k ⟨T.val.erase a.val, by
                rw [Finset.card_erase_of_mem a.property, hT]; rfl⟩) =
            (-1 : R) ^ (k+1) • rr F (C.overlap (T.val.erase a.val)) (C.overlap T.val)
              (overlap_anti C _ _ (Finset.erase_subset _ _)) (r - (k : ℤ))
              (y (T.val.erase a.val) (r - (k : ℤ))) :=
          map_smul (rr F (C.overlap (T.val.erase a.val)) (C.overlap T.val)
            (overlap_anti C _ _ (Finset.erase_subset _ _)) (r - (k : ℤ))) _ _
        have htrs : ∀ {i j : ℤ} (e : i = j) (c c' : R) (w : (F.obj (C.overlap T.val)).X i),
            tr (F.obj (C.overlap T.val)) e (c • c' • w) =
              c • c' • tr (F.obj (C.overlap T.val)) e w := by
          intro i j e c c' w
          subst e
          rfl
        rw [h1, htrs, tr_rr, tr_val, smul_comm]
        rfl
      have h3 : (F.obj (C.overlap T.val)).d (r - ((k+1 : ℕ) : ℤ)) (r + 1 - ((k+1 : ℕ) : ℤ))
            (fromE F C r y (k+1) T) =
          (-1 : R) ^ (k+2) • dF F (C.overlap T.val) (r + 1 - ((k+1 : ℕ) : ℤ) - 1)
            (r + 1 - ((k+1 : ℕ) : ℤ)) (y T.val (r + 1 - ((k+1 : ℕ) : ℤ) - 1)) := by
        unfold fromE
        rw [map_smul, d_congr F C T.val y
          (show r + 1 - ((k+1 : ℕ) : ℤ) - 1 = r - ((k+1 : ℕ) : ℤ) by omega)]
        rfl
      rw [hh, h3, smul_add, smul_smul, neg_add, smul_smul]
      have s1 : ((-1 : R) ^ (k+1+1)) * ((-1 : R) ^ (k+1+1)) = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      have s2 : -((-1 : R) ^ (k+1) * (-1 : R) ^ (k+2)) = 1 := by
        rw [pow_succ (-1 : R) (k+1), ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
          one_mul, neg_neg]
      have s3 : (-1 : R) ^ (k+1+1) = -(-1 : R) ^ (k+1) := by
        rw [pow_succ, mul_neg_one]
      rw [s1, ← neg_smul ((-1 : R) ^ (k+1) * (-1 : R) ^ (k+2)), s2, s3, neg_smul]
  funext p T
  exact key p T

theorem augmentation_bijective (hE : emptyDescent F) (hM : mvDescent F) (q : ℤ) :
    Function.Bijective (HomologicalComplex.homologyMap (cechAugmentation C F) q).hom := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have dt : ∀ s : ℤ, ∀ w : CechGraded C F s,
      (compactTotal C F).d s (s+1) w = cechD C F s w := by
    intro s w
    rw [cechTotal_d]
    rfl
  refine homologyMap_bijective_of_elements _ r (r+1) (r+1+1) rfl rfl ?_ ?_
  · rintro a ha ⟨w0, hw0⟩
    let w : CechGraded C F r := w0
    have hw : cechD C F r w = (cechAugmentation C F).f (r+1) a := (dt r w).symm.trans hw0
    let x : E F C.overlap := conc F C.overlap (fun i =>
        if h : r + 1 = i then tr (F.obj (C.overlap ∅)) h (up0 F C (r+1) a) else 0)
      + toE F C r (-w)
    have hx : Dc F C x = 0 := by
      have hwneg : ∀ (p : ℕ) (T : {T : Finset (Fin n) // T.card = p + 1}),
          cechD C F r (-w) p T = -((cechAugmentation C F).f (r+1) a p T) := by
        intro p T
        rw [map_neg, hw]
        rfl
      funext T i
      show Dc F C x T i = 0
      simp only [x, map_add, Pi.add_apply]
      by_cases hT : T.card = 0
      · rw [Finset.card_eq_zero] at hT
        subst hT
        rw [D_toE_empty, add_zero, D_empty, conc_empty]
        split
        · rename_i h
          have key : ∀ j k (hj : j = i - 1) (e : r + 1 = j) (_ : r + 1 + 1 = k),
              dF F (C.overlap ∅) j k (tr (F.obj (C.overlap ∅)) e (up0 F C (r+1) a)) = 0 := by
            intro j k _ e hk
            subst e hk
            show dF F (C.overlap ∅) (r+1) (r+1+1) (up0 F C (r+1) a) = 0
            rw [up0, dF_rr]
            have : dF F ⟨Set.univ, isCompact_univ⟩ (r+1) (r+1+1) a = 0 := ha
            rw [this, map_zero]
          exact key _ _ rfl h (by omega)
        · rw [map_zero]
      · obtain ⟨p, hp⟩ : ∃ p, T.card = p + 1 := ⟨T.card - 1, by omega⟩
        have hconc : Dc F C (conc F C.overlap (fun i =>
              if h : r + 1 = i then tr (F.obj (C.overlap ∅)) h (up0 F C (r+1) a) else 0)) T i =
            ∑ b ∈ T, sgn R T b • rr F (C.overlap (T.erase b)) (C.overlap T)
              (overlap_anti C _ _ (Finset.erase_subset _ _)) i
              (conc F C.overlap (fun i => if h : r + 1 = i then
                tr (F.obj (C.overlap ∅)) h (up0 F C (r+1) a) else 0) (T.erase b) i) := by
          have hne : T ≠ ∅ := by
            rintro rfl
            exact hT Finset.card_empty
          change Dval F C.overlap (overlap_anti C) _ T i = _
          unfold Dval
          have h0 : conc F C.overlap (fun i => if h : r + 1 = i then
              tr (F.obj (C.overlap ∅)) h (up0 F C (r+1) a) else 0) T (i-1) = 0 := dif_neg hne
          rw [h0, map_zero, smul_zero, add_zero]
        rw [hconc]
        cases p with
        | zero =>
          obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (show T.card = 1 from hp)
          by_cases hi : i = r + 1
          · subst hi
            have hzero : toE F C r (-w) = toE F C r (-w) := rfl
            have h1 := D_toE F C r (-w) 0 ⟨T, hp⟩
            have e1 : r + 1 - ((0 : ℕ) : ℤ) = r + 1 := by omega
            have h2 : Dc F C (toE F C r (-w)) T (r+1) =
                -(rr F ⟨Set.univ, isCompact_univ⟩ (C.overlap T) (Set.subset_univ _) (r+1) a) := by
              have key : ∀ j (e : r + 1 - ((0 : ℕ) : ℤ) = j),
                  Dc F C (toE F C r (-w)) T j = -(tr (F.obj (C.overlap T))
                    (show r + 1 = j by omega)
                    (rr F ⟨Set.univ, isCompact_univ⟩ (C.overlap T) (Set.subset_univ _) (r+1) a)) := by
                intro j e
                subst e
                rw [h1, pow_zero, one_smul, hwneg, aug_zero]
              exact key (r+1) e1
            rw [h2, hb, Finset.sum_singleton]
            have hs : sgn R ({b} : Finset (Fin n)) b = 1 := by
              unfold sgn
              rw [Finset.filter_singleton, if_neg (lt_irrefl b), Finset.card_empty, pow_zero]
            have he : ({b} : Finset (Fin n)).erase b = ∅ := Finset.erase_singleton b
            rw [hs, one_smul, rr_congr F C.overlap _ he (C.overlap {b}) _
              (overlap_anti C _ _ (Finset.empty_subset _)), conc_empty, dif_pos rfl]
            change rr F (C.overlap ∅) (C.overlap {b}) _ (r+1) (up0 F C (r+1) a) + _ = 0
            unfold up0
            rw [rr_rr]
            exact add_neg_cancel _
          · rw [D_toE_of_ne F C r (-w) 0 ⟨T, hp⟩ i (by omega), add_zero]
            refine Finset.sum_eq_zero fun b' hb' => ?_
            have he : T.erase b' = ∅ := by
              rw [hb] at hb' ⊢
              rw [Finset.mem_singleton.mp hb', Finset.erase_singleton]
            rw [rr_congr F C.overlap _ he (C.overlap T) _
              (overlap_anti C _ _ (Finset.empty_subset _)), conc_empty,
              dif_neg (fun h => hi h.symm), map_zero, smul_zero]
        | succ k =>
          have hs : (∑ b ∈ T, sgn R T b • rr F (C.overlap (T.erase b)) (C.overlap T)
              (overlap_anti C _ _ (Finset.erase_subset _ _)) i
              (conc F C.overlap (fun i => if h : r + 1 = i then
                tr (F.obj (C.overlap ∅)) h (up0 F C (r+1) a) else 0) (T.erase b) i)) = 0 := by
            refine Finset.sum_eq_zero fun b hb => ?_
            have hne : T.erase b ≠ ∅ := by
              intro h
              have := Finset.card_erase_of_mem hb
              rw [h, Finset.card_empty, hp] at this
              omega
            have h0 : conc F C.overlap (fun i => if h : r + 1 = i then
                tr (F.obj (C.overlap ∅)) h (up0 F C (r+1) a) else 0) (T.erase b) i = 0 :=
              dif_neg hne
            rw [h0, map_zero, smul_zero]
          rw [hs, zero_add]
          by_cases hi : i = r + 1 - ((k+1 : ℕ) : ℤ)
          · subst hi
            rw [D_toE F C r (-w) (k+1) ⟨T, hp⟩, hwneg, aug_succ, neg_zero, smul_zero]
          · exact D_toE_of_ne F C r (-w) (k+1) ⟨T, hp⟩ i hi
    obtain ⟨y, hy⟩ := cover_exact F C hE hM x hx
    refine ⟨down0 F C r (y ∅ r), ?_⟩
    have h1 := congrFun (congrFun hy ∅) (r+1)
    change Dc F C y ∅ (r+1) = x ∅ (r+1) at h1
    have h2 : x ∅ (r+1) = up0 F C (r+1) a := by
      simp only [x, Pi.add_apply, conc_empty, dif_pos]
      rw [toE_zero F C r (-w) ∅ _ (fun h => h.1 Finset.card_empty), add_zero]
      rfl
    rw [D_empty, h2] at h1
    have h3 : dF F (C.overlap ∅) r (r+1) (y ∅ r) = up0 F C (r+1) a := by
      rw [d_congr F C ∅ y (show r + 1 - 1 = r by omega)] at h1
      exact h1
    change dF F ⟨Set.univ, isCompact_univ⟩ r (r+1) (down0 F C r (y ∅ r)) = a
    unfold down0
    rw [dF_rr, h3]
    exact down0_up0 F C (r+1) a
  · intro z hz
    rw [dt] at hz
    obtain ⟨y, hy⟩ := cover_exact F C hE hM _ (D_toE_cocycle F C (r+1) z hz)
    have h1 := fromE_D F C r y
    rw [show Dc F C y = toE F C (r+1) z from hy, fromE_toE] at h1
    refine ⟨-(down0 F C (r+1) (y ∅ (r+1))), -(fromE F C r y), ?_, ?_⟩
    · have h2 := congrFun (congrFun hy ∅) (r+1+1)
      change Dc F C y ∅ (r+1+1) = toE F C (r+1) z ∅ (r+1+1) at h2
      rw [D_empty, toE_zero F C (r+1) z ∅ _ (fun h => h.1 Finset.card_empty),
        d_congr F C ∅ y (show r + 1 + 1 - 1 = r + 1 by omega)] at h2
      change dF F ⟨Set.univ, isCompact_univ⟩ (r+1) (r+1+1) (-(down0 F C (r+1) (y ∅ (r+1)))) = 0
      unfold down0
      rw [map_neg, dF_rr, h2, map_zero, neg_zero]
    · rw [dt, map_neg, map_neg]
      exact (sub_eq_add_neg _ _).symm.trans h1.symm

/-! ## The direct limit -/

theorem augment_bijective (q : ℤ)
    (h : ∀ (m : ℕ) (C : CompactCover X m),
      Function.Bijective (HomologicalComplex.homologyMap (cechAugmentation C F) q).hom) :
    Function.Bijective (augment F q) := by
  let e : (U : CoverIndex X) → (F.obj ⟨Set.univ, isCompact_univ⟩).homology q ≃ₗ[R]
      (compactTotal U.2 F).homology q := fun U =>
    LinearEquiv.ofBijective _ (h U.1 U.2)
  let σ : sumCovers F q →ₗ[R] (F.obj ⟨Set.univ, isCompact_univ⟩).homology q :=
    DirectSum.toModule R (CoverIndex X) _ fun U => (e U).symm.toLinearMap
  have hσ : ∀ (m : ℕ) (C : CompactCover X m) (x : (compactTotal C F).homology q),
      σ (coverIn F q C x) = (e ⟨m, C⟩).symm x := by
    intro m C x
    exact DirectSum.toModule_lof R (ι := CoverIndex X)
      (M := fun U => ↥((compactTotal U.2 F).homology q)) ⟨m, C⟩ x
  have hker : refinementRelations F q ≤ LinearMap.ker σ := by
    refine Submodule.span_le.mpr ?_
    rintro v ⟨m, k, C, D', f, hf, x, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hσ, hσ, sub_eq_zero]
    obtain ⟨a, rfl⟩ := (e ⟨m, C⟩).surjective x
    rw [LinearEquiv.symm_apply_apply, eq_comm, LinearEquiv.symm_apply_eq]
    change HomologicalComplex.homologyMap (cechRefine C D' f hf F) q
      (HomologicalComplex.homologyMap (cechAugmentation C F) q a) =
      HomologicalComplex.homologyMap (cechAugmentation D' F) q a
    rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp, cechAugmentation_refine]
  have left : ∀ a, (refinementRelations F q).liftQ σ hker (augment F q a) = a := by
    intro a
    rw [cechAugmentH_cover F (trivialCover X)]
    change σ (coverIn F q (trivialCover X) _) = a
    rw [hσ]
    exact (e ⟨1, trivialCover X⟩).symm_apply_apply a
  refine ⟨Function.LeftInverse.injective left, fun t => ?_⟩
  obtain ⟨s, rfl⟩ := Submodule.mkQ_surjective _ t
  induction s using DirectSum.induction_on with
  | H_zero => exact ⟨0, by rw [map_zero, map_zero]⟩
  | H_basic U x =>
    obtain ⟨a, ha⟩ := (e U).surjective x
    refine ⟨a, ?_⟩
    rw [cechAugmentH_cover F U.2]
    exact congrArg (fun y => (refinementRelations F q).mkQ (coverIn F q U.2 y)) ha
  | H_plus x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩

theorem homotopySheafSelf : HomotopySheafSelfStatement R X := by
  intro F hE hM q
  exact augment_bijective F q fun m C => augmentation_bijective F C hE hM q

end ImplicitAtlas.Full.HA.CompactCech.SelfProof
