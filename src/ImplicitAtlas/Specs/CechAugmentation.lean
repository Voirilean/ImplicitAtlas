import ImplicitAtlas.Specs.CechTotal

/-!
# Augmentation of the Čech total complex

Pardon, Proposition A.4.14 (first part of the proof) and (A.4.6).  For a finite compact cover `C`
of the compact space `X` and a K-presheaf `F`, the restriction maps `F(X) → F(C_i)` assemble to a
cochain map
`cechAugmentation C F : F(X) ⟶ cechTotal C F`
whose degree-`q` component sends `x` to the sequence of columns
`(p ↦ column p)` with column `0` the family of restrictions to the single pieces
(`T = {i}` ↦ `res (F X) (F C_i) x`) and all columns `p ≥ 1` zero.
Only the existence of the augmentation is constructed here; that it is a quasi-isomorphism needs
the hypotheses (hShK1), (hShK2) and is not asserted.
-/

open CategoryTheory
noncomputable section
namespace ImplicitAtlas

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {n : ℕ} (C : CompactCover X n) (F : KPresheaf X)

/-- Restriction of a global degree-`i` element to the pieces `C_j` (the column `p = 0`). -/
private def augRes (i : ℤ) : (F.obj ⟨Set.univ, isCompact_univ⟩).X i →ₗ[ℚ] CechColumn C F 0 i where
  toFun x T := (F.res ⟨Set.univ, isCompact_univ⟩ (C.overlap T.val) (Set.subset_univ _)).f i x
  map_add' x y := by
    funext T
    simp only [Pi.add_apply, map_add]
  map_smul' c x := by
    funext T
    simp only [RingHom.id_apply, Pi.smul_apply, map_smul]

/-- `augRes` with an explicit identification of the internal degrees. -/
private def augStep (q i : ℤ) (e : q = i) :
    (F.obj ⟨Set.univ, isCompact_univ⟩).X q →ₗ[ℚ] CechColumn C F 0 i := by
  subst i
  exact augRes C F q

private theorem augStep_apply (q i : ℤ) (e : q = i) (x : (F.obj ⟨Set.univ, isCompact_univ⟩).X q) :
    augStep C F q i e x = cast (congrArg (CechColumn C F 0) e) (augRes C F q x) := by
  subst i
  rfl

/-- Degree-`q` component of the augmentation on the graded pieces. -/
private def augGraded (q : ℤ) :
    (F.obj ⟨Set.univ, isCompact_univ⟩).X q →ₗ[ℚ] CechGraded C F q :=
  LinearMap.pi fun p => match p with
    | 0 => augStep C F q (q - ((0 : ℕ) : ℤ)) (by omega)
    | p+1 => 0

private theorem augGraded_zero (q : ℤ) (x : (F.obj ⟨Set.univ, isCompact_univ⟩).X q) :
    augGraded C F q x 0 = augStep C F q (q - ((0 : ℕ) : ℤ)) (by omega) x := rfl

private theorem augGraded_succ (q : ℤ) (x : (F.obj ⟨Set.univ, isCompact_univ⟩).X q) (p : ℕ) :
    augGraded C F q x (p+1) = 0 := rfl


private theorem res_comm (K L : KSet X) (h : L.1 ⊆ K.1) (i j : ℤ) (z : (F.obj K).X i) :
    (F.obj L).d i j ((F.res K L h).f i z) = (F.res K L h).f j ((F.obj K).d i j z) := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.Hom.comm, ModuleCat.comp_apply]

private theorem cast_zero_col (p : ℕ) {a b : ℤ} (h : a = b) :
    cast (congrArg (CechColumn C F p) h) (0 : CechColumn C F p a) = 0 := by
  subst h
  rfl

/-- The alternating signs of a two-element face cancel. -/
private theorem sign_sum_lt (x y : Fin n) (h : x < y) :
    ∑ a ∈ ({x, y} : Finset (Fin n)),
      (-1 : ℚ) ^ (({x, y} : Finset (Fin n)).filter (fun b => b < a)).card = 0 := by
  have hxy : x ≠ y := h.ne
  have h1 : ({x, y} : Finset (Fin n)).filter (fun b => b < x) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact lt_irrefl _
    · rw [Finset.mem_singleton.mp hb']
      exact not_lt_of_gt h
  have h2 : ({x, y} : Finset (Fin n)).filter (fun b => b < y) = {x} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hb⟩
      · rfl
      · exact absurd hb (lt_irrefl _)
    · rintro rfl
      exact ⟨Or.inl rfl, h⟩
  rw [Finset.sum_pair hxy, h1, h2]
  simp

private theorem sign_sum (T : Finset (Fin n)) (hT : T.card = 2) :
    ∑ a : ↥T, (-1 : ℚ) ^ (T.filter (fun b => b < a.val)).card = 0 := by
  rw [Finset.sum_coe_sort T (fun a => (-1 : ℚ) ^ (T.filter (fun b => b < a)).card)]
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hT
  rcases lt_or_gt_of_ne hxy with h | h
  · exact sign_sum_lt x y h
  · rw [Finset.pair_comm]
    exact sign_sum_lt y x h

/-- The restrictions of a global element to the pieces are compatible, so the first
horizontal differential kills the augmentation. -/
private theorem augRes_horizontal (i : ℤ) (x : (F.obj ⟨Set.univ, isCompact_univ⟩).X i) :
    cechHorizontal C F 0 i (augRes C F i x) = 0 := by
  funext T
  have hT : T.val.card = 2 := T.property
  have key : ∀ a : ↥T.val,
      (C.faceRes F (T.val.erase a.val) T.val (Finset.erase_subset _ _)).f i
        (augRes C F i x ⟨T.val.erase a.val, by
          rw [Finset.card_erase_of_mem a.property, T.property]⟩) =
      (F.res ⟨Set.univ, isCompact_univ⟩ (C.overlap T.val) (Set.subset_univ _)).f i x := by
    intro a
    show (C.faceRes F (T.val.erase a.val) T.val _).f i
      ((F.res ⟨Set.univ, isCompact_univ⟩ (C.overlap (T.val.erase a.val)) (Set.subset_univ _)).f i x)
        = _
    rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f]
    unfold CompactCover.faceRes
    rw [F.res_comp]
  simp only [cechHorizontal, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  simp only [key]
  rw [← Finset.sum_smul]
  have h0 := congrArg (fun r : ℚ => r • (F.res ⟨Set.univ, isCompact_univ⟩ (C.overlap T.val)
    (Set.subset_univ _)).f i x) (sign_sum T.val hT)
  simp only [zero_smul] at h0
  exact h0

private theorem augStep_horizontal (q i : ℤ) (e : q = i)
    (x : (F.obj ⟨Set.univ, isCompact_univ⟩).X q) :
    cechHorizontal C F 0 i (augStep C F q i e x) = 0 := by
  subst e
  rw [augStep_apply, cast_eq]
  exact augRes_horizontal C F q x

private theorem augStep_d (q i j : ℤ) (e : q = i) (e' : q + 1 = j)
    (x : (F.obj ⟨Set.univ, isCompact_univ⟩).X q) (T : {T : Finset (Fin n) // T.card = 0 + 1}) :
    augStep C F (q+1) j e' ((F.obj ⟨Set.univ, isCompact_univ⟩).d q (q+1) x) T =
      (F.obj (C.overlap T.val)).d i j (augStep C F q i e x T) := by
  subst e
  subst e'
  rw [augStep_apply, augStep_apply, cast_eq, cast_eq]
  simp only [augRes, LinearMap.coe_mk, AddHom.coe_mk]
  exact (res_comm F ⟨Set.univ, isCompact_univ⟩ (C.overlap T.val) (Set.subset_univ _) q (q+1) x).symm

/-- The augmentation commutes with the total differential. -/
private theorem cechD_aug (q : ℤ) (x : (F.obj ⟨Set.univ, isCompact_univ⟩).X q) :
    cechD C F q (augGraded C F q x) =
      augGraded C F (q+1) ((F.obj ⟨Set.univ, isCompact_univ⟩).d q (q+1) x) := by
  funext p
  cases p with
  | zero =>
    funext T
    rw [cechD_zero, augGraded_zero, augGraded_zero]
    exact (augStep_d C F q (q - ((0 : ℕ) : ℤ)) (q + 1 - ((0 : ℕ) : ℤ)) (by omega) (by omega) x T).symm
  | succ p =>
    rw [cechD_succ, augGraded_succ C F (q+1)]
    have h1 : (fun T : {T : Finset (Fin n) // T.card = p + 1 + 1} => ((-1 : ℚ) ^ (p+1)) •
        (F.obj (C.overlap T.val)).d (q - ((p+1 : ℕ) : ℤ)) (q + 1 - ((p+1 : ℕ) : ℤ))
          (augGraded C F q x (p+1) T)) = 0 := by
      funext T
      rw [augGraded_succ]
      simp
    have h2 : cechHorizontal C F p (q - (p : ℤ)) (augGraded C F q x p) = 0 := by
      cases p with
      | zero =>
        rw [augGraded_zero]
        exact augStep_horizontal C F q _ _ x
      | succ p =>
        rw [augGraded_succ, map_zero]
    rw [h1, h2, cast_zero_col C F (p+1)
      (show q - (p : ℤ) = q + 1 - ((p+1 : ℕ) : ℤ) by omega), add_zero]

/-- The augmentation `F(X) → Tot(Čech(C, F))` of Pardon (A.4.6), p. 122: restriction to the single
pieces in column `0`, zero in the columns `p ≥ 1`. -/
def cechAugmentation : F.obj ⟨Set.univ, isCompact_univ⟩ ⟶ cechTotal C F where
  f q := ModuleCat.ofHom (augGraded C F q)
  comm' := by
    rintro i j (rfl : i + 1 = j)
    rw [cechTotal_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact cechD_aug C F i x

theorem cechAugmentation_zero (q : ℤ) (x : (F.obj ⟨Set.univ, isCompact_univ⟩).X q) :
    (cechAugmentation C F).f q x 0 =
      cast (congrArg (CechColumn C F 0) (show q = q - ((0 : ℕ) : ℤ) by omega))
        (show CechColumn C F 0 q from fun T =>
          (F.res ⟨Set.univ, isCompact_univ⟩ (C.overlap T.val) (Set.subset_univ _)).f q x) := by
  show augGraded C F q x 0 = _
  rw [augGraded_zero, augStep_apply]
  rfl

theorem cechAugmentation_succ (q : ℤ) (x : (F.obj ⟨Set.univ, isCompact_univ⟩).X q) (p : ℕ) :
    (cechAugmentation C F).f q x (p+1) = 0 :=
  augGraded_succ C F q x p

end ImplicitAtlas
end
