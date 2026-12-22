import ImplicitAtlas.Specs.CechAugmentationLimit
import ImplicitAtlas.Impl.PhaseOne.Comparison.Augmentation.Merged.Defs
import ImplicitAtlas.Impl.PhaseOne.Comparison.Augmentation.Merged.FilStable

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.PhaseOne

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

theorem even_mergeFun_succ (n : ℕ) (i : Fin (n + 1)) : mergeFun n i.succ = i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

theorem even_succ_mergeFun (n : ℕ) (j : Fin (n + 2)) (hj : 2 ≤ j.val) :
    (mergeFun n j).succ = j := by
  apply Fin.ext
  rw [Fin.val_succ, filStable_mergeFun_val]
  omega

omit [CompactSpace X] [T2Space X] in
theorem even_piece_eq (n : ℕ) (D : CompactCover X (n + 2)) (i : Fin (n + 1)) (hi : i ≠ 0) :
    ((mergedCover D).piece i).1 = (D.piece i.succ).1 := by
  revert hi
  refine Fin.cases ?_ (fun j => ?_) i
  · intro h
    exact absurd rfl h
  · intro _
    rfl

theorem even_overlap_lift {n : ℕ} (D : CompactCover X (n + 2)) (S : Finset (Fin (n + 1)))
    (h0 : (0 : Fin (n + 1)) ∉ S) :
    ((mergedCover D).overlap S).1 = (D.overlap (S.image Fin.succ)).1 := by
  ext x
  simp only [CompactCover.overlap, Set.mem_setOf_eq, Finset.mem_image]
  constructor
  · intro hx j hj
    obtain ⟨i, hi, rfl⟩ := hj
    have hi0 : i ≠ 0 := fun h => h0 (h ▸ hi)
    rw [← even_piece_eq n D i hi0]
    exact hx i hi
  · intro hx i hi
    have hi0 : i ≠ 0 := fun h => h0 (h ▸ hi)
    rw [even_piece_eq n D i hi0]
    exact hx i.succ ⟨i, hi, rfl⟩

theorem even_image_lift {n : ℕ} (S : Finset (Fin (n + 1))) :
    (S.image Fin.succ).image (mergeFun n) = S := by
  rw [Finset.image_image]
  have : (mergeFun n ∘ Fin.succ) = id := funext (even_mergeFun_succ n)
  rw [this, Finset.image_id]

theorem even_lift_image {n : ℕ} (T : Finset (Fin (n + 2))) (hT : ∀ j ∈ T, 2 ≤ j.val) :
    (T.image (mergeFun n)).image Fin.succ = T := by
  rw [Finset.image_image]
  conv_rhs => rw [← Finset.image_id (s := T)]
  refine Finset.image_congr (fun j hj => ?_)
  exact even_succ_mergeFun n j (hT j hj)

theorem even_card_lift {n : ℕ} (S : Finset (Fin (n + 1))) :
    (S.image Fin.succ).card = S.card :=
  Finset.card_image_of_injective _ (Fin.succ_injective _)

theorem even_lift_ge {n : ℕ} (S : Finset (Fin (n + 1))) (h0 : (0 : Fin (n + 1)) ∉ S) :
    ∀ j ∈ S.image Fin.succ, 2 ≤ j.val := by
  intro j hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  have hi0 : i ≠ 0 := fun h => h0 (h ▸ hi)
  have : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr (fun h => hi0 (Fin.ext (by simpa using h)))
  rw [Fin.val_succ]
  omega

/-- A coarse simplex not containing `0` has level twice its cardinality. -/
theorem even_coarseLevel_eq {n : ℕ} (S : Finset (Fin (n + 1))) (h0 : (0 : Fin (n + 1)) ∉ S) :
    coarseLevel S = 2 * S.card := by
  unfold coarseLevel
  rw [if_neg h0]
  have : S.filter (fun j => 1 ≤ j.val) = S := by
    apply Finset.filter_true_of_mem
    intro j hj
    have hj0 : j ≠ 0 := fun h => h0 (h ▸ hj)
    exact Nat.one_le_iff_ne_zero.mpr (fun h => hj0 (Fin.ext (by simpa using h)))
  rw [this]
  omega

/-- A fine simplex with all indices `≥ 2` has level twice its cardinality. -/
theorem even_fineLevel_eq {n : ℕ} (T : Finset (Fin (n + 2))) (hT : ∀ j ∈ T, 2 ≤ j.val) :
    fineLevel T = 2 * T.card := by
  unfold fineLevel
  have h1 : ¬ ∃ j ∈ T, j.val < 2 := by
    rintro ⟨j, hj, hlt⟩
    have := hT j hj
    omega
  rw [if_neg h1]
  have : T.filter (fun j => 2 ≤ j.val) = T := Finset.filter_true_of_mem hT
  rw [this]
  omega

theorem even_coarse_no_zero {n : ℕ} (S : Finset (Fin (n + 1))) (k : ℕ) (hk : Even k)
    (hS : coarseLevel S = k) : (0 : Fin (n + 1)) ∉ S := by
  intro h0
  unfold coarseLevel at hS
  rw [if_pos h0] at hS
  obtain ⟨r, hr⟩ := hk
  omega

theorem even_fine_ge {n : ℕ} (T : Finset (Fin (n + 2))) (k : ℕ) (hk : Even k)
    (hT : fineLevel T = k) : ∀ j ∈ T, 2 ≤ j.val := by
  intro j hj
  by_contra hlt
  push_neg at hlt
  unfold fineLevel at hT
  rw [if_pos ⟨j, hj, hlt⟩] at hT
  obtain ⟨r, hr⟩ := hk
  omega


omit [CompactSpace X] [T2Space X] in
theorem even_res_roundtrip (F : KPresheaf X) {K L : KSet X} (h1 : L.1 ⊆ K.1) (h2 : K.1 ⊆ L.1)
    (i : ℤ) (z : (F.obj K).X i) :
    (F.res L K h2).f i ((F.res K L h1).f i z) = z := by
  rw [CechRefineAux.res_res F h1 h2 i z]
  have hK : K = L := Subtype.ext (Set.Subset.antisymm h2 h1)
  subst hK
  rw [F.res_id]
  simp

/-- The vertical part of the Čech differential at a simplex all of whose faces carry level
`< k`, for a cochain vanishing below level `k`. -/
theorem even_cechD_vertical {N : ℕ} (C : CompactCover X N) (F : KPresheaf X) (q : ℤ)
    (z : CechGraded C F q) (lev : Finset (Fin N) → ℕ) (k : ℕ)
    (hz : ∀ (p : ℕ) (S : {S : Finset (Fin N) // S.card = p + 1}), lev S.1 < k → z p S = 0)
    (p : ℕ) (S : {S : Finset (Fin N) // S.card = p + 1})
    (hface : ∀ b ∈ S.1, lev (S.1.erase b) < k) :
    cechD C F q z p S = ((-1 : ℚ) ^ p) •
      (F.obj (C.overlap S.1)).d (q - (p : ℤ)) (q + 1 - (p : ℤ)) (z p S) := by
  cases p with
  | zero =>
    rw [cechD_zero C F q z S]
    simp
  | succ p =>
    have h1 : (cast (congrArg (CechColumn C F (p + 1))
        (show q - (p : ℤ) = q + 1 - ((p + 1 : ℕ) : ℤ) by omega))
        (cechHorizontal C F p (q - (p : ℤ)) (z p))) S = 0 := by
      refine filStable_cast_column_apply_zero C F (p + 1)
        (show q - (p : ℤ) = q + 1 - ((p + 1 : ℕ) : ℤ) by omega) _ S ?_
      rw [cechHorizontal_apply']
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [hz p ⟨S.val.erase a.val, by
          rw [Finset.card_erase_of_mem a.property, S.property]; rfl⟩
        (hface a.val a.property), map_zero, smul_zero]
    rw [cechD_succ C F q z p]
    simp only [Pi.add_apply]
    rw [h1, zero_add]

theorem even_refineSign_mergeFun (n : ℕ) (T : Finset (Fin (n + 2))) :
    refineSign (mergeFun n) T = 1 := by
  unfold refineSign
  have : ((T ×ˢ T).filter (fun ab => ab.1 < ab.2 ∧ mergeFun n ab.2 < mergeFun n ab.1)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro ⟨u, v⟩ _ ⟨huv, hlt⟩
    rw [Fin.lt_def, filStable_mergeFun_val, filStable_mergeFun_val] at hlt
    rw [Fin.lt_def] at huv
    simp only at huv hlt
    omega
  rw [this]
  simp

/-- The candidate primitive of the even step: restriction of the fine component at the lifted
simplex, for simplices not containing `0`; zero otherwise. -/
def evenY (F : KPresheaf X) {n : ℕ} (D : CompactCover X (n + 2)) (a : ℤ)
    (x : (cechTotal D F).X a) : (cechTotal (mergedCover D) F).X a :=
  (fun (p : ℕ) (S : {S : Finset (Fin (n + 1)) // S.card = p + 1}) =>
    if h0 : (0 : Fin (n + 1)) ∈ S.1 then
      (0 : (F.obj ((mergedCover D).overlap S.1)).X (a - (p : ℤ)))
    else
      (F.res (D.overlap (S.1.image Fin.succ)) ((mergedCover D).overlap S.1)
        (even_overlap_lift D S.1 h0).subset).f (a - (p : ℤ))
        ((x : CechGraded D F a) p ⟨S.1.image Fin.succ, by rw [even_card_lift, S.2]⟩) :
    CechGraded (mergedCover D) F a)

theorem evenY_apply (F : KPresheaf X) {n : ℕ} (D : CompactCover X (n + 2)) (a : ℤ)
    (x : (cechTotal D F).X a) (p : ℕ) (S : {S : Finset (Fin (n + 1)) // S.card = p + 1})
    (h0 : (0 : Fin (n + 1)) ∉ S.1) :
    (evenY F D a x : CechGraded (mergedCover D) F a) p S =
      (F.res (D.overlap (S.1.image Fin.succ)) ((mergedCover D).overlap S.1)
        (even_overlap_lift D S.1 h0).subset).f (a - (p : ℤ))
        ((x : CechGraded D F a) p ⟨S.1.image Fin.succ, by rw [even_card_lift, S.2]⟩) := by
  show (if h : (0 : Fin (n + 1)) ∈ S.1 then _ else _) = _
  rw [dif_neg h0]

theorem evenY_apply_zero (F : KPresheaf X) {n : ℕ} (D : CompactCover X (n + 2)) (a : ℤ)
    (x : (cechTotal D F).X a) (p : ℕ) (S : {S : Finset (Fin (n + 1)) // S.card = p + 1})
    (h0 : (0 : Fin (n + 1)) ∈ S.1) :
    (evenY F D a x : CechGraded (mergedCover D) F a) p S = 0 := by
  show (if h : (0 : Fin (n + 1)) ∈ S.1 then _ else _) = _
  rw [dif_pos h0]

theorem evenY_mem (F : KPresheaf X) {n : ℕ} (D : CompactCover X (n + 2)) (k : ℕ) (a : ℤ)
    (x : (cechTotal D F).X a) (hx : x ∈ fineFil F D k a) :
    evenY F D a x ∈ coarseFil F D k a := by
  refine mem_coarseFil.2 (fun p S hS => ?_)
  by_cases h0 : (0 : Fin (n + 1)) ∈ S.1
  · exact evenY_apply_zero F D a x p S h0
  · rw [evenY_apply F D a x p S h0]
    have hlt : fineLevel (S.1.image Fin.succ) < k := by
      rw [← filStable_coarseLevel_image, even_image_lift]
      exact hS
    rw [mem_fineFil.1 hx p ⟨S.1.image Fin.succ, by rw [even_card_lift, S.2]⟩ hlt, map_zero]


theorem even_core_B (F : KPresheaf X) {n : ℕ} (D : CompactCover X (n + 2)) {p : ℕ} (i : ℤ)
    (S : {S : Finset (Fin (n + 1)) // S.card = p + 1}) (S' : Finset (Fin (n + 1)))
    (e : S'.card = p + 1) (hS' : S' = S.1) (T : Finset (Fin (n + 2)))
    (h1 : (D.overlap T).1 ⊆ ((mergedCover D).overlap S').1)
    (h2 : ((mergedCover D).overlap S.1).1 ⊆ (D.overlap T).1)
    (zz : CechColumn (mergedCover D) F p i) :
    (F.res (D.overlap T) ((mergedCover D).overlap S.1) h2).f i
      ((F.res ((mergedCover D).overlap S') (D.overlap T) h1).f i (zz ⟨S', e⟩)) = zz S := by
  subst hS'
  exact even_res_roundtrip F (K := (mergedCover D).overlap S.1) (L := D.overlap T) h1 h2 i
    (zz ⟨S.1, e⟩)

theorem even_core_A (F : KPresheaf X) {n : ℕ} (D : CompactCover X (n + 2)) {p : ℕ} (i : ℤ)
    (T : {T : Finset (Fin (n + 2)) // T.card = p + 1}) (T' : Finset (Fin (n + 2)))
    (e' : T'.card = p + 1) (hT' : T' = T.1) (S0 : Finset (Fin (n + 1)))
    (h1 : ((mergedCover D).overlap S0).1 ⊆ (D.overlap T').1)
    (h2 : (D.overlap T.1).1 ⊆ ((mergedCover D).overlap S0).1)
    (xx : CechColumn D F p i) :
    (F.res ((mergedCover D).overlap S0) (D.overlap T.1) h2).f i
      ((F.res (D.overlap T') ((mergedCover D).overlap S0) h1).f i (xx ⟨T', e'⟩)) = xx T := by
  subst hT'
  exact even_res_roundtrip F (K := D.overlap T.1) (L := (mergedCover D).overlap S0) h1 h2 i
    (xx ⟨T.1, e'⟩)

end ImplicitAtlas.PhaseOne
end
