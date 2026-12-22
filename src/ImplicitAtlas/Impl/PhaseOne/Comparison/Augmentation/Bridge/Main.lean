import ImplicitAtlas.Specs.CechAugmentationLimit
import ImplicitAtlas.Impl.PhaseOne.Comparison.Augmentation.Bridge.Homology

/-!
# Base cases of Pardon's Proposition A.4.14: covers by zero and by one compact piece

Pardon, arXiv:1309.2370, Proposition A.4.14 (pp. 121–122), proof by induction on the number `n` of
pieces of a finite compact cover `C` of the compact space `X`: the augmentation
`cechAugmentation C F : F(X) ⟶ cechTotal C F` induces a bijection `H^q F(X) → H^q Tot Č(C; F)`.
The two base cases are proved here, together with the homological bridge lemmas of
`Bridge.Homology`:

* `cechAugmentation_bijective_empty`: for `n = 0`, `X = ∅`; `cechTotal C F` is the zero complex, and
  `H^q F(X) = 0` is the hypothesis `(hShK 1)` `F.vanishes ∅` (`X = ∅`, so `F(X) = F(∅)` for the
  compact set `Set.univ = ∅`).  Bijectivity follows from `homologyMap_bijective_of_cycle_bounds`:
  every cocycle of `F(X)` is a coboundary, and the target is a zero complex.
* `cechAugmentation_bijective_one`: for `n = 1`, the single piece is `X`, `C.overlap {0}` has
  underlying set `X`, the augmentation in column `0` is a restriction map `F(X) → F(X)` which is
  invertible by `res_id`/`res_comp`, and columns `p ≥ 1` vanish.  Hence the augmentation is bijective
  in every degree, and `homologyMap_bijective_of_components` applies.
-/

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.PhaseOne

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- Base case `n = 0` of Prop. A.4.14: if `X` is covered by no pieces then `X = ∅`, the Čech total
complex is zero and, `F` having no cohomology over `∅` (hypothesis `(hShK 1)`), the augmentation is
a bijection on cohomology. -/
theorem cechAugmentation_bijective_empty (F : KPresheaf X)
    (h₁ : ∀ i : ℤ, F.vanishes ⟨∅, isCompact_empty⟩ i) (C : CompactCover X 0) (q : ℤ) :
    Function.Bijective ((HomologicalComplex.homologyMap (cechAugmentation C F) q).hom) := by
  have hX : (Set.univ : Set X) = ∅ := Set.eq_empty_of_forall_not_mem fun x _ => by
    obtain ⟨i, _⟩ := C.cover x
    exact i.elim0
  have hK : (⟨Set.univ, isCompact_univ⟩ : KSet X) = ⟨∅, isCompact_empty⟩ := Subtype.ext hX
  have hv : F.vanishes ⟨Set.univ, isCompact_univ⟩ q := by
    rw [hK]
    exact h₁ q
  have hempty : ∀ p : ℕ, IsEmpty {S : Finset (Fin 0) // S.card = p + 1} := fun p =>
    ⟨fun S => by
      have h0 : S.1 = ∅ := Finset.eq_empty_of_isEmpty S.1
      have h1 := S.2
      rw [h0] at h1
      simp at h1⟩
  have hsub : Subsingleton ((cechTotal C F).X q) := by
    show Subsingleton (CechGraded C F q)
    haveI : ∀ p : ℕ, Subsingleton (CechColumn C F p (q - (p : ℤ))) := fun p => by
      haveI := hempty p
      haveI := Pi.uniqueOfIsEmpty
        (fun S : {S : Finset (Fin 0) // S.card = p + 1} =>
          (F.obj (C.overlap S.val)).X (q - (p : ℤ)))
      infer_instance
    infer_instance
  apply homologyMap_bijective_of_cycle_bounds
  · intro z hz _
    exact hv z hz
  · intro x _
    exact ⟨0, 0, map_zero _, Subsingleton.elim _ _⟩

section One

variable (F : KPresheaf X) (C : CompactCover X 1)

omit [CompactSpace X] [T2Space X] in
/-- Every piece of a cover by one piece is all of `X`. -/
theorem piece_eq_univ (i : Fin 1) : (C.piece i).1 = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨j, hj⟩ := C.cover x
  have : j = i := Subsingleton.elim j i
  subst this
  exact hj

/-- The unique simplex of dimension `0` of a cover by one piece. -/
theorem exists_unique_simplex :
    ∃ S₀ : {S : Finset (Fin 1) // S.card = 0 + 1}, ∀ T, T = S₀ := by
  refine ⟨⟨{0}, by simp⟩, fun T => Subtype.ext ?_⟩
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 T.2
  rw [ha, Subsingleton.elim a 0]

theorem univ_subset_overlap (S : Finset (Fin 1)) :
    (Set.univ : Set X) ⊆ (C.overlap S).1 := fun x _ =>
  show ∀ i ∈ S, x ∈ (C.piece i).1 from fun i _ => by
    rw [piece_eq_univ C i]
    trivial

/-- Restriction to `C.overlap S` followed by the inverse restriction is the identity. -/
theorem res_overlap_left_inv (S : Finset (Fin 1)) (n : ℤ) (x : (F.obj ⟨Set.univ, isCompact_univ⟩).X n) :
    (F.res (C.overlap S) ⟨Set.univ, isCompact_univ⟩ (univ_subset_overlap C S)).f n
      ((F.res ⟨Set.univ, isCompact_univ⟩ (C.overlap S) (Set.subset_univ _)).f n x) = x := by
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, F.res_comp, F.res_id]
  rfl

theorem res_overlap_right_inv (S : Finset (Fin 1)) (n : ℤ) (x : (F.obj (C.overlap S)).X n) :
    (F.res ⟨Set.univ, isCompact_univ⟩ (C.overlap S) (Set.subset_univ _)).f n
      ((F.res (C.overlap S) ⟨Set.univ, isCompact_univ⟩ (univ_subset_overlap C S)).f n x) = x := by
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, F.res_comp, F.res_id]
  rfl

theorem aug_injective_aux (n : ℤ) (S₀ : {S : Finset (Fin 1) // S.card = 0 + 1})
    (i : ℤ) (e : n = i) (x : (F.obj ⟨Set.univ, isCompact_univ⟩).X n)
    (h : cast (congrArg (CechColumn C F 0) e)
      (show CechColumn C F 0 n from fun T =>
        (F.res ⟨Set.univ, isCompact_univ⟩ (C.overlap T.val) (Set.subset_univ _)).f n x) = 0) :
    x = 0 := by
  subst e
  simp only [cast_eq] at h
  have h1 := congrFun h S₀
  have h2 : (F.res ⟨Set.univ, isCompact_univ⟩ (C.overlap S₀.val) (Set.subset_univ _)).f n x = 0 :=
    h1
  rw [← res_overlap_left_inv F C S₀.val n x, h2]
  exact map_zero _

theorem aug_surjective_aux (n : ℤ) (S₀ : {S : Finset (Fin 1) // S.card = 0 + 1})
    (hS₀ : ∀ T, T = S₀) (i : ℤ) (e : n = i) (w : CechColumn C F 0 i) :
    ∃ x : (F.obj ⟨Set.univ, isCompact_univ⟩).X n,
      cast (congrArg (CechColumn C F 0) e)
        (show CechColumn C F 0 n from fun T =>
          (F.res ⟨Set.univ, isCompact_univ⟩ (C.overlap T.val) (Set.subset_univ _)).f n x) = w := by
  subst e
  refine ⟨(F.res (C.overlap S₀.val) ⟨Set.univ, isCompact_univ⟩
    (univ_subset_overlap C S₀.val)).f n (w S₀), ?_⟩
  simp only [cast_eq]
  funext T
  obtain rfl := hS₀ T
  exact res_overlap_right_inv F C T.val n (w T)

/-- For a cover by one piece, the augmentation is bijective in every degree. -/
theorem aug_bijective_one (n : ℤ) :
    Function.Bijective ((cechAugmentation C F).f n).hom := by
  obtain ⟨S₀, hS₀⟩ := exists_unique_simplex
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 : (cechAugmentation C F).f n x 0 = (0 : CechGraded C F n) 0 := congrFun hx 0
    rw [cechAugmentation_zero C F n x] at h0
    exact aug_injective_aux F C n S₀ (n - ((0 : ℕ) : ℤ)) (by omega) x h0
  · intro y
    obtain ⟨x, hx⟩ := aug_surjective_aux F C n S₀ hS₀ (n - ((0 : ℕ) : ℤ)) (by omega) (y 0)
    refine ⟨x, ?_⟩
    show (cechAugmentation C F).f n x = y
    funext p
    cases p with
    | zero =>
      rw [cechAugmentation_zero C F n x]
      exact hx
    | succ p =>
      rw [cechAugmentation_succ C F n x p]
      exact (cechColumn_high C F (p+1) _ (by omega) (y (p+1))).symm

/-- Base case `n = 1` of Prop. A.4.14: for the cover by the single piece `X`, the augmentation is
bijective on cohomology. -/
theorem cechAugmentation_bijective_one (q : ℤ) :
    Function.Bijective ((HomologicalComplex.homologyMap (cechAugmentation C F) q).hom) :=
  homologyMap_bijective_of_components _ (aug_bijective_one F C) q

end One

end ImplicitAtlas.PhaseOne
end
