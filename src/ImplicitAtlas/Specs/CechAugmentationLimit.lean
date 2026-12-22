import ImplicitAtlas.Specs.CechAugmentation
import ImplicitAtlas.Specs.CechCohomology

/-!
# The augmentation into the direct limit of Čech cohomology

Pardon, arXiv:1309.2370, Proposition A.4.14 (the canonical map `H^• F^•(X) → Ȟ^•(X; F^•)`, p. 122,
whose proof uses the augmentation `F^•(X) → Č^•(X; F^•; K₁, …, K_n)` of D24) and equation
(A.5.3), first arrow (p. 125), together with Remark A.4.1 and Definition A.4.10 (pp. 119–121).

For a complex of K-presheaves `F` on a compact space `X` and any finite compact cover `C`, the
augmentation `cechAugmentation C F : F(X) ⟶ cechTotal C F` (D24) is a chain map.  The first
result is that these augmentations are compatible, *on the nose*, with every refinement map of
D29: for a refinement `f : D → C` we have
`cechAugmentation C F ≫ cechRefine C D f h F = cechAugmentation D F`
(`cechAugmentation_refine`): in column `0` the refinement is the restriction composed with the sign
`refineSign f {j} = 1` of a singleton, and all positive columns are zero on both sides.  Hence
the maps induced on cohomology are compatible with the relations of the direct limit `CechH`
(D30).

## What is defined

* `trivialCover X`: the cover of `X` by the single piece `X` (so that `Č(X; F; X) = F(X)`).
* `cechAugmentH F q : H^q(F(X)) →ₗ[ℚ] CechH F q`: the canonical map to the Čech cohomology, defined
  through the trivial cover: the class of the augmentation to `cechTotal (trivialCover X) F`.

## What is proved

* `cechAugmentation_refine`: the augmentations are compatible with all refinements of D29.
* `cechAugmentH_cover`: for **every** finite compact cover `C` (possibly empty, with repeated
  pieces), `cechAugmentH F q x` is the class in `CechH F q` of the image of `x` under the map on
  cohomology induced by `cechAugmentation C F`.  This is the generator formula; it shows that
  the map does not depend on the cover used.

## What is not asserted

Nothing is assumed about `F` and `X` (no non-emptiness, no `(hShK 1)`/`(hShK 2)`), and bijectivity
of `cechAugmentH` (the content of Proposition A.4.14) is *not* claimed here.
-/

open CategoryTheory
noncomputable section
namespace ImplicitAtlas

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- The cover of `X` by the single compact piece `X`. -/
def trivialCover (X : Type) [TopologicalSpace X] [CompactSpace X] : CompactCover X 1 where
  piece _ := ⟨Set.univ, isCompact_univ⟩
  cover x := ⟨0, Set.mem_univ x⟩

section Compatible

variable {n m : ℕ} (C : CompactCover X n) (D : CompactCover X m)
  (f : Fin m → Fin n) (h : C.Refines D f) (F : KPresheaf X)

/-- The sign of the refinement of a singleton simplex is `1`. -/
theorem refineSign_singleton (j : Fin m) : refineSign f {j} = 1 := by
  unfold refineSign
  have e : (({j} ×ˢ {j} : Finset (Fin m × Fin m)).filter
      (fun ab => ab.1 < ab.2 ∧ f ab.2 < f ab.1)) = ∅ := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Finset.not_mem_empty,
      iff_false, not_and]
    rintro ⟨rfl, rfl⟩ h'
    exact absurd h' (lt_irrefl _)
  rw [e]
  simp

/-- Column `0` of the composite of the augmentation and the refinement, at a degree identified by
`e : q = i`. -/
theorem aug_refine_zero_col (q i : ℤ) (e : q = i)
    (x : (F.obj ⟨Set.univ, isCompact_univ⟩).X q)
    (T : {T : Finset (Fin m) // T.card = 0 + 1}) (hc : (T.val.image f).card = 0 + 1) :
    (F.res _ _ (C.refinement_subset D f h T.val)).f i
      ((cast (congrArg (CechColumn C F 0) e)
        (show CechColumn C F 0 q from fun S =>
          (F.res ⟨Set.univ, isCompact_univ⟩ (C.overlap S.val) (Set.subset_univ _)).f q x))
        ⟨T.val.image f, hc⟩) =
    (cast (congrArg (CechColumn D F 0) e)
        (show CechColumn D F 0 q from fun S =>
          (F.res ⟨Set.univ, isCompact_univ⟩ (D.overlap S.val) (Set.subset_univ _)).f q x)) T := by
  subst e
  simp only [cast_eq]
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, F.res_comp]

/-- The augmentations are compatible with the refinement maps of Čech total complexes. -/
theorem cechAugmentation_refine :
    cechAugmentation C F ≫ cechRefine C D f h F = cechAugmentation D F := by
  refine HomologicalComplex.hom_ext _ _ fun q => ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  show (cechRefine C D f h F).f q ((cechAugmentation C F).f q x) = (cechAugmentation D F).f q x
  funext p
  cases p with
  | zero =>
    funext T
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (show T.val.card = 1 from T.property)
    have hc : (T.val.image f).card = 0 + 1 := by
      rw [hj, Finset.image_singleton]
      rfl
    have hs : refineSign f T.val = 1 := by
      rw [hj]
      exact refineSign_singleton f j
    rw [cechRefine_apply, dif_pos hc, cechAugmentation_zero C F q x,
      cechAugmentation_zero D F q x, hs, one_smul]
    exact aug_refine_zero_col C D f h F q (q - ((0 : ℕ) : ℤ)) (by omega) x T hc
  | succ p =>
    funext T
    rw [cechRefine_apply, cechAugmentation_succ C F q x p, cechAugmentation_succ D F q x p]
    split_ifs <;> simp

end Compatible

/-- The canonical map from the cohomology of `F(X)` to the Čech cohomology `ˇH^q(X; F)` of the
direct limit (Pardon, Proposition A.4.14 and (A.5.3), first arrow): the class of the augmentation
to the Čech total complex of the cover by the single piece `X`. -/
def cechAugmentH (F : KPresheaf X) (q : ℤ) :
    ↥((F.obj ⟨Set.univ, isCompact_univ⟩).homology q) →ₗ[ℚ] CechH F q :=
  (cechRelations F q).mkQ.comp
    ((coverIn F q (trivialCover X)).comp
      (HomologicalComplex.homologyMap (cechAugmentation (trivialCover X) F) q).hom)

/-- The generator formula: on any finite compact cover `C`, the canonical map is the class of the
image under the map on cohomology induced by the augmentation of `C`. -/
theorem cechAugmentH_cover (F : KPresheaf X) {n : ℕ} (C : CompactCover X n) (q : ℤ)
    (x : (F.obj ⟨Set.univ, isCompact_univ⟩).homology q) :
    cechAugmentH F q x = (cechRelations F q).mkQ (coverIn F q C
      (HomologicalComplex.homologyMap (cechAugmentation C F) q x)) := by
  have hR : (trivialCover X).Refines C (fun _ => 0) := fun j => Set.subset_univ _
  have hc := coverIn_refine (trivialCover X) C (fun _ => 0) hR F q
    (HomologicalComplex.homologyMap (cechAugmentation (trivialCover X) F) q x)
  have e : HomologicalComplex.homologyMap (cechRefine (trivialCover X) C (fun _ => 0) hR F) q
      (HomologicalComplex.homologyMap (cechAugmentation (trivialCover X) F) q x) =
      HomologicalComplex.homologyMap (cechAugmentation C F) q x := by
    rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp,
      cechAugmentation_refine]
  rw [e] at hc
  exact hc

end ImplicitAtlas
end
