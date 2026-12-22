import ImplicitAtlas.Specs.CechAugmentation

open CategoryTheory
noncomputable section
namespace ImplicitAtlas


variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {n : ℕ} (C : CompactCover X n) (F : KPresheaf X)

theorem verify_d24_cechAugmentation_zero (q : ℤ) (x : (F.obj ⟨Set.univ, isCompact_univ⟩).X q) :
    (cechAugmentation C F).f q x 0 =
      cast (congrArg (CechColumn C F 0) (show q = q - ((0 : ℕ) : ℤ) by omega))
        (show CechColumn C F 0 q from fun T =>
          (F.res ⟨Set.univ, isCompact_univ⟩ (C.overlap T.val) (Set.subset_univ _)).f q x) := cechAugmentation_zero C F q x

theorem verify_d24_cechAugmentation_succ (q : ℤ) (x : (F.obj ⟨Set.univ, isCompact_univ⟩).X q) (p : ℕ) :
    (cechAugmentation C F).f q x (p+1) = 0 := cechAugmentation_succ C F q x p


end ImplicitAtlas
end
