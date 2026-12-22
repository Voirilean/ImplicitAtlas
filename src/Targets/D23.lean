import ImplicitAtlas.Specs.CechTotal

open CategoryTheory
noncomputable section
namespace ImplicitAtlas


variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {n : ℕ} (C : CompactCover X n) (F : KPresheaf X)


theorem verify_d23_grade (q : ℤ) :
    (cechTotal C F).X q = ModuleCat.of ℚ ((p : ℕ) → CechColumn C F p (q - (p : ℤ))) := rfl

theorem verify_d23_cechD_zero (q : ℤ) (x : CechGraded C F q) (T : {T : Finset (Fin n) // T.card = 0+1}) :
    cechD C F q x 0 T =
      (F.obj (C.overlap T.val)).d (q - (0 : ℕ)) (q+1 - (0 : ℕ)) (x 0 T) := cechD_zero C F q x T

theorem verify_d23_cechD_succ (q : ℤ) (x : CechGraded C F q) (p : ℕ) :
    cechD C F q x (p+1) =
      cast (congrArg (CechColumn C F (p+1))
        (show q - (p : ℤ) = q + 1 - ((p+1 : ℕ) : ℤ) by omega))
        (cechHorizontal C F p (q - (p : ℤ)) (x p)) +
      fun T => ((-1 : ℚ) ^ (p+1)) •
        (F.obj (C.overlap T.val)).d (q - ((p+1 : ℕ) : ℤ)) (q + 1 - ((p+1 : ℕ) : ℤ))
          (x (p+1) T) := cechD_succ C F q x p

theorem verify_d23_cechTotal_d (q : ℤ) :
    (cechTotal C F).d q (q+1) = ModuleCat.ofHom (cechD C F q) := cechTotal_d C F q


end ImplicitAtlas
end
