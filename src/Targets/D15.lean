import ImplicitAtlas.Specs.CechHorizontal

open CategoryTheory
noncomputable section
namespace ImplicitAtlas
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {n : ℕ} (C : CompactCover X n) (F : KPresheaf X) (p : ℕ) (i : ℤ)

theorem verify_d15_faces (x : (S : {S : Finset (Fin n) // S.card = p + 1}) →
    (F.obj (C.overlap S.val)).X i) (T : {T : Finset (Fin n) // T.card = p + 1 + 1}) :
    cechHorizontal C F p i x T =
    ∑ a : ↥T.val, ((-1 : ℚ) ^ (T.val.filter (fun b => b < a.val)).card) •
    (C.faceRes F (T.val.erase a.val) T.val (Finset.erase_subset _ _)).f i
      (x ⟨T.val.erase a.val, by rw [Finset.card_erase_of_mem a.property, T.property]; rfl⟩) := rfl
theorem verify_d15_square (x : CechColumn C F p i) :
    cechHorizontal C F (p+1) i (cechHorizontal C F p i x) = 0 :=
  cechHorizontal_sq C F p i x

end ImplicitAtlas
end
