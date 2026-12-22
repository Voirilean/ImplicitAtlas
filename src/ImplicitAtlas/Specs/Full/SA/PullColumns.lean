import ImplicitAtlas.Specs.Full.SA.PullOrientation

/-!
# Signed pullback on Čech columns

Pardon, Remark A.4.1, footnote 42, and Definitions A.9.2–4. We use the increasing
orientation of each finite set of labels, even when the set of all labels is infinite.
-/

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.SA.PullDatum

variable {I J : Type} [LinearOrder I] [LinearOrder J]
    {R : Type} [CommRing R] {g : I → J}
    {A : FaceSystem R I} {B : FaceSystem R J} (D : PullDatum g A B)

/-- Pull back a simplex component with its orientation sign. A simplex whose image
has smaller dimension contributes zero. -/
def column (p : ℕ) (i : ℤ) : B.Column p i →ₗ[R] A.Column p i where
  toFun x S :=
    if e : (S.val.image g).card = p + 1 then
      pullSign g S.val • (D.app S.val).f i (x ⟨S.val.image g, e⟩)
    else 0
  map_add' x y := by
    funext S
    by_cases e : (S.val.image g).card = p + 1
    · simp only [Pi.add_apply, dif_pos e, map_add, smul_add]
    · simp only [Pi.add_apply, dif_neg e, add_zero]
  map_smul' c x := by
    funext S
    by_cases e : (S.val.image g).card = p + 1
    · simp only [RingHom.id_apply, Pi.smul_apply, dif_pos e, map_smul]
      exact smul_comm _ _ _
    · simp only [RingHom.id_apply, Pi.smul_apply, dif_neg e, smul_zero]

theorem column_apply (p : ℕ) (i : ℤ) (x : B.Column p i)
    (S : {S : Finset I // S.card = p + 1}) :
    D.column p i x S =
      if e : (S.val.image g).card = p + 1 then
        pullSign g S.val • (D.app S.val).f i (x ⟨S.val.image g, e⟩)
      else 0 := rfl

/-- Both internal differentials carry the same column sign. -/
theorem column_vertical (p : ℕ) (i j : ℤ) (x : B.Column p i) :
    D.column p j (B.vertical p i j x) = A.vertical p i j (D.column p i x) := by
  funext S
  by_cases e : (S.val.image g).card = p + 1
  · simp only [column_apply, FaceSystem.vertical_apply, dif_pos e, map_smul, map_zsmul]
    rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, HomologicalComplex.Hom.comm]
    exact smul_comm _ _ _
  · simp only [column_apply, FaceSystem.vertical_apply, dif_neg e, map_zero, smul_zero]

/-- A commuting square of coefficient maps gives a commuting square on columns. -/
theorem column_natural {A' : FaceSystem R I} {B' : FaceSystem R J} (D' : PullDatum g A' B')
    (u : FaceSystem.Hom A A') (u' : FaceSystem.Hom B B')
    (h : ∀ S : Finset I, D.app S ≫ u.app S = u'.app (S.image g) ≫ D'.app S)
    (p : ℕ) (i : ℤ) (x : B.Column p i) :
    D'.column p i (u'.column p i x) = u.column p i (D.column p i x) := by
  funext S
  by_cases e : (S.val.image g).card = p + 1
  · simp only [column_apply, FaceSystem.Hom.column_apply, dif_pos e, map_zsmul]
    exact congrArg (fun f : B.obj (S.val.image g) ⟶ A'.obj S.val =>
      pullSign g S.val • f.f i (x ⟨S.val.image g, e⟩)) (h S.val).symm
  · simp only [column_apply, FaceSystem.Hom.column_apply, dif_neg e, map_zero]

end ImplicitAtlas.Full.SA.PullDatum
end
