import ImplicitAtlas.Specs.Full.SA.FaceColumns

/-!
# Morphisms of face systems on fixed labels

Pardon, Definitions A.9.2–3, (A.9.1)–(A.9.2). Refinements of rigid covers preserve
the index set, so a restriction map or a change of coefficients acts on each simplex
separately. The product over simplices need not be finite.
-/

open CategoryTheory

noncomputable section
namespace ImplicitAtlas.Full.SA.FaceSystem

variable {R : Type} [CommRing R] {I : Type}

/-- A family of cochain maps natural in the finite set of labels. -/
structure Hom (A B : FaceSystem R I) where
  app : ∀ S, A.obj S ⟶ B.obj S
  naturality : ∀ S T (h : S ⊆ T), A.map S T h ≫ app T = app S ≫ B.map S T h

namespace Hom
variable {A B C : FaceSystem R I}

/-- The identity on each simplex. -/
def id (A : FaceSystem R I) : Hom A A where
  app S := 𝟙 (A.obj S)
  naturality S T h := by simp

/-- Compose the cochain maps at each simplex. -/
def comp (u : Hom A B) (v : Hom B C) : Hom A C where
  app S := u.app S ≫ v.app S
  naturality S T h := by
    rw [← Category.assoc, u.naturality, Category.assoc, v.naturality, Category.assoc]

variable (u : Hom A B)

/-- In bidegree (p,i), apply the degree i components on the whole product. -/
def column (p : ℕ) (i : ℤ) : A.Column p i →ₗ[R] B.Column p i where
  toFun x S := (u.app S.val).f i (x S)
  map_add' x y := by
    funext S
    simp only [Pi.add_apply, map_add]
  map_smul' c x := by
    funext S
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul]

theorem column_apply (p : ℕ) (i : ℤ) (x : A.Column p i)
    (S : {S : Finset I // S.card = p + 1}) :
    u.column p i x S = (u.app S.val).f i (x S) := rfl

theorem column_id (A : FaceSystem R I) (p : ℕ) (i : ℤ) (x : A.Column p i) :
    (id A).column p i x = x := rfl

theorem column_comp (v : Hom B C) (p : ℕ) (i : ℤ) (x : A.Column p i) :
    (u.comp v).column p i x = v.column p i (u.column p i x) := rfl

/-- Naturality evaluated at one cochain. -/
theorem naturality_apply (S T : Finset I) (h : S ⊆ T) (i : ℤ) (z : (A.obj S).X i) :
    (u.app T).f i ((A.map S T h).f i z) = (B.map S T h).f i ((u.app S).f i z) :=
  congrArg (fun f : A.obj S ⟶ B.obj T => f.f i z) (u.naturality S T h)

/-- The sign on the internal differential depends only on the column. -/
theorem column_vertical (p : ℕ) (i j : ℤ) (x : A.Column p i) :
    u.column p j (A.vertical p i j x) = B.vertical p i j (u.column p i x) := by
  funext T
  simp only [column_apply, vertical_apply, map_smul]
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, HomologicalComplex.Hom.comm]

variable [LinearOrder I]

/-- The signed restriction for every deleted vertex commutes with the component map. -/
theorem column_horizontal (p : ℕ) (i : ℤ) (x : A.Column p i) :
    u.column (p+1) i (A.horizontal p i x) = B.horizontal p i (u.column p i x) := by
  funext T
  simp only [column_apply, horizontal_apply, map_sum, map_smul, u.naturality_apply]

/-- Version with degree transport for a summand of the direct-sum totalization. -/
theorem column_hStep (p : ℕ) {i j : ℤ} (e : i = j) (x : A.Column p i) :
    u.column (p+1) j (A.hStep p e x) = B.hStep p e (u.column p i x) := by
  subst j
  exact u.column_horizontal p i x

end Hom
end ImplicitAtlas.Full.SA.FaceSystem
end
