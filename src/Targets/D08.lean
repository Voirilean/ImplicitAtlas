import ImplicitAtlas.Specs.CompactCover

open CategoryTheory

noncomputable section
namespace ImplicitAtlas

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {n m : ℕ}
variable (C : CompactCover X n) (F : KPresheaf X)

theorem verify_d08_cover (x : X) : ∃ i, x ∈ (C.piece i).1 := C.cover x

theorem verify_d08_overlap (S : Finset (Fin n)) (x : X) :
    x ∈ (C.overlap S).1 ↔ ∀ i ∈ S, x ∈ (C.piece i).1 := Iff.rfl

theorem verify_d08_term (p : ℕ) (q : ℤ)
    (S : {S : Finset (Fin n) // S.card = p+1}) :
    C.term F p q S = (F.obj (C.overlap S.1)).X (q - (p : ℤ)) := rfl

theorem verify_d08_face (S T : Finset (Fin n)) (h : S ⊆ T)
    (g : (C.overlap T).1 ⊆ (C.overlap S).1) :
    C.faceRes F S T h = F.res (C.overlap S) (C.overlap T) g := rfl

theorem verify_d08_refines (D : CompactCover X m) (f : Fin m → Fin n) :
    C.Refines D f ↔ ∀ j, (D.piece j).1 ⊆ (C.piece (f j)).1 := Iff.rfl

theorem verify_d08_image (D : CompactCover X m) (f : Fin m → Fin n)
    (h : C.Refines D f) (S : Finset (Fin m)) :
    (D.overlap S).1 ⊆ (C.overlap (S.image f)).1 :=
  C.refinement_subset D f h S

end ImplicitAtlas
end
