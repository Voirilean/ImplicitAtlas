import ImplicitAtlas.Specs.KPresheaf

open CategoryTheory

noncomputable section
namespace ImplicitAtlas

/-- A finite compact cover, indexed with multiplicity (Pardon, A.4.1–2, A.4.10). -/
structure CompactCover (X : Type) [TopologicalSpace X] (n : ℕ) where
  piece : Fin n → KSet X
  cover : ∀ x : X, ∃ i, x ∈ (piece i).1

namespace CompactCover

variable {X : Type} [TopologicalSpace X] {n m : ℕ} (C : CompactCover X n)

/-- A refinement assigns each fine piece to a containing coarse piece. -/
def Refines (D : CompactCover X m) (f : Fin m → Fin n) : Prop :=
  ∀ j, (D.piece j).1 ⊆ (C.piece (f j)).1

variable [T2Space X] [CompactSpace X]

/-- The empty intersection is the whole compact space. -/
def overlap (S : Finset (Fin n)) : KSet X :=
  ⟨{x | ∀ i ∈ S, x ∈ (C.piece i).1}, by
    have heq : {x | ∀ i ∈ S, x ∈ (C.piece i).1} = ⋂ i ∈ S, (C.piece i).1 := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
    rw [heq]
    exact (isClosed_iInter fun i => isClosed_iInter fun _ => (C.piece i).2.isClosed).isCompact⟩

theorem overlap_antitone {S T : Finset (Fin n)} (h : S ⊆ T) :
    (C.overlap T).1 ⊆ (C.overlap S).1 := by
  intro x hx i hi
  exact hx i (h hi)

/-- Contravariant restriction from a face to a larger index set. -/
def faceRes (F : KPresheaf X) (S T : Finset (Fin n)) (h : S ⊆ T) :
    F.obj (C.overlap S) ⟶ F.obj (C.overlap T) :=
  F.res _ _ (C.overlap_antitone h)

/-- A single summand of total degree q in Čech column p, Pardon (A.4.6). -/
def term (F : KPresheaf X) (p : ℕ) (q : ℤ)
    (S : {S : Finset (Fin n) // S.card = p + 1}) : ModuleCat.{0} ℚ :=
  (F.obj (C.overlap S.1)).X (q - (p : ℤ))

/-- Repeated coarse indices collapse in the image without changing containment. -/
theorem refinement_subset (D : CompactCover X m) (f : Fin m → Fin n)
    (h : C.Refines D f) (S : Finset (Fin m)) :
    (D.overlap S).1 ⊆ (C.overlap (S.image f)).1 := by
  intro x hx i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
  exact h j (hx j hj)

end CompactCover
end ImplicitAtlas
end
