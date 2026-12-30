import Mathlib
import ImplicitAtlas.Specs.Full.EQ.ManifoldFaces
import ImplicitAtlas.Specs.Full.EQ.SimplexComparison

/-!
Split contract for `EQ_MF_SIMPLEX_MODEL` (Pardon Example 8.7.5):
defines the raw `FaceIndex ℕ` of standard simplices `simplexFaceIndex` and separates
its geometric validity (`SimplexMFSetValid`) from its standard orientation and boundary
sign formula (`SimplexStandardOrient`).
-/

noncomputable section

namespace ImplicitAtlas.Full.EQ

/-- The unique strictly increasing embedding `Fin (|s|) ↪o Fin (n + 1)` onto a nonempty face `s`. -/
def simplexFaceEmb (n : ℕ) (s : (simplexCells n).S) :
    Fin (s.1.card - 1 + 1) ↪o Fin (n + 1) :=
  s.1.orderEmbOfFin (Nat.sub_add_cancel (Finset.card_pos.mpr s.2)).symm

/-- The raw `FaceIndex ℕ` of standard simplices `Δⁿ = simplexCells n` with increasing face maps. -/
def simplexFaceIndex : FaceIndex ℕ where
  obj := simplexCells
  child := fun _ s => s.1.card - 1
  incl := fun n s x =>
    ⟨fun j => ∑ i : Fin (s.1.card - 1 + 1), if simplexFaceEmb n s i = j then x.1 i else 0,
      ⟨fun j => Finset.sum_nonneg fun i _ => by
        split_ifs
        · exact x.2.1 i
        · exact le_rfl,
       by
        rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        exact x.2.2⟩⟩
  parentFace := fun n s t => ⟨t.1.map (simplexFaceEmb n s).toEmbedding, t.2.map⟩

/-- Subcard 1 (`EQ_MF_SIMPLEX_CELLS`): `simplexFaceIndex` is a valid, strictly transitive
MF-set (steps 1–3: PL homeomorphism simplex ↔ cube, `IsPLCells`, `IsFaceIdentification`,
and `strictFaces`). -/
def SimplexMFSetValid : Prop :=
  simplexFaceIndex.Valid ∧ strictFaces simplexFaceIndex

/-- Subcard 2 (`EQ_MF_SIMPLEX_ORIENT`): given validity and strict transitivity of
`simplexFaceIndex`, construct the standard orientations `orient n` of `Δⁿ` satisfying
the point normalization and the outward-normal-first boundary formula
`∂[Δⁿ⁺¹] = Σ_j (-1)^j [∂_j Δⁿ⁺¹]` (steps 4–5). -/
def SimplexStandardOrient : Prop :=
  simplexFaceIndex.Valid → strictFaces simplexFaceIndex →
    ∃ orient : ∀ n, MFOr simplexFaceIndex n,
      (∃ o : Orientation (simplexCells 0).carrier,
        (∀ c, o.sign c = 1) ∧ orient 0 = OrMod.gen o) ∧
      (∀ (n : ℕ) (s : (simplexCells (n + 1)).S) (j : Fin (n + 2)),
        s.1 = Finset.univ.erase j →
          faceOr simplexFaceIndex (n + 1) s (orient (n + 1)) =
            (-1 : ℤ) ^ (j : ℕ) • orient (simplexFaceIndex.child (n + 1) s))

end ImplicitAtlas.Full.EQ
