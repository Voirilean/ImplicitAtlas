import Mathlib
import ImplicitAtlas.Specs.Full.EQ.ManifoldFaces
import ImplicitAtlas.Specs.Full.EQ.FlowFaceChains
import ImplicitAtlas.Impl.Full.VA.VirtualScalars.ChainCoeff

/-!
Pardon, *Implicit atlases and integral virtual fundamental classes* (arXiv:1309.2370v6), §8.7,
Example 8.7.5 and Lemma 8.7.7: the comparison of singular chains with the augmented MF chains.

A `SimplexFrame` of an MF-set `Y` is a model `Δ` of the MF-set of standard simplices with their
standard orientations, together with a valid morphism `Δ → Y` (which exists for saturated `Y` by
Lemma 8.7.7).  It sends a singular simplex `σ : Δⁿ → S` to the augmented generator of multi-degree
zero on the image of `Δⁿ`, with the transported standard orientation (`SimplexFrame.IsImage`).

The standard orientations are determined by the orientation of the point and by the boundary
formula `∂[Δⁿ⁺¹] = Σ_j (-1)^j [∂_j Δⁿ⁺¹]` (outward normal first).
-/

noncomputable section
open CategoryTheory
open scoped TensorProduct Classical

namespace ImplicitAtlas.Full.EQ

/-- The point of the topological simplex of Mathlib's singular chains with the given barycentric
coordinates. -/
def simplexPoint (n : ℕ) (x : mfSimplex n) :
    ↥(SimplexCategory.toTop.obj (SimplexCategory.mk n)) :=
  ⟨fun i => ⟨x.1 i, x.2.1 i⟩, by
    change (∑ i : Fin (n + 1), (⟨x.1 i, x.2.1 i⟩ : NNReal)) = 1
    apply NNReal.coe_injective
    rw [NNReal.coe_sum]
    exact x.2.2⟩

/-- A chain of the MF-set `Y` as an augmented chain of multi-degree zero. -/
def augZero {I : Type} (Y : MFSet I) (A X : Type) [TopologicalSpace X] (n : ℕ) :
    mfChain Y.toFaceIndex X n →ₗ[ℤ] augmentedChain Y A X n :=
  DirectSum.toModule ℤ (MFGen Y.toFaceIndex X n) (augmentedChain Y A X n) (fun p =>
    DirectSum.lof ℤ (AugmentedGenN Y A X n) (fun q => AugmentedOr Y A X q.1)
      ⟨⟨p.1.1, 0, fun z => p.1.2 z.1, p.1.2.continuous.comp continuous_fst⟩, by
        simp [AugmentedGen.degree, augmentedDegree, p.2]⟩)

/-- A model `Δ` of the standard simplices with its standard orientations, and a valid morphism
`Δ → Y` of MF-sets. -/
structure SimplexFrame {I : Type} (Y : MFSet I) where
  model : MFSet ℕ
  points : ∀ n, (model.toFaceIndex.obj n).space ≃ (simplexCells n).space
  strata : ∀ n, (model.toFaceIndex.obj n).S ≃o (simplexCells n).S
  cellsIso : ∀ n,
    IsCellsIso (model.toFaceIndex.obj n) (simplexCells n) (points n) (strata n)
  /-- The face identifications are the increasing ones (`IsSimplexModel`). -/
  face_eq : ∀ (n : ℕ) (s : (model.toFaceIndex.obj n).S),
    ∃ ψ : Fin (model.toFaceIndex.child n s + 1) ↪o Fin (n + 1),
      Finset.univ.map ψ.toEmbedding = (strata n s).1 ∧
      (∀ x : model.toFaceIndex.cell (model.toFaceIndex.child n s),
        (points n (model.toFaceIndex.incl n s x)).1 =
          fun j => ∑ i, if ψ i = j then (points (model.toFaceIndex.child n s) x).1 i else 0) ∧
      ∀ t : (model.toFaceIndex.obj (model.toFaceIndex.child n s)).S,
        (strata n (model.toFaceIndex.parentFace n s t)).1 =
          (strata (model.toFaceIndex.child n s) t).1.map ψ.toEmbedding
  map : model.toFaceIndex.Hom Y.toFaceIndex
  map_valid : map.Valid
  /-- The standard orientation of `Δⁿ`. -/
  orient : ∀ n, MFOr model.toFaceIndex n
  orient_point : ∃ o : Orientation (model.toFaceIndex.obj 0).carrier,
    (∀ c, o.sign c = 1) ∧ orient 0 = OrMod.gen o
  orient_face : ∀ (n : ℕ) (s : (model.toFaceIndex.obj (n + 1)).S) (j : Fin (n + 2)),
    (strata (n + 1) s).1 = Finset.univ.erase j →
      faceOr model.toFaceIndex (n + 1) s (orient (n + 1)) =
        (-1 : ℤ) ^ (j : ℕ) • orient (model.toFaceIndex.child (n + 1) s)

theorem SimplexFrame.isSimplexModel {I : Type} {Y : MFSet I} (F : SimplexFrame Y) :
    IsSimplexModel F.model.toFaceIndex :=
  ⟨F.points, F.strata, F.cellsIso, F.face_eq⟩

/-- `c` is the image of the singular simplex `σ` under the comparison of `F`. -/
def SimplexFrame.IsImage {I : Type} {Y : MFSet I} (F : SimplexFrame Y) {A S : Type}
    [TopologicalSpace S] (n : ℕ) (σ : VA.SingularIndex S n) (c : augmentedChain Y A S n) :
    Prop :=
  ∃ (f : C((F.model.toFaceIndex.obj n).space, S))
    (hn : (F.model.toFaceIndex.obj n).topDim = n),
    (∀ m, f m = (show C(↥(SimplexCategory.toTop.obj (SimplexCategory.mk n)), S) from σ)
      (simplexPoint n (F.points n m))) ∧
    c = augZero Y A S n (mfPush S F.map n
      (DirectSum.lof ℤ (MFGen F.model.toFaceIndex S n)
        (fun p => MFOr F.model.toFaceIndex p.1.1) ⟨⟨n, f⟩, hn⟩ (F.orient n)))

end ImplicitAtlas.Full.EQ
end
