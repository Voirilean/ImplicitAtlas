import ImplicitAtlas.Specs.Full.EQ.ManifoldFaces

/-! Pardon §8.7.1, Definitions 8.7.2 and 8.7.3. The two incidence questions. -/
noncomputable section
namespace ImplicitAtlas.Full.EQ.MFSquare
open Classical

/-- Every flag of two successive facets has a unique other intermediate facet.
With no incident facet the flag family is empty, and the corresponding sum is zero. -/
noncomputable def OtherFacet : Prop :=
  ∀ (M : PLCellsData), M.IsPLCells → ∀ u s : M.S,
    M.dim u + 2 = M.topDim → M.dim s + 1 = M.topDim → u ≤ s →
    ∃! r : M.S, r ≠ s ∧ M.dim r + 1 = M.topDim ∧ u ≤ r

/-- Two distinct intermediate facets induce opposite signs on their common face.
The two lower inclusions have been put over the very same copy of that face. -/
noncomputable def Opposite : Prop :=
  ∀ {I : Type} (Y : MFSet I) (i : I) (u s r : Y.toFaceIndex.face i),
    s ≠ r → u ≤ s → u ≤ r → (Y.obj i).dim u + 2 = (Y.obj i).topDim →
    (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).topDim + 1 = (Y.toFaceIndex.obj i).topDim →
    (Y.toFaceIndex.obj (Y.toFaceIndex.child i r)).topDim + 1 = (Y.toFaceIndex.obj i).topDim →
    ∀ (t : Y.toFaceIndex.face (Y.child i s)) (v : Y.toFaceIndex.face (Y.child i r))
      (a : Y.toFaceIndex.cell (Y.child i u) → Y.toFaceIndex.cell (Y.child i s))
      (b : Y.toFaceIndex.cell (Y.child i u) → Y.toFaceIndex.cell (Y.child i r)),
    (∃ σ, IsFaceIdentification (Y.obj (Y.child i s)) (Y.obj (Y.child i u)) t a σ) →
    (∃ σ, IsFaceIdentification (Y.obj (Y.child i r)) (Y.obj (Y.child i u)) v b σ) →
    (∀ x, Y.incl i s (a x) = Y.incl i u x) →
    (∀ x, Y.incl i r (b x) = Y.incl i u x) →
    ∀ (o : Orientation (Y.obj i).carrier)
      (os : Orientation (Y.obj (Y.child i s)).carrier)
      (or' : Orientation (Y.obj (Y.child i r)).carrier)
      (p q : Orientation (Y.obj (Y.child i u)).carrier),
    IsFaceOrientation (Y.incl i s) o os → IsFaceOrientation (Y.incl i r) o or' →
    IsFaceOrientation a os p → IsFaceOrientation b or' q → q = -p

end ImplicitAtlas.Full.EQ.MFSquare
