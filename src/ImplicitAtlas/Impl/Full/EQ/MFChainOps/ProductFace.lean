import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Basic

/-!
# The codimension-one faces of a product and their orientations

The statement `ProductFaceWellPosed` below is **not proved here**.  It is used only as an explicit
premise of the compatibility of the external product with the vertical differential
(`External.lean`); no definition depends on it.

It does not follow formally from `FaceOrientationWellPosed` and `ProductOrientationWellPosed`: one
has to compare product ball charts with face charts at generic points.

Conventions of `Specs/Full/EQ/ManifoldFaces.lean`: the face orientation is "outward normal first"
(`facetSign j b` is `(-1)^j` on `x_j = 1` and `(-1)^(j+1)` on `x_j = 0`), and the product
orientation is measured against the charts `c₁ × c₂` in this order.  Hence on `∂M × M'` there is
no sign, and on `M × ∂M'` the outward normal has to move past the coordinates of `M`, which gives
`(-1)^(dim M)`.  Check on `M = M' = [0,1]`, with both standard orientations (the four edges of the
square, `facetSign` of the square on the left, the product formula on the right):

* `x = 1`: `+1`, and `ε(pt₁) · ε(M') = (+1)(+1)`;
* `x = 0`: `-1`, and `ε(pt₀) · ε(M') = (-1)(+1)`;
* `y = 1`: `-1`, and `(-1)^1 · ε(M) · ε(pt₁) = -(+1)(+1)`;
* `y = 0`: `+1`, and `(-1)^1 · ε(M) · ε(pt₀) = -(+1)(-1)`.

At the corner `(1,1)` the two iterated face orientations (through `x = 1` and through `y = 1`)
are `+1` and `-1`, as needed for `∂² = 0`.
-/

open Set

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFChainOps

/-- The dimension of the member identified with a face is the dimension of the face. -/
theorem topDim_child {I : Type} (Y : MFSet I) (i : I) (s : Y.toFaceIndex.face i) :
    (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).topDim = (Y.toFaceIndex.obj i).dim s := by
  obtain ⟨-, -, ⟨e, he⟩, -, hdim, -, -⟩ := Y.valid.2 i s
  have hc := (Y.valid.1 (Y.toFaceIndex.child i s)).2.2.2.1
  have htop : (e (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).top :
      (Y.toFaceIndex.obj i).S) = s := by
    refine le_antisymm (e _).2 ?_
    have h := e.monotone (hc (e.symm ⟨s, le_rfl⟩))
    rw [e.apply_symm_apply] at h
    exact h
  rw [he] at htop
  show (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).dim _ = _
  rw [← hdim, htop]

/-- A codimension-one face of `M_i × M'_{i'}` is a codimension-one face of one factor times the
whole other factor. -/
def ProductFaceDim : Prop :=
  ∀ {I I' : Type} (Y : MFSet I) (Y' : MFSet I') (i : I) (i' : I')
    (s : Y.toFaceIndex.face i) (s' : Y'.toFaceIndex.face i'),
    (Y.toFaceIndex.obj i).dim s + (Y'.toFaceIndex.obj i').dim s' + 1 =
        (Y.toFaceIndex.obj i).topDim + (Y'.toFaceIndex.obj i').topDim →
      ((Y.toFaceIndex.obj i).dim s + 1 = (Y.toFaceIndex.obj i).topDim ∧
          s' = (Y'.toFaceIndex.obj i').top) ∨
        (s = (Y.toFaceIndex.obj i).top ∧
          (Y'.toFaceIndex.obj i').dim s' + 1 = (Y'.toFaceIndex.obj i').topDim)

/-- On the face `∂M × M'` the orientation induced by the product orientation is the product of
the orientation induced on `∂M` with that of `M'`. -/
def ProductFaceOrientationLeft : Prop :=
  ∀ {I I' : Type} (Y : MFSet I) (Y' : MFSet I') (i : I) (i' : I') (s : Y.toFaceIndex.face i),
    (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).topDim + 1 = (Y.toFaceIndex.obj i).topDim →
    ∀ (ε : Orientation (Y.toFaceIndex.obj i).carrier)
      (ε' : Orientation (Y'.toFaceIndex.obj i').carrier)
      (εs : Orientation (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).carrier)
      (εp : Orientation ((Y.toFaceIndex.obj i).prod (Y'.toFaceIndex.obj i')).carrier)
      (η : Orientation ((Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).prod
        (Y'.toFaceIndex.obj i')).carrier),
      IsFaceOrientation (Y.toFaceIndex.incl i s) ε εs →
      IsProductOrientation ε ε' εp → IsProductOrientation εs ε' η →
      IsFaceOrientation (M := (Y.toFaceIndex.obj i).prod (Y'.toFaceIndex.obj i'))
        (M' := (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).prod (Y'.toFaceIndex.obj i'))
        (fun x => (Y.toFaceIndex.incl i s x.1, x.2)) εp η

/-- On the face `M × ∂M'` the induced orientation is `(-1)^(dim M)` times the product of the
orientation of `M` with that induced on `∂M'`. -/
def ProductFaceOrientationRight : Prop :=
  ∀ {I I' : Type} (Y : MFSet I) (Y' : MFSet I') (i : I) (i' : I') (s' : Y'.toFaceIndex.face i'),
    (Y'.toFaceIndex.obj (Y'.toFaceIndex.child i' s')).topDim + 1 =
      (Y'.toFaceIndex.obj i').topDim →
    ∀ (ε : Orientation (Y.toFaceIndex.obj i).carrier)
      (ε' : Orientation (Y'.toFaceIndex.obj i').carrier)
      (εs : Orientation (Y'.toFaceIndex.obj (Y'.toFaceIndex.child i' s')).carrier)
      (εp : Orientation ((Y.toFaceIndex.obj i).prod (Y'.toFaceIndex.obj i')).carrier)
      (η : Orientation ((Y.toFaceIndex.obj i).prod
        (Y'.toFaceIndex.obj (Y'.toFaceIndex.child i' s'))).carrier),
      IsFaceOrientation (Y'.toFaceIndex.incl i' s') ε' εs →
      IsProductOrientation ε ε' εp → IsProductOrientation ε εs η →
      IsFaceOrientation (M := (Y.toFaceIndex.obj i).prod (Y'.toFaceIndex.obj i'))
        (M' := (Y.toFaceIndex.obj i).prod (Y'.toFaceIndex.obj (Y'.toFaceIndex.child i' s')))
        (fun x => (x.1, Y'.toFaceIndex.incl i' s' x.2)) εp
        (if Even (Y.toFaceIndex.obj i).topDim then η else -η)

/-- The faces of products of members of MF-sets and their orientations. -/
def ProductFaceWellPosed : Prop :=
  ProductFaceDim ∧ ProductFaceOrientationLeft ∧ ProductFaceOrientationRight

end ImplicitAtlas.Full.EQ.MFChainOps

end
