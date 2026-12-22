import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeExtension

/-! Pardon, Definition 4.1.3 and Remark 4.4.1. The normal factor stays on
the right on both sides of the boundary comparison. -/
noncomputable section
namespace ImplicitAtlas.Full.GA.Impl.BoundaryExact

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]
  {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ}

/-- Read the comparison in the extension direction, from the smaller chart to the larger. -/
private theorem extendIdentification {A : Atlas X ι d} {O : OrientationSystem X R}
    {e : OrientationIdentification A R O} (he : CompatibleIdentification A R O e)
    (u : NormalComparisonLaws A R) {I J : Finset ι} (hIJ : I ⊆ J) (x : X)
    (y : A.Regular I) (z : A.Regular J)
    (p : Foot A.transitions ∅ I y.val (A.base x)) (q : Foot A.transitions ∅ J z.val (A.base x))
    (r : Foot A.transitions I J z.val y.val) (c : NormalModel A I J y z) (v : O.fiber x) :
    normalExtension A R u.toNormalProductLaws I J hIJ y z r c (e I x y p v) =
      e J x z q v := by
  let t := NormalComparison A R u I J hIJ y z r c
  apply t.injective
  exact (t.apply_symm_apply _).trans (DFunLike.congr_fun (he.compare u hIJ x y z r q c) v)

/-- The defining square for transport through one chart, in the chart's Hom line. -/
private theorem identifyViaEdge (A : Atlas X ι d) (h : BoundaryRestrictionValid A)
    (O : OrientationSystem X R) (Obd : OrientationSystem ↥A.boundary R)
    (e : OrientationIdentification A R O) (eb : OrientationIdentification (boundaryAtlas A h) R Obd)
    (x : ↥A.boundary) (I : Finset ι) (y : (boundaryAtlas A h).Regular I)
    (p : Foot (boundaryAtlas A h).transitions ∅ I y.val ((boundaryAtlas A h).base x))
    (pA : Foot A.transitions ∅ I y.val.val (A.base x.val)) (v : O.fiber x.val) :
    eb I x y p (viaEdge A h O Obd e eb x I y p v) =
      (edgeLine A h R I y).toLinearMap ∘ₗ e I x.val ⟨y.val.val, y.property⟩ pA v := by
  exact (eb I x y p).apply_symm_apply
    (LinearEquiv.arrowCongr (LinearEquiv.refl R (ObsLine A.lab I R)) (edgeLine A h R I y)
      (e I x.val ⟨y.val.val, y.property⟩ pA v))

/-- Restricting a virtual orientation to the boundary commutes with passing
from I to J along the footprint. Both normal models use the same added factor. -/
theorem edgeNormal
    (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (O : OrientationSystem X R)
    (Obd : OrientationSystem ↥A.boundary R) (e : OrientationIdentification A R O)
    (he : CompatibleIdentification A R O e)
    (eb : OrientationIdentification (boundaryAtlas A h) R Obd)
    (heb : CompatibleIdentification (boundaryAtlas A h) R Obd eb)
    (x : ↥A.boundary) (I J : Finset ι) (hIJ : I ⊆ J)
    (y : (boundaryAtlas A h).Regular I) (z : (boundaryAtlas A h).Regular J)
    (p : Foot (boundaryAtlas A h).transitions ∅ I y.val ((boundaryAtlas A h).base x))
    (q : Foot (boundaryAtlas A h).transitions ∅ J z.val ((boundaryAtlas A h).base x))
    (r : Foot (boundaryAtlas A h).transitions I J z.val y.val) :
    viaEdge A h O Obd e eb x I y p =
      viaEdge A h O Obd e eb x J z q := by
  let yA : A.Regular I := ⟨y.val.val, y.property⟩
  let zA : A.Regular J := ⟨z.val.val, z.property⟩
  have pA : Foot A.transitions ∅ I yA.val (A.base x.val) := by
    obtain ⟨i, j, k⟩ := p
    exact ⟨i, j, congrArg Subtype.val k⟩
  have qA : Foot A.transitions ∅ J zA.val (A.base x.val) := by
    obtain ⟨i, j, k⟩ := q
    exact ⟨i, j, congrArg Subtype.val k⟩
  have rA : Foot A.transitions I J zA.val yA.val := by
    obtain ⟨i, j, k⟩ := r
    exact ⟨i, j, congrArg Subtype.val k⟩
  obtain ⟨u, models, _⟩ := he.2.2
  obtain ⟨ub, _⟩ := heb.2.2
  obtain ⟨c⟩ := models I J hIJ yA zA rA
  obtain ⟨cb, square⟩ := extensionSquare A h I J hIJ y z r c
    u.toNormalProductLaws ub.toNormalProductLaws rA
  apply LinearEquiv.ext
  intro v
  apply (eb J x z q).injective
  rw [← extendIdentification heb ub hIJ x y z p q r cb (viaEdge A h O Obd e eb x I y p v),
    identifyViaEdge A h O Obd e eb x I y p pA v,
    identifyViaEdge A h O Obd e eb x J z q qA v,
    ← extendIdentification he u hIJ x.val yA zA pA qA rA c v]
  exact (square _).symm

end ImplicitAtlas.Full.GA.Impl.BoundaryExact
end
