import Mathlib
import ImplicitAtlas.Specs.Full.GA.OrientationExistence
import ImplicitAtlas.Specs.Full.GA.RelativeExtension
import ImplicitAtlas.Specs.Full.GA.BoundaryRestriction
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeOrbit
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeNormal

/-!
# Pardon Def. 4.1.3 · the boundary comparison is independent of the boundary chart

The edge transport `viaEdge` (A.6.3) is defined through one boundary chart `(I, y)` lying over a
boundary point `x`.  `edgeOrbit` shows it does not depend on the lift of `x` to a chart with the
*same* index set, and `edgeNormal` shows it does not change on passing from `I` to a larger `J`.
Here we combine the two: given two boundary charts `(I, y)`, `(J, z)` over the same boundary point,
the footprint union axiom puts `x` in the footprint of `I ∪ J`, so both transports factor through
a chart over `I ∪ J`, and the two lifts of `x` to `I ∪ J` differ by a group element (`edgeOrbit`).
-/

open CategoryTheory TopologicalSpace

noncomputable section
namespace ImplicitAtlas.Full.GA.Impl.BoundaryExact

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]
  {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ}

/-- The graph of a footprint map is contained in the footprint: a chart lying over `x` puts `x`
in the footprint of its index set. -/
private theorem foot_mem_of (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (x : ↥A.boundary)
    {I : Finset ι} {y : (boundaryAtlas A h).charts.space I}
    (hf : Foot (boundaryAtlas A h).transitions ∅ I y ((boundaryAtlas A h).base x)) :
    (boundaryAtlas A h).base x ∈ (boundaryAtlas A h).charts.foot ∅ I := by
  obtain ⟨i, j, k⟩ := hf
  rw [← k]
  exact ((boundaryAtlas A h).transitions.psi ∅ I i ⟨y, j⟩).property

/-- Any boundary chart `(I, y)` over `x` can be replaced by a chart over a larger index set
`K ⊇ I` whose footprint contains `x`: the transport through `(I, y)` agrees with the transport
through some chart `(K, w)` over `x`. -/
private theorem viaEdge_extend (A : Atlas X ι d) (h : BoundaryRestrictionValid A)
    (O : OrientationSystem X R) (Obd : OrientationSystem ↥A.boundary R)
    (e : OrientationIdentification A R O) (he : CompatibleIdentification A R O e)
    (eb : OrientationIdentification (boundaryAtlas A h) R Obd)
    (heb : CompatibleIdentification (boundaryAtlas A h) R Obd eb)
    {I K : Finset ι} (hIK : I ⊆ K) (x : ↥A.boundary)
    (hxK : (boundaryAtlas A h).base x ∈ (boundaryAtlas A h).charts.foot ∅ K)
    (y : (boundaryAtlas A h).Regular I)
    (p : Foot (boundaryAtlas A h).transitions ∅ I y.val ((boundaryAtlas A h).base x)) :
    ∃ (w : (boundaryAtlas A h).Regular K)
      (s : Foot (boundaryAtlas A h).transitions ∅ K w.val ((boundaryAtlas A h).base x)),
      viaEdge A h O Obd e eb x I y p = viaEdge A h O Obd e eb x K w s := by
  -- a lift `a` of `x` to the chart `K`
  obtain ⟨a, ha⟩ := (boundaryAtlas A h).transitions.surj ∅ K (Finset.empty_subset K)
    ⟨(boundaryAtlas A h).base x, hxK⟩
  have hs : Foot (boundaryAtlas A h).transitions ∅ K a.val ((boundaryAtlas A h).base x) :=
    ⟨Finset.empty_subset K, a.property, congrArg Subtype.val ha⟩
  -- factor the footprint `∅ → K` through `I`
  obtain ⟨y', hr, hp'⟩ :=
    ((boundaryAtlas A h).compatible.2.1 ∅ I K (Finset.empty_subset I) hIK a.val
      ((boundaryAtlas A h).base x)).mp hs
  -- `y'` lies over `x` in chart `I`, hence is in the orbit of `y`
  obtain ⟨g, _, hact⟩ :=
    (Foot.fibre (boundaryAtlas A h).transitions (Finset.empty_subset I) p).mp hp'
  have hreg : y' ∈ (boundaryAtlas A h).charts.reg I := by
    rw [← hact]
    exact (boundaryAtlas A h).charts.reg_act I g y.val y.property
  -- the lift `a` to `K` is regular
  have hwK := ((boundaryAtlas A h).lifts I K hIK a.val y' hr hreg).1
  refine ⟨⟨a.val, hwK⟩, hs, ?_⟩
  exact (edgeOrbit A h O Obd e he eb heb x I y ⟨y', hreg⟩ p hp').trans
    (edgeNormal A h O Obd e he eb heb x I K hIK ⟨y', hreg⟩ ⟨a.val, hwK⟩ hp' hs hr)

/-- **Pardon Def. 4.1.3**: the boundary comparison `viaEdge` along (A.6.3) does not depend on the
boundary chart: through any two boundary charts `(I, y)`, `(J, z)` over the same boundary point
`x` the transports agree. -/
theorem edgeIndependent (A : Atlas X ι d) (h : BoundaryRestrictionValid A)
    (O : OrientationSystem X R) (Obd : OrientationSystem ↥A.boundary R)
    (e : OrientationIdentification A R O) (he : CompatibleIdentification A R O e)
    (eb : OrientationIdentification (boundaryAtlas A h) R Obd)
    (heb : CompatibleIdentification (boundaryAtlas A h) R Obd eb)
    (x : ↥A.boundary) (I J : Finset ι)
    (y : (boundaryAtlas A h).Regular I) (z : (boundaryAtlas A h).Regular J)
    (p : Foot (boundaryAtlas A h).transitions ∅ I y.val ((boundaryAtlas A h).base x))
    (q : Foot (boundaryAtlas A h).transitions ∅ J z.val ((boundaryAtlas A h).base x)) :
    viaEdge A h O Obd e eb x I y p = viaEdge A h O Obd e eb x J z q := by
  have hxI := foot_mem_of A h x p
  have hxJ := foot_mem_of A h x q
  -- footprint union: `x` lies in the footprint of `I ∪ J`
  have hxK : (boundaryAtlas A h).base x ∈ (boundaryAtlas A h).charts.foot ∅ (I ∪ J) :=
    (Set.ext_iff.1 ((boundaryAtlas A h).compatible.2.2.2.2.1 ∅ I J (Finset.empty_subset I)
      (Finset.empty_subset J)) ((boundaryAtlas A h).base x)).mp ⟨hxI, hxJ⟩
  have hIK : I ⊆ I ∪ J := by simp
  have hJK : J ⊆ I ∪ J := by simp
  obtain ⟨w, s, hw⟩ := viaEdge_extend A h O Obd e he eb heb hIK x hxK y p
  obtain ⟨w', s', hw'⟩ := viaEdge_extend A h O Obd e he eb heb hJK x hxK z q
  exact hw.trans ((edgeOrbit A h O Obd e he eb heb x (I ∪ J) w w' s s').trans hw'.symm)

end ImplicitAtlas.Full.GA.Impl.BoundaryExact
end
