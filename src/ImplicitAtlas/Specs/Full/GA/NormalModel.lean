import ImplicitAtlas.Specs.Full.GA.StabilizerOrientation

/-! Pardon 3.1.1 (v), (ix), 3.2.1 and 4.1.3. A *local* product coordinate
over a regular footprint, with its actual restriction on the boundary.
There is no global section of the quotient and no global product chart. -/
noncomputable section
namespace ImplicitAtlas.Full.GA

variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X]
  [CompactSpace X] [T2Space X] {d : ℤ} (A : Atlas X ι d)

/-- In the regular product chart the first coordinate on the zero fibre is
the footprint itself. The second coordinate is prescribed on the entire source.
The boundary restriction records the chart used by the boundary branch of GA06. -/
structure NormalModel (I J : Finset ι) (y : A.Regular I) (z : A.Regular J) where
  projection : LocalProjection A.charts d I J z.val
  chart : PartialHomeomorph (A.Regular J) (A.Regular I × E A.lab (J \ I))
  atSource : z ∈ chart.source
  atPoint : chart z = (y, 0)
  normal : ∀ w ∈ chart.source, (chart w).2 = added A.charts I J w.val
  slice : ∀ w ∈ chart.source, w.val ∈ extraZero A.charts I J →
    Foot A.transitions I J w.val (chart w).1.val
  boundary : ∀ w ∈ chart.source, w.val ∈ A.charts.bd J ↔ (chart w).1.val ∈ A.charts.bd I
  edge : PartialHomeomorph (BoundaryRegular A J) (BoundaryRegular A I × E A.lab (J \ I))
  edgeSource : ∀ w, w ∈ edge.source ↔ w.val ∈ chart.source
  edgeTarget : ∀ v, v ∈ edge.target ↔ (v.1.val, v.2) ∈ chart.target
  edgeEq : ∀ w ∈ edge.source, ((edge w).1.val, (edge w).2) = chart w.val

/-- The local model is a statement to prove by shrinking a projection chart
and a free quotient slice. It is not an extra field imposed on the atlas. -/
def NormalModelExistence : Prop :=
  ∀ (I J : Finset ι), I ⊆ J → ∀ (y : A.Regular I) (z : A.Regular J),
    Foot A.transitions I J z.val y.val → Nonempty (NormalModel A I J y z)

end ImplicitAtlas.Full.GA
end
