import ImplicitAtlas.Specs.Full.VA.EquivariantDeformation
import ImplicitAtlas.Specs.Full.HA.RelativeDuality
import ImplicitAtlas.Impl.Full.VA.DeformationCharts.Basic

open CategoryTheory Opposite TopologicalSpace ImplicitAtlas.Full

theorem verify_XT3_ABSOLUTE_RELATIVE_MANIFOLD :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (I J : Finset ι), I ⊆ J → ∀ (n : ℕ) [NeZero n],
      (n : ℤ) = d + (GA.dimE A.lab Finset.univ : ℤ) + (I.card : ℤ) →
      ∃ c : ChartedSpace (EuclideanHalfSpace n) ↥(VA.deform A I J),
        letI := c
        HA.boundaryPoints n ↥(VA.deform A I J) =
          VA.boundaryPart A I J ∪ ⋃ α ∈ I, VA.face A I J α ∧
        HA.IsTameBoundarySubmanifold n ↥(VA.deform A I J) (VA.boundaryPart A I J) :=
  ImplicitAtlas.Impl.Full.VA.DeformationCharts.proved
