import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.Naturality.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

/-- §5.2 提升不变性：自然性、可加性、不交并 -/
theorem verify_XT3_STEENROD_NATURALITY :
    (∀ (R : Type) [CommRing R] {X X' : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [TopologicalSpace X'] [CompactSpace X'] [T2Space X'] {ι ι' : Type} [DecidableEq ι]
      [Fintype ι] [DecidableEq ι'] [Fintype ι'] {d : ℤ} (A : GA.Atlas X ι d) (A' : GA.Atlas X' ι' d)
      (h : GA.UnitsAt A.lab R) (h' : GA.UnitsAt A'.lab R) (O : GA.OrientationSystem X R)
      (O' : GA.OrientationSystem X' R) [CompactSpace ↥A.boundary] [CompactSpace ↥A'.boundary]
      (I : VirtualInput A R h O) (I' : VirtualInput A' R h' O') (W : VirtualResolution I)
      (W' : VirtualResolution I'), ClassNaturalityStatement W W') ∧
      (∀ (R : Type) [CommRing R] {X X' X'' : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [TopologicalSpace X'] [CompactSpace X'] [T2Space X'] [TopologicalSpace X''] [CompactSpace X'']
      [T2Space X''] {ι ι' ι'' : Type} [DecidableEq ι] [Fintype ι] [DecidableEq ι'] [Fintype ι']
      [DecidableEq ι''] [Fintype ι''] {d : ℤ} (A : GA.Atlas X ι d) (A' : GA.Atlas X' ι' d)
      (A'' : GA.Atlas X'' ι'' d) (h : GA.UnitsAt A.lab R) (h' : GA.UnitsAt A'.lab R)
      (h'' : GA.UnitsAt A''.lab R) (O : GA.OrientationSystem X R) (O' : GA.OrientationSystem X' R)
      (O'' : GA.OrientationSystem X'' R) [CompactSpace ↥A.boundary] [CompactSpace ↥A'.boundary]
      [CompactSpace ↥A''.boundary] (I : VirtualInput A R h O) (I' : VirtualInput A' R h' O')
      (I'' : VirtualInput A'' R h'' O'') (W : VirtualResolution I) (W' : VirtualResolution I')
      (W'' : VirtualResolution I''), ClassAdditivityStatement W W' W'') ∧
      DisjointUnionVirtualStatement ℚ :=
  ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.Naturality.proved
