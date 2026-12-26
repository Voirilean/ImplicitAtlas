import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.Naturality.Class
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.Naturality.Union

/-!
# Lifting invariance of the virtual class (§5.2): naturality, additivity, disjoint union

* `class_naturality` and `class_additivity` (`Class.lean`): the trace on cycles of degree zero
  extends to all cochains of degree zero, which turns both statements into explicit chain
  homotopies.
* `disjoint_union` (`Union.lean`): relative singular chains split along the two open-closed
  pieces, the splitting survives the fixed chains and the total complex, and (4.2.12) is the sum.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.Naturality

theorem proved :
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
      DisjointUnionVirtualStatement ℚ := by
  refine ⟨?_, ?_, ?_⟩
  · intros
    exact class_naturality _ _
  · intros
    exact class_additivity _ _ _
  · intro ι _ _ d lab X Y _ _ _ _ _ _ P Q hP hQ hU h
    exact disjoint_union ℚ ι d lab X Y P Q hP hQ hU h

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.Naturality
end
