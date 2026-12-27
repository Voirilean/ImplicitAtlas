import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.AugEnlarge.GoodConvex
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.AugEnlarge.GoodMax
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.AugEnlarge.GoodTwoOfThree
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.AugEnlarge.GoodRestrict

noncomputable section

open CategoryTheory
open ImplicitAtlas.Full

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso

/-- Bundle of the four conclusions on good index sets at a point. -/
theorem good_vertex_bundle :
  (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
      (A : ImplicitAtlas.Full.GA.Atlas X ι d) {x : X} {I J K : Finset ι},
      I ⊆ J → J ⊆ K →
      ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Good A x I →
      ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Good A x K →
      ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Good A x J) ∧
    (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {R : Type} [CommRing R] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
      (A : ImplicitAtlas.Full.GA.Atlas X ι d) (hU : ImplicitAtlas.Full.GA.UnitsAt A.lab R) (x : X),
      ∃ M : Finset ι,
        ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Good A x M ∧
        (∀ I : Finset ι, ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Good A x I → I ⊆ M) ∧
        ImplicitAtlas.Full.HA.isQuasiIso
          (ImplicitAtlas.Full.HA.vertexIncl
            (ImplicitAtlas.Full.VA.relDiagram A R hU ⟨{x}, isCompact_singleton⟩) M)) ∧
    (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {R : Type} [CommRing R] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
      (A : ImplicitAtlas.Full.GA.Atlas X ι d) (hU : ImplicitAtlas.Full.GA.UnitsAt A.lab R) (x : X)
      {a b : Finset ι},
      a ⊆ b →
      ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Good A x a →
      ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Good A x b →
      ImplicitAtlas.Full.HA.isQuasiIso
        (ImplicitAtlas.Full.HA.vertexIncl
          (ImplicitAtlas.Full.VA.relDiagram A R hU ⟨{x}, isCompact_singleton⟩) b) →
      ImplicitAtlas.Full.HA.isQuasiIso
        (ImplicitAtlas.Full.HA.vertexIncl
          (ImplicitAtlas.Full.VA.relDiagram A R hU ⟨{x}, isCompact_singleton⟩) a)) ∧
    (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
      (A : ImplicitAtlas.Full.GA.Atlas X ι d) (S : Set ι) [Fintype ↥S]
      (g : ImplicitAtlas.Full.GA.RestrictionValid A S) (x : X) (I : Finset ↥S),
      x ∈ (A.restrict S g).regularImage I ↔
        x ∈ A.regularImage (ImplicitAtlas.Full.GA.upSet S I)) :=
  ⟨GoodConvex.good_convex, GoodMax.good_max, GoodTwoOfThree.good_two_of_three,
    GoodRestrict.regularImage_restrict_iff⟩

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso

end
