import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares.Points

/-!
# The product at a boundary point of the slice

The boundary atlas turns a boundary point into an interior one, and the order swap identifies the
two boundary slices.
-/

noncomputable section

open CategoryTheory TopologicalSpace
open ImplicitAtlas ImplicitAtlas.Full
open scoped TensorProduct

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 4000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares

open ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk
open ImplicitAtlas.Full.GA.Impl.BoundaryExact (edgeSwap edgeSwapMap regDim_boundaryAtlas)

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}

/-- The top local homology of the boundary slice at a boundary point is the product. -/
theorem boundary_cross_bij (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (hb : GA.BoundaryRestrictionValid A) (u : GA.NormalProductLaws A R) (I : Finset ι)
    (y : GA.BoundaryRegular A I) :
    Function.Bijective (HA.pointCross R u.leibniz y (0 : GA.E A.lab (Finset.univ \ I))
      (GA.regDim A I - 1) (GA.dimE A.lab (Finset.univ \ I))) := by
  -- instance search for `T2Space` loops under these imports, so separate by balls
  haveI : ∀ a : ↥(Finset.univ \ I), T2Space (A.lab.E a.val) := fun a => by
    refine ⟨fun x y hxy => ?_⟩
    have h0 : 0 < dist x y := dist_pos.2 hxy
    exact ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2), Metric.isOpen_ball,
      Metric.isOpen_ball, Metric.mem_ball_self (by linarith), Metric.mem_ball_self (by linarith),
      Metric.ball_disjoint_ball (by linarith)⟩
  haveI : T2Space (GA.E A.lab (Finset.univ \ I)) := Pi.t2Space
  have ub : GA.NormalProductLaws (GA.boundaryAtlas A hb) R :=
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.normalProductLaws
      ι ↥A.boundary (d - 1) (GA.boundaryAtlas A hb) R
  have h2 : Function.Bijective (HA.pointCross R u.leibniz (edgeSwap A hb I y)
      (0 : GA.E A.lab (Finset.univ \ I))
      (GA.regDim (GA.boundaryAtlas A hb) I) (GA.dimE A.lab (Finset.univ \ I))) :=
    DiagPoint.cross_bij (GA.boundaryAtlas A hb) R I ub (edgeSwap A hb I y) (fun h => h)
  rw [show GA.regDim (GA.boundaryAtlas A hb) I = GA.regDim A I - 1 from
    regDim_boundaryAtlas A hb I] at h2
  exact (ImplicitAtlas.Full.HA.Impl.LocalCross.pointCross_bijective_iff R u.leibniz y
    (0 : GA.E A.lab (Finset.univ \ I)) (edgeSwap A hb I y)
    (0 : GA.E A.lab (Finset.univ \ I)) (edgeSwapMap A hb I) (ContinuousMap.id _)
    (edgeSwap A hb I).isOpenEmbedding Topology.IsOpenEmbedding.id rfl rfl _ _).2 h2

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares
end
