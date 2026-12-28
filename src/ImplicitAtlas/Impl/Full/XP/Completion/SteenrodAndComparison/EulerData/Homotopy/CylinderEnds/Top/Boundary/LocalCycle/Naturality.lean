import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Basic

open CategoryTheory TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.GA.Impl.ReliefStalk

noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Boundary

variable (R : Type) [CommRing R]

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Pushing a relative cycle forward preserves its class under the induced homology map. -/
theorem localCycle_cl_push {A : Set X} {B : Set Y} (f : C(X,Y)) (hf : Set.MapsTo f A B) (k : ℕ)
    (c : singularChain R X k) (h : ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel R A k c) :
    ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel R B k (push R k f c) ∧
      cl R B k (push R k f c) =
        HomologicalComplex.homologyMap (pairMap R A B f hf) k (cl R A k c) := by
  have e := pairMap_pr R A B f hf k c
  have h' : ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel R B k (push R k f c) := by
    unfold ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel
    rw [← e]
    refine (congrArg (fun g => g (pr R A k c))
      ((pairMap R A B f hf).comm k ((ComplexShape.down ℕ).next k))).trans ?_
    show (pairMap R A B f hf).f _ ((singularPair R A).d k _ (pr R A k c)) = 0
    rw [h, map_zero]
  refine ⟨h', ?_⟩
  rw [cl_of h, cl_of h', chainClass_map _ _ _ _ _ (by rw [e]; exact h')]
  congr 1
  exact e.symm

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Boundary
