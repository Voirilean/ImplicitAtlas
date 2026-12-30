import ImplicitAtlas.Specs.Full.HF.StableTrajectories
import ImplicitAtlas.Specs.Full.HF.CappedOrbits
import ImplicitAtlas.Impl.Full.HF.CapGroupComparison.Main

set_option synthInstance.maxHeartbeats 200000

noncomputable section

open scoped Classical Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.HF

theorem verify_HF_CAP_GROUP_COMPARISON :
  ∀ (X : Type) [TopologicalSpace X] [PathConnectedSpace X] (D : DiskChain) (x : X),
    ∃ e : capChangeGroup X ≃+ sphereGroup D x,
      ∀ (γ : LoopCircle → X) (u v : Cap γ) (T : TriangleChart) (a : capChangeGroup X),
        gluedClass D v u = (e a).val ↔
          (QuotientAddGroup.mk (triangleCap T v).chain -
              QuotientAddGroup.mk (triangleCap T u).chain :
            AN.FloerCap.Chains X ⧸ AN.FloerCap.boundaries X) = a.val :=
  ImplicitAtlas.Full.HF.CapGroup.exists_capGroupEquiv

end
