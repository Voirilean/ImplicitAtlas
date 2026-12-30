import ImplicitAtlas.Specs.Full.AT.ArnoldStatement
import ImplicitAtlas.Impl.Full.AT.ArnoldBridgeFlow.Main

open scoped Manifold
open ImplicitAtlas.Full ImplicitAtlas.Full.AT

theorem verify_XT3_ARNOLD_BRIDGE_FLOW :
  ArnoldInputBridge ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (X : Type) [TopologicalSpace X] [ChartedSpace E X]
      (form : LocalTwoForm E X) (H : ℝ → X → ℝ),
      hamiltonFlowExistsUnique E form H :=
  @ImplicitAtlas.Full.AT.ArnoldBridgeFlow.proved
