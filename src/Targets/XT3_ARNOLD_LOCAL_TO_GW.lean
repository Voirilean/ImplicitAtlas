import ImplicitAtlas.Specs.Full.AT.ClosedSymplecticForm
import ImplicitAtlas.Impl.Full.AT.ArnoldLocalToGW.Main

open scoped Manifold
open ImplicitAtlas.Full ImplicitAtlas.Full.AT

theorem verify_XT3_ARNOLD_LOCAL_TO_GW :
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X]
    (form : LocalTwoForm E X), LocalToGW E X form :=
  @ImplicitAtlas.Full.AT.ArnoldLocalToGW.proved
