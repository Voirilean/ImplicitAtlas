import ImplicitAtlas.Impl.Full.DM.HolomorphicFlowOrbit.ConnectedPuncture.PuncturedBall

open scoped Manifold ContDiff Topology

theorem verify_PRC05E_ORBIT_CONN_PBALL (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.ball c r \ {c}) :=
  ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.ConnectedPuncture.PuncturedBall.punctured_ball_isConnected
    c hr
