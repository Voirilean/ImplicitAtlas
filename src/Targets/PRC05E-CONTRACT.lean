import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.DM.ElementaryContraction.Basic

open ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open scoped Manifold ContDiff Topology

theorem verify_PRC05E_CONTRACT (g n : ℕ) (hg : stableRange g n) (A : MarkedCurve g n)
    (K : ConnectedComponents A.curve.N) (hK : unstableRational A K) :
    ∃ (B : MarkedCurve g n) (p : A.curve.C → B.curve.C), ContractsOne A B p ∧
      Nat.card (ConnectedComponents B.curve.N) < Nat.card (ConnectedComponents A.curve.N) :=
  ImplicitAtlas.Full.DM.Impl.ElementaryContraction.contractUnstableComponent g n hg A K hK
