import ImplicitAtlas.Impl.Full.DM.StableComponents.Basic

open ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

theorem verify_PRC05W_REDUCE_STABLE : ∀ (g n : ℕ) (A : MarkedCurve g n),
    IsStable (markedRelation g n) A → ∀ K : ConnectedComponents A.curve.N, ¬ unstableRational A K :=
  ImplicitAtlas.Full.DM.Impl.StableComponents.noUnstableRational_of_isStable
