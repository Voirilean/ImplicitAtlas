import ImplicitAtlas.Impl.Full.DM.ForgetReduction.Basic

open ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

theorem verify_PRC05W_REDUCE_CORE
    (H : ∀ (g n : ℕ) (A : MarkedCurve g n), IsStable (markedRelation g n) A →
      ∀ K : ConnectedComponents A.curve.N, ¬ unstableRational A K) :
    SingleForgetReduction :=
  ImplicitAtlas.Full.DM.Impl.ForgetReduction.singleForgetReduction_of_noUnstable H
