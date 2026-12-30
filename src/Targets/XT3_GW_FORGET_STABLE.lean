import ImplicitAtlas.Specs.Full.GW.ThickenedEquation
import ImplicitAtlas.Impl.Full.GW.ForgetStable.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.GW

theorem verify_XT3_GW_FORGET_STABLE
    {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W}
    {Idx : Type} (data : Idx → ThickeningDatum g n atlas J) (β : H₂ X) :
    ForgetStableStatement data β :=
  ImplicitAtlas.Full.GW.forgetStableStatement data β
