import ImplicitAtlas.Impl.Full.GW.TamePath.Smooth

/-! Pardon §9.1, Lemma 9.3.2: tame almost complex structures are path connected. -/

namespace ImplicitAtlas.Impl.Full.GW.TamePath.Basic

theorem proved {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [ChartedSpace E X] (M : ImplicitAtlas.Full.GW.ClosedSymplectic E X) :
    ImplicitAtlas.Full.GW.TamePathStatement (M := M) :=
  ImplicitAtlas.Impl.Full.GW.TamePath.Smooth.proved M

end ImplicitAtlas.Impl.Full.GW.TamePath.Basic
