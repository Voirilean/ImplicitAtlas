import ImplicitAtlas.Specs.Full.GW.MarkedNodes
import ImplicitAtlas.Impl.Full.GW.IsoLift.Basic

/-- Pardon Def. 9.1.1、§B.1 · 带标记结点曲线同构的正规化提升唯一 -/
theorem verify_GW_ISO_LIFT :
    ImplicitAtlas.Full.GW.IsoLiftUniqueStatement :=
  @ImplicitAtlas.Impl.Full.GW.IsoLift.Basic.proved
