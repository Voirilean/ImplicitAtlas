import ImplicitAtlas.Specs.Full.GW.MarkedNodes
import ImplicitAtlas.Impl.Full.GW.ArithmeticGenus.Basic

/-- Pardon Def. 9.1.1 · 连通结点曲线的算术亏格非负 -/
theorem verify_GW_ARITH_GENUS :
    ImplicitAtlas.Full.GW.ArithmeticGenusNonnegStatement :=
  @ImplicitAtlas.Impl.Full.GW.ArithmeticGenus.Basic.proved
