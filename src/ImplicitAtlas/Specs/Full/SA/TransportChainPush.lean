import Mathlib
import ImplicitAtlas.Specs.Full.SA.TransportChainPushDef
import ImplicitAtlas.Impl.Full.SA.TransportChainPush.BoundaryKept
import ImplicitAtlas.Impl.Full.SA.TransportChainPush.Boundary
import ImplicitAtlas.Impl.Full.SA.TransportChainPush.ChainMap

/-!
# Pardon Def. A.9.11 · 推前链映射 `transportChainMap`（汇点模块）

SA04TB 的汇点模块：只汇集已经集成的部分，不含新的定义或证明。

* 数据定义（`ImplicitAtlas.Specs.Full.SA.TransportChainPushDef`）：`transportPushCoefficient`、
  `transportPush`、`transportChainMapDegree`、`transportChainMap`。
* 坐标公式与碰撞面为零（`Impl.Full.SA.TransportChainPush.BoundaryKept`）：
  `transportPush_kept`、`transportPush_collapsed`。
* 与边缘相容（`Impl.Full.SA.TransportChainPush.Boundary`）：`transportPush_boundary`。
* 链映射的坐标公式、恒等、复合与顶点相等性（`Impl.Full.SA.TransportChainPush.ChainMap`）：
  `transportChainMap_f`、`transportChainMap_id`、`transportChainMap_comp`、
  `transportChainMap_agree`。
-/
