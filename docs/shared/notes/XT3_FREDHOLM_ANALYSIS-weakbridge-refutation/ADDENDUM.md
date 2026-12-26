# 起草修复卡时的补充发现（2026-12-26）

1. **结点/标记点/交点（纸面）**：`IsPointValue` 只由图卡代表元决定，落在挖掉圆盘内部的点没有确定的值。
   因此 `ConstrainedRowsExist` 对任意有限结点族为假；只把四处等式改到 `puncturedTarget` 不够，
   还要限定这些点在 `coreSurf` 内。
2. **`FloerGluingFormula` 的 Koszul 号（`SignCheck.lean`，job `5bbd2d77-88fa-402f-85c6-d38ddf31495c`，PASSED）**：
   `(-1)^(n₁·dim K₂)` 依赖稳定化；`DetFrame.pair` 的约定 `(-1)^((dim K₁ + n₁)·n₂)` 一致。
   `SignCheck` 照抄公式体、把算子换成 `0 : PUnit → PUnit`；Floer 数据上的矛盾用零列扩张，是纸面论证。
3. **粘合自然性/结合性（纸面）**：对任意颈长、与预粘合无关的 glued datum 全称量化，强于 FH93。

修法见维护卡 `FIX_EL_FREDHOLM_PUNCTURED` 的描述。
