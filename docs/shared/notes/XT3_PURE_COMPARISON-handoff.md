# XT3_PURE_COMPARISON 交接

父卡已拆为 `_GLUING`（A.8.1–A.8.2）、`_SHEAF`（4.3.1 前半）、`_PURITY`（4.3.1 后半）、`_CHARTS`（4.3.2）。
子卡陈述在 `src/ImplicitAtlas/Specs/Full/XP/Completion/PureComparisonParts.lean`。

`XT3_PURE_COMPARISON-drafts/` 中两份草稿均已在会话 87a1179b 的 scratch 检查通过（Lean v4.16.0）：

- `Abstract.lean`：`PureComparisonTheorem` 第 (i) 部分。`KPresheaf → HA.KComplex ℚ` 的桥加 `cech_purity_proved`。
  `cechAugmentH = augment` 直接 `rfl` 会内存爆掉（6G OOM），须逐层用 `refine_eq` / `augmentation_eq` / `relations_eq` / `coeff_eq`。
- `Assembly.lean`：假设 `AbstractStatement`、`GluingStatement`、`PartialPurityStatement`、`ChartStatement` 推出父卡目标（`assemble`）。
  文件前半是 Specs 内容的原样拷贝，接手时删掉并改为 import。

父卡接手者：把两份合进 `Impl/Full/XP/Completion/PureComparison/Basic.lean`，三个假设换成子卡的 `proved`，定义 `proved`。
