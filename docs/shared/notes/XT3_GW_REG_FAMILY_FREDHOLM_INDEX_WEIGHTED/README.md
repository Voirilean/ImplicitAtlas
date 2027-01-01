# XT3_GW_REG_FAMILY_FREDHOLM_INDEX_WEIGHTED：拆分草稿

**未编译，仅供参考。** 本目录的 Lean 文件没有经过任何编译；引理名、类型类实例、证明步骤都可能有错。五条子命题的陈述审读过一遍，但审读不能代替编译。用不用、改不改由领卡的人决定。

原文：Pardon, arXiv:1309.2370v6, §B.4、§B.5。

## 结构

公共定义和五条陈述在 `WeightedModelSpec.lean`。归约定理 `nearbyFredholm_of_parts` 由五条陈述推出 `∀ I g w, g.Good → w.Good → ∀ᶠ p in 𝓝 0, IsFredholmOperator (w.f p).D`（即 `FredholmParts.Index.NearbyFredholm` 展开后的内容）。五张子卡互不依赖。

## 子卡说明

### CHARTS（`ChartsStatement`）
在节点纤维的正规化上造出坐标卡、源丛与靶丛的转移矩阵和端几何（`ModelAtlas`）。节点两个原像处的圆盘卡由 `cyl ∘ endToDisc⁻¹` 经可去奇点定理延拓得到；颈卡同样由 `cyl` 给出。不依赖 `w`。

### OPERATOR（`OperatorStatement`）
对任给的 `ModelAtlas` 给出 `ModelOps`，并证明 `IsLinearization` 与 `Admissible`。
`O.core` **不能另选**：当中心标记点落在正则部分时（`p` 近 0 恒成立），`IsLinearization` 在各卡的 target 上唯一确定它的作用。节点卡里定义域复结构是标准的，`tube.pt` 与 `J` 交换使主部成为常矩阵，所以端算子首项恰好等于极限；零阶项在圆盘卡里有界，换到柱面后按 `e^{-s}` 衰减。

### SPACES_X（`SpacesXStatement`）
造 Fredholm 映射 `S : frozen → Xs`，代表元为 `srcRep`。分析量最大；节点值、加权余项、两个原像的匹配和尖端只涉及有限多个条件。

### SPACES_H（`SpacesHStatement`）
造 Fredholm 映射 `T : H → Xt`，代表元为 `tgtRep`。只涉及各卡与柱面坐标之间的范数比较。

### IDENTITY（`IdentityStatement`）
对 `ξ ∈ frozen` 证明 `(srcRep (fld ξ), tgtRep (form (D ξ)))` 是弱像。

- 标记点沿 `frozen` **完全不移动**（不只是二阶小量，不需要隐函数定理）：`ξ` 在中心标记点处取零，`Tube.Good` 给出 `exp x 0 = x`，所以中心标记点对 `s • ξ` 仍满足定义域里的条件，由定义域中的唯一性得 `pts p (s • ξ) = pts p 0`（`Constraint.lean` 的 `pts_smul_eq`）。系数部分为零，故参数也不变。
- 于是 `ResidueAt p (s • ξ)` 的右端就是 `residualAt`，对 `s` 在 0 处求导：左端由 `EquationAt` 第四条给出 `form (D ξ)`，右端由 `IsLinearization` 给出核心算子。
- `hx` 从 `ResidueAt p 0` 取（`Embedded` 给出 `0 ∈ dom p`）。
- 节点卡中心处场不必是 C²：先对截面做截断，再用一阶算子的局部性。

## 文件和编译顺序

1. `WeightedModelSpec.lean` → `src/ImplicitAtlas/Specs/Full/GW/AtlasFredholmWeightedModel.lean`。**先单独编这一个**。
2. `Transfer.lean` → `Constraint.lean` → `Model.lean` → `WeightedReduction.lean`，放在 `Impl/Full/GW/AtlasRegularity/GeometricFamily/Fredholm/NearbyIndex/Weighted/`。`Model.lean` import `Weighted.Constraint`，`WeightedReduction.lean` import `Weighted.Model`，文件名按此保持。
3. 全部通过后再提交拆卡。

## 风险：`ModelAtlas` 字段是否够用

`OperatorStatement`、`SpacesXStatement`、`SpacesHStatement`、`IdentityStatement` 都是对**任意** `ModelAtlas` 陈述的（子卡之间不能依赖，只能这样写），所以它们的证明只能用结构里写明的字段，用不到 `CHARTS` 的具体构造。字段是否足够证明这四条，**还没有逐条验证**。发现缺字段时需要把它加进公共定义（同时 `CHARTS` 要多证一条），这会改动命题，应在拆卡前处理好；建议拆卡前对每条子命题先走一遍证明思路。

## 编译时的通用坑

- 用到 `R.Xs`、`R.Xt` 的文件都要加 `attribute [local instance] CylindricalFredholmRealization.normedS CylindricalFredholmRealization.spaceS CylindricalFredholmRealization.completeS CylindricalFredholmRealization.normedT CylindricalFredholmRealization.spaceT CylindricalFredholmRealization.completeT`。
- 当前 Mathlib 版本没有 `PiLp.norm_apply_le`（可用 `EuclideanSpace.norm_eq` 加 `Real.abs_le_sqrt` 和 `Finset.single_le_sum` 现证）。
- 对连续线性映射的算子范数 `rw [norm_smul]` 可能失败，改用 `ContinuousLinearMap.opNorm_smul_le`。
- `FiniteDimensional.proper ℝ _` 可能导致类型类超时，改用 `FiniteDimensional.proper_real _`。
- 检查结果的摘要只显示日志末尾，要看全部错误得在完整作业日志里搜 `error:`。
