# XT3_FLOER_RESOLUTION 陈述为假

## 原因
`FA.ResolutionFundamentalData.fundamental_to_one` 对所有三元组 `t` 量化，没有 `Supp t` 前提。
`FlowTriple` 只要求 `0 < n ∨ a(p) < a(q)`，所以 `n ≥ 1` 时总有三元组；`t` 不在支集时
`augmented_isZero_of_not_supp` 给出障碍复形为零，于是 `fundamentalCycle t = 0`，取 `w = 0` 得
`constIso t 1 = [[E]] 0 = 0`，即 `R` 中 `1 = 0`。同一结构里 `fundamentalCycle_eq`、`topVectorCycle`、
`coneIso`、`pair_class` 都带 `Supp t`，只有这一字段漏了。

## 反例（已编译通过）
`Counterexample.lean`：`X` 单点，一个生成元（次数、作用量 0），`H = PUnit`，所有流空间为空，
`R = ℤ`，`n = 1`。定理 `refutes` 证明目标陈述的否定。

## 影响
- `FA.FloerTheory` 第一个合取项为假，因此 `XT3_FLOER_THEORY` 与依赖本卡的 `XT3_FLOER_KAN` 无法按现陈述完成。
- `EQ.MFAugmentedResolutionCell.fundamental_to_one`（`Specs/Full/EQ/LocalizationStatement.lean`）
  有同样的缺失前提。

## 建议修复
两处字段加前提 `(h : pullbackDiagram.toFlowCategoryDiagram.X.Supp t)`：
```lean
fundamental_to_one : ∀ (t) (h : pullbackDiagram.toFlowCategoryDiagram.X.Supp t) (w), ... 
```
只验证过：上述反例依赖的矛盾在加前提后消失。非退化情形下其余字段是否可满足，未检查。

## 修复后拆卡时需要注意
- 库里没有下列任何一项的构造：拉回三元组（Rem. 7.5.4 / `PullbackIdentification`）、
  余纤维替换的存在性（`cofibrant_replacement_exists_stmt`）、§7.3 的增广数据与 `s_*`
  （`SStarFModuleStatement`、`AugmentedQuasiIsoStatement`）、链系 λ。需要拆卡。
- 不要按 `ResolutionChainData → ResolutionFundamentalData` 直接拆成“任给链数据，补出 (v)(vi)”：
  链数据里的外积和新障碍空间的循环没有被钉到基本类（零映射也满足外积的定义性质），
  这样的子命题很可能为假。中间接口应带上“乘积和面映射保持基本类（同调意义下）”。
