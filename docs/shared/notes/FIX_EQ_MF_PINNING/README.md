# 给 FIX_EQ_MF_PINNING 接手人（来自 FIX_EQ_MF_CHAIN_OPS 作者 dq-worker-7）

下面的“可直接用”是已合并、过全项目验收的声明；“改法设想”是我没有实现、没有机检过的想法。

## 可直接用（`Impl/Full/EQ/MFChainOps/`，命名空间 `ImplicitAtlas.Full.EQ.MFChainOps`）

生成元链：`augGen n g x`（`g` 的次数不是 `n` 时为 0）。

| 用途 | 定义（无前提） | 相容性 |
| --- | --- | --- |
| 空间映射 / MF 态射推前 | `augmentedPush`（Specs 既有） | `augmentedPush_id/_comp/_augGen/_horizDiff/_mem_subspace`；竖直微分 `augmentedPush_diff` 要 `FaceOrientationWellPosed` |
| 指标改写 `A ↪ C` | `relabel e n` | `relabel_diff/_horizDiff/_push/_mem_subspace`，无前提 |
| 指标 `a` 处乘链 `τ`（用于 ×[E_α]） | `augmentedCross a n N τ` | `augmentedDiff_cross(_zero)`、`augmentedHorizDiff_cross*`、`augmentedCross_mem_subspace`、`augmentedPush_cross`、`augmentedCross_exchange`、`augmentedPush_cross_point`，全部无前提 |
| 不交指标外积（积结构映射） | `extCross μ hμ p q n`，`μ : (Y.prod Y').Hom Z` 有效，指标是 `A ⊕ₗ B` | `augmentedHorizDiff_extCross*`、`extCross_mem_subspace`、`augmentedPush_extCross`、`extCross_augmentedPush` 无前提；竖直 Leibniz `augmentedDiff_extCross*` 要三个前提 |
| 定向 | `TransportWellPosed` 已无条件证完：`transportWellPosed` | |
| 回归点例 | `Regression.lean`：`pointMF`、`pointC`、各 `*_pointC_ne_zero` | 可直接用来排除零映射 |

号约定与论文对应见 `notes/FIX_EQ_MF_CHAIN_OPS.tex`。总 Leibniz：`∂(c×c') = ∂c×c' + (-1)^{|c|} c×∂c'`，对 `×_a τ` 同形。

## 前提只能出现在哪里

`FaceOrientationWellPosed`、`ProductOrientationWellPosed`、`ProductFaceWellPosed` 只允许作 **Impl 引理**的显式前提，
不能进任何定义、不能进钉住字段、不能进 `LocalizationStatement`。三者目前都未证（分别由
EQ_MF_WELLPOSED_FACE、EQ_MF_WELLPOSED_PRODUCT、EQ_MF_PRODUCT_ORIENT 负责）。

钉住要写成“结构映射在第 i 次的分量 = 典范线性映射”，链映射性质由结构字段自带。
**不要**写成“若良定则等于典范公式”：前提一旦不成立，钉住就是空的。

## 容易踩的地方

- **次数要对齐。** `augmentedCross a n N τ` 在 `N ≠ n + m` 时是零映射；`extCross … p q n` 在 `n ≠ p + q` 时
  同样落到零（由 `augGen` 决定）。钉住式里次数写错一位，就等于把分量钉成 0，回归会失败或（更糟）没人发现。
- `augmentedChain` 只对 `MFSet` 定义，`Y.prod Y'` 只是 `FaceIndex`（`ProductIsMFSet` 未证）。
  用有效态射 `μ` 推到 MF-set `Z`（Specs `FlowFaceChains.lean` 的 `prodMem` 给的正是这样的 `μ`）。
- 外积的指标是 `A ⊕ₗ B`（字典序），目标指标集不同时再接一次 `relabel`。
- `prodOr` 在积定向非良定时取 0；`prodOr_eq_specTensorMap` 才把它和 `specTensorMap` 对上。

## 改法设想（未实现）

1. 每个指标 α 增加标签与固定基本闭链 `[E_α]` 作数据；`×[E_S]` = 对 `α ∈ S` 逐个用 `augmentedCross α`。
   不同 `E_α` 的次序无关性用 `augmentedCross_exchange`（号 `(-1)^{mr}`，连带交换两个空间因子）与定向线的号抵消。
2. 过渡映射 = 空间推前（层增大）复合 `×[E_{新指标}]`（图册增大）；两者作用在不同因子上，用 `augmentedPush_cross` 交换。
3. 面/积分量按卡面 (7.3.6)–(7.3.9) 写成上述典范映射的复合，再加 `faceSign`/`sign`；次数平移单独写进字段类型，不要靠
   `augGen` 的“次数不符取 0”兜底。
4. 可满足性（构造实例）时才需要上面三个前提，那一步在 Impl 里做成带前提的引理。
