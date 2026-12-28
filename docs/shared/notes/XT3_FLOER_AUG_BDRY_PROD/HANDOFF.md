# XT3_FLOER_AUG_BDRY_PROD 交接说明（2026-12-28，会话 a2ff2ff3）

## 1. 本目录草稿的编译状态：**全部通过**

会话 `a2ff2ff3-8281-4783-b3ae-3663f6ba4b06` 把本目录 7 个 `.lean` 原样上传到
`src/ImplicitAtlas/Impl/Full/FA/AugBoundaryProd/`（命名空间
`ImplicitAtlas.Full.FA.AugBoundaryProd`）并做了 `check --kind LEAN`：

| 文件 | 内容 | 作业 | 状态 |
| --- | --- | --- | --- |
| `Supp.lean` | 旗支撑 `Supp`、EZ 双线性型支撑界 | `4d48bb04`（经 Components 链） | PASSED |
| `ProdSupp.lean` | `prodMap` 及其 `d` 的支撑、shift 交换 | 同上 | PASSED |
| `EZCoeff.lean` | EZ 在单条链上的系数、格路满射性 | 同上 | PASSED |
| `ProdStrata.lean` | 积层的分解、拼接与格引理 | 同上 | PASSED |
| `FComp.lean` | `flagComp` 与 `flagSumMap`/`shift`/`reindex`/`totalMap`/`prodMap` 的交换 | 同上 | PASSED |
| `Components.lean` | 余链分量计算（`flagComp_flagD` 等） | `4d48bb04` | PASSED |
| `Vanish.lean` | 空层情形的相对链消没、推前在内点为零 | `21c940ea` | PASSED |

`Components.lean` 依赖链 `FComp → ProdSupp/ProdStrata → EZCoeff → Supp`，因此一次
`check` 即覆盖前 6 个文件。**这 7 个文件可以直接作为 `Main` 的前置层使用，无需修改。**

## 2. 阻塞原因：卡 `dependsOn` 缺前置边（已发维护卡）

`ProdResidueStatement` 的证明必须走 STRATUM 卡的导出
`ResiduePointStatement`（`ImplicitAtlas.Full.FA.AugBoundaryStratum.Export`，正文见
`docs/shared/notes/XT3_FLOER_AUG_BDRY_STRATUM/Export.lean`），但
`XT3_FLOER_AUG_BDRY_PROD.dependsOn` 只有 `XT3_FLOER_AUG_BDRY_ALG`，
`XT3_FLOER_AUG_BDRY_STRATUM`（ACTIVE）与 `XT3_FLOER_AUG_BDRY_CORNER_PROD`（ACTIVE）
都还没合并，模块 `ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.Main` 在主线上不存在，
因此本卡在主线层面**不可完成**（`split` 的 `reductionFiles` 同样无法通过
`SPLIT_TYPECHECK`）。同理 `XT3_FLOER_AUG_BDRY_FACE` 缺
`XT3_FLOER_AUG_BDRY_STRATUM` 与 `XT3_FLOER_AUG_BDRY_CORNER_VALUE`。
已发布维护卡 `FIX_XT3_FLOER_AUG_BDRY_PROD_DEPS` 补这两组前置边。

## 3. 还差什么（组装 `Main`）

目标：`theorem proved : ProdResidueStatement`，即
`ResidueZero (c.below T hT) ⟨prodStratum (top A) (top B), hs⟩ (κ₀ − eps•f)`。

路线与 `XT3_FLOER_AUG_BDRY_FACE/DRAFT.md` 的 `faceResidue_of` 完全平行：
对 `κ := κ₀ − (SystemLift.eps T d.k.val) • f` 套用 E3
（`ResiduePointStatement`，`s := ⟨prodStratum (top A hA) (top B hB), hs⟩`，`s.codim = 1`
由 `codim_prod'` 给出），只需验证 E3 的两条前提：

* **h1（模下层闭性）**：`∃ e, resInr_{≤s} (flagD κ) = inclSum_{frontier} e`。
  由 `flagD κ₀ = 0` 只需看 `flagD f`；`incl T f = prodMap (x_A ⊗ x_B)`，
  `flagD (prodMap (x_A ⊗ x_B)) = prodMap ((augArrow μ_A) ⊗ x_B + x_A ⊗ (augArrow μ_B))`，
  `augArrow μ_A = augArrow (incl A ν_A)` 支撑在 `A` 的真层上，故两项都支撑在
  `prodStratum a b`（`a < top A` 或 `b < top B`，余维 ≥ 2 < 1 + 1）上，即落在 `s` 的
  frontier 里；用 `prodMap_d_supp`（`ProdSupp.lean`）与 `resInr`/`inclSum` 的支撑引理收尾。
* **h2（点取值）**：对每个以 `s` 结尾的饱和旗 `σ` 与 `σ 0` 的开层内点 `x`，
  `κ` 在 `σ` 上的分量放大到 `σ 0` 的图册后在 `x` 处是边缘。T 侧用
  `IsBasicClass T` 的锥闭链 `W` 给出 `(-1)^p · z_T`，值 `cornerSign T (p+1) • (1 ⊗ cS_T)`；
  积侧用官方陈述
  `ImplicitAtlas.Full.FA.AugBoundaryCornerCoherence.CornerCoherenceProdStatement`
  （`src/ImplicitAtlas/Specs/Full/FA/AugCornerCoherence.lean`），
  由 `ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceProd.proved` 证，
  其前提 `ProdChartIndependenceStatement` 由
  `ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceChart.proved` 无条件给出；
  即 `CoherenceProd.proved CoherenceChart.proved` 已可直接使用（两张卡都已合并）。
  本目录的 `CornerCohStatement.lean` / `CornerProdStatement.lean` 只是当时的本地桩，
  已被上述官方 Spec 取代，组装时请改用官方名字（命名空间 `AugBoundaryCornerCoherence`）
  把它写成 `eps · (−1)^{p_B(vdim A − p_A) + inv π} • (z_A ⊗ z_B)`，`f` 侧由
  `flagComp_prodMap`（`FComp.lean`）给出同一值；`relValueUnique` ⇒ 同类 ⇒ `mk = 0` ⇒ E3 要的 `∃ y`。
  点上的局部值若需要 `CornerProdValueStatement`，来自 `XT3_FLOER_AUG_BDRY_CORNER_PROD`。

符号：`cornerProdSign = eps · (-1)^{p_B (vdim A - p_A) + inv π}`；`eps² = 1`。

## 4. 依赖状态（以合并为准）

* `XT3_FLOER_AUG_BDRY_ALG`、`..._PSI`、`..._RES`：COMPLETED。
* `XT3_FLOER_AUG_BDRY_CORNER_COHERENCE_PROD`：COMPLETED（(CC, product)）。
* `XT3_FLOER_AUG_BDRY_STRATUM`（E3）、`XT3_FLOER_AUG_BDRY_CORNER_PROD`（点取值）：ACTIVE。
