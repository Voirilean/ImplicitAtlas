# XT3_FLOER_AUG_BDRY_PROD 草稿说明

会话 `497eb637-544a-4922-9dff-a5c44c7a1907`。这里是组装前已写好的部件，**还没有 `Main`**，
卡未完成。`.lean` 文件按原样存放在本目录；它们的目标路径是
`src/ImplicitAtlas/Impl/Full/FA/AugBoundaryProd/`，命名空间
`ImplicitAtlas.Full.FA.AugBoundaryProd`。

## 文件（按 import 顺序）

| 文件 | 内容 |
| --- | --- |
| `Supp` | 支撑（support）与 EZ 项、EZ 双线性型的支撑界 |
| `ProdSupp` | `prodMap` 及其 `d` 的支撑，shift 交换 |
| `EZCoeff` | EZ 双线性型在单条链上的系数，格路满射性 |
| `ProdStrata` | 积层的分解、拼接与格引理 |
| `FComp` | `flagComp` 与 `flagSumMap`、`shift`、`reindex`、`totalMap`、`prodMap` 的交换 |
| `Components` | 余链分量计算 |
| `Vanish` | 空层情形的相对链消没 |
| `CornerProdStatement`、`CornerCohStatement` | (CC, product) 陈述的本地拷贝，仅作组装时的桩；正式版本见 `Specs/Full/FA/AugCornerCoherence` |

## 组装还差什么

1. `p = 0` 的子句。
2. 一条 `±1` 缩放引理。
3. 把 STRATUM 卡的导出与合并后的 (CC) 接进来。卡合并前用桩，合并后换成真引用再 `finish`。
4. 写 `Main`（留数恒等式 `prod_residue_of`）。

## 依赖状态

- (CC, product)：卡 `XT3_FLOER_AUG_BDRY_CORNER_COHERENCE_PROD` 在假设
  `ProdChartIndependenceStatement` 下证明 `CornerCoherenceProdStatement`，入口
  `ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceProd.proved`。图卡无关性由另一张卡证。
- STRATUM、TRANSPORT 等前置卡：以合并状态为准。

号的约定：`cornerProdSign = eps * (-1)^{p_B (vdim A - p_A) + inv π}`。
