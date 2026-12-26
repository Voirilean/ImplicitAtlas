# XT3_STEENROD：`SA.SteenrodAndComparison` 为假，修复清单

目标 `verify_XT3_STEENROD : ImplicitAtlas.Full.SA.SteenrodAndComparison`。下文路径省略前缀
`src/ImplicitAtlas/`。论文指 Pardon arXiv:1309.2370v6（`docs/shared/papers/`）。

## 两处假陈述（Lean 反例，公理仅 propext / Classical.choice / Quot.sound）

| 位置 | 问题 | 反例文件 | job |
|---|---|---|---|
| `Specs/Full/SA/LocalNerveSystem.lean` `ChangeTrivializationExistenceStatement`（经 `SteenrodLocalStatement` 进入目标第 1 项） | `Comparable` 只给某个公共细化上的同构，结论却要求原来两个底分割上的整组传输映射 | `ChangeTrivializationCounterexample.lean`（5 点空间） | `98a35d65-a1a7-4ae0-886f-7d121d784f6f` |
| `Specs/Full/SA/SteenrodAndComparisonStatement.lean` `DerivedDualityStatement` 第 3 项的 `PairSetupExistsStatement` | 对任意拓扑空间 `X` 全称量化，没有紧性 | `PairSetupCounterexample.lean`（扇形空间，超滤子极限） | `e296d049-e5ec-4721-8724-243a8a0f0ee3` |

## 一处缺前提

`DerivedDualityStatement` 第 2 项（`LemmaA912Statement`）有 `[CompactSpace X]`、没有 `[T2Space X]`。
第 1、4 项和论文 A.9 都是紧 Hausdorff。手审认为不补前提也成立（单点处的 counit 单射迫使各开集上的截面
局部常值，再用两点满射分离任意两个正秩点，所以 `F` 的支撑是开闭且 Hausdorff 的），但库里的证明要整个
`X` 上的 `T2Space`，照原样证要做一次约化（估计 500–1500 行，未做）。加 `[T2Space X]` 后已有 Lean 证明。

## 修法草稿（已远端编译并证明）

* `ChangeTrivializationFix.lean`（job `fa6c499a-7a97-439c-a0c9-7034c8805c59`）：
  `restrictChart`、`refineBase`（把同一下降数据读到更细底分割上）、新陈述 `Fixed`（前提
  `A.Comparable B e` 不变；结论为存在公共细化 `P` 使两边细化到 `P` 后有 `ChangeTrivialization`，且在
  每个公共细化的每个非空顶点上是同构）及证明 `fixed`；比较映射
  `comparison : localSteenrod A ⟶ localSteenrod (refineBase A P h)` 及
  `comparison_quasiIso`（在 A.9.6 `DerivedLimitCofinality` 下为拟同构；层级同构部分无额外假设）。
* `DerivedDualityFix.lean`（job `2780a09e-ddd5-42b0-ab9b-daf6493cb62d`）：第 3 项改为
  `(∀ [CompactSpace X] [T2Space X], PairSetupExistsStatement p S) ∧ …` 及证明 `third`。

## 改后的最终文件（`final/`）

按维护卡的落盘形式写好：`LocalNerveSystem.lean`、`SteenrodAndComparisonStatement.lean`、
`Basic.lean`（投影）、`ChangeTrivializationFix.lean`（新陈述的证明与比较映射）。名字与上面草稿不同的
地方：`restrictChart` → `StalkChart.restrict`，`refineBase` → `AdaptedPartition.refineBase`，
`fixed` → `changeTrivializationExistence`。拼接编译：job `6bb85f25-95b3-421c-a763-8799ed3d0731`
（局部脉系统、`SteenrodChains`、证明模块）与 `41f3a66f-074d-46c9-b0c9-cc486072880d`（对偶陈述、投影、
第 3 项回归），均 PASSED。

## `Specs/Full/WT/RepresentedPush.lean` 不需要改

`ChangeTrivialization` 结构本身不变。724、1003、1136 行处 `chg` 与 `DualSetup`（`S` 或 `W.S`）同在存在
量词之下：证明者可以先把分片细化到 `u(1)` 在框架坐标里分片常值（紧性给出有限分片），不会出现上面的缺陷。
这是手审结论，没有在 Lean 里构造。

## 其余合取项审计

“真(Lean)”表示库里已有证明并接上；“真”“倾向真”是手审（读代码与论文，未编译）。

| 合取项 | 子命题 | 结论 |
|---|---|---|
| 1 `SteenrodModelStatement` | 常系数部分 | 真(Lean) |
| | TransportSquare、LocalLiftExistence、LocalPushIndependent、LocalPushComp、BaseChange、ConstantModel、RestrictedModel | 真 |
| | **ChangeTrivializationExistence** | **假(Lean)** |
| | SteenrodFiniteCW（已由 FIX_SA_STEENROD_FINITE_CW 修过） | 真 |
| 2 `DerivedDualityStatement` | DualSetupExists、RelativeDuality | 真(Lean) |
| | LemmaA912 | 缺 `T2Space`（见上） |
| | **PairSetupExists** | **假(Lean)** |
| | VirtualInput | 倾向真 |
| 3 `VirtualClassLiftStatement` | VirtualClass、Projection | 倾向真 |
| | Remark541 | 真(Lean) |
| 4 `LiftedInvarianceStatement` | Independence、ClassNaturality、ClassAdditivity | 真 |
| | LiftedSubatlas、LiftedShrink、DisjointUnion、CoefficientChange | 倾向真（障碍迹由单位条件唯一确定） |
| | **LiftedBoundary** | **`d` 为偶数时差 `-1`**（手推，见 `LiftedBoundary-sign.md`）；另开卡修，不在 FIX_SA 内 |
| 5 `SectionEulerSummary` | CanonicalOrientation、VirtualEulerData、VirtualHomotopy、VirtualEulerSign | 倾向真 |
| | SmoothEulerClass | 真 |
| 6 `NeighborhoodShadowSummary` | PolyhedralComparison、NeighborhoodShadow、KernelSignIdentification | 真 |
| | SectionComparison | 倾向真 |
