# XT3_GROMOV_WITTEN_ATLAS：`AtlasTheorem` 各合取项的出处

给以后装配总卡的人。状态是 2027-01-01 查询时的状态，用之前请重新查卡。

总卡目标：`∀ M atlas J β D g n, AtlasTheorem atlas J β D g n`
（要求实现 `AtlasTheorem.Basic.proved`；总卡当前 BLOCKED）。
`AtlasTheorem` 在 `Specs/Full/GW/AtlasCoverage.lean`。
下文模块名省略前缀 `ImplicitAtlas.Impl.Full.GW.`。

## 一、外层合取项

| 合取项 | 出处 | 状态 | 用法 |
|---|---|---|---|
| `TransverseSliceStatement` | XT3_GW_ATLAS_TRANSVERSE_SLICE：`TransverseSlice.Main.proved` | 开放 | 无前提 |
| `∃ c, FirstChernNumber J β c` | GW_FIRST_CHERN：`FirstChernPairing.Basic.proved` | 已完成 | 取 `∃! φ, IsFirstChernPairing J φ`，令 `c := φ β` |
| 以下都在 `atlas.Holomorphic →` 之下 | | | |
| `StabilizationSteps`（对每个 `a`，四项） | 见第二节 | | |
| `CoveringAxiom` | XT3_GW_ATLAS_COVERING_REDUCTION：`CoveringReduction.Main.proved` | 开放 | 需要先有 `∀ a, CoveringPoint a` |
| `∀ I, ∃ t, Vertical.TopologyFor D t` | XT3_GW_TOPOLOGY_EXISTS：`TopologyExists.Main.proved` | 已完成 | 用 `D.DMCompatible` |
| `AtlasAxioms data β D` | 见第三节 | | |

## 二、`StabilizationSteps`

| 项 | 出处 | 状态 | 用法 |
|---|---|---|---|
| `DomainStabilization a` | XT3_GW_ATLAS_DOMAIN_STAB：`DomainStabilization.Main.proved` | 验收中 | 无前提 |
| `CokernelComparison (unthickened a)` | XT3_GW_ATLAS_COKERNEL：`CokernelComparison.Main.proved` | 开放 | 用 `atlas.Holomorphic` |
| `PerturbationExists (unthickened a)` | XT3_GW_ATLAS_PERT_EXISTS：`PerturbationExists.Main.proved` | 开放 | 取 `S := ∅`，喂入 COKERNEL，丢掉“在 `ν⁻¹(S)` 附近为零”那一条 |
| `CoveringPoint a` | **没有找到装配它的卡** | | 见下 |

`CoveringPoint a` 的零件（装配本身没有卡）：

1. DOMAIN_STAB 给出关联除子 `D`、标记数 `r`、`MeetsExactly D a.domain a.u r`，
   以及对任意编号 `e : ↥(a.u ⁻¹' D.carrier) ≃ Fin r`，加上这些标记后的曲线是稳定的。
   PERT_EXTEND 的前提正好要 `MeetsExactly`。
2. XT3_GW_ATLAS_ORBIT_CHART（`OrbitChart.Main.proved`，开放）：由该稳定曲线给出 `ThickeningFamily`、`openPresentation` 和纤维同构。
3. PERT_EXISTS：取 `S := a.u ⁻¹' D.carrier`（有限性见 `DomainStabilization/Finite.lean` 的
   `finite_preimage_of_transverse`），得到在 `ν⁻¹(S)` 附近为零的满扰动。
4. XT3_GW_ATLAS_PERT_EXTEND（`PerturbationExtension.Main.proved`，开放）：等变延拓扰动。
5. 仍要自己做：构造 `datumOfExtension` 上的 `incident`、纤维识别 `φ`/`IsFibreIdentification`，
   并证明零点处的加厚映射落在 `Vertical.locus`（正则）。

## 三、`AtlasAxioms`

定义在 `Impl/Full/GW/AtlasCoverage/Atlas.lean`。前提：`c`（首陈数）和一族满足 `TopologyFor` 的拓扑 `τ`。

| 分量 | 出处 | 状态 |
|---|---|---|
| `Vertical.RegularityPackage data β D` | XT3_GROMOV_WITTEN_ATLAS_REG：`AtlasRegularity.Basic.proved` | BLOCKED |
| `hs : Small` | `AtlasRegularity.SmoothOrientAssemble.Main.small_thickened` | 已有定理 |
| `ChartLaws.t2` | XT3_GW_CHART_T2：`ChartSeparated.Basic.proved`（第二部分）。它另要 `reorderClass` 连续，由 XT3_GROMOV_WITTEN_DM_CLASSIFY：`DMClassify.Basic.proved` 从 `D.DMCompatible` 给出 | 已完成 |
| `ChartLaws.act_continuous` / `coord_continuous` / `reg_act` | XT3_GW_CHART_EQUIVARIANCE：`ChartEquivariance.Basic.proved` | 已完成 |
| `ChartLaws.foot_open` | **没有找到** | |
| `hst : ForgetStableStatement` | XT3_GW_FORGET_STABLE：`ImplicitAtlas.Full.GW.forgetStableStatement` | 已完成 |
| `hb : ForgetBijection hst` | XT3_GW_ATLAS_FORGET_BIJ：`ForgetBijection.Main.proved` | 开放 |
| `hf : FootLaws`（`chartPsi` 连续且开） | **没有找到** | |
| `hA : AtlasLaws`（`compatible`、`reg_open`、`lifts`） | **没有找到** | |
| `hcompact` | XT3_GW_EMPTY_COMPACT：`EmptyCompact.Main.proved` | 已完成 |
| 给定 `Covering`：`LocallyOrientable` 与 `∀ R, OrientationExists` | **没有找到** | |

## 四、缺口小结

没有对应卡或现成定理的是：`CoveringPoint` 的最后装配、`ChartLaws.foot_open`、`FootLaws`、
`AtlasLaws`、图册层面的定向结论。

“没有找到”的查法：按 `XT3_GW`、`XT3_GROMOV_WITTEN` 两个前缀列卡（含 ERROR 状态），
并按 `footprint`、`chartPsi`、`AtlasLaws`、`LocallyOrientable` 搜声明。换了名字的结论可能漏掉。

推测（未核实）：`reg_open` 和 `lifts` 大概要用 `RegularityPackage` 里的开性和投影浸没，
把它们从 `ThickenedMapSpace` 搬到图上。
