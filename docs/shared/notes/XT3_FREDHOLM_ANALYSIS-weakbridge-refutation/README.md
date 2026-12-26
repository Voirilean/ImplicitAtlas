# XT3_FREDHOLM_ANALYSIS：目标是假命题（审计与 Lean 证据）

环境：implicit-atlas 主线，leanprover/lean4:v4.16.0，session `547bab4b-7583-4260-becd-0b1f65cfc7b8`。
下面标 **Lean** 的结论都经过远程 `check --kind LEAN`，公理只有 `propext`、`Classical.choice`、`Quot.sound`。

## 0. 结论

`¬ ImplicitAtlas.Full.EL.FredholmAnalysis`，**无条件**成立（`Excised.lean`：`fredholmAnalysis_false`，job `f720371f-fe70-4e4e-adda-b752ffea59ee`）。
不需要任何额外假设或实例，所以本卡不能靠补证明完成，只能改规格。
另外还有几处独立的缺陷（第 2 到 4 节）。修复时请一次改齐，只改其中一处目标仍然为假或空真。

## 1. 挖掉的闭圆盘没有排除（根因，影响 4 个定义）

`IsFiniteTermImage`、`IsZeroOrderImage`、`IsConnectionImage`、`ThickeningModel.spec` 都在**整个**图卡目标 `(L.data.S.chart a).target` 上要求等式或弱方程。
而 `tgtSections`/`tgtNorm`（以及 ordinary 版本）只看 `puncturedCore` 和 collar。
所以在挖掉的圆盘上改代表元，范数不变、仍是同一个元素；`relT` 又对加上零范数元素封闭，要求就自相矛盾。

| 定义 | 文件 | 后果 | 验证 |
|---|---|---|---|
| `IsFiniteTermImage` | Specs/Full/EL/EllipticFredholm.lean | 只要某端的 `excised` 含正测集，加权靶就**没有任何** `FiniteTermMap`（`finiteTermMap_false`）；故 `EllipticFredholmAnalysis` 假（`ellipticFredholm_false`） | **Lean**，无条件 |
| `IsZeroOrderImage` | Specs/Full/EL/LinearizedPerturbation.lean | `WeightedInclusionStatement → ¬ LinearizedPerturbationAnalysis`（`linearizedPerturbation_false_of_inclusion`） | **Lean**，条件是该合取项（仓库里尚无它的证明） |
| `IsConnectionImage` | 同上 | 同一类问题：弱方程写在整个图卡目标上 | 纸面 |
| `ThickeningModel.spec` 与字段 `fin` | Specs/Full/EL/FloerThickeningDerivative.lean | `ThickeningModel` 含加权靶的 `FiniteTermMap`，挖盘数据上不存在；只要有一组合法 `ChartData` 压在这种数据上，`FloerThickeningAnalysis` 就为假 | 前半 **Lean**；合法 `ChartData` 未构造，整体为纸面 |

反例数据是仓库现成的 `puncturedTorusData`（`puncturedTorusData_admissible 6 (1/2) (1/2)`），`Excised.lean` 里在其上构造了零扰动的 `torusDatum : LinearizedDatum (Fin 2)`，`torusDatum.endDecay` 成立。

建议修法（未验证修后可证）：上述四处把 `(L.data.S.chart a).target` 改成 `L.data.puncturedTarget a`。

受影响的已取消子卡：`XT3_FA_ELL_ROWS`（目标含 `LinearizedPerturbationAnalysis ∧ EllipticFredholmComparison`）、`XT3_FA_FLOER_DERIV`（含 `FloerThickeningAnalysis`）。

## 2. `FloerDerivativeWeakBridge` 空真（靶维数 > 0 时）

它是 `FloerDerivativeAnalysis` 和 `FloerThickeningAnalysis` 的合取项。
`FloerLocalCoefficients` 的测试函数用了 `A (floerTS (lift b) - y)`，直接依赖 `lift b` 的整数部分；`MatchesDerivative` 因此迫使 punctured lift 连续，与 collar 绕数矛盾。

- **Lean**：`Basic.lean` 的 `lift_continuousAt`、`matches_false`、`weakBridge_vacuous`（job `70e0e6d6-8122-48be-9ffe-9ef39e055d07`、`1650b40e-8b59-4c79-b535-563f5608a92b`）。
- 修法：把测试函数改为 `v + A (floerTS (dlift z (b - z)))`，它在 `z` 处的值和一阶导与局部分支版本相同，不用多引入 `f`。
  - 已验证：新测试函数与 `lift b` 的整数部分无关（`FixCheck.lean`：`fix_test_modPeriod`，job `21548ff8-45d2-4d50-86d2-e0f239badb11`）。
  - 已验证：旧的 `lift_continuousAt` 证明照搬到新定义不再通过（`FixOldProof.lean`，job `d45f10ba-9a45-4bff-84a8-ec6cc4a2ff95`，**预期 FAILED**）。
  - **没做**：在例子上证明新定义下 `MatchesDerivative` 可满足。纸面理由：系数可逐点解出。
- 端部 strip 分支：`lift = id`，测试函数在 `z` 附近光滑，新旧一致，未见同类问题（只读代码）。
- `MatchesDerivative` 的第一个合取项要求 `u` 在所有 patch 上光滑，看起来是有意的。

## 3. `FloerEL04Bridge`：只要有实例就是假的

它是 `FloerSectionAnalysis` 的合取项。`SrcCorr`/`TgtCorr` 和桥接都不要求 `ξ ∈ sourceCarrier`、`ζ ∈ targetCarrier`。
`TgtCorr` 只约束 `ζ` 的 `∂₀` 分量，在端部深处改 `∂₁` 分量就破坏反线性。

- **Lean**：`Basic.lean` 的 `bridge_false`（job `1650b40e-…`）。前提是能取到一组 `x/ι/D/dict/δb/hD/r/Ws/Wt/ms/mt` 且 `Nontrivial E`。
- **未验证**：这组实例是否存在。`FloerDictionaryRegression.lean` 只有部件级正向检查和一个"特定 D 上无字典"的结论，**没有构造任何 `FloerEL04Dictionary`**。没有实例时该合取项空真。
- 源侧同样缺 carrier 前提（纸面）。
- 修法：桥接加 `ξ ∈ ms.choice.sourceCarrier`、`ζ ∈ mt.choice.targetCarrier`（`FloerDerivativeWeakBridge` 已有这两个前提）。

## 4. `FloerHoferAnalysis`：定向唯一性和粘合自然性

- `FloerOrientationLocalSystem`：`FloerTransport` 的 `entry/exit/entry'/exit'` 是任意 Banach 同构。沿核里一个向量做反射，`D` 不变、核上行列式为 `-1`，定向映射变号，`∃!` 不成立。
  - **Lean**：`Orientation.lean` 的 `localSystem_false`（job `286031e6-86f7-43e9-b746-e7fe46262b86`），条件是存在一个 `FloerModelledDatum` 使 `op` 的核非零。余核非零时同理（纸面）。
  - **未验证**：这样的 datum 是否存在。
- `FloerGluingNatural`：同样的反射给出 `Φ = -Φ`（纸面）。
- `FloerGluingDiagram.inner_l2` 要求在整个平面上可积，周期函数只有零可积，内积约束是空的（纸面）。
- `FloerOrientationCoherent`、`ConjugationFrameIndependent`、`GluingExistence`、`ComparisonCriteria`：未见反例（只读代码或纸面）。
- 修法方向（未验证）：限定 `entry/exit` 与模型识别相容；`inner_l2` 改为在一个周期域上积分。

## 5. 其余合取项

主线已有无条件 Lean 证明（所以不为假；空真性只粗看过）：
`SobolevLegalityAnalysis` 的 6 个部分（LocalChart、SectionBanach、SectionAtlas、SectionPoint、SectionExp、SectionMoving）、
`AsymptoticAnalysis`、`LocalEllipticAnalysis`、`CompactNormalizationAnalysis` 与三条稳定性（`XT3_FA_ELL_COMPACT`）、
`StabilizationAnalysis`、`IntegralOrientationAnalysis`、`DeterminantFamilyAnalysis`、
`FloerEnd/Connection/Coordinate/Map/Relative/Topology/Tube Analysis`。

尚无证明、只读过代码、未发现反例（**不代表已确认为真**）：
`CylindricalEllipticAnalysis`（弱方程只写在 punctured 靶和端部条带上）、`WeightedInclusionStatement`、
`FloerSectionAnalysis` 前六项、`FloerDerivativeAnalysis` 的 Existence/OnModels/Fredholm/Comparison、
`FloerLinearizationContinuity`、`FloerLinearizationIndex`。

## 6. 需要改的文件

- `Specs/Full/EL/EllipticFredholm.lean`（`IsFiniteTermImage`）
- `Specs/Full/EL/LinearizedPerturbation.lean`（`IsZeroOrderImage`、`IsConnectionImage`）
- `Specs/Full/EL/FloerThickeningDerivative.lean`（`ThickeningModel.spec`）
- `Specs/Full/EL/FloerDerivative.lean`（`FloerLocalCoefficients` 测试函数）
- `Specs/Full/EL/FloerSectionModels.lean`（`FloerEL04Bridge` 的 carrier 前提）
- `Specs/Full/EL/FloerHoferOrientation.lean`（`FloerTransport`、`inner_l2`）

## 附件

`Basic.lean`、`Excised.lean`、`Orientation.lean`、`FixCheck.lean`、`FixOldProof.lean`（最后一个是预期编译失败的对照）。
`Excised.lean` 用了 `open private torusChart_change_locally_add` 取仓库私有引理，只用于证据。
