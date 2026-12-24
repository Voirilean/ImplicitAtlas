# PR_ANALYSIS · 目标审计与交接（`AN.GluingAnalysis` 缺陷已于 2026-12-24 19:08 修复）

> **状态更新（19:08 之后接手本卡的人先读这一段）**
> `FIX_AN_LOCAL_PRODUCT_SUBMERSION` 已于 **2026-12-24 19:08 COMPLETED**：
> * `Specs/Full/AN/GluingOrientation.lean` 的 `TopologicalSubmersionAt` 已从「到整个 `ℝⁿ×ℝᵐ` 的同胚 +
>   线性等价」改为「`e : ↥U → ℝⁿ×ℝᵐ` 是 `Topology.IsOpenEmbedding` + `φ : ℝⁿ ≃ₗ[ℝ] Z` 线性等价」
>   （`∃` 的位置保持 `U, IsOpen U, x ∈ U, U ⊆ S, e, φ, …`，因此 `Specs/Full/HF/FloerAtlas.lean:493-497`
>   的 `example : ¬ AN.TopologicalSubmersionAt … 2 1` 仍然编译）；
> * 新增 `Impl/Full/AN/TerminalAnalysis/RegularSetManifold.lean`，其中
>   `regularSetIsManifold` 证明 `∀ M Z [ … ] (reg) (b) (n m), RegularSetIsManifold reg b n m`；
> * `Targets/PRB01.lean` 已改为直接引用该定理。
>
> **结论：`AN.GluingAnalysis` 第 1 合取项已在主线被证明，`verify_pr_analysis` 不再被证伪。**
> 下文第 1–3 节是**历史记录与根因分析**（说明缺陷从何而来、为何修复方案必须保持 `∃` 结构），
> 第 4–5 节是**当前剩余工作清单与拆卡建议**。

## 1. （历史）缺陷：旧 `TopologicalSubmersionAt` 不是局部条件

修复前（sha256 `350964a0…`）：

```lean
def TopologicalSubmersionAt … : Prop :=
  ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ S ∧
    ∃ e : ↥U ≃ₜ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)),
      ∃ φ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] Z, ∀ t : ↥U, π t = φ (e t).1
```

`e` 到整个 `ℝⁿ × ℝᵐ` 上（满射）、`φ` 线性等价（满射）⇒ `π (U) = Z`。于是：

```lean
theorem topologicalSubmersionAt_surjective … (h : TopologicalSubmersionAt π S x n m) :
    ∀ z : Z, ∃ t ∈ S, π t = z
```

即「在一点是淹没」竟然强制 `π` 在 `S` 上**全局满射**，与 Pardon B.1.1 (iii) 的局部淹没
（`π (U)` 只需在 `Z` 中开）不符。反例（`E = EuclideanSpace ℝ (Fin 1)`，`M = E × E`，`Z = E`，
`b = Prod.fst`，`reg = {t | t.1 0 ≠ 1}`，`n = m = 1`）已在多个会话独立证出：

* 作业 `c7f55067-b0f8-433a-af69-c329cc7be2c8`、`8292b772-ad2a-4b43-ba58-89b0f9ec0f32`、
  `d82bbf68-758d-4721-948d-d72f3dec1096`（PASSED）；
* 本会话 `0eeee920` 的独立复核：`629b03fe-9228-448e-b834-fe54d99c1d34`（证出
  `¬ (EL.FredholmAnalysis ∧ AN.GluingAnalysis ∧ DM.CurveFamilies)`）与
  `fe6ace7a-6857-4c9b-ba8a-2e07b23e5e63`（加入 `topologicalSubmersionAt_surjective`）。
  代码存档：`docs/shared/notes/PR_ANALYSIS-drafts/Refute.lean`
  （**该文件只对 19:08 之前的旧定义有效，现已作废，仅作历史记录**）。

## 2. （历史）修复方案为何必须保持 `∃` 结构

`Specs/Full/HF/FloerAtlas.lean:493-497` 按 `U, IsOpen U, x ∈ U, U ⊆ S, e, φ, ∀ t` 的**位置**
析构并用 `φ.finrank_eq`。维护卡前两次失败（作业 `af9a1bcb`、`8960652a`，反馈者 `hlxy`）都是因为
把 `φ` 换成了 `IsOpenEmbedding`（于是 `φ.finrank_eq` 不存在）。最终落地的方案只把
`e : ↥U ≃ₜ ℝⁿ×ℝᵐ` 换成 `e : ↥U → ℝⁿ×ℝᵐ` 加一条 `Topology.IsOpenEmbedding e`，**保持 `φ` 为
`LinearEquiv` 并保持合取项顺序**，因而无需改动 `FloerAtlas.lean`（该文件不在维护卡 `ownedPaths` 内）。

## 3. 修复后 `RegularSetIsManifold` / `GluingGermGivesChart` / `GluingChartDimension` 的证明要点

设 `x ∈ reg`，`projectedChart g q₀ x reg a b` 给出 `U₁ ∋ q₀`，`SourceProductStructure a q₀ n m` 给出
`U₂ ∋ q₀`（两者在**同一个**源空间 `Q` 中——这是修复后能证的关键）：

1. `V := U₁ ∩ U₂` 开且含 `q₀`；
2. `U := g '' V`：`g | U₁` 是到开集 `g '' U₁ ⊆ reg` 上的同胚，故 `U` 开、含 `x`、`U ⊆ reg`；
3. `W := e₂ '' V`：`W` 在 `ℝⁿ × ℝᵐ` 中开；
4. `e := (e₂ | V) ∘ (g | V)⁻¹ : ↥U → ℝⁿ × ℝᵐ` 是开嵌入；对 `t = g s`（`s ∈ V`）有
   `b t = b (g s) = a s = φ ((e₂ s).1) = φ ((e t).1)`；
5. `IsOpen reg`：各点 `g '' U₁` 开且含于 `reg`，取并；
6. `LocallyEuclideanOfDimension reg (n+m)`：`U ≃ₜ W ⊆ ℝⁿ×ℝᵐ` 开，缩到含该点的小球即可。

`GluingGermGivesChart` 为真且容易：`GluingGermStatement` 就是 `projectedChart (gluingGerm …)`，
只是结论里的 `a` 取乘积值投影 `(sourceGluingProjection …)` 的**第二分量** `(sourceModuliCoefficient …)`，
用 `congrArg Prod.snd` 从 `b (g t) = a t` 传递；`SourceProductStructure` 本身是假设。

## 4. 三个合取项的主线现状（拆卡前先看这里）

* `EL.FredholmAnalysis`（`Specs/Full/EL/FredholmDeterminant.lean:112`）：18 个 `*Analysis` 合取项
  **全部仍未证明**（主线只有 `FredholmAnalysis.*` 投影定理与 `fredholmAnalysis_iff`）。
  定义所在文件：
  `SobolevLegalityAnalysis`→`EL/SobolevLegality.lean`、`AsymptoticAnalysis`→`EL/AsymptoticAnalysis.lean`、
  `EllipticFredholmAnalysis`→`EL/EllipticFredholm.lean`、`StabilizationAnalysis`→`EL/StabilizationCharts.lean`、
  `IntegralOrientationAnalysis`→`EL/IntegralOrientation.lean`、`DeterminantFamilyAnalysis`→`EL/DeterminantFamilies.lean`、
  `FloerLinearizationAnalysis`→`EL/FloerLinearization.lean`、`FloerDerivativeAnalysis`→`EL/FloerDerivative.lean`、
  `FloerSectionAnalysis`→`EL/FloerSectionModels.lean`、`FloerEndAnalysis`→`EL/FloerEnds.lean`、
  `FloerConnectionAnalysis`→`EL/FloerCovariantDerivative.lean`、
  `FloerCoordinateAnalysis`/`FloerMapAnalysis`/`FloerTopologyAnalysis`/`FloerTubeAnalysis`→`EL/FloerWeightedMaps.lean`、
  `FloerRelativeAnalysis`→`EL/FloerHomotopy.lean`、`FloerThickeningAnalysis`→`EL/FloerThickeningDerivative.lean`、
  `FloerHoferAnalysis`→`EL/FloerHoferOrientation.lean`。
  已完成可复用的碎片：`PRA01-CB/CC/IF/LC(MOL,RK,SIE,ICE)/SB-ALG/TG`（Sobolev 合法性）。
* `AN.GluingAnalysis`（`GluingOrientation.lean`）8 个合取项：
  * (1) `RegularSetIsManifold` ✅ `Impl/Full/AN/TerminalAnalysis/RegularSetManifold.lean`（`regularSetIsManifold`）；
  * (3) `IsOrientationLine (simplexOrientation n)` ✅ `…/SimplexOrientationLines.lean`（PRB03）；
  * (4)(5) `ConcatenationLaw` / `DeletionLaw` ✅ `…/SimplexBoundaryLaws.lean`（PRB04）；
  * (2) `GluingGermGivesChart ∧ ∀ …, GluingChartDimension …` ⏳ 未证（见第 3 节要点）；
  * (6) `GluingOrientationIdentification` ⏳ 未证；
  * (7) `fredholmCondition D → IsOrientationLine ⟨fredholmOrientation D, determinantParity D⟩ ∧
    Nonempty (FredholmStabilization D)` ⏳ 未证。
* `DM.CurveFamilies`（`Specs/Full/DM/GromovBasis.lean`）：仅
  `∀ g n, ∀ C : MarkedCurve g n, Nonempty (Rigidification C)` ✅
  （`Impl/Full/DM/TerminalAnalysis/RigidificationExistence.lean`，PRC01）；
  `CurveMetrics`/`CurveCharts` 存在性、`atlasComparison`、`lastSectionComparison`、
  `UniversalProjectionStatement`、`rigidCurveComparison`、`forgetComparison`、`localRemarking` ⏳ 未证。

## 5. 拆卡建议（按论文结构，单汇点 DAG）

父卡 `analysis_proved` 写在 `src/ImplicitAtlas/Impl/Full/XP/TerminalAnalysis/Proof.lean`
（`⟨fredholmAnalysis_proved, gluingAnalysis_proved, curveFamilies_proved⟩`）。
子卡各占互不重叠的目录前缀：

| 组 | 建议 `ownedPaths` | 目标 |
| --- | --- | --- |
| EL（18 项，建议每个 `*Analysis` 一张子卡，标注 Pardon B.1/B.4–B.5/C.1/C.4–C.5/B.13/C.11/C.13.2–5） | `src/ImplicitAtlas/Impl/Full/EL/TerminalAnalysis/<Analysis>` | `theorem verify_… : <Analysis> := <analysis>_proved` |
| AN (2) 粘合芽图卡 + 维数 | `src/ImplicitAtlas/Impl/Full/AN/TerminalAnalysisGluing` | 复用第 3 节构造 |
| AN (6)(7) 定向识别 + Fredholm 行列式线/稳定化 | `src/ImplicitAtlas/Impl/Full/AN/TerminalAnalysisOrientation` | — |
| DM (a) 度量/图卡存在性 + 三项比较 | `src/ImplicitAtlas/Impl/Full/DM/TerminalAnalysisFamilies` | — |
| DM (b) 万有投影 + 忘却 + 局部重标记 | `src/ImplicitAtlas/Impl/Full/DM/TerminalAnalysisForgetting` | — |

注意事项：

1. **不要**把 AN 子卡的目录写成 `src/ImplicitAtlas/Impl/Full/AN/TerminalAnalysis`（目录前缀）——
   该目录下已有 `RegularSetManifold.lean` / `SimplexOrientationLines.lean` / `SimplexBoundaryLaws.lean`
   （属已完成卡），用兄弟目录避免路径重叠判定；
2. `PRB01` 卡本身仍是 `ERROR` 终态（其内容已由 `RegularSetManifold.lean` 提供），
   它仍留在 `PR_ANALYSIS` 的 `dependsOn` 里；若最终 `finish` 因 ERROR 依赖受阻，
   需管理员处理（新建/复活 PRB01 或清理依赖）；
3. 任何拆卡都**不得**再依赖 19:08 之前的旧 `TopologicalSubmersionAt` 语义。
