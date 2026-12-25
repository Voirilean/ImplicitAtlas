# TERMINAL-3（ProjectTheoremConvention）题目问题汇总

2026-12-26 整理。路径均相对 `src/ImplicitAtlas/`。“Lean 已证”指远端 LEAN check 通过且只用 propext / Classical.choice / Quot.sound；其余为纸面论证。

## 一、直接为假的合取项

| 合取项 | 原因 | 依据 | 建议修法 |
|---|---|---|---|
| `FA.FloerTheory` | X 取空单纯集，n=0 的 ResolutionData 不存在 | Lean 已证，见 XT3_FLOER_THEORY 报告（job ebec1155） | X 加各维非空，或改为先给定单形 |
| `VA.VirtualCycle` | 空图册、d=-1 时 DeformationManifoldStatement 要求自然数 n=-1 | Lean 已证（job 8609479d），`docs/shared/notes/XT3_VIRTUAL_CYCLE-refutation/Refute.lean` | 加 `Nonempty ↥(deform A I J)` 或 `0 ≤ d + dimE univ + |I|`；BoundaryTameEmbeddingStatement 同改 |
| `SA.SteenrodAndComparison` | IsFiniteCWComplex 不限胞腔个数，离散 ℕ 满足它；SteenrodH ℚ ℕ 0 不可数，singularH ℚ ℕ 0 可数 | Lean 已证（job 423cac0c），同目录 `RefuteSteenrod.lean` | 要求胞腔总数有限，或加 `CompactSpace X`（修后是否为真未证） |
| `comparePerturbations` | SectionModelComparison 的 κ 只要求同构，κ、κrel 同乘 2 仍合法，与 SectionAgreement 唯一性矛盾（B 取一点） | 乘 2 引理 Lean 已验证（job 3832d984），最后的矛盾为纸面 | κ 固定为归一化的典范同构 |
| `GW.GromovWitten` | 内嵌 VA.VirtualCycle | 由上可得 | 随 VA.VirtualCycle 一起修好 |
| `HF.HamiltonianFloer` | 含 RevisedNeckAnalysis，其中 NeckDecayStatement 含 k=0、AsymptoticGapPositive 含零维 V | 纸面，见第三部分第 2 节 | k 从 1 开始；加 `[Nontrivial V]` |

## 二、空真与强烈怀疑

- `FloerEL04Bridge`（在 EL.FredholmAnalysis 内）空真：admissible 的 D 都没有 `FloerEL04Dictionary X D`。Lean 已证（job 87065046），同目录 `FloerDictionaryVacuous.lean`。`FloerDerivativeWeakBridge` 带同样前提。建议 lift 只要求模 ℤ·e₀ 光滑。
- `EQ.CircleLocalization`、`FC.calculationTheorem` 强烈怀疑为假：MF 解消胞腔的计数可以按标量缩放。见第三部分第 3 节，尚差“横截单点虚计数非零”这一步没有逐行展开。

## 三、GW / HF / EQ / FC 的审查细节

没有发现问题的：`DM.CurveFamilies`、`AT.arnoldTheorem`、`WT.GWFull`（只查了退化情形，存在性依赖的虚链构造没有细审）。

### 1. GW.GromovWitten：有反例

- 出错处：`Specs/Full/GW/GromovWitten.lean:249`，`def GromovWitten`（236 行）的合取块里有 `VA.VirtualCycle`。
- 主线已有投影 `GromovWitten.virtualCycle : GromovWitten → VA.VirtualCycle`。
- `¬VA.VirtualCycle` 已机器验证（`XT3_VIRTUAL_CYCLE` 反馈，job 8609479d，`docs/shared/notes/XT3_VIRTUAL_CYCLE-refutation/Refute.lean`）。反例数据：`X = ∅`、`d = -1`。
- 所以 `¬GW.GromovWitten` 一行可得。
- 修法：修 `VA.VirtualCycle` 即可同时修好这一处（给 `DeformationManifoldStatement` 加维数非负或非空前提）。
- 顺带：`WT.SectionNineStatement` 也内嵌它，但它不在总目标里。

### 2. HF.HamiltonianFloer：有反例

链条：`HamiltonianFloer` → `HF08ClosedFloer M`（`Specs/Full/HF/FloerCalculation.lean:134`）第 136 行含 `RevisedNeckAnalysis` → `Specs/Full/HF/MorseRevisedRegularity.lean:446`。`M` 取空流形（`E` 任意有限维，`X = Empty`，各条件空真）即可实例化。

反例 A：`AN.NeckDecayStatement`（`Specs/Full/AN/NeckDecay.lean:70`）
- 结论对所有 `k : ℕ` 断言 `‖Dᵏu(s,t)‖ ≤ c_k·e^{μ(|s|−R)}·√E`，其中 `E` 是端部能量 `∫|∂_t u|²`。
- 取 `n = 1`、`J ≡ Jstd`、`u ≡ x`（`0 < ‖x‖ < 1`）、`R = 1`、`s = t = 0`、`k = 0`。
- `u` 全纯、周期、`E = 0 < ε`，左边 `‖x‖ > 0`，右边 `0`。矛盾。
- 修法：改为 `k ≥ 1`（用 `iteratedFDeriv ℝ (k+1)`，与 `BubbleNeckEstimate` 一致；Pardon B.11.1 说的是导数）。

反例 B：`AN.AsymptoticGapPositive`（同文件 173 行）
- 取 `V = EuclideanSpace ℝ (Fin 0)`。前提（`J² = −1`、光滑、周期、自伴、非退化）全部成立。
- 不存在 L² 范数为 1 的截面，`asymptoticGap = sInf ∅ = 0`（99 行），结论成了 `0 < 0`。
- 修法：加 `[Nontrivial V]`。

注意：修完这两处，下面第 3 节的问题仍会打到 HF（`HF08ActualCalculation.global` 是同一个 MF 模型，`Impl/Full/HF/MFNovikovCalculation/Assembly.lean:123`）。

### 3. EQ.CircleLocalization / FC.calculationTheorem：怀疑（很强）

出错处：`Specs/Full/EQ/LocalizationStatement.lean:386` 起的 `MFAugmentedResolutionCell`。
- `relIso`（443）、`bdIso`（445）只是逐项任选的同构。
- `coneIso`（467）另行独立任选，和 `relIso` 没有联系。
- 计数 `mfCoefficient`（539）走的是 `relIso → sStar（492）→ lamTilde（498）`。

缩放：任给胞腔 `ρ` 和 `H`-不变的 `λ : FlowTriple → ℚˣ`，把 `relIso`、`bdIso`、`sStar`、`lamTilde` 同乘 `λ_t`，其余字段不动，仍满足全部字段（相关等式都是线性的），而 `mfCoefficient` 变成 `λ_t` 倍。

矛盾：`mfResolutionSemiBase`（572）的胞腔是**全部** `MFAugmentedResolutionCell`，`DgNerveDiagram` 必须对每个胞腔成立。
- 取单点流范畴（单生成元），它满足 `CircleLocalizationStatement` 的前提。
- 顶点微分为 0，`f₀₁₂` 因次数为 0，所以对任一 2-胞腔必须 `c₀₁·c₁₂ = c₀₂`。
- 只缩放 `01` 这条边得到另一个合法胞腔，于是又要 `λ·c₀₁·c₁₂ = c₀₂`。取 `λ = 2`，推出 `c₀₂ = 0`。
- 横截单点的虚计数是 `±1`，不是 0。若根本没有胞腔，`boundaryLifting π` 同样不成立。
- 结论：这样的 MF 模型不存在。

影响：
- `CircleLocalizationStatement`（1000）要求存在 `F`、`Ht`、`IsMFResolutionDiagram` 和 `boundaryLifting`，因此为假。
- `calculationTheorem` 要求 `Nonempty (liftData X v)`；`liftData`（`Specs/Full/FC/FloerVertex.lean:198`）→ `VertexComponent.mf : HF08MFModel`（108 行）是同一个 MF 模型。`X` 取单点时为假。

还差的一步（所以标“怀疑”）：“横截单点计数非零”用的是 Pardon 虚基本类的数学事实，没有逐行展开 `localPush` 验证。缩放引理本身很短，可以直接机器验证，

修法：让锥同调的归一化与 `relIso`、`relTermIso` 绑定，例如删掉独立任选的 `coneIso`，改用由 `localModel`、`relTermIso` 和几何定向典范导出的同构（VA05 的 `[E] ↦ 1`）。那样缩放 `relIso` 会迫使链反向缩放，计数不变。只钉 `relIso` 不够：缩放全部 `relTermIso` 是第二条缩放路径。

未核查：`FA.ResolutionChainData` 同样是 `relIso` 逐项、`coneIso` 独立（`FA.FloerTheory` 已因空 `X` 为假），修它时建议一并看。
