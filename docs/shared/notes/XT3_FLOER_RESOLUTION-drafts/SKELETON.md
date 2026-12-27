# Prop. 7.5.5（boundaryLifting π）纸面骨架与合并 FIX 清单

worker-9，会话 0062bd6a。基线与主线一致。以下是纸面分析，没有做 Lean 反例或类型预检。

## 0. 结论

补上 §3 的数据后，骨架按论文逐步能走通。**现有定义下**第 1、4、10 步走不通：下层面数据可任意选时，没有保证顶层有解。
这是形式论证，不是已经构造出的反例。
更正一处：我在定向卡笔记里写过“拉回识别缺自然性不进入提升性质”，这个判断是错的。

需要你裁决一项：拉回部分用哪种修法（§4）。

## 1. 设定

- `F : ResolutionFaceData` 是存在量化的，由我们选：`F.face ρ g := ρ` 沿 `g : Δᵏ → Δᵐ` 预复合。
  `toSemiMap` 复合；所有按三元组索引的字段取 `t ↦ 原字段 (g_* t)`。
  `Δⁿ` 面映射的 `comm` 是 `rfl`，`along` 里的 `cast` 可定义性消去，`face_id`/`face_comp`/`twistedCoefficientAt_face` 应是直接的。
- `π ρ := ρ.toSemiMap.app n top`。给定 σ 和相容的真面数据 `b.part`，要造 τ 使 `F.face τ f = b.part m f`（**严格相等**）。
- τ 在非顶单形的三元组上直接取面数据（相容性来自 `part_face`）。
  在顶单形三元组上，按 (p,q) 区间归纳、按 H 轨道代表元构造（H 作用自由，`FlowCategory.lean:105`）。

## 2. 逐步填充（顶三元组 t）

| 步 | 论文 | 字段 | t 上怎么给 | 依赖的修正 |
|---|---|---|---|---|
| 1 | f\*X, f\*A, f\*ω | `pullbackDiagram/Atlas/Orientation`, `pullback_*` | 由 toSemiMap 决定 | **A** |
| 2 | (ii) B | `B`, `B_finite/invariant`, `subAtlasB*` | 紧性取有限覆盖，轨道搬运；跨三元组无包含条件（各三元组指标集独立） | D |
| 3 | (iii) [E_α] | `obsLabel*`, `cycle*` | `chosenVectorCycle (label α)`（VectorCycle.lean 已编译） | — |
| 4 | §7.3 结构 | `augData`, `augCoh/Obs/Push`, `faceData`, `prodData` | 全部由 (图册, B, cycle) 决定；Coherent/EZ 都是 Prop，是一般定理 | **B C E F** |
| 5 | C_vir, C(E) | `relFModule/bdFModule/obstruction`, `*Iso`, `*Pinned`, `sStarData`, `const`, `coneIso*`, `topVectorCycle`, `fundamentalCycle*` | 下层取面数据，顶层取典范值经 `*Iso` 共轭；F-模律由典范律共轭得到 | B E |
| 6 | (iv) λ（关键步） | `chainSystem`, `mu*`, `d_chain`, `pair_class` | 7.4.9：`[μ_t] = dω`。用下层 `pair_class`、`coneIso_pinned`、相干定向的 pinned，层论比较 (7.5.5)–(7.5.13) | **E**（号错则类对不上） |
| 7 | QC | `replacement` | colim_∂(下层 Q) → C(E)(t) 的映射柱（7.4.4 给余纤维） | — |
| 8 | (v) λ̃ | `lamSystem`, `pi_lamTilde` | 满拟同构提升（7.4.8） | — |
| 9 | (vi) [[E]] | `fundamentalMap`, `fundamental_to_one` | 7.4.11 延拓余圈。复形链次数下有界、投射、H_i=0 (i<0) 时对任意 R 成立（下有界按构造应成立，未逐条核实） | — |
| 10 | H 不变性 | `relAct*`, `replacementAct*`, `*_invariant` | 代表元上造，再搬运到整个轨道 | **G** |

## 3. 缺口（下层面数据可任意取时，顶层方程没有保证有解）

- **A 拉回**：`pullback_pinned` 只是逐三元组的 `Nonempty`，与 restr/face/prod 无任何交换性。
  面数据的图册可以把角点识别扭一个自同构，顶层要同时接上各面，扭曲不一定能延拓。
- **B 闭链**：`restrCycle`、`faceCycle`、`ProductInput.cycle` 是任意基本闭链，和字段 (iii) 的 `cycle` 毫无联系（与论文不符）。
  下层只需满足下层的相容律；顶层要同时和多个面接上（链级严格等式），没有保证有解。
  修：`AugmentationData` 只带种子 `cyc`（逐指标），其余闭链统一 def 为 `cycleProd cyc (新指标)`；`augData.cyc = ρ.cycle`。
- **C** `augData.ident` 自由。修：钉为拉回图册识别在子图册上的限制。
- **D** `subAtlasB` 的 `orientData/normalData/chartLevel` 自由。修：def 为限制。
- **E 号**：`faceSign/obsFaceSign/sign/obsSign` 自由。修：def 为典范值。
  数值等 w7 的外积卡合并后算（该卡仍 ACTIVE），并手算带三重积角点、奇数障碍维的例子，查 face_face、结合律和 `[μ]=dω`。
- **F（新）** `ProductInput.ident_chart` 用的是自己存在量化的 `e`，和外积用的图卡同胚没有关系。
  修：改用 w7 草稿里 `RelativeExteriorProduct.chart`。
- **G（新）** `relAct`/`replacementAct` 只有单位律和乘法律，和面/积映射、π 不交换。
  于是顶层 `dλ_{gt}`（下层 `λ_{g·}` 的面）不必等于典范作用下的 `g·dλ_t`；另找满足 `relAct` 律的链同构没有保证。
  修：`relAct` 直接 def 为 barAct 诱导的典范作用；`replacementAct` 保留字段，加 `_face`、`_prod`、`_π` 三条交换律。

## 4. 拉回部分的两种修法（请裁决）

- **甲（推荐）**：`pullbackDiagram/Atlas/Orientation` 改成 toSemiMap 的典范拉回 def（论文 7.5.4 就是字面拉回）。
  提升里第 1 步自动成立，没有依赖类型粘合。
  代价：典范拉回构造要先进主线（Specs 可 import Impl），估计 800–1500 行。
  这件工作 XT3 本来就要做（现在造 ρ 也得造拉回图册），只是顺序提前。
- **乙**：保留字段，识别改成数据并加与 restr/face/prod/θ 的自然性律。
  这张 FIX 很小，但 KAN 要按“下层/顶层”分情形重拼图册和 10 条相容律，带大量 cast。

甲的顺序：① 典范拉回构造（XT3 拆出的子卡，只动 Impl）→ ② 本 FIX → ③ XT3 其余部分。

## 5. ownedPaths（甲）

- `src/ImplicitAtlas/Specs/Full/FA/ResolutionAtlasData.lean`
- `src/ImplicitAtlas/Specs/Full/FA/ResolutionChainData.lean`
- `src/ImplicitAtlas/Specs/Full/FA/ResolutionFundamentalData.lean`
- `src/ImplicitAtlas/Specs/Full/FA/ResolutionPinning.lean`（文档注释）
- `src/ImplicitAtlas/Impl/Full/FA/AugmentedFlow/{Flow,Faces,Obstruction}.lean`
- `src/ImplicitAtlas/Impl/Full/FA/AugmentedFlow/CycleProduct.lean`（新）
- `src/ImplicitAtlas/Impl/Full/FA/FundamentalToOneRegression/Main.lean`
- `notes/<卡号>.tex`

依赖：w7 的 FIX_VA_EXTERIOR_PRODUCT_PINNING（E、F）；甲还依赖①。

## 6. 你那四点

1. MF：`faceHom/prodHom/obsFaceHom/obsProdHom` 是自由的 `DiagramHom`，`geom` 的号只出现在 docstring。钉号不会让 MF 数据变空，`LocalizationStatement` 不用改。`geom` 的闭链字段变成种子 `cyc`，主线里没有代码构造它。
2. 7 个 target（FA04、FA06、FA06-A、A1、A2、A2b1、A2b2）：只有 A2b1/A2b2 用 `rfl`/`Iff.rfl` 依赖 `extends` 链上的 `toSemiMap`，保留 `extends` 就不断。
3. w8 用的名字全部保留（def 与原字段同名）。
4. 构造这些结构体的只有 `FundamentalToOneRegression/Main.lean`（已在清单里）。
