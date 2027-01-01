# XT3_GW_REG_FAMILY_FREDHOLM_INDEX_FORMULA：拆分草稿

**未编译，仅供参考。** 本目录的 Lean 文件没有经过任何编译；引理名、类型类实例、证明步骤都可能有错。用不用、改不改由领卡的人决定。

原文：Pardon, arXiv:1309.2370v6, 附录 B.4–B.5，(B.5.7)–(B.5.9)。

## 思路

紧模型算子 `D_c = D₀ ⊕ b + K`（定义域 = 节点匹配且带切点约束的 `W^{k,2}` × E）。它的指标由已合入的 `normalization_real_index`、`nodal_index_transfer`、`CompactFredholm.proved` 给出。再用 `comparison_criterion` 和加权算子 `(w.f p).D` 比较：需要单射 `i : L×E → X`、单射且像稠密的 `j : Y → H`、交换图、提升性质。命题已经假设 `D` 是 Fredholm，所以不需要加权先验估计。

## 三条子命题（`Parts.lean`）

子卡之间不能互相依赖，所以后一张要用前一张的结论时，都写成了命题的前提。

### A `LinearizeStatement`：线性化公式
对 `p` 近 0 和任意拉回丛 `B`、标架 `F`，存在整个闭合正规化面上光滑的零阶 (0,1) 项 `Z`（含节点原像）、有限个连续线性泛函 `λ_i : X →L ℝ` 和光滑形式 `β_i`（在奇点附近为零），使正则点处
`formValue (D ξ) = e (localOperator (localField ξ) + Z · localField ξ + Σ λ_i ξ • β_i)`。

- `λ_i` 定义在整个源空间 `X` 上，**包含 E 分量（障碍系数）**，不能只定义在场分量上。
- 可用材料：`EquationAt` 的 `HasDerivAt` 子句；`Tube.Good` 的 `exp x 0 = x`、`d exp = id`、`pt x x = id`；扰动项光滑性见 `Residual.Diff.Core.Formula.perturbCoord_contDiffAt`；移动标记点见 `Residual.Diff.Points.Basic.proved`（`UniformMovingPoints`）。已有的逐点公式 `coreFormula_eq_coreForm`、`neckForm_diffForm_eq` 用的是 core/neck 标架，且不含节点原像点，只能作参照。

### B `EmbedStatement`：紧侧嵌入加权空间
对任意满足 `Incidence` 的节点对和切点、任意 `Model`，存在 `i`、`j` 满足 `Coordinates`。

- 盘上的 `W^{k,2}` 函数减去节点值后，在柱坐标里属于 `δ<1` 的加权空间；`dz̄` 系数多一个 `|z|`；稠密性用颈部截断加紧支光滑逼近；连续性可以用闭图像定理。
- `Coordinates.form_ext`（H 中元素由各 core 上的值决定）也归 B 证：`ChartSystem.core_cover` 使每个点落在某个开的 core 里（`isOpen_core`）；差在正则点非零时由连续性在开集上非零，与该 core 上 a.e. 为零矛盾；奇点处两者都是 0；`toRiem` 满射；`w.form p` 单射（`SpacesAt`）。

### C `LiftStatement`：穿孔处的正则性提升
前提：A 的 `Linearization`、B 的 `Coordinates`。结论：`D x ∈ range j → x ∈ range i`。

- 分析部分有现成结论（`ChartNodeRemovability`）：`ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.localEllipticAnalysis.2.2.2.2`（定义见 `Specs/Full/EL/EllipticLocal.lean`）。弱方程在 `U \ N` 上成立、`u η` 在 `U` 上连续、`η ∈ W^{k-1,2}_loc` 时，推出弱方程在 `U` 上成立且 `u ∈ W^{k,2}_loc`。
- 还要做的：由 `CylSq` 得到节点处的连续延拓（公共节点值即节点匹配）；`C^1` 经典解是弱解；把局部 `W^{k,2}` 拼成 `W` 中元素。

## 文件和编译顺序

1. `Parts.lean` → `src/ImplicitAtlas/Specs/Full/GW/AtlasFredholmFormulaParts.lean`。**先单独编这一个**。
2. `Bundle.lean`（拉回丛 `exists_pullbackBundle`）、`Points.lean`（节点对与切点 `exists_incidence`）、`Model.lean`（紧模型的实现和指标，任意紧扰动 `K`）、`Absorb.lean`（把 `Z` 吸进联络）、`Strong.lean`（三条分析小引理）。
3. `Reduction.lean`：`formula_of : LinearizeStatement → EmbedStatement → LiftStatement → PregluingClass → Index.NearbyIndexFormula`。

第 2、3 组放在 `Impl/Full/GW/AtlasRegularity/GeometricFamily/Fredholm/NearbyIndex/Formula/`（import 路径按这个写的）。

## 注意点

- `Bundle.lean` 最长（约一千行），估计编译错误主要出在这里。
- `Reduction.lean` 特意不 `open ImplicitAtlas.Full.GW.Vertical`（那里也有 `Model` 和 `Coordinates`，会撞名）；`Parts.lean` 开头 `open` 了它，如果报歧义照此处理。
- 节点下标集是 `{j // p.1 j = 0}`，可以为空，`Γ.N` 也可能不连通；`p` 近 0 时有些节点可能已经被光滑掉。
- `6 ≤ D.k` 直接从 `g.Good` 里取，不需要加前提。
- `EmbedStatement`、`LiftStatement` 里的 `Model` 是任意给的；父卡归约里自己造了一个（见 `Reduction.lean`）。
- 编译时的通用坑见同级目录 `../XT3_GW_REG_FAMILY_FREDHOLM_INDEX_WEIGHTED/README.md` 末节。
