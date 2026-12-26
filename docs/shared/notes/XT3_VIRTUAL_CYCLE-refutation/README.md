# XT3_VIRTUAL_CYCLE：`VA.VirtualCycle` 为假，一次修复清单

目标 `verify_XT3_VIRTUAL_CYCLE : ImplicitAtlas.Full.VA.VirtualCycle`。`VirtualCycle` 是 15 个合取项
（`src/ImplicitAtlas/Specs/Full/VA/VirtualCycleStatement.lean:89`），其中第 2、4、11、14、15 项有无条件的
Lean 反例，第 6 项有条件反例。任一项为假，整个目标就不可证。

下文路径省略前缀 `src/ImplicitAtlas/Specs/Full/VA/`。论文指 Pardon arXiv:1309.2370v6
（`docs/shared/papers/`）。

## 总表

| 项 | 文件:行 | 问题 | 验证程度 | 建议改法 | 要改的文件 |
|---|---|---|---|---|---|
| 2a | EquivariantDeformation.lean:416 `DeformationManifoldStatement`；:431 `BoundaryTameEmbeddingStatement` | 要求图卡像 `e.target` 在 `H` 中开且含于 `range I₀`，像就全在内部，`boundaryPart` 非空时与边界刻画矛盾；边界部分的图卡同样要求开像，迫使 `boundaryPart` 是开集。另外 `n` 与 `H` 无任何联系 | Lean：`Half.not_virtualCycle_manifold`、`Half.not_virtualCycle_boundaryTame` | 换成 `Impl/Full/VA/DeformationCharts/Basic.lean:455 proved` 的结论（见下） | EquivariantDeformation.lean、VirtualCycleStatement.lean:96、Projections |
| 2b | EquivariantDeformation.lean:378 `ExtensionMapStatement` | `A`、`A'` 之间没有任何扩张关系；结论又同时要求 `e` 的新分量等于 `v`、且 `Φ(p,v)∈supp ↔ p∈supp`，而 `supp` 要求 `e=0` | Lean：`Pt.not_virtualCycle_extension` | 加真正的子图册扩张数据，支撑条件改为 `↔ p∈supp ∧ v=0` | 同上 |
| 4 | OrientedComparison.lean:342 `IsAbsoluteOrientationIdentification`（被 :520 `OrientedComparisonStatement` 的 `∃!` 使用） | `M : ℕ` 与 `hM` 放在整条刻画的最外层；`chainShift ≤ 0` 时不存在这样的 `M`，内部点和边界点两个子句一起变空，`j` 与 `-j` 都满足，`∃!` 假 | Lean：`Pt.not_virtualCycle_orientedComparison` | `M`、`hM`、`a` 只放进边界点子句；内部点子句取 `z=(a', b)`，`a'` 任意 | OrientedComparison.lean |
| 6 | OrientedComparison.lean:769 `PairSequenceStatement` | 同一根源：`ja` 与 `-ja` 都合法，方块不能同时交换 | Lean 条件版：`Pt.not_pairSequence`（给定满足谓词的 `jr`、`ja`；它们的存在性未在 Lean 中构造） | 第 4 项修好后应一并解决（未验证） | 无额外改动 |
| 11 | StratumTotal.lean:50 `CoboundaryAnticommute`（VirtualCycleStatement.lean:187 无条件断言） | 定向数据是抽象的：四个层组成的方块、余边缘全取恒等，和为 `1+1≠0` | Lean：`Refute.not_virtualCycle_anticommute` | 首选补几何条件后证明；备选删掉无条件合取（较弱），见下 | 见下 |
| 14 | AtlasProductCore.lean:253 `ProductOrientationStatement` | `dim₁`、`dim₂` 任意：乘积的余维一关系可以两个因子同时动（`+2` 与 `-1`），此时没有要求的宇称 | Lean：`Refute.not_virtualCycle_orientation` | 加前提 `StrictMono dim₁`、`StrictMono dim₂` | AtlasProductCore.lean、VirtualCycleStatement.lean:235 |
| 15 | AtlasProductCore.lean:263 `ProductStratifiedAtlasStatement` | 同上（它包含第 14 项） | Lean：`Refute.not_virtualCycle_product` | 加前提 `StrictMono SA.baseStrata.dim`、`StrictMono SB.baseStrata.dim` | AtlasProductCore.lean、VirtualCycleStatement.lean:243 |

Lean 文件（本目录）：`Refute2.lean`（第 11、14、15 项）、`Refute3.lean`（第 2、4、6 项）。两者都作为会话
`scratch/` 文件编译通过（job `36f94c29-…`、`d3c11422-…`），公理只有 `propext`、`Classical.choice`、
`Quot.sound`。同目录的 `Refute.lean` 针对旧版目标（空图册反例），已过时。

## 改法细节

### 第 2a 项

`proved`（已集成、无 `sorry`）正是 Pardon Lemma 4.3.1 的内容。建议合取项写成它的签名：

```
∀ I J, I ⊆ J → ∀ (n : ℕ) [NeZero n], (n : ℤ) = d + dimE univ + #I →
  ∃ c : ChartedSpace (EuclideanHalfSpace n) (deform A I J),
    boundaryPoints n _ = boundaryPart A I J ∪ ⋃ α ∈ I, face A I J α ∧
    IsTameBoundarySubmanifold n _ (boundaryPart A I J)
```

`I ⊆ J` 不丢信息（`deform` 的定义含 `I ⊆ J`，否则为空）。它比原陈述强在模型固定为 `n` 维半空间。
原陈述允许 `n = 0`，若要保留，需另写“离散、无边界”（未验证）。

### 第 2b 项

Pardon (4.2.1) 针对 `A ⊆ A'`，`t_{A'∖A}=0`，新分量 `v ∈ E_{A'∖A}`；`X^K` 是 `e=0` 且落在 `K` 上。
所以像点在支撑里当且仅当 `p` 在支撑里且 `v=0`。只改结论不够：`pad` 对 `e` 的新分量没有约束，
可以取 `e` 的新分量为 `dist(p, supp)`，满足现有三条假设但让结论失败（手审）。
建议让 `A` 就是 `A'` 在子指标集上的限制（`Specs/Full/GA/Restriction.lean` 已有 `IsSubatlas`），
`pad` 取典范的零扩张而不是任意映射。

### 第 4 项

`z` 的两个分量中，内部点的值只由第二个分量 `b` 决定（第一个分量支在边界上），所以内部子句对任意
第一分量成立。这样只增强刻画、不弱化任何结论；`chainShift = 0` 时内部子句仍非空。
“增强后 `∃!` 可证”未验证。

### 第 11 项

事实：

- `StratumSquareZeroStatement`（:464）、`StratumQuasiIsoStatement`（:1400）、
  `StratumOrientationSquareStatement`（:1411）都把 `CoboundaryAnticommute` 当前提；
  `StratumSupportStatement`（:1443）不需要它。
- Pardon p.50：`d²=0` 由 Lemma 6.1.5 与余边缘映射和几何边界映射的相容性（图 (6.1.1)）推出，是定理而非假设。
- Lean 里 `NormalOrientationCompatibility.boundaryIso`
  （CellStrata.lean:457）是任意线性同构族，没有任何条件说它是几何边界映射，所以从现有数据推不出反交换，
  只限制到正则点也不行（正方形 `[0,1]²` 上定向层平凡、各映射全取恒等，仍满足 `diagram_611`，角点处和为 2；手审）。

首选（不弱化论文结论）：

1. `NormalOrientationCompatibility`（CellStrata.lean:448）增加字段：在 `(X_I^reg)_{≤s}` 上，跨每个余维二区间
   `s ≤ u` 的 `boundaryIso` 复合之和为零（几何边界映射的性质）。
2. `CoboundaryAnticommute` 的触发条件从“层在某个图卡点出现”改为“在某个**正则**图卡点出现”
   （`∃ J x, x ∈ reg J ∧ chartLevel J x ≤ s`）。非正则点处没有任何几何约束，现有反例正是利用这一点。
3. 证明：对两条路各用两次 `diagram_611`，再用 Lemma 6.1.5(v)（余维二处恰有两个中间层；局部模型由
   `stratified_lifts` 在 `I = J` 处给出）。
4. `Impl/Full/VA/StratumTotal` 中 `d²` 的证明要补“只在非正则点出现的层，其项为零”
   （`deform` 的点都带正则图卡点）；边界与闭层限制的构造要补新字段。以上均未验证。

备选（改动小，但结论弱于论文）：只删掉 VirtualCycleStatement.lean:187 处的无条件
`CoboundaryAnticommute`。其余分层陈述内部一致，但 `d²=0` 只剩条件形式。

### 第 14、15 项

Pardon 的胞腔分层里，非空层满足 `s < t ⇒ dim s < dim t`（Lemma 6.1.5(i)、(ii)），此时乘积的余维一关系只能有
一个因子动一步。`StrictMono` 只排除带空层的退化数据。弱单调不够。只对 `s ≤ t` 的单步加条件能修 14、
修不了 15。加前提后这两项是否可证未验证。

另有保真问题（不使目标为假）：`ProductOrientationData`（:231）第二方向是 `1 ⊗ ∂₂`，缺 Koszul 号
`(-1)^{|o_s|}`，两个方向交换而非反交换。若按第 11 项首选方案加反交换要求，这里要一起改。

## 其余合取项

| 项 | 结论 |
|---|---|
| 1 `VirtualTotalStatement` | 手审未发现反例（未形式验证） |
| 3 `TrivialCompatStatement` | 手审认为成立 |
| 4 的其他子命题（`pureComparison`、`SliceQuasiIso`、`PartialZeroth`） | 手审未发现反例；`PartialZeroth` 相对部分已证 |
| 5 `VirtualCone` / 长正合列 | 手审未发现反例 |
| 7–9 §5 各陈述 | 手审未发现反例（它们依赖第 4 项识别的存在唯一，需随第 4 项复查） |
| 10 胞腔分层与限制 | 手审未发现反例 |
| 11 的其他子命题 | 手审未发现反例 |
| 12、13 相对外积 | **真但空**：`RelativeExteriorProduct`（AtlasProductCore.lean:286）各映射全取零即可满足。`tautologicalOnPoints`（:476）有定义但没有进目标；建议把它加入第 12 项 |

“手审”指只读代码与论文的人工检查，没有编译。
