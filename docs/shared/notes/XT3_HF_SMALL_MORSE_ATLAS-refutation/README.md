# `XT3_HF_SMALL_MORSE_ATLAS` 反例与不可证性分析报告

- **卡代码**：`implicit-atlas:XT3_HF_SMALL_MORSE_ATLAS`
- **会话 ID**：`178e3342-d111-480b-808b-012f95308f8e`
- **目标**：`ImplicitAtlas.Full.HF.HamiltonianFloerSplit.SmallMorseAtlasStep`（`src/ImplicitAtlas/Specs/Full/HF/HamiltonianFloerSplit.lean:132-133`）
- **机器验证文件**：`docs/shared/notes/XT3_HF_SMALL_MORSE_ATLAS-refutation/Refute.lean`（经远端 `vl.sh check --kind LEAN --path scratch/Refute.lean` 验通，`job 6842cb82-ab4b-4f10-854c-5a6bf274dc17`，`PASSED`，零 `sorry` / 零新 `axiom` / 零 `admit` / 零 `native_decide`）

---

## 摘要

对 `SmallMorseAtlasStep`（`ContinuationAll → CappedGeometryAll → RevisedNeckAnalysis → TrajectoriesAll → SmallMorseAtlasAll`）及其依赖契约进行极简边界与宇宙层级体检后，发现**两个彼此独立的严重规格缺陷**：

1. **缺陷 1（Lean 4 内可严格证伪 `→ False`）**：`SmallMorseAtlasAll` 对 `{Bm Cm : ℕ → Type}` 与 `U : ∀ r, 1 ≤ r → AN.FloerUniversalCurve r (Bm r) (Cm r) ...` 全称量化，仅用 `∀ r h, (U r h).IsUniversal` 约束 `r ≥ 1`，**完全未约束未使用的 `r = 0` 槽位 `Bm 0`**；但结论 `HF06LocalContracts` 要求 `RevisedMetricFaithful ∅ (P ∅).data.md`，后者要求 **`∀ r : ℕ, ∃ D : GraphMetric (Bm r)`（包含 `r = 0`）**，从而强制 `T2Space (Bm 0)`。将 `Bm 0` 设为双原点直线 `TwoOrigin`（非 Hausdorff 的 `ChartedSpace ℝ`），同时在 `r ≥ 1` 保持任意万有曲线族 `U'`，即可在 0 维连通闭辛流形 `X = PUnit`（`E = Fin 0 → ℝ`）上严格推出 `False`。
2. **缺陷 2（宇宙层级基数悖论，在 Lean 4 标准集合论模型 `V_κ` 中恒假、不可证，且同时影响 `XT3_HF_CONNECTED_CALCULATION` 与父卡 `XT3_HAMILTONIAN_FLOER`）**：即使固定完全合法的万有曲线族 `U`（例如 `Bm 0 = PUnit`），`HF06SmallPointAtlasStatement`（以及 `HF08ConnectedFloerOutput`）要求存在 `R : MorseRevisedBReadout U B J₀ f`，其字段 `R.label_complete`（`src/ImplicitAtlas/Impl/Full/HF/MorseEquivariantSubatlas/Atlas.lean:43`）要求 **`Type 0` 索引集 `FA.cornerIndex ...` 满射到 `Type 1` 类型 `FloerThickeningIndex` 的全部容许元素**。在 `X = PUnit` 上取空余维 2 子流形 `D.carrier = ∅`（`r = 1`）与零扰动 `lam = 0`，可在 Lean 4 内严格推出 **`Small.{0} (AN.FloerObstruction 1)`**。在 Lean 4 的标准 Grothendieck 宇宙集合模型（`Type 0 = V_κ`）中，`AN.FloerObstruction 1` 的基数为 `κ`（每个单点集 `{x}` 均给出不同 0 维实表示），严格大于任意 `Type 0` 集合，故 `HF06SmallPointAtlasStatement` 在 Lean 4 中**不可证**。

---

## 缺陷 1 详解：`Bm 0` 未约束与 `RevisedMetricFaithful` 对 `r = 0` 要求 `GraphMetric`

### 1. 精确出处
- `src/ImplicitAtlas/Specs/Full/HF/HamiltonianFloerSplit.lean:84-99`（`SmallMorseAtlasAll`）：
  ```lean
  noncomputable def SmallMorseAtlasAll : Prop :=
    ∀ (E : Type) ... (X : Type) ... [ConnectedSpace X] (M : GW.ClosedSymplectic E X)
      {Bm Cm : ℕ → Type} [∀ r, TopologicalSpace (Bm r)] ...
      [∀ r, ChartedSpace (HBm r) (Bm r)] ...
      (U : ∀ r, 1 ≤ r → AN.FloerUniversalCurve r (Bm r) (Cm r) (IBm r) (ICm r)),
      (∀ r h, (U r h).IsUniversal) →
      (∀ J H₀, HF06SmallMorseLocalStatement (M := M) U J H₀) ∧
      (∀ Z J H₀, HF06SmallPointAtlasStatement (M := M) U Z J H₀)
  ```
- `src/ImplicitAtlas/Specs/Full/HF/MorseLocalization.lean:96-99`（`HF06LocalContracts`）：要求 `∀ J, RevisedMetricFaithful J (P J).data.md`。
- `src/ImplicitAtlas/Specs/Full/HF/MorseRevisedThickening.lean:677-680`（`RevisedMetricFaithful`）：
  ```lean
  def RevisedMetricFaithful (J : Finset (FloerThickeningIndex U σ γm γp))
      (md : RevisedMetricData J) : Prop :=
    (∀ r, ∃ D : GraphMetric (Bm r), letI := D.metric
      ∀ x y, md.old.baseDist r x y = dist x y) ∧ ...
  ```
- `src/ImplicitAtlas/Specs/Full/HF/StableTrajectories.lean:475-478`（`GraphMetric`）：包含 `metric : MetricSpace Y` 与 `compatible : metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = t`，因此 `Nonempty (GraphMetric Y) → T2Space Y`。

### 2. 机器验证反例定理（`Refute.lean`）
定理 `SmallMorseAtlasRefute.refute_SmallMorseAtlasAll_Bm0`（已通过 `job 6842cb82-ab4b-4f10-854c-5a6bf274dc17` 编译，零 `sorry` / 零 `axiom`）：
- 输入任意满足 `∀ r h, (U' r h).IsUniversal` 的万有曲线族 `U'`（对 `r ≥ 1`）与 `CappedGeometryAll`；
- 构造新族 `(Bm, Cm, ..., U)`：在 `r ≥ 1` 处与 `U'` 完全一致（从而 `∀ r h, (U r h).IsUniversal` 依然成立），仅在 `r = 0` 处令 `Bm 0 := TwoOrigin`（双原点直线，配备标准 `ChartedSpace ℝ TwoOrigin` 且 `¬ T2Space TwoOrigin`）；
- 取 0 维连通闭辛流形 `E0 := Fin 0 → ℝ`, `X0 := PUnit`, `M0 : GW.ClosedSymplectic E0 X0`, `J0 : MC.CompatibleJ M0`, `H0 := 0`, 平凡 Morse–Smale 梯度流 `F0`，显式构造的圆盘基本链 `unitDiskChain : DiskChain`，常值 0-单形 `constSimplex0 (δ/2)` 与 `J = ∅`；
- 由 `SmallMorseAtlasAll` 得到 `RevisedMetricFaithful ∅ (P ∅).data.md`，在 `r = 0` 处抽出 `D0 : GraphMetric TwoOrigin`，导出 `T2Space TwoOrigin`，与 `not_t2_TwoOrigin` 矛盾，证得 **`¬ HamiltonianFloerSplit.SmallMorseAtlasAll`**。

### 3. 建议修复方案（缺陷 1）
- **主修复（最贴合几何语义）**：将 `Specs/Full/HF/MorseRevisedThickening.lean:679` 的 `RevisedMetricFaithful`（以及同步检查 `Specs/Full/HF/OrdinaryFloerGeometry.lean:201` 的 `Ordinary.MetricFaithful`）中的
  `∀ r, ∃ D : GraphMetric (Bm r), ...`
  改为
  `∀ r, 1 ≤ r → ∃ D : GraphMetric (Bm r), ...`
  （所有实际增厚指标均满足 `α.1.datum.core.one_le_r : 1 ≤ α.1.datum.core.r`，几何上从未访问 `Bm 0`；经检索 `Impl/Full/HF/JointGromov/Saturated.lean` 也仅在 `α.1.datum.core.r` 处使用 `baseDist`）。
- **备选/补充**：若需在 `HamiltonianFloerSplit.lean` 保留旧 `RevisedMetricFaithful` 不动，则须在 `SmallMorseAtlasAll` 中额外假设 `∀ r, Nonempty (GraphMetric (Bm r))`（或将 `Bm 0` 限制为 `PUnit`/要求 `Nonempty (GraphMetric (Bm 0))`）。但从根源上看，修改 `RevisedMetricFaithful` 为 `1 ≤ r` 更合理。

---

## 缺陷 2 详解：`MorseRevisedBReadout.label_complete` 的 `Type 0 → Type 1` 基数不可证性

### 1. 精确出处
- `src/ImplicitAtlas/Impl/Full/HF/MorseEquivariantSubatlas/Atlas.lean:40-43`（被 `Specs/Full/HF/MorseLocalization.lean` 公开导入并进入 `HF06PointAtlasSpecification` / `HF06SmallPointAtlasStatement` / `HF08ConnectedFloerOutput`）：
  ```lean
  label : ∀ t s, FA.cornerIndex D.toFlowCategoryDiagram B.index t s →
    FloerThickeningIndex U (simplex t) (minus t) (plus t)
  label_injective : ∀ t s, Function.Injective (label t s)
  label_complete : ∀ t s α, RevisedAdmissibleFor {α} (stratum t s) → α ∈ Set.range (label t s)
  ```
- **对比 `Ordinary.Charts`**（`src/ImplicitAtlas/Specs/Full/HF/OrdinaryFloerGeometry.lean:323, 368`）：
  `Ordinary.Charts` 只要求单射 `label : Labels A t s ↪ Index U t` 与覆盖条件 `cover : ∀ x, ∃ I y, ...`，**刻意没有要求 `label_complete`**，正是为了避免把 `Type 1` 的全部增厚数据强行装进 `Type 0` 的 `FA.cornerIndex`。
- 经全库检索，**`label_complete` 在整个代码库中没有任何下游消费者引用**。

### 2. 机器验证定理（`Refute.lean`）
定理 `SmallMorseAtlasRefute.smallPointAtlas_implies_small_FloerObstruction`（已通过 `job 6842cb82-ab4b-4f10-854c-5a6bf274dc17` 编译，零 `sorry` / 零 `axiom`）：
- 对**任意**万有曲线族 `U`（完全不依赖 `Bm 0`！即使 `Bm 0 = PUnit` 也完全成立）及 `CappedGeometryAll`；
- 仅假设 `HF06SmallPointAtlasStatement (M := M0) U pointSimpBase J0 H0`；
- 构造点单形基 `pointSimpBase` 上的 1-单形流三元组 `t = ⟨1, (), p0, p0, Or.inl zero_lt_one⟩`，利用主线已证的 `waveLaws_holds` 构造稳定的 1-段常值 Morse 轨迹 `oneMorsePath`，经 `R.morse_homeo t` 与 `R.base t` 证得 `G.X.obj t` 非空（`¬ IsInitialObj`），从而存在顶层 `s := FA.FModule.Strata.top G.X t hSupp` 与对应组合层 `st := R.stratum t s`（`0 < st.blocks`）；
- 对每个障碍表示 `V : AN.FloerObstruction 1`，取空余维 2 子流形 `emptyCornerSubmanifold`（`carrier = ∅`、`r = 1`）与零垂直扰动 `zeroPerturbation (U 1 le_rfl) V`，得到容许指标 `mkIdx V : FloerThickeningIndex U (R.simplex t) (R.minus t) (R.plus t)`，且 `RevisedAdmissibleFor {mkIdx V} st` 恒成立；
- 由 `R.label_complete t s (mkIdx V)` 与 `Function.Injective mkIdx` 得到单射 `g : AN.FloerObstruction 1 → FA.cornerIndex ...`（值域在 `Type 0`），从而证得：
  **`Small.{0} (AN.FloerObstruction 1)`**。

### 3. 为什么导致 Lean 4 不可证
- `AN.FloerObstruction 1` 含字段 `carrier : Type`（宇宙 `Type 0`）。在 Lean 4（CIC + `propext` + `Classical.choice` + `Quot.sound`）的标准 Grothendieck 宇宙集合模型（`Type 0 = V_κ`, `Type 1 = V_λ`, `κ < λ` 不可达基数）中，对每个 `x ∈ V_κ`，单点集 `{x} ∈ V_κ` 均携带一个 0 维实向量空间与平凡 `S_1` 表示，给出 `κ` 个互不相等的 `AN.FloerObstruction 1` 元素；而任意 `I : Type 0` 的基数严格小于 `κ`，故 `Small.{0} (AN.FloerObstruction 1)` 在标准模型中**严格为假**。
- 由 Lean 4 相对于标准集合模型的可靠性，**在 Lean 4 中不存在任何 `HF06SmallPointAtlasStatement` 的证明**。这同时阻塞：
  - `XT3_HF_SMALL_MORSE_ATLAS`（`SmallMorseAtlasStep`）
  - `XT3_HF_CONNECTED_CALCULATION`（`ConnectedCalculationStep` 中 `HF08ActualCalculation` 也含 `MorseRevisedBReadout`）
  - 父卡 `XT3_HAMILTONIAN_FLOER`（`HF08ConnectedFloerOutput` 含 `∀ Z J H₀, HF06SmallPointAtlasStatement`）

### 4. 建议修复方案（缺陷 2）
- 在 `src/ImplicitAtlas/Impl/Full/HF/MorseEquivariantSubatlas/Atlas.lean:43` **删除 `MorseRevisedBReadout.label_complete`**（可参照 `Ordinary.Charts` 只保留 `label_injective`，并将覆盖性要求放在 `MorseRevisedBReadout` 或已有的 `MorseInvariantAtlasStatement` 中，即要求每个层中的每条稳定轨线都被 `B` 的某个由 `label` 选出的正则 `Type 0` 有限集图卡覆盖，且存在不变正则提升，无需把 `Type 1` 全部增厚数据都纳入 `Type 0` 索引集）。
- 需经用户同意后，通过一次 `MAINTENANCE` 卡同步修复缺陷 1（`MorseRevisedThickening.lean:679`，可选同步 `OrdinaryFloerGeometry.lean:201`）与缺陷 2（`MorseEquivariantSubatlas/Atlas.lean:43`）。
