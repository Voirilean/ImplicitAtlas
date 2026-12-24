# PR_ANALYSIS · 目标审计：`AN.GluingAnalysis` 第 1 合取项仍为假，及**无需改动 `HF/FloerAtlas.lean` 的规格修复方案**

- 日期：2026-12-24；会话 `0eeee920-2b45-474f-97d8-6ac100933925`（卡片 `PR_ANALYSIS`，状态 `ACTIVE`）。
- 结论：**锁定目标 `verify_pr_analysis : EL.FredholmAnalysis ∧ AN.GluingAnalysis ∧ DM.CurveFamilies`
  在当前主线（`headRevisionSeq = 673`）下仍然为假**，根因与 PRB01 的三次 `INVALID_STATEMENT`
  完全相同；`Specs/Full/AN/GluingOrientation.lean` 至今未改（sha256 `350964a0…`）。
- 本会话的独立复核（两次远程 `LEAN` 作业，均 **PASSED**，公理审计仅
  `propext / Classical.choice / Quot.sound`）：
  - `629b03fe-9228-448e-b834-fe54d99c1d34`：`scratch/Refute.lean` 证出
    `¬ (EL.FredholmAnalysis ∧ AN.GluingAnalysis ∧ DM.CurveFamilies)`；
  - `fe6ace7a-6857-4c9b-ba8a-2e07b23e5e63`：同一文件加入下文的
    `topologicalSubmersionAt_surjective`（非局部性引理）后再次 PASSED。

## 1. 为什么是假的：`TopologicalSubmersionAt` 根本不是局部条件

现行定义（`GluingOrientation.lean:60-66`）：

```lean
def TopologicalSubmersionAt {M Z : Type} [TopologicalSpace M] [AddCommGroup Z] [Module ℝ Z]
    [TopologicalSpace Z] (π : M → Z) (S : Set M) (x : M) (n m : ℕ) : Prop :=
  ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ S ∧
    ∃ e : ↥U ≃ₜ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)),
      ∃ φ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] Z, ∀ t : ↥U, π t = φ (e t).1
```

`e` 是**到整个 `ℝⁿ × ℝᵐ` 上的同胚**（即满射），`φ` 是**线性等价**（即满射），故
`π (U) = φ (ℝⁿ) = Z`。于是：

```lean
/-- 任何一点满足 `TopologicalSubmersionAt` 都强制 `π '' S = Z`：该结论是全局满射性，而非局部淹没。 -/
theorem topologicalSubmersionAt_surjective {M Z : Type} [TopologicalSpace M] [AddCommGroup Z]
    [Module ℝ Z] [TopologicalSpace Z] {π : M → Z} {S : Set M} {x : M} {n m : ℕ}
    (h : TopologicalSubmersionAt π S x n m) : ∀ z : Z, ∃ t ∈ S, π t = z := by
  obtain ⟨U, hUo, hx, hUr, e, φ, hproj⟩ := h
  intro z
  have ht : (e.symm (φ.symm z, 0) : M) ∈ U := (e.symm (φ.symm z, 0)).property
  refine ⟨e.symm (φ.symm z, 0), hUr ht, ?_⟩
  have h1 := hproj (e.symm (φ.symm z, 0))
  rw [Homeomorph.apply_symm_apply] at h1
  simpa using h1
```

这与 Pardon 的原意不符：B.1.1 (iii) 的局部淹没只要求 `π (U)` 在 `Z` 中**开**，不要求 `π (U) = Z`。
真实淹没（如 `Prod.fst : ℝ × ℝ → ℝ`）在局部图卡上只给出 `π (U) = 开区间`，永远无法覆盖整个 `Z`。

反例（`E = EuclideanSpace ℝ (Fin 1)`，`M = E × E`，`Z = E`，`b = Prod.fst`，
`reg = {t | t.1 0 ≠ 1}`，`n = m = 1`）：

- `reg` 开且含原点；每点 `x ∈ reg` 取 `Q = M`、`g = id`、`q₀ = x`、`a = Prod.fst`，
  `U₁ = reg` 见证 `projectedChart`（`g '' U₁ = reg` 开、含于 `reg`、`b ∘ g = a`、恒等同胚），
  `U₂ = univ` 上的恒等乘积结构见证 `SourceProductStructure`；
- 但若原点处存在 `e, φ`，则 `topologicalSubmersionAt_surjective` 给出 `t ∈ reg` 使 `b t = v = (1)`，
  与 `t ∈ reg`（即 `b t ≠ (1)`）矛盾。

完整代码见 `sessions/0eeee920-…/Refute.lean`（并已在本会话 `scratch/Refute.lean` 编译通过）。
前两次报告的完整反例亦见 `docs/shared/notes/PR_ANALYSIS-GluingAnalysis-counterexample.md`。

**注意**：`GluingChartDimension`（`GluingOrientation.lean:127-134`，PRB02 的锁定目标）的结论
同样是 `TopologicalSubmersionAt`，因此**也被同一缺陷污染**；只修 PRB01 的目标不够。

## 2. 修复方案（关键：不要改 `φ` 的类型，也不要改 `e` 的存在量词位置）

维护卡 `FIX_AN_LOCAL_PRODUCT_SUBMERSION` 的前两次失败（`hlxy`，作业 `af9a1bcb`、`8960652a`）
都是因为改动了 `∃` 的**结构**：`Specs/Full/HF/FloerAtlas.lean:493-497` 有

```lean
example : ¬ AN.TopologicalSubmersionAt (M := ℝ × ℝ) (Z := ℝ) Prod.snd Set.univ (0,0) 2 1 := by
  rintro ⟨U, hU, hx, hS, e, φ, hp⟩
  have h := φ.finrank_eq
  simp at h
```

它按 `U, IsOpen U, x ∈ U, U ⊆ S, e, φ, ∀ t` 的**位置**析构，并使用 `φ.finrank_eq`
（`φ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] Z` 是 `LinearEquiv`）。任何把 `φ` 换成
`IsOpenEmbedding`、或在 `e` 与 `φ` 之间插入合取项的改动都会让该 `example` 失效，
而该文件不在维护卡的 `ownedPaths` 内（`CHECK` 永远无法通过）。

### 方案 A（推荐，零外溢）：保留旧定义名，新增“开像版”定义并切换消费方

```lean
/-- B.1.1 (iii) 的正确局部形式：`U` 上的图卡只同胚到 `ℝⁿ × ℝᵐ` 的一个**开子集** `W`。 -/
def TopologicalSubmersionChartAt {M Z : Type} [TopologicalSpace M] [AddCommGroup Z] [Module ℝ Z]
    [TopologicalSpace Z] (π : M → Z) (S : Set M) (x : M) (n m : ℕ) : Prop :=
  ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ S ∧
    ∃ W : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)), IsOpen W ∧
      ∃ e : ↥U ≃ₜ ↥W, ∃ φ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] Z, ∀ t : ↥U, π t = φ (e t).1
```

- `TopologicalSubmersionAt` **原样保留**（于是 `HF/FloerAtlas.lean:493-497` 继续编译，
  且它作为“更强（要求 `π (U) = Z`）”的记号仍然是良定义的）；
- 把 `RegularSetIsManifold` 与 `GluingChartDimension` 的结论换成 `TopologicalSubmersionChartAt`；
- `FIX` 卡已拥有 `Targets/PRB01.lean`，可同步改写 PRB01 的锁定目标。

### 方案 B（若坚持只保留一个定义）：必须同时把 `FloerAtlas.lean` 加入维护卡 `ownedPaths`

## 3. 修复后 `RegularSetIsManifold` / `GluingGermGivesChart` / `GluingChartDimension` 均可证

设 `x ∈ reg`，取 `projectedChart g q₀ x reg a b` 的 `U₁ ∋ q₀` 与
`SourceProductStructure a q₀ n m` 的 `U₂ ∋ q₀`（两者都在**同一个**源空间 `Q` 中，这是关键）。

1. `V := U₁ ∩ U₂` 开且含 `q₀`；
2. `U := g '' V`：因 `g | U₁` 是到开集 `g '' U₁` 上的同胚，`U` 在 `M` 中开，含 `x`，且 `U ⊆ g '' U₁ ⊆ reg`；
3. `W := e₂ '' V`：因 `e₂` 是同胚，`W` 在 `ℝⁿ × ℝᵐ` 中开；
4. `e := (e₂ | V) ∘ (g | V)⁻¹ : ↥U ≃ₜ ↥W`；对 `t = g s ∈ U`（`s ∈ V ⊆ U₁ ∩ U₂`）：
   `b t = b (g s) = a s = φ ((e₂ s).1) = φ ((e t).1)`。
5. `IsOpen reg`：每点的 `g '' U₁` 开且含于 `reg`，`reg` 是这些开集之并；
6. `LocallyEuclideanOfDimension reg (n + m)`：`U ≃ₜ W ⊆ ℝⁿ×ℝᵐ` 开，取 `W` 中含该点的小球
   （球 `≃ₜ ℝ^{n+m}`）缩小 `U` 即可。

`GluingGermGivesChart` 本身**为真且容易**：`GluingGermStatement` 就是
`projectedChart (gluingGerm …)`，只是 `a` 是乘积值 `(sourceGluingProjection …)`、
而结论里的 `a` 是它的第二分量 `(sourceModuliCoefficient …)`，用 `congrArg Prod.snd`
从 `b (g t) = a t` 传递即可；`SourceProductStructure` 直接是假设。

## 4. 三个合取项的主线现状（供重新拆卡参考）

- `EL.FredholmAnalysis`（`Specs/Full/EL/FredholmDeterminant.lean:112`）：18 个 `*Analysis` 合取项，
  **主线没有任何一个被证明**（只有 `FredholmAnalysis.*` 投影定理与 `fredholmAnalysis_iff`）。
  已完成的相关子卡：`PRA01-CB/CC/IF/LC(MOL,RK,SIE,ICE)/SB-ALG/TG`（Sobolev 合法性的碎片）。
- `AN.GluingAnalysis`（`GluingOrientation.lean:345`）8 个合取项：
  - (3) `IsOrientationLine (simplexOrientation n)` ✅ `Impl/Full/AN/TerminalAnalysis/SimplexOrientationLines.lean`（PRB03）；
  - (4)(5) `ConcatenationLaw` / `DeletionLaw` ✅ `…/SimplexBoundaryLaws.lean`（PRB04）；
  - (1) `RegularSetIsManifold` ❌ **假**（PRB01 `ERROR`，待 `FIX_AN_LOCAL_PRODUCT_SUBMERSION`）；
  - (2) `GluingGermGivesChart ∧ GluingChartDimension` ⏳ 未证（后者受同一缺陷影响）；
  - (6) `GluingOrientationIdentification`、(7) Fredholm 定向线 + `FredholmStabilization` ⏳ 未证。
- `DM.CurveFamilies`（`Specs/Full/DM/GromovBasis.lean:350`）：仅
  `∀ g n, ∀ C : MarkedCurve g n, Nonempty (Rigidification C)` ✅
  （`Impl/Full/DM/TerminalAnalysis/RigidificationExistence.lean`，PRC01）；
  `CurveMetrics`/`CurveCharts` 的存在性、`atlasComparison`、`lastSectionComparison`、
  `UniversalProjectionStatement`、`rigidCurveComparison`、`forgetComparison`、`localRemarking` ⏳ 未证。

## 5. 建议的下一步

1. 等 `FIX_AN_LOCAL_PRODUCT_SUBMERSION` 按上文方案 A 落地（或由管理员把
   `Specs/Full/HF/FloerAtlas.lean` 加入其 `ownedPaths`）；
2. 之后重新领取 `PR_ANALYSIS` 并按论文结构拆卡（建议第一层就按三个合取项拆）：
   - `EL.FredholmAnalysis` → `src/ImplicitAtlas/Impl/Full/EL/TerminalAnalysis`；
   - `AN.GluingAnalysis` → `src/ImplicitAtlas/Impl/Full/AN/TerminalAnalysisGluing`
     （**不要**用目录 `…/AN/TerminalAnalysis`：维护卡拥有其下的 `RegularSetManifold.lean`，会路径重叠）；
   - `DM.CurveFamilies` → `src/ImplicitAtlas/Impl/Full/DM/TerminalAnalysisFamilies`；
   - 父卡 `analysis_proved` 仍写在 `src/ImplicitAtlas/Impl/Full/XP/TerminalAnalysis/Proof.lean`。
3. 在此之前**不要**再次领取 `PR_ANALYSIS`：目标不可证，任何拆卡都会重演
   `05e9427b` 的整批回滚。
