# PR_HA_DUALITY：父卡锁定目标 `verify_pr_ha_duality` 为假（缺少 `[T2Space M]`）

> 本卡（`PR_HA_DUALITY`，Pardon A.6 相对 Poincaré–Lefschetz 对偶的汇点 `PROOF` 卡）的锁定目标
> `src/Targets/PR_HA_DUALITY.lean` 的 `ImplicitAtlas.Full.XP.verify_pr_ha_duality` **缺少
> `[T2Space M]` 前提**，在非 Hausdorff 的 `ChartedSpace (EuclideanHalfSpace n)` 流形上为假。
> 本文件记录：(1) 论文与 Spec 依据；(2) 父 target 与已被 Lean 4 机器验证证伪的子目标之间的逐字
> 蕴含关系；(3) 双原点直线反例；(4) 本次会话新增的 Lean 4 机器验证（假设侧）；(5) 精确修法。

## 1. 论文与 Spec 依据

* Pardon, *Implicit atlases and virtual fundamental classes*（arXiv:1309.2370v6，
  `docs/shared/papers/pardon-1309.2370v6-implicit-atlases-and-vfc.txt`），附录 A：

  > **Convention A.0.1.** In this appendix, by space we mean locally compact Hausdorff space.

  > **Convention A.6.1.** Throughout this paper, we make no second countability or
  > paracompactness assumptions on manifolds (topological or smooth).

  即附录 A 中 "空间" 一律指**局部紧 Hausdorff 空间**，A.6.1 只放宽第二可数与仿紧性，从未放宽
  Hausdorff 性。

* `src/ImplicitAtlas/Specs/Full/HA/RelativeDuality.lean` 第 320–326 行的模块文档自己写明：

  > A manifold with boundary of dimension `n ≥ 1` is a **Hausdorff space** with a `ChartedSpace`
  > structure modelled on the half space `EuclideanHalfSpace n`.

* 但该文件 `Manifold` / `BoundaryMorphism` / `Relief` 三个 section 的 `variable` 声明（第 330–331、
  604–605、668–669 行）只有
  `(M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]`，**没有 `[T2Space M]`**；
  Mathlib 的 `ChartedSpace` 并不蕴含 `T2Space`（双原点直线即反例）。

## 2. 父 target 为假的逻辑链条（逐字对应子卡目标）

`src/Targets/PR_HA_DUALITY.lean` 的 `verify_pr_ha_duality` 是两个合取项的合取：

```lean
(∀ (R : Type) [CommRing R] (n : ℕ) [NeZero n] (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M],
    OrientationConeComparison … ∧ BoundaryTargetComparison … ∧ OrientationBoundarySequence … ∧
    OrientationInteriorLocallyFree … ∧ ReliefDuality … ∧ NoBoundaryRelief …) ∧
(∀ (R : Type) [CommRing R] (n : ℕ) [NeZero n] (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] (X N : Set M) [T2Space ↥X] [LocallyCompactSpace ↥X],
    IsClosed X → IsTameBoundarySubmanifold n M N → ReliefGlobalComparison …)
```

（注意第二合取项也只对 **子空间 `↥X`** 要求 `[T2Space ↥X]`，对 `M` 本身同样没有 `[T2Space M]`。）

而 `Specs/Full/HA/RelativeDuality.lean` 第 724–728 行

```lean
def ReliefDuality (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] : Prop :=
  ∀ X N : Set M, IsClosed X → IsTameBoundarySubmanifold n M N →
    ReliefHomotopyKSheaf R n X N ∧ ReliefPure R n X N ∧ ReliefStalks R n X N ∧
      ReliefSheafComparison R n X N
```

因此：**父 target 的第一合取项逐字包含** `ReliefHomotopyKSheaf`（以及 `ReliefSheafComparison`）。
而回滚前拆出的子卡目标恰好就是这两个合取支：

* `src/Targets/PR_HA_DUALITY_RELIEF_HOMK.lean`（子卡 `PR_HA_DUALITY_RELIEF_HOMK`）：

  ```lean
  theorem verify_pr_ha_duality_relief_homk : ∀ (R : Type) [CommRing R] (n : ℕ) [NeZero n]
      (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] (X N : Set M),
      IsClosed X → IsTameBoundarySubmanifold n M N →
        ReliefHomotopyKSheaf (R := R) (n := n) (M := M) (X := X) (N := N)
  ```

* `src/Targets/PR_HA_DUALITY_RELIEF_SHEAF.lean`（子卡 `PR_HA_DUALITY_RELIEF_SHEAF`）：同样形式，
  结论为 `ReliefSheafComparison (R := R) (n := n) (M := M) (X := X) (N := N)`。

两者都已被 Lean 4 **精确否定**（见父卡 `feedbacks` 的 `ROLLBACK_NOTICE`）：

| 子目标 | 机器验证的否定 | job | 公理 |
| --- | --- | --- | --- |
| `verify_pr_ha_duality_relief_homk` | `RefuteReliefHomK.target_statement_is_false` | `bdd8e163-0fc7-4d99-b9d8-31e9bfd9da9e`（PASSED） | `[propext, Classical.choice, Quot.sound]`，零 `sorryAx` |
| `verify_pr_ha_duality_relief_sheaf` | `RefuteReliefSheaf.refute_relief_sheaf_comparison` | `08133d43-a43e-446f-b9ab-a00d2e73ebbf`（PASSED） | 同上 |

于是 `¬ verify_pr_ha_duality_relief_homk → ¬ verify_pr_ha_duality`：取该否定中的同一组
`(R, n, M, X, N)`，父 target 的第一个合取项立即失败。故 **`verify_pr_ha_duality` 不可证**。

## 3. 反例：双原点直线

取 `n = 1`、任意非零交换环 `R`（例如 `R = ℚ` 或 `R = ZMod 2`）、`M = TwoOrigin`（双原点直线：
`M = (ℝ × Bool) / ~`，其中 `(x, false) ~ (x, true)` 对 `x ≠ 0`；记 `std x = ⟦(x,false)⟧`、
`alt x = ⟦(x,true)⟧`，`std x = alt x` 当 `x ≠ 0`，但 `std 0 ≠ alt 0`）。则

* `ChartedSpace (EuclideanHalfSpace 1) M` 成立（两张图卡 `chartA : std x ↦ exp x`、
  `chartB : alt x ↦ exp x`，目标都在开半空间 `{y | 0 < y 1 0}` 内）；
* `¬ T2Space M`（`std 0` 与 `alt 0` 的任何两个开邻域都相交）；
* 所有点都是内点：`interiorPoints 1 M = Set.univ`，故 `boundaryPoints 1 M = ∅`；
* 取 `X = Set.univ`（闭）、`N = ∅`：`IsTameBoundarySubmanifold 1 M ∅` 成立
  （每点取图卡、`V = source`、模型 `S = ∅ ∈ tameModels 1`）。

在这个空间上 `ReliefHomotopyKSheaf` 的 `compactContinuity` 条款（A.6.7）与
`ReliefSheafComparison`（A.6.8）都失败，失败机制都是**紧集不必闭**：

* `compactContinuity`：`K = {some ⟨std 0, _⟩}`、`i = 0`、`L = some '' [-b, a]`（`L` 在 `M` 中紧
  但不闭，因为 `alt 0 ∈ closure L`）。`F(L) = H_1(M, M ∖ L) ≅ R³` 而 `F(K) = H_1(M, M ∖ {std 0}) ≅ R`，
  取 `b₀ ∈ ker(F(L) → F(K))` 非零；任何 `M' ∈ S = {M' | K ⊆ interior M'}`、`M' ⊆ L` 都含某个
  `[-δ, δ]_std`，复合 `F(L) → F(M') → F([-δ,δ])` 是同构，故 `b₀` 在 `F(M')` 中不为零 ——
  `classComparison` 的核条款不成立。
* `ReliefSheafComparison`：在 `K₀ = {some ⟨std 0, _⟩}` 处右端 `(reliefH0).obj K₀ ≅ R`
  （已集成定理 `relief_stalks_proved`），左端 `(alphaToCompact (reliefSheaf)).obj K₀` 是
  `o_M` 在 `std 0` 的茎，等于 `colim_{W ∋ std 0} lim_{K ⊆ W 紧} H_1(M, M ∖ K) ≅ R³`
  （`M ∖ [-b,a] = (-∞,-b) ⊔ {alt 0} ⊔ (a,∞)` 三个开闭可缩分支，长正合列给出 `H_1(M, M∖L) ≅ R³`），
  于是 `R³ ≇ R`。

（上述两条已由前序会话在 Lean 4 中完整机器验证，job 号见上表；详见
`docs/shared/notes/PR_HA_DUALITY_RELIEF_SHEAF-counterexample.md`。）

## 4. 本次会话新增的 Lean 4 机器验证（假设侧）

`docs/shared/notes/PR_HA_DUALITY-drafts/TwoOriginCounterexample.lean`（可直接 `import`/复用，
零 `sorry`/`axiom`，远程 `LEAN` 检查 job `4207599b-18ec-41fb-828c-5d9c38ca777b` **PASSED**）
把反例的**假设侧**全部机器验证：

```lean
theorem exists_nonHausdorff_with_hypotheses :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 1) M),
      ¬ T2Space M ∧ ImplicitAtlas.Full.HA.interiorPoints 1 M = Set.univ ∧
      IsClosed (Set.univ : Set M) ∧ ImplicitAtlas.Full.HA.IsTameBoundarySubmanifold 1 M ∅
```

即：锁定目标所要求的全部假设（`ChartedSpace (EuclideanHalfSpace 1) M`、`IsClosed X`、
`IsTameBoundarySubmanifold 1 M ∅`，取 `X = Set.univ`、`N = ∅`）**可以被一个非 Hausdorff 空间满足**，
所以缺失的 `[T2Space M]` 是陈述本身的实际缺口，而不是可以绕过的技术细节。

## 5. 精确修法（需管理员 `MAINTENANCE` 卡；`PROOF` 卡无法改 `Targets/`、`Specs/`）

1. `Specs/Full/HA/RelativeDuality.lean`：在 `Manifold`（第 330–331 行）、`BoundaryMorphism`
   （第 604–605 行）、`Relief`（第 668–669 行）三个 `variable` 声明中给 `M` 加 `[T2Space M]`
   （从而 `OrientationConeComparison`、`BoundaryTargetComparison`、`OrientationBoundarySequence`、
   `OrientationInteriorLocallyFree`、`ReliefHomotopyKSheaf`、`ReliefPure`、`ReliefStalks`、
   `ReliefSheafComparison`、`ReliefDuality`、`NoBoundaryRelief`、`ReliefGlobalComparison`
   一起带上 Hausdorff 假设，与 Pardon A.0.1 及本文件第 320–326 行文档一致）；
2. `Specs/Full/HA/PureDiagramGluing.lean`：`HomologicalAlgebra` 的 A.6 合取项（第 94–100 行）
   与 (A.6.5) 合取项（第 103–108 行）同步加 `[T2Space M]`；
3. `src/Targets/PR_HA_DUALITY.lean`（以及仍留在主线、已 `ERROR`/`CANCELED` 的子卡目标
   `PR_HA_DUALITY_RELIEF_HOMK`、`PR_HA_DUALITY_RELIEF_SHEAF`、`PR_HA_DUALITY_ORIENT_SHEAF`）
   的定理签名给 `M` 加 `[T2Space M]`。

> 备注：`ChartedSpace (EuclideanHalfSpace n) M` 已蕴含 `LocallyCompactSpace M`
> （局部欧氏 + 半空间局部紧），因此补 `[T2Space M]` 后即回到 Pardon Convention A.0.1 的
> "局部紧 Hausdorff 空间"，反例随之消失。
