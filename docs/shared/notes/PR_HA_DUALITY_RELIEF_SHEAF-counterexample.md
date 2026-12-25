# PR_HA_DUALITY_RELIEF_SHEAF：锁定目标为假（缺少 `[T2Space M]`）

## 结论

`src/Targets/PR_HA_DUALITY_RELIEF_SHEAF.lean` 的 `verify_pr_ha_duality_relief_sheaf` 以及
`Specs/Full/HA/RelativeDuality.lean` 中的 `ReliefSheafComparison` / `ReliefDuality` 只假设

```lean
(M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
```

**没有 `[T2Space M]`**，因此在非 Hausdorff 的 `ChartedSpace` 流形上命题为假，整张卡不可证。

- Pardon 附录 Convention A.0.1（p. 122）：“In this appendix, by space we mean locally compact
  Hausdorff space.”
- `Specs/Full/HA/RelativeDuality.lean` 第 320–326 行的文档也明确写道：“A manifold with boundary
  of dimension `n ≥ 1` is a Hausdorff space with a `ChartedSpace` structure modelled on the half
  space `EuclideanHalfSpace n`.”
- 形式化陈述漏掉了这个 Hausdorff 假设。

同一 split 的兄弟卡 `PR_HA_DUALITY_RELIEF_HOMK`（`ReliefHomotopyKSheaf` 的 `compactContinuity`
条款）也因同一缺失前提被 3 次 `INVALID_STATEMENT` 判为 `ERROR`（阈值触发，父卡 `PR_HA_DUALITY`
已恢复）。本卡（`PR_HA_DUALITY_RELIEF_SHEAF`）另有两次 `INVALID_STATEMENT` 反馈（Voirilyn
2026-12-25 10:35，附 Lean 4 机器验证的精确否定 `RefuteReliefSheaf.refute_relief_sheaf_comparison`；
starry-sky-155 2026-12-25 09:21，双原点直线 `R³ ≇ R` 反例）。

## 反例（双原点直线）

取 `n = 1`、`R = ZMod 2`（任意非零交换环均可）、`M = TwoOriginLine`（双原点直线：
`M = {std x | x ∈ ℝ} ∪ {extra}`，拓扑由 `std : ℝ → M` 与 `η : ℝ → M`（`η 0 = extra`，
`η x = std x (x ≠ 0)`）的像生成；`U₁ = M ∖ {extra} ≅ ℝ`、`U₂ = M ∖ {std 0} ≅ ℝ` 为两张开图卡，
`e₁(std x) = exp x`、`e₂(std x) = exp x (x ≠ 0)`、`e₂(extra) = 1`，值域 `(0,∞)` 落在
`EuclideanHalfSpace 1` 的内部）。

- `ChartedSpace (EuclideanHalfSpace 1) M` 成立，但 `¬ T2Space M`（`std 0` 与 `extra` 的任意
  两个开邻域相交）。
- 两张图卡的像都在开半空间 `{y | 0 < y 0}` 内，故 `interiorPoints 1 M = Set.univ`、
  `∂M = boundaryPoints 1 M = ∅`。
- 取 `X = Set.univ`（闭）与 `N = ∅`：`IsTameBoundarySubmanifold 1 M ∅` 成立（每个点取图卡
  `e₁` 或 `e₂`、`V = source`、模型 `S = ∅ ∈ tameModels 1`）。
- 此时 `interiorUnion 1 M ∅ = Set.univ`。

取单点紧集 `K₀ = {OnePoint.some ⟨std 0, _⟩} ⊆ X⁺ = OnePoint ↥X`。

### 右侧 `(reliefH0).obj K₀`

由定义 `reliefH0.obj K = (reliefComplex.obj K).homology 0`，而
`pointValue C p = C.obj {p}`，故 `(reliefH0).obj K₀ = (pointValue (reliefComplex …) (some p₀)).homology 0`。
已集成的定理 `relief_stalks_proved`（卡 `PR_HA_DUALITY_RELIEF_STALKS`，COMPLETED）在
`p₀ ∈ interiorUnion` 时给出

```
(reliefH0).obj K₀ ≅ ModuleCat.of R R .
```

对 `R = ZMod 2` 其基数为 `2`。

### 左侧 `(alphaToCompact (reliefSheaf)).obj K₀`

由 `alphaToCompact_singleton`，`(alphaToCompact F).obj {x} = openStalk F x`。令

```
reliefSheaf = f_! i^* j_! j^* o_M ,
f : X ↪ X⁺,  i : X ↪ M,  j : M° ∪ N° ↪ M ,  o_M = j_* o_{M ∖ ∂M} .
```

逐层取茎（每一步都是标准的开/闭嵌入取茎）：

1. `f` 是开嵌入（`X ⊆ X⁺` 开），`extensionByZero` 在像内点的茎等于原层在该点的茎；
2. `i : ↥X ↪ M` 是到 `M` 上的同胚（`X = univ`），`inverseOpen` 的茎等于原层在 `i x` 的茎；
3. `j : ↥(interiorUnion) ↪ M` 是 `univ` 的开嵌入，`extensionByZero` 不改变茎；
4. `restrictOpen` 是沿开子空间含入的 `inverseOpen`，茎不变；
5. `o_M = directOpen interiorInclusion o_{M ∖ ∂M}`，而 `interiorPoints = univ`。

于是

```
openStalk (reliefSheaf) (some p₀) ≅ openStalk (orientationInterior) q₀
  = colim_{W ∋ q₀, W open} lim_{K ⊆ W compact} H₁(M, M ∖ K) .
```

这里 `orientationInterior = alphaToOpen (orientationK R 1 M)`，
`orientationK.obj K = H₁(M, M ∖ K) = (singularPair R Kᶜ).homology 1`。

对 `W = std '' (-ε, ε)`（`M` 中开邻域，同胚于 `(-ε, ε)`）：

- `W` 中的紧集都含于某个紧区间 `L = std '' [-b, a]`（`0 < b, a < ε`），故区间族在
  `{K ⊆ W compact}` 中共尾；
- 对 `L = std '' [-b, a]`：`M ∖ L = std '' (-∞, -b) ⊔ {extra} ⊔ std '' (a, ∞)` 是三个开闭的
  可缩分支（`extra` 在 `M ∖ L` 中是孤立点：取 `δ < min(a, b)`，`extra` 的邻域
  `{extra} ∪ std '' (-δ, δ)` 与 `M ∖ L` 的交只有 `{extra}`），故 `H₁(M ∖ L) = 0`、
  `H₀(M ∖ L) = R³`；又 `H₀(M) = R`、`H₁(M) ≅ R`（Mayer–Vietoris，`M = U₁ ∪ U₂`，
  `U₁ ∩ U₂ = std '' (ℝ ∖ {0})`，`H₀(U₁ ∩ U₂) = R² → H₀(U₁) ⊕ H₀(U₂) = R²` 为
  `(x, y) ↦ (x + y, x + y)`，核 `≅ R`）。长正合列给出

  ```
  0 → H₁(M) ≅ R → H₁(M, M ∖ L) → ker(R³ → R) ≅ R² → 0 ,
  ```

  故 `H₁(M, M ∖ L) ≅ R³`；
- 对区间 `L' ⊆ L`，限制映射 `H₁(M, M ∖ L) → H₁(M, M ∖ L')` 在三段分支上都是恒等
  `R³ → R³`，由五引理是同构。

因此 `lim_{K ⊆ W} H₁(M, M ∖ K) ≅ R³`，且所有 `W' ⊆ W` 之间的过渡映射都是同构，于是

```
(alphaToCompact (reliefSheaf)).obj K₀ ≅ R³ .
```

对 `R = ZMod 2` 其基数为 `8`。

### 矛盾

若 `Nonempty ((alphaToCompact (reliefSheaf)).diagram ≅ (reliefH0).diagram)`，则限制到 `K₀`
得到 `R³ ≅ R`，与 `|ZMod 2³| = 8 ≠ 2 = |ZMod 2|` 矛盾。∎

（该反例在 Lean 4 中已被 Voirilyn 完整机器验证：`RefuteReliefSheaf.refute_relief_sheaf_comparison`，
远程 LEAN 检查 job `08133d43-a43e-446f-b9ab-a00d2e73ebbf` PASSED，公理审计仅依赖
`[propext, Classical.choice, Quot.sound]`，零 `sorryAx`。）

## 建议修法

给下列陈述统一补上 `[T2Space M]`（与 Pardon A.0.1 及 Spec 自身文档一致）：

- `Specs/Full/HA/RelativeDuality.lean`：
  - `ReliefSheafComparison`、`ReliefDuality`、`NoBoundaryRelief`（以及 `Relief` section 的
    `variable` 里的 `[T2Space M]`，从而 `ReliefHomotopyKSheaf` / `ReliefPure` / `ReliefStalks`
    也带上）；
  - 相应地 `BoundaryMorphism` section 中 `OrientationConeComparison`、
    `BoundaryTargetComparison`、`OrientationBoundarySequence`、`OrientationInteriorLocallyFree`
    是否也需要 `[T2Space M]`，需一并核对（`compactContinuity` 等 K-层公理在非 Hausdorff
    空间上同样失效）；
- `Specs/Full/HA/PureDiagramGluing.lean`：`HomologicalAlgebra` 的 A.6 合取项与 A.6.5 合取项；
- `src/Targets/PR_HA_DUALITY_RELIEF_SHEAF.lean` 与 `src/Targets/PR_HA_DUALITY_RELIEF_HOMK.lean`：
  目标定理签名加 `[T2Space M]`。

注意：本卡 `PR_HA_DUALITY_RELIEF_SHEAF` 因兄弟卡 `PR_HA_DUALITY_RELIEF_HOMK` 达 3 次
`INVALID_STATEMENT` 已被系统标记为 `CANCELED`（split 回滚），父卡 `PR_HA_DUALITY` 已恢复。
修复 Spec/target 需通过管理员维护卡完成。
