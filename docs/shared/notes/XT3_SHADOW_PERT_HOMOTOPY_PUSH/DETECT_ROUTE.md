# NERVE_DETECT 的一条省事路线：对偶化 + 显式锥同伦（仅供参考，纸面推导，未经 Lean 验证）

目标 `SteenrodNerveDetectionStatement`：`y` 是 `derivedLimit (nerveSystem ℚ X)` 在次数 `-d` 的闭链，
且对每个分割 `P`、每个神经上闭链 `c`（`c ∘ₗ nerveBoundary ℚ P d = 0`）有 `c (evalCoord P d y) = 0`，则 `[y] = 0`。

**不需要**证线性紧系统的 `lim^i = 0`（Jensen）。下面的做法只用：域上线性泛函可以从子空间延拓、有限维空间的双对偶、
分割的有限族有公共加细。

## 与实际定义对照

- `derivedLimit F`（`Specs/Full/SA/ChainProductTotal.lean:15`）：次数 `n` 是 `Π_q Π_{σ : Fin (q+1) →o I} (F.obj (σ 0)).X (n − q)`，无有限性条件。
- 微分（同文件 `derivedLimit_d_zero` / `derivedLimit_d_succ`）：
  `(dx)_0(σ) = d_N (x_0 σ)`，
  `(dx)_{q+1}(σ) = (−1)^{q+1} d_N (x_{q+1} σ) + Σ_k (−1)^k step (x_q (faceChain σ k))`。
  `k > 0` 时 `step` 是恒等，`k = 0` 时是从 `σ 1` 到 `σ 0` 的加细链映射。
- `nerveSystem`（`Specs/Full/SA/ConstantNerveSystem.lean:91`）：`N_P` 在次数 `−p` 是 `nerveFaces P p →₀ ℚ`，正次数为零；
  微分就是 `nerveBoundary`（`nerveCoordinates_d`）。`P.parts` 有限，所以每个 `N_P` 的每一项都有限维。
- `Pieces X` 只是预序，`σ` 取单调映射，包含退化链；下面的论证不受影响。

## 论证

记 `M_P^p := Dual ℚ (NerveGroup ℚ P p)`，上边缘 `δ c = c ∘ₗ nerveBoundary`，加细 `P ≤ P'` 给出 `τ : M_P^p → M_{P'}^p`。

**1. 对偶模型。** 对固定的 `n`，令 `C_n := ⨁_{(q,σ)} M_{σ 0}^{q−n}`（`q − n < 0` 的项为零）。必须用**直和**。
有限维双对偶给出 `(derivedLimit N).X n ≅ Dual ℚ C_n`，`x ↦ (c 在 (q,σ) 处 ↦ c (x_q σ))`。
总微分是下面这个 `∂ : C_{n+1} → C_n` 的对偶：对长度 `q` 的链 `σ`（即 `Fin (q+1)`），

```
∂(σ, c) = (−1)^q (σ, δc) + Σ_{k=0}^{q} (−1)^k (faceChain σ k, τ_k c)      （q = 0 时没有第二项）
```

其中 `k > 0` 时 `τ_k = id`，`k = 0` 时 `τ_0 : M_{σ 0} → M_{σ 1}`。`∂² = 0` 由 `totalD_sq` 对偶得到。

**2. 锥同伦。** 取 `z ∈ C_{−d}` 为 `∂`-闭链。它只涉及有限个链，取 `Q` 大于等于其中所有顶点（反复用 `commonRefinement`）。
在顶点都 `≤ Q` 的链张成的子复形上定义

```
h(σ, c) = (−1)^{q+1} (σ⋆Q, c)，    σ⋆Q := Fin.snoc σ Q
```

`σ⋆Q` 的第 0 个顶点不变，所以系数空间不变。直接计算得

```
∂h + h∂ = id − ι_Q ∘ ρ
```

其中 `ρ` 在长度 0 处把 `((P), c)` 送到 `τ_{P→Q} c ∈ M_Q^d`，在长度 `≥ 1` 处为零，`ι_Q` 把它放回链 `(Q)`。
符号核对：`q ≥ 1` 时，删去最后一个顶点的项给出 `(σ,c)`，其余项与 `h∂` 逐项抵消；上边缘部分 `δ∂`、两次序相消；
`q = 0` 时 `∂h((P),c) = ((P),c) − ((Q), τc)`。

于是 `z = ∂(hz) + ι_Q(ρz)`。两边作用 `∂`，得 `δ(ρz) = 0`，即 `w := ρz` 是 `N_Q` 的 `d` 次上闭链。

**3. 结论。** 把 `y` 看作 `C_{−d}` 上的泛函 `Y`。`dy = 0` 即 `Y ∘ ∂ = 0`（在 `C_{−d+1}` 上），所以
`Y z = Y (ι_Q w) = w (evalCoord Q d y) = 0`（`evalCoord` 正是常链 `(Q)` 处、长度 0 的坐标）。
因此 `Y` 在 `ker (∂ : C_{−d} → C_{−d−1})` 上为零，经 `∂` 的像分解；用 `LinearMap.exists_extend` 延拓到整个 `C_{−d−1}`，
得到 `B` 使 `B ∘ ∂ = Y`。`B` 由第 1 步对应一个 `b ∈ (derivedLimit N).X (−d−1)`，且 `d b = y`。故 `[y] = 0`。

## 形式化时的提示

- `C_n` 可用 `DirectSum` 或 `DFinsupp`，指标为 `Σ q, (Fin (q+1) →o Pieces X)`；不必把它做成 `ModuleCat` 复形。
- 长度 `q` 处的内部次数是 `p = q − n`，`n = −d` 时 `p = q + d`；用自然数 `p` 参数化可避免整数转换。
- 有限维双对偶：`Module.evalEquiv`（`NerveGroup` 是有限类型上的 `Finsupp`）。
- 需要的链组合引理：`faceChain (snoc σ Q) (last _) = σ`；`q ≥ 1` 时 `faceChain (snoc σ Q) k.castSucc = snoc (faceChain σ k) Q`。
- 也可以不建 `C_n`：把第 2、3 步直接写成对 `Dual ℚ C_n ≅ Π` 的计算；但建出来最清楚。
