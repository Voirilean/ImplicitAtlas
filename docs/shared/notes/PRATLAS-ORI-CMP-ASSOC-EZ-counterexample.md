# PRATLAS-ORI-CMP-ASSOC-EZ：锁定目标 `shuffle_bd` 的符号错误

结论：`src/Targets/PRATLAS-ORI-CMP-ASSOC-EZ.lean` 中 `verify_PRATLAS_ORI_CMP_ASSOC_EZ_shuffle_bd`
的陈述为假。本卡已按 `INVALID_STATEMENT` 放弃。

## 错在哪里

记 `sh = shuffleChain R p q`（`Specs/Full/HA/RelativeShuffle.lean`，单个格路的符号是
`(-1)^invCount`，**没有**乘归一化因子 `(-1)^{pq}`）。`a` 为 `p+1` 次链，`b` 为 `q+1` 次链。

- 目标写的是：`∂ sh(a,b) = cast (sh(∂a,b)) + (-1)^(p+1) • sh(a,∂b)`
- 正确公式是：`∂ sh(a,b) = (-1)^(q+1) • cast (sh(∂a,b)) + sh(a,∂b)`

目标里的形状是归一化乘积 `relativeShuffle = (-1)^{pq} • (sh 的投影)` 的 Leibniz 律
（`RelativeShuffleLeibniz`），照搬到未归一化的 `sh` 上就错了。

## 正确公式的来源（手推，未单独机器核验）

已集成的 `ImplicitAtlas.Full.VA.shuffle_positive_generators`
（`Impl/Full/VA/ShuffleFaces/OnGenerators.lean`）给出，记 `R = sh`：

`∂((-1)^{(p+1)(q+1)} R(a,b)) = (-1)^{p(q+1)} R(∂a,b) + (-1)^{p+1} (-1)^{(p+1)q} R(a,∂b)`

两边乘 `(-1)^{(p+1)(q+1)}`，两个指数分别同余于 `q+1` 和 `0 (mod 2)`，即得上面的正确公式。
取 `A = B = ∅` 时相对链投影是单射，所以这个恒等式降到绝对链上。

## 反例（机器核验）

`PRATLAS-ORI-CMP-ASSOC-EZ-drafts/Counterexample.lean` 中
`EZDisproof.shuffle_bd_false` 证明了该全称陈述的否定，公理只有
`propext`、`Classical.choice`、`Quot.sound`。
取 `p = q = 0`，`R = X = Y = ℝ`，`a = b` 为从 0 到 1 的直线单形；
上链 `s ↦ (s(v1).2 - s(v0).2) * s(v0).1` 在左边取值 `-1`，在右边取值 `+1`。
几何上：`∂ sh_{1,1}(a,b) = a×∂b - ∂a×b`，目标给出的恰好是它的相反数。
该文件只 import `Impl/Full/HA/SmallChains/Chains`，放进任一会话的 `scratch/` 即可复核。

## 修题时要一起改的地方

1. 本卡：只改 `shuffle_bd` 一条。`shuffle_bd_zero_left`、`shuffle_bd_zero_right` 是对的，
   并且与改正后的公式一致（`b` 为 0 次时符号为 `+1`，`a` 为 0 次时只剩 `sh(a,∂b)`）。
2. `PRATLAS-ORI-CMP-ASSOC-HOMOTOPY`：卡面把 `shuffleChain_bd` 当作链映射性质来用。改正后
   `shuffleChain` 是链映射所对应的张量微分是
   `d(a⊗b) = (-1)^{|b|} ∂a⊗b + a⊗∂b`，
   不是通常的 `∂a⊗b + (-1)^{|a|} a⊗∂b`。三重积的面项符号要按
   `d(a⊗b⊗c) = (-1)^{|b|+|c|} ∂a⊗b⊗c + (-1)^{|c|} a⊗∂b⊗c + a⊗b⊗∂c` 写。
3. 父卡用到的 `RelativeShuffleLeibniz` 针对归一化的相对乘积，不受影响。

## 本卡其他条目

放弃时本卡其余引理（支撑集子模、相对闭链提升、自然性等）**尚未实现**，
所以 `-drafts/` 里只有反例文件。没有发现这些条目的陈述有问题。
