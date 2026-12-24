# PRATLAS-ORI-LINES-SHUF：独立复核结论（目标 `HA.RelativeShuffleLeibniz` 为假）

> 复核会话：`0c8b0ff3-0a32-4be5-a6fb-1b1aac6b15b2`（账号 Voirilyn），主线 `headRevisionSeq = 645`。
> 结论与 `PRATLAS-ORI-LINES-SHUF-counterexample.md`（starry-sky-155）一致，此处只做**独立复核 + 符号推导**，
> 并补充论文侧（Pardon Remark 4.2.2）的说明。

## 1. 独立复现（本会话亲手跑过，非转述）

把 `PRATLAS-ORI-LINES-SHUF-counterexample.md` 中的反例代码**逐字**放入本会话 `scratch/Refute.lean`，
执行 `check --kind LEAN --path scratch/Refute.lean --wait`：

```
'ScratchRefute.not_relativeShuffleLeibniz_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
[job c82693a5-a178-4090-b28c-f18e681604e2] finished with state=PASSED
```

即在当前主线（含 `Specs/Full/HA/RelativeShuffle.lean` 现行版本）下有内核证明

```lean
theorem not_relativeShuffleLeibniz_rat : ¬ HA.RelativeShuffleLeibniz ℚ
```

其中 `HA.RelativeShuffleLeibniz` 正是 `src/Targets/PRATLAS-ORI-LINES-SHUF.lean` 要求的
`∀ (R : Type) [CommRing R], HA.RelativeShuffleLeibniz R` 中的谓词（`Specs/Full/HA/RelativeShuffle.lean:623`）。
取 `R = ℚ` 即得反例，故锁定目标不可证。

## 2. 符号推导（与主线 `VA.shuffle_positive_generators` 互相印证）

`LatticePath.invCount`（`Specs/Full/HA/HomotopyTensor.lean:867`）定义为

```
invCount π = Σ_{k : 第 k 步为纵步} (π.pos k).1.val
```

即「**横步在纵步之前**」的对数。把格路写成 `(p,q)`-shuffle `(μ,ν)`（`μ` = 横步下标集，`ν` = 纵步下标集），则

```
invCount = #{(i,j) : μ_i < ν_j},  标准 shuffle 符号 = (-1)^{#{(i,j) : μ_i > ν_j}},
#{(i,j) : μ_i < ν_j} + #{(i,j) : μ_i > ν_j} = p·q
⟹ (-1)^{invCount} = (-1)^{p·q} · (标准 shuffle 符号)
⟹ relativeShuffle = (-1)^{p·q} · EZ_std .
```

标准 EZ 满足 Koszul 形式 `∂(a ×_std b) = ∂a ×_std b + (-1)^{deg a} a ×_std ∂b`；把 `×' = (-1)^{pq} ×_std` 代入

```
∂(a ×' b) = (-1)^{deg b} · (∂a ×' b) + a ×' ∂b .
```

这正是主线已证定理 `VA.shuffle_positive_generators`（`Impl/Full/VA/ShuffleFaces/OnGenerators.lean:92`）的内容：
它写成 `∂((-1)^{pq}·(a×b)) = (-1)^{p(q+1)}(∂a×b) + (-1)^{p+1}(a×∂b)`，两边除以 `(-1)^{(p+1)(q+1)}`
即得上式。而规格要求 `∂a × b + (-1)^{deg a} a × ∂b`。两式**仅在 `deg a`、`deg b` 皆为偶数时相同**；
`deg a ≡ deg b ≡ 1 (mod 2)` 时相差整体负号，`deg a + deg b` 为奇数时相差单项符号。

反例取 `X = Y = Δ[1]`、`A = B = ∅`、`a = b = id`（`deg = 1`）：规格 + 主线定理给出
`2·(∂a×b − a×∂b) = 0`，而该 1-链在 `ℚ` 上非零（对「第二坐标恒为顶点 `vtx 1 0`」的指示泛函 `χ` 取值为 1）。

## 3. 论文侧说明（Pardon, arXiv:1309.2370v6, Remark 4.2.2, p.35）

原文只说 EZ 映射是「`Δ^n × Δ^m` 的标准剖分（`(n+m choose n)` 个 `Δ^{n+m}`）」，并要求它
**结合、交换**（图 (4.2.2)，竖直箭头为交换因子的链映射），**未写出符号公式**。
注意：任何符号约定都不可能让 (4.2.2) 严格交换（链 `A`、`B` 是不同单形），故 (4.2.2) 只能按
分次交换 `swap(b×a) = (-1)^{pq}(a×b)` 理解 —— 而这一形式对两种符号约定**都成立**
（`×' = (-1)^{pq}×_std` 与 `×_std` 满足同一条分次交换律）。所以规格里的
`RelativeShuffleSymmetry` 与定义本身并无冲突，**出错的只是「定义的符号约定」与「Leibniz 律形式」的配对**。

## 4. 两种修复（需维护卡改 `Specs/`，由项目管理员决定）

1. **改定义、保留目标**（推荐，与论文「标准 EZ」一致）：`shuffleChainRaw` 的符号改为
   `(-1) ^ (p * q + π.invCount)`（即改用标准逆序数）。`RelativeShuffleSymmetry` 形式不变，
   `RelativeShuffleLeibniz` 的 Koszul 形式随之成立；需同步改 `VA/ShuffleFaces/*` 中的生成元公式与证明。
2. **改规格**：把 `RelativeShuffleLeibniz` 正次数一支改为
   `∂(a×b) = (-1)^{deg b}·(∂a×b) + a×∂b`（`p = 0`、`q = 0` 两支不变）。改动面小，
   但下游 `GA.NormalProductLaws.leibniz` 等引用处的符号约定需一并核对。
