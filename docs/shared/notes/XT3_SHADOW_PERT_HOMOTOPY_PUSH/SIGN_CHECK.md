# SectionMatchNervePairingStatement 的符号检查（仅供参考，纸面推导，未经 Lean 验证）

## 结论

命题形如 `⟨c, evalCoord P d y⟩ = sign n r · v (nerveCechClass … x)`。
**符号不可能依赖图册中障碍空间的维数 `m`**：含 `m` 的全部内容都落在同一个复合算子 `τ ∘ virtualPushClass ∘ c⁻¹` 里，
它在左右两侧原样出现。对下面两个试验情形，`m = 1` 与 `m = 2` 两套图册给出完全相同的结果。

**没有确定的部分**见最后一节；不要把本文当成“符号值已算出”。

下文简写：`SA/` = `src/ImplicitAtlas/Specs/Full/SA/`，`VA/` = `src/ImplicitAtlas/Specs/Full/VA/`，
`XP/` = `src/ImplicitAtlas/Specs/Full/XP/Completion/`，`Impl-XP/` = `src/ImplicitAtlas/Impl/Full/XP/Completion/`，
`Impl-DR/` = `src/ImplicitAtlas/Impl/Full/DR/`。

## 右侧：`v` 从哪里来

1. `IsVFCWith`（VA/VirtualFunctional.lean:116）要求**每个**覆盖子图册 `S` 都有 `finiteFormula`（同文件:93）：
   `v = evaluateCycle c (virtualPushClass …) τ`，其中
   - `evaluateCycle c p τ` 把 `x` 送到 `τ(p(c⁻¹ x))`（同文件:42）；
   - `c` 由 `comparisonSquare … j d c` 给出（VA/OrientedComparison.lean:496，定义里没有符号）；
   - `j` 满足 `IsRelativeOrientationIdentification`（同文件:318）；
   - `τ` 满足 `IsObstructionTrace`（VA/VirtualFunctional.lean:66）。
2. 同一个 `S` 的两份 `finiteFormula` 给出同一个 `v`：
   `formula_unique`（Impl-XP/VirtualCycle/Functional/Subatlas/Restrict.lean:33）。
3. `D.I'`（XP/SectionMatchCoreStatements.lean:16–44 中的 `SectionMatchChoice`）里的 `(u, j, τ)` 给出全图册的一份公式
   （经平凡重编号 `A ≅ A.restrict univ`，见“没有确定的部分”第 2 条），所以
   `v(x) = I'.τ (virtualPushClass (c⁻¹ x))`。

## 左侧：`D.z` 从哪里来

1. `D.z = κ (z_loc)`（XP/SectionMatchCoreStatements.lean:81）。`canonical`（同文件:69）里的 `κ` 只用 `W.S` 和生成元 `D.gen`
   （Impl-XP/SteenrodAndComparison/SectionComparisonProof/Model/Basic.lean 的 `sectionModel`），不含图册的障碍空间。
2. `z_loc` 提升 `z_rel`（`hlift`），`z_rel` 由 `IsVirtualClass W`（SA/DerivedVirtualClass.lean:377）确定：它经 `W.t`、`W.e`
   等于 `W.y` 的类。
3. `W.t`、`W.e` 被完全确定，只含依赖次数的固定符号：
   `identifiesCone`（Impl-DR/RelativePairing/Triangle.lean:110）在两个直和项上给出 `t`；
   `coneComparison`（同文件:43）规定 `e(b,a) = a(·) − shiftSign(q)·b(·)`（`coneEvaluation`，同文件:36）。
4. `y` 由 `reads : ReadsVirtual … I.τ μ y`（SA/DerivedVirtualClass.lean:308、367）规定为“`μ` 经 virtualPush 后用 `τ` 读数”。
   已在主线证明的 `ProjectionStatement`（同文件:394；`VirtualClass.projection`，
   Impl-XP/SteenrodAndComparison/VirtualClass/Basic.lean:173）给出：对模型上的闭链 `a`，
   `⟨[X]^vir, a⟩ = I'.τ (virtualPushClass (μ_* a))`。
5. `augments`、`lifts`（SA/DerivedVirtualClass.lean:360、363）和 `comparisonSquare` 给出 `φ_* a = c (μ_* a)`，过程中没有符号。

合起来：`⟨[X]^vir, a⟩ = I'.τ (virtualPushClass (c⁻¹ (φ_* a))) = v (φ_* a)`。
`φ` 不唯一，但后面只用到 `φ_proj`（同文件:350）。

## 为什么与 `m` 无关

左右两侧含图册数据的部分只有 `(I'.u, I'.j, I'.τ)`（以及由它们决定的 `c`、`virtualPushClass`），两侧用的是同一个复合，
不需要逐项抵消。其余对象（`D.gen`、`W.S` 的分割和框架、带 `chainSign(d)` 的对偶 `Θ`、`t`、`e`、`lam`、`res`、`φ`、`κ`、
`evalCoord`、`NerveRepresents`、`nerveCechClass`）只依赖 `(X, o_X, θ, d)`。
因此 `(−1)^(m·d)`、`(−1)^(m·n)`、`(−1)^(m·r)` 这类因子没有地方可以进入。

## 两个试验情形

图册：一张卡，障碍空间 `ℝ^m`，`m = 1, 2`。

| 情形 | 数据 | `v` |
|---|---|---|
| 1 | `n=1, r=0`，`B` = 圆，`s=0`，`d=1`，零点集 = `B` | 由空子图册计算 |
| 2 | `n=1, r=1, d=0`，`s` 有一个正则零点（例如 `B=ℝ`, `s(x)=x`） | 由空子图册计算 |

两种情形里 `s` 都是正则的，所以 `reg ∅` 是整个零点集，空子图册就覆盖。`IsVFCWith` 对 `S = ∅` 的公式里**没有任何障碍空间**
（主线的 `section_points`，Impl-XP/SteenrodAndComparison/EulerData/Sign/RegularCase.lean:1281–1295，正是这样取
`S = ∅`，得到 `v` 在一族张成元上取值 1）。框架 `e` 在各个指标集上都由 `θ` 固定
（`IsCanonicalSectionFrame`，SA/SectionEuler.lean:185）。所以 `m=1` 与 `m=2` 的图册给出同一个 `v`，左侧又等于
“只依赖 `(X, o_X, θ, d)` 的因子 × `v`”，两套结果一致。

顺带一提：情形 2 里一般的紧流形上单个正则零点与 `E` 可定向矛盾（带号零点数为 0），所以取非紧的 `B=ℝ`；
`SectionMatchChoice` 只要求零点集紧（`hcompact`），这是允许的。

## 没有确定的部分

1. **符号的具体值没有算。** 它来自 `chainSign`、`shiftEquiv`、锥识别、`κ`、`evalCoord` 与神经坐标之间的换算，属于
   `NERVE_PAIR` 子卡的内容。本文只确认它与图册的障碍空间无关。至于它是否只依赖 `(n, r)`、与 `S, T, Θ, lam, P`
   等非图册选择无关，本文没有逐个验证；这也要在子卡里证。
2. 右侧第 3 步用到的重编号 `AtlasMap (A.restrict univ) A` 在主线里没有现成声明（查过几个可能的名字）。
   它可由现有的自然性定理得到（`formula_of_atlasMap`、`comparisonSquare_transport`、`virtualPushClass_natural`、
   `obstructionTrace_natural`），不涉及定向选择，但这里只是纸面判断。
3. 两个试验情形中“两套图册限制到 `∅` 后给出同一个正则部分”同样是纸面判断。
