# XT3_FLOER_AUG_ACT_PROD 交接（未完成，未 finish）

会话 d850dda2-b2cf-476e-ac04-e3ea0c937739。本目录是草稿快照；同名文件也在会话工作区
`src/ImplicitAtlas/Impl/Full/FA/AugmentedCoherence/ActProd/`（Rel、Main 只在本目录）。
没有发现命题反例；卡点是 Lean 繁饰/内核性能。

## 各文件状态

- 已编译通过：Sum、Square、Chain、Dual、Degree、Formula。
- Partial（`pp_nat`，偏外积与换图交换）：**未通过**，只剩最后一个分支 `h₃`。
  `apply tensorPair_square_smul` 及 `ha hb hc h₁ h₂` 约 30 秒全部通过。
- Rel、Main（交付定理 `actProd`）：**从未编译过**，里面可能还有很多错误。

## `h₃` 的目标形状

`∀ w, g' (f' (pd w)) = r (g (f w))`，各映射都在 `p + q` 次：

- pd = `((pairMap R _ _ ((deformTo φ ..).prodMap (deformTo ψ ..)) hs).f (p+q)).hom'`
- f' = `((pairMap R _ _ θ' hθ').f (p+q)).hom'`
- g' = `((pairMap R _ _ (ContinuousMap.id _) hm').f (p+q)).hom`
- f  = `((pairMap R _ _ θ hθ).f (p+q)).hom'`
- g  = `((pairMap R _ _ (ContinuousMap.id _) hm).f (p+q)).hom`
- r  = `((rawTransport χ ..).f (p+q)).hom`

底层空间上的内容就是 `deformTo_sum`。用 `Chain.pairMap_hexagon` 可以在约 45 秒内构造出
等式实例 `key`。`key` 与目标的差异（只列了前 8 处）全部是半环实例路径：
`key` 用 `Ring.toSemiring`（来自 ModuleCat），目标用 `CommSemiring.toSemiring`
（来自张量积引理 Square）。

## 试过而没有通过的写法

1. `simp only [comp_apply, relCast_self]; exact chain_nat ..`：OOM（17G）。当时错误发生在
   `case` 内，目标被 admit 后会进内核检查，所以 OOM 不一定出自 `simp`。
2. 顶层 `exact chain_nat_hom ..`：数分钟无结果（繁饰阶段）。
3. `apply pairMap_hexagon R`：17 分钟无结果。
4. `with_reducible_and_instances exact key`（当前 Partial.lean 里的写法）：11 分钟无结果，
   未区分是 `exact` 还是内核检查。

## 调试时的坑

- 打印这个目标本身就会卡死（`done`、unsolved goals、type mismatch、trace_state）。
  用 `first | tac | run_tac <只抛一行文字>`。
- `case` 内的错误会被恢复为 admit，随后整条证明仍进内核检查；只测繁饰的探针要在顶层抛错。
- 把 Degree 里两条重写引理的 `.hom` 改成 `.hom'` 会让 `pp_nat` 的 `rw` 卡死。

## 建议的下一步（未验证）

1. 在 `exact key` 后于顶层抛一行消息，分清繁饰与内核。
2. 改 `tensorPair_square_smul`：让 `h₃` 里的映射以 ModuleCat 态射给出，条件写成
   `pd ≫ f' ≫ g' = f ≫ g ≫ r`，两边实例就都来自 ModuleCat，可直接用 `pairMap` 的复合律。
