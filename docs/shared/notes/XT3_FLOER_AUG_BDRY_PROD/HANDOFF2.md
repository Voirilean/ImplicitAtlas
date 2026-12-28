# XT3_FLOER_AUG_BDRY_PROD 交接（会话 53a3da1a，2026-12-28）

本文接续 `HANDOFF.md`（会话 a2ff2ff3）。只写三件事：(1) 当前结构性阻塞；
(2) 本会话机器核对通过的装配层；(3) 剩余两条陈述（E-D0 / E-D2）的精确形态与证明路线，
其中 E-D0 的路线已化到一个**纯组合缺口**。

## 0. TL;DR

* 本卡仍被**结构性阻塞**，与命题真假无关：`src/Targets/XT3_FLOER_AUG_BDRY_PROD.lean`
  需要 `import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.Main`（E3 =
  `ResiduePointStatement`，卡 `XT3_FLOER_AUG_BDRY_STRATUM`，ACTIVE，会话 c5a1eff9）与
  `import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product.Main`
  （`CornerProdValueStatement`，卡 `XT3_FLOER_AUG_BDRY_CORNER_PROD`，ACTIVE，会话 88d32a79）。
  主线两模块均不存在（`vl.sh ls src/ImplicitAtlas/Impl/Full/FA/AugBoundaryStratum` → 404），
  故 `AugBoundaryProd/Main.lean` 无法编译，`split` 的 `reductionFiles` 也过不了
  `SPLIT_TYPECHECK`（父卡 target 的 import 本身无法解析）。
* 本会话完成并**机器核对通过**装配层 `prodResidue_of`（见 §2，`scratch/ProdAssembly.lean`，
  作业 a787405e PASSED；E3 用本地副本陈述以便独立类型检查）。
* 本会话把 E-D0 的证明化到：`flagD κ ∈ Supp (frontier)`（§4，含 5 步，其中 4 步的零件在主线
  已有或极易补，只剩 1 个组合缺口，见 §4 步骤 4）。

## 1. 已验证可复用的部分（不变）

`src/ImplicitAtlas/Impl/Full/FA/AugBoundaryProd/` 七文件（`Supp`、`ProdSupp`、`EZCoeff`、
`ProdStrata`、`FComp`、`Components`、`Vanish`），本目录有同名副本，`check --kind LEAN`
全部 PASSED（作业 4d48bb04、21c940ea、a2299eed、7dec369f）。

## 2. 装配层（本会话已机器核对）

文件：`ProdAssembly.lean`（本目录有副本；会话内为 `scratch/ProdAssembly.lean`）。
设 `κ := κ₀ − SystemLift.eps T d.k.val • f`，`s := ⟨prodStratum c.F.X d (c.top A hA) (c.top B hB), hs⟩`。

```lean
theorem prodResidue_of (hE3 : ResiduePointStatement) (hCl : ProdClosedStatement)
    (hpt : ProdPointStatement) : ProdResidueStatement := by
  intro c T A B d hT hA hB μ₀ x₀ h₀ μA xA h₁ μB xB h₂ νA hνA νB hνB κ₀ hκ w hw f hf hs
  exact hE3 c T hT ⟨prodStratum c.F.X d (c.top A hA) (c.top B hB), hs⟩
    (codim_prodTop c d hA hB) (κ₀ - SystemLift.eps T d.k.val • f)
    (hCl c d hT hA hB μ₀ x₀ h₀ μA xA h₁ μB xB h₂ νA hνA νB hνB κ₀ hκ w hw f hf hs)
    (hpt c d hT hA hB μ₀ x₀ h₀ μA xA h₁ μB xB h₂ νA hνA νB hνB κ₀ hκ w hw f hf hs)
```

注意：`maxRecDepth` 需要调大（`set_option maxRecDepth 20000`），否则最后一行
`exact` 会报 `maximum recursion depth has been reached`（作业 9dd3c3ac 的失败原因）。
`ProdClosedStatement` / `ProdPointStatement` 的完整文本见 `ProdAssembly.lean`。

## 3. 剩余两条陈述

* **E-D0（闭性）** `ProdClosedStatement`：与父卡完全相同的假设下，
  `∃ e, resInr (c.below T hT) (fun x => x ≤ s) (fun _ _ h h' => h.trans h') (0+1+1)
      (flagD (c.below T hT) (0+1) κ) = inclSum (restrictDiagram …) (frontierInP …) (0+1+1) e`。
  这正是 E3 在 `s` 处的第一条前提。
* **E-D2（点取值）** `ProdPointStatement`：E3 在 `s` 处的第二条（逐点）前提，对
  `κ = κ₀ − eps•f`、每个以 `s` 结尾的饱和旗 `σ` 与 `σ 0` 开层内点 `x` 给出 `∃ y, …`。

## 4. E-D0 的证明路线（本会话分析；已化到一个组合缺口）

记 `G := c.below T hT`，`P := fun x : {a : c.F.X.Strata T // a ≠ c.top T hT} => x ≤ s`，
`hP : ∀ ⦃a b⦄, a ≤ b → P b → P a`。要证 `∃ e, resInr G P hP 2 (flagD G 1 κ) = inclSum_fr e`。

**步骤 1（主线已有）** `Impl/Full/FA/AugBoundaryAlgebra/Residue/Basic.lean` 的
`residue_proved : ResidueStatement R V`（即 B2）给出，对任意 `z`：
`resInr G P hP (q+1) (flagD G q z) = inclSum_fr (q+1) (resInl G P hP q z) + flagD_P q (resInr G P hP q z)`。
取 `q = 1`、`z = κ₀`，由 `flagD κ₀ = 0` 得 `flagD_P (resInr κ₀) = − inclSum_fr (resInl κ₀)`。
于是（线性展开 `κ = κ₀ − eps•f`）

```
resInr (flagD κ) = −eps • resInr (flagD f) − eps • [inclSum_fr (resInl f) + flagD_P (resInr f)] + …
```

精确地说：`resInr(flagD κ) = inclSum_fr(resInl κ − resInl κ₀) − eps•flagD_P(resInr f)`，而
`κ − κ₀ = −eps•f`，故 **E-D0 ⟺ resInr(flagD f) ∈ range(inclSum_fr)**。

**步骤 2（支撑，零件已在主线）** `incl` 是链映射且 `incl f = prodMap(xA ⊗ₜ xB)`，故
`incl (flagD f) = flagD (prodMap (xA ⊗ₜ xB))`。`ProdSupp.lean` 的 `prodMap_d_supp` 给出

```
flagD (prodMap (xA ⊗ₜ xB)) ∈ Supp (bdDiag cohT) W 2,
W := fun c => ∃ a b, (U' a ∧ V b ∨ U a ∧ V' b) ∧ c = prodStratum D.X d a b,
U := supp (xA), U' := supp (augRel.d xA), V := supp (xB), V' := supp (augRel.d xB),
```

而 `IsBasicClass A` 的第二分量是 `augRel.d xA = augArrow μA`（B 同理）。还需要一条支撑引理：
`supp (augArrow (incl A hA (0+1) νA)) ⊆ {a // a ≠ top A hA}`（`νA` 来自真层，
`augArrow_injective` 见 `Impl/Full/FA/AugmentedCoherence/AugAction/Mono.lean`）。
于是 `W ⊆ {c // c = prodStratum a b, a ≠ top A ∨ b ≠ top B}`，且由 `codim_prodStratum`
这些层余维 ≥ 2，即 `W` 中的层都严格低于 `s`。

**步骤 3（分量，零件已在主线）** `Components.lean` 的 `flagComp_inclSum` 说明 `inclSum`
逐旗保持分量，`incl` 单射 ⇒ `flagD f` 在旗 `σ ⊆ ≤s` 上的分量等于
`incl (flagD f)` 在 `σ.trans belowTop` 上的分量；后者除「整条旗落在 `W` 中」外为零。
这里需要一条极易补的引理（尚无，建议先写）：

```lean
theorem flagComp_eq_zero_of_not_mem_supp {U : S → Prop} {q : ℤ} {z : flagSum G q}
    (hz : z ∈ Supp G U q) (n : ℕ) (ρ : BarFlag S n) (hρ : ¬ ∀ i, U (ρ i)) :
    flagComp G n ρ q z = 0
```

（用 `Submodule.iSup_induction` 三次 + `flagComp_gen_same` / `flagComp_gen_of_ne`。）

**步骤 4（唯一的组合缺口）** 需要 `W ⊆ Frontier P`，即：

> 每个 `d`-积层 `c = prodStratum a b`（`a ≠ top A` 或 `b ≠ top B`）在
> `{a : Strata T // a ≠ top T hT}` 中有一个严格上界 `v`，满足 `v ≰ s`。

块/词的语言：`a ≠ top A` 意味 `a` 至少有 2 个块（每断一次余维 +1），故 `c` 至少有 3 个块；
把 `a` 的最后一块与 `b` 的第一块跨 `d`-切割合并，得到 `c` 的严格加粗 `v`，它不是
`d`-积层（`d`-积层在 `d`-切割处必断）。再用 `ProdStrata.lean` 的 `exists_prodStratum_of_le`
（「≤ s 的层都是 `d`-积层」）得 `v ≰ s`，即 `c ∈ Frontier P`。
这一步落在 `CofibrantExists` 的 `FlowFactors`/词组合上，是 E-D0 唯一未完成的部分。

**步骤 5（通用引理，尚无，建议先写）**

```lean
theorem resInr_mem_image_of_supp (F : Diagram R V) (P : V → Prop) (hP) (q : ℤ)
    (U : V → Prop) (hU : ∀ a, U a → P a ∧ ∃ v, ¬ P v ∧ a < v) {z : flagSum F q}
    (hz : z ∈ Supp F U q) :
    ∃ e, resInr F P hP q z = inclSum (restrictDiagram F (inP P)) (frontierInP P) q e
```

（对 `Supp` 的生成元逐个算：`resInr` 在「末项 ∈ P」的旗上恒等、其余为零；
`inclSum_fr` 在 frontier 旗上恒等；两边都用 `flagSumIn`/`flagIn` 的定义直接 `rfl`/`simp`。）

**合并**：步骤 2+3 ⇒ `flagD f ∈ Supp G W 2`；步骤 4 ⇒ `W ⊆ Frontier P`；步骤 5 ⇒
`resInr (flagD f) = inclSum_fr e'`；代回步骤 1 的等式得
`resInr (flagD κ) = inclSum_fr (−eps • e')`，即 E-D0（取 `e := −eps • e'`）。

**附注（可用于简化）** `ResidueZero s κ` 在 `κ ↦ κ + flagD b` 下不变（对
`resInr (flagD b) = inclSum_fr (resInl b) + flagD_P (resInr b)` 移项即可），所以 E-D0 的
「闭性」是类的性质，不是代表元的性质。

## 5. E-D2 的证明路线（未变，见 HANDOFF.md §3 h2）

T 侧用 `IsBasicClass T` 的锥闭链 `W` 给出 `(-1)^p · z_T`，值 `cornerSign T (p+1) • (1 ⊗ cS_T)`；
积侧用官方陈述 `ImplicitAtlas.Full.FA.AugBoundaryCornerCoherence.CornerCoherenceProdStatement`
（`CoherenceProd.proved CoherenceChart.proved`，两卡均已合并），
把它写成 `eps · (−1)^{p_B (vdim A − p_A) + inv π} • (z_A ⊗ z_B)`；`f` 侧由 `flagComp_prodMap`
（`FComp.lean`）给出同一值；`relValueUnique` ⇒ 同类 ⇒ `mk = 0` ⇒ E3 要的 `∃ y`。
点上的局部值若需要 `CornerProdValueStatement`，来自 `XT3_FLOER_AUG_BDRY_CORNER_PROD`（ACTIVE）。

## 6. 建议

1. 等 `XT3_FLOER_AUG_BDRY_STRATUM` 与 `XT3_FLOER_AUG_BDRY_CORNER_PROD` 合并后，本卡的
   `Main.lean` 只需三行：
   ```lean
   import ImplicitAtlas.Impl.Full.FA.AugBoundaryProd.{Closed,Point,Assembly}
   theorem proved : ProdResidueStatement :=
     prodResidue_of ResiduePointStatement-proved prodClosed_proved prodPoint_proved
   ```
2. 合并后建议按 `CLOSED`（E-D0）/ `POINT`（E-D2）/ `ASSEMBLY`（`prodResidue_of`）三张平铺子卡
   拆分（与 FACE 卡 `HANDOFF-reduction.md` §4 的建议一致）；`specFiles` 只放 E-D0/E-D2，
   E3 直接引用 `AugBoundaryStratum` 那份陈述，避免重复契约。
3. 优先做 §4 的步骤 3、5 两条通用引理（与 FACE 卡共用），再攻步骤 4 的组合缺口。
