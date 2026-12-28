# XT3_FA2_HOFER_LOCAL_LOOP：目标缺前提（两个假设推不出结论）与修复方案

状态：只做诊断与修复方案，未改主线。下面的 Lean 结论都在远程 `check --kind LEAN` 上通过
（`Gap.lean`：job `087f12b9-1194-4a15-a59f-5e2d4783160c-4cefe647`；`Gap2.lean`：
job `be576609-0d88-4326-895f-a2b73e1bf8bb`；公理只有 `propext`、`Classical.choice`、`Quot.sound`）。前两次 `giveup` 的分析
（`docs/shared/notes/XT3_FA2_HOFER_LOCAL_LOOP/analysis.md`）在"难"这一层是对的，这里补上
**为什么现有前提不够**的机器验证，以及一个可落地的修法。

## 1. 目标要证什么

```
(∀ h, FloerOrientationCoherent h) →
(∀ h … (t : FloerTransport m m'), ∃ t' : FloerTransport m' m, t'.orientation h = (t.orientation h).symm) →
∀ h … (t : FloerTransport m m), t.orientation h = LinearEquiv.refl ℤ m.orientation
```

即：自传输回路的单数（monodromy）平凡。这是 `FloerOrientationLocalSystem` 里
`∃! c` 的**唯一性**那一半：若 `t₁ t₂ : FloerTransport m base`，用逆传输把 `t₂` 翻成
`m base → m m`，再用相干性把它与 `t₁` 复合，得到 `m → m` 的自传输，其定向等于
`t₁.orientation ∘ (t₂.orientation).symm`；结论说它是恒等，于是 `t₁.orientation = t₂.orientation`。

## 2. 两个假设恰好只给出"子群"（Lean 已验证）

对固定 `h`，令 `S(m) := {f : m.orientation ≃ₗ[ℤ] m.orientation | ∃ t : FloerTransport m m, t.orientation h = f}`。

- `realized_comp`：`FloerOrientationCoherent h` ⇒ `S(m)` 对复合封闭；
- `realized_symm`：逆传输存在 ⇒ `S(m)` 对取逆封闭。

所以两个假设正好说 `S(m)` 是 `Aut(m.orientation) ≅ {±1}` 的子群。`{±1}` 自己也是子群，
于是"所有自传输定向恒等"（`S(m) = {1}`）**不能**由这两个假设推出。

## 3. 缺的前提正好是"路径无关性"（Lean 已验证）

```
def FloerTransportPathIndependent (h : PathLifting) : Prop :=
  ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ)
    (m m' : FloerModelledDatum T p q k δ) (t₁ t₂ : FloerTransport m m'),
    t₁.orientation h = t₂.orientation h
```

`pathIndependent_of_loop`：卡片的结论 + 两个假设 ⇒ 路径无关性。
所以把路径无关性加作第三条假设，加进去的**恰好**是缺的那块内容，不多不少：
`结论 ∧ H1 ∧ H2 ↔ 路径无关性`（在 H1、H2 下等价）。

论文依据：[FH93, Theorem 2] 及其后注记；Pardon arXiv:1309.2370v6 §C.13.2, pp. 192–193 原文
"The results of Floer–Hofer [FH93] (see the remark after Theorem 2) imply that the Fredholm
orientation line of `D_Floer` is a **trivial bundle over the space of paths `H`, `J`, and maps
`u`**. Thus if we fix `p`, `q`, and a homotopy class of maps `u`, there is a well-defined
orientation line `o_{p,q}`, canonically isomorphic to `o_{D_Floer}` for any choice of `H`, `J`,
and `u`"。 也就是说：**这条缺失前提正是 [FH93] Thm 2 的内容**，是分析性命题
（行列式丛在 Floer 数据参数空间上的平凡性），必须作为 SPEC 单列、由分析类卡片去证，
不能靠 `FloerTransport` 群体的纯代数性质推出。

顺带：`FloerGluingSystem` 的自然性条款对**任意**传输 `t₁ t₂ t₃` 要求
`Φ (t₁.orientation x₁ ⊗ t₂.orientation x₂) = t₃.orientation (Φ (x₁ ⊗ x₂))`，
若两条平行传输定向不同，该条款自相矛盾；所以路径无关性本来就是这个 SPEC 文件的隐含前提。

## 4. 修法（只动两个文件）

**(a) `src/ImplicitAtlas/Specs/Full/EL/FloerHoferOrientation.lean`**：在 `FloerOrientationCoherent`
之后、`end Transport` 之前，新增上面第 3 节的定义（带论文出处的 docstring）。
不并入 `FloerHoferAnalysis`（它是 `FredholmAnalysis` 的锁定合取项，不能改）。

**(b) `src/Targets/XT3_FA2_HOFER_LOCAL_LOOP.lean`**：在第二条假设之后插入一行
`(∀ h : FamilyDet.PathLifting, FloerTransportPathIndependent h) →`，其余不动。

修后本卡就是一张**可证的归约卡**：
- `δ ≤ 0` 时结论空真（`transport_weight_pos`：`FloerDataFamily.minWeight_pos` 与
  `minWeight_le 0`、`weight_zero` 强制 `0 < δ`）；
- `δ > 0` 时取常值数据族（`stage ≡ m.stage`、`op ≡ m.op`、`Φ ≡ Ψ ≡ refl`、
  `srcTransport ≡ tgtTransport ≡ refl`、`weight ≡ δ`、`minWeight := δ`）得到自传输 `t₀`，
  其定向是恒等（`Conjugation.orientation` 在 `ker = refl`、`coker = quotEquivOfEq` 上由
  `detframe_transport_refl`（`Gap2.lean`，已验证：`DetFrame.transport a c refl refl = refl`）
  与 Specs 里的 `orientationTransport_refl` 给出恒等），再用第三条假设比较 `t` 与 `t₀`。
  唯一需要动手的分析点是常值族的 `continuous_srcTransport` / `continuous_tgtTransport`
  （`FloerFibreContinuous` 目前主线只有定义，没有现成引理），需要
  `contDiffOn_extChartAt`/`contDiffOn_extChartAt_symm` 一类的图卡光滑性把
  `a ↦ mfderiv (chart) a` 的连续性写出来；其余字段都是常值，逐字段 `rfl`/`continuous_const`。

**(c) 后续**：新 SPEC `FloerTransportPathIndependent` 需要单独一张卡（分析类，[FH93] Thm 2：
沿回路的复平凡化、加权 Sobolev 零阶扰动紧性、规范变换在 det 上的符号等，见
`analysis.md` 第 22–32 行）。父卡 `XT3_FA2_HOFER_LOCAL` 的装配随之变成
`EXIST`（存在性）+ 路径无关性（唯一性）+ `COH`（相干性）。

## 5. 附件

`Gap.lean`（本目录）：`realized_comp`、`realized_symm`、`pathIndependent_of_loop`、
`transport_weight_pos`，以及建议新增的定义原文 `FloerTransportPathIndependentProposed`。
`Gap2.lean`（本目录）：`detframe_transport_refl`，常值自传输定向恒等的代数核心。
