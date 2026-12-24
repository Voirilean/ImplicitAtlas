# PR_HA_CECH_CONE：锁定目标是假命题（A.4.16–A.4.18 漏了 F(∅)=0）

## 结论

`Specs/Full/HA/CompactCechComparison.lean` 中下面三条陈述为假（已在 Lean 中证明其否定，
公理仅 `propext`、`Classical.choice`、`Quot.sound`）：

| Specs 声明 | Pardon | 缺少的前提 |
|---|---|---|
| `StalksVanishStatement` | Lemma A.4.16 | `shKOne F`（F(∅)=0） |
| `AcyclicStalksStatement` | Lemma A.4.17 | `emptyDescent F`（hShK1） |
| `StalkwiseInvarianceStatement` | Prop A.4.18 | `emptyDescent F`、`emptyDescent G` |

`verify_pr_ha_cech_cone` 的第五个合取项就是 `StalksVanishStatement`，所以整张卡不可证。

`LongExactSequenceStatement`（A.4.20）按同一例子推断也为假（S.F := G，S.G = S.H = 0），
这一条**没有**在 Lean 中核实。

## 反例

X = Bool（两点离散），R = ℚ。K-预层 G：G(∅)=ℚ，其余紧集上为 0。
- (ShK3) 成立：K=∅ 时余极限由 ∅ 自身实现；K≠∅ 时两边都是 0。
- 所有茎 G({x}) = 0。
- 覆盖 X = {true} ∪ {false} 上，F(∅) 中的 1 给出 1-闭链；任意细化后仍非零，
  故 Ȟ^1(X; G) ≠ 0。

原文 Lemma A.4.16 只写了 (ShK 3)，证明中 “find a compact cover annihilating α” 在 K=∅、
α ∈ F(∅) 非零时不成立。补上 (ShK1)/(hShK1) 后论证可行（K≠∅ 时取一点 p∈K，
α 在 p 的邻域上为零，限制到 ∅ 也为零；K=∅ 时 F(∅)=0）。

## 建议修法

给 `StalksVanishStatement` 加 `shKOne F`；给 `AcyclicStalksStatement` 加 `emptyDescent F`；
给 `StalkwiseInvarianceStatement` 加两端的 `emptyDescent`；A.4.20 相应给三项加 `shKOne`。
`QuasiIsoInvarianceStatement`、`ConeSequenceStatement`、`HomotopySheafSelfStatement`、
`ModuleZeroStatement` 未发现问题。

## 可复用的证明（本目录 `PR_HA_CECH_CONE-drafts/`，均已远程编译通过）

`Cube.lean`、`Exact.lean`、`Homology.lean`、`Augment.lean` 给出了
`HomotopySheafSelfStatement R X`（Prop A.4.14，任意交换环）的完整证明
（`ImplicitAtlas.Full.HA.CompactCech.Basics.homotopySheafSelf`）。
原路径前缀：`src/ImplicitAtlas/Impl/Full/XP/TerminalAlgebra/CechPurity/CompactBasics/`。
反例源码：`Counterexample.lean`（编译时位于 `scratch/`）。
