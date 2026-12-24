# PR_HA_CECH_CONE 复核记录（2026-12-24，session `3d4a1229-7f38-463e-a5f8-36a6e26b934d`）

## 结论

锁定目标 `verify_pr_ha_cech_cone`（`src/Targets/PR_HA_CECH_CONE.lean`）在当前主线上**仍为假命题**：
第五合取项 `CompactCech.StalksVanishStatement`（Pardon Lemma A.4.16）只假设 `shKThree F` 与
`vanishingStalks F`，缺少 `F(∅) = 0`（`shKOne F`）。`Specs/Full/HA/CompactCechComparison.lean`
第 1631 行起的三条陈述（A.4.16 / A.4.17 / A.4.18）自前两次反馈以来**没有改动**。

## 复核方式

在会话工作区把 `docs/shared/notes/PR_HA_CECH_CONE-drafts/` 的 `Cube.lean`、`Exact.lean`、
`Homology.lean`、`Augment.lean` 写入
`src/ImplicitAtlas/Impl/Full/XP/TerminalAlgebra/CechPurity/CompactBasics/`，
把 `Counterexample.lean` 写入 `scratch/`，执行远程单文件诊断：

```
check --kind LEAN --path scratch/Counterexample.lean --wait
→ job a1a2cfc9-bb91-498d-9946-c7cf0e9e3f38  state=PASSED
```

`#print axioms` 结果：`locked_target_false`、`acyclicStalks_false`、`stalkwise_false`
均只依赖 `propext`、`Classical.choice`、`Quot.sound`。
同一作业还确认 **A.4.14 的完整证明链（`homotopySheafSelf : HomotopySheafSelfStatement R X`）
在当前主线可编译**（`CompactBasics.Homology` 等 `6089/6090` 构建通过，无 `sorry`）。

## 反例（同前两次反馈）

`X = Bool`（两点离散，紧 T2），`R = ℚ`，K-预层 `G(∅) = ℚ`，`G(K) = 0`（`K ≠ ∅`）。
`G` 满足 `shKThree`（`CounterexampleA416.G_shKThree`）且所有茎 `compactStalk G x = 0`，
但覆盖 `X = {true} ∪ {false}` 上 `G(∅) ∋ 1` 给出的 1-闭链在任意细化后仍非零，
故 `compactCechH (moduleKComplex G) 1` 非 `Subsingleton`（`not_subsingleton`）。

## 影响范围

| 卡片 | 陈述 | 状态 |
|---|---|---|
| `PR_HA_CECH_CONE` | `StalksVanishStatement` (A.4.16) | 已在 Lean 中证伪 |
| `PR_HA_CECH_STALK` | `AcyclicStalksStatement` (A.4.17)、`StalkwiseInvarianceStatement` (A.4.18) | 已在 Lean 中证伪 |
| `PR_HA_CECH_STALK` | `LongExactSequenceStatement` (A.4.20) | 按同一例子推断为假，未在 Lean 中核实 |

`QuasiIsoInvarianceStatement`、`ConeSequenceStatement`、`HomotopySheafSelfStatement`、
`ModuleZeroStatement` 未发现问题。

## 建议修法（需要项目管理员的 `MAINTENANCE` 卡修改 `Specs/`，先例：`FIX_EQ01_BOREL`）

- `StalksVanishStatement`：加前提 `shKOne F`；
- `AcyclicStalksStatement`：加前提 `emptyDescent F`；
- `StalkwiseInvarianceStatement`：加前提 `emptyDescent F` 与 `emptyDescent G`；
- `LongExactSequenceStatement`：三项分别加对应的 `shKOne`。

目标文件按名字引用这些陈述，修法落地后目标文件无需改动。建议随后把 `PR_HA_CECH_CONE`
按 A.4.12 / A.4.9 / A.4.14 / A.4.15 / A.4.16 拆成单汇点子卡；A.4.14 可直接复用 drafts。
