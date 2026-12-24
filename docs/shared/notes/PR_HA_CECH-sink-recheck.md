# PR_HA_CECH（汇点卡）复核：锁定目标本身为假（2026-12-24）

会话 `1fd97bfd-da2b-4700-929a-2a542363091b`（用户 Voirilyn）。

## 结论

`src/Targets/PR_HA_CECH.lean` 的锁定命题 `verify_pr_ha_cech` 在**当前主线**上是**假命题**。
它的第二个合取项（A.4–A.5 的紧支撑 Čech 部分）包含三条已被 Lean 证伪的 Specs 陈述：

| 目标中的合取项 | Specs 声明（`Specs/Full/HA/CompactCechComparison.lean`） | Pardon | 缺少前提 |
|---|---|---|---|
| `CompactCech.AcyclicStalksStatement` (第 4 项) | 1638 行 | Lemma A.4.17 | `emptyDescent F`（hShK1） |
| `CompactCech.StalksVanishStatement` (第 12 项) | 1631 行 | Lemma A.4.16 | `shKOne F`（F(∅)=0） |
| `CompactCech.StalkwiseInvarianceStatement` (第 13 项) | 1645 行 | Prop A.4.18 | `emptyDescent F`、`emptyDescent G` |

同一次拆卡回滚（`PR_HA_CECH_CONE` 达到 3 次 `INVALID_STATEMENT`）已记录同一缺口；
本次复核确认三条 Specs 陈述**至今仍未修改**（见下行号），因此汇点卡同样不可证。
`LongExactSequenceStatement`（A.4.20，2354 行）按同一例子推断也为假，本次未在 Lean 中核实。

## 本次远程编译证据（当前主线，公理仅 propext / Classical.choice / Quot.sound）

在会话工作区把 `docs/shared/notes/PR_HA_CECH_CONE-drafts/{Cube,Exact,Homology,Augment}.lean`
写入 `src/ImplicitAtlas/Impl/Full/XP/TerminalAlgebra/CechPurity/CompactBasics/`，再编译：

1. `scratch/Counterexample.lean`（即 drafts 里的反例，逐字）→
   job `0e4dffa9-11b4-4c81-89aa-6c7c408788e6`，`state=PASSED`：
   `stalksVanish_false`、`acyclicStalks_false`、`stalkwise_false`、`locked_target_false`。
2. `scratch/CounterexampleSink.lean`（在上面基础上追加）→
   job `2382c804-f031-4b3f-98b0-3acd134bfbbd`，`state=PASSED`：
   - `sink_second_conjunct_false`：否定汇点目标的第二个合取项（14 项）；
   - `verify_pr_ha_cech_target_false`：**逐字否定整张卡的锁定目标**
     （`¬ ((∀ {R X Y : Type} …) ∧ (∀ (R : Type) [CommRing R] (X : Type) … ) ∧ pureComparisonAll)`）。

反例源码（可复用）：`docs/shared/notes/PR_HA_CECH-sink-drafts/CounterexampleSink.lean`。

## 反例（与 CONE 卡一致）

`X = Bool`（两点离散，紧 T2），`R = ℚ`；K-预层 `G(∅) = ℚ`，`G(K) = 0`（`K ≠ ∅`）。
`G` 满足 `shKThree`（`CounterexampleA416.G_shKThree`）、`vanishingStalks`（`G_vanishingStalks`）；
`F := moduleKComplex G` 满足 `compactContinuity`、`lowerVanishing`、`acyclicStalks`。
但覆盖 `X = {true} ∪ {false}` 的空交上 `G(∅) ∋ 1` 给出的 1-闭链在任意细化下仍非零，
故 `compactCechH F 1` 非 `Subsingleton`（`not_subsingleton`）。

## 建议修法（需项目管理员 `MAINTENANCE` 卡修改 `Specs/`；先例 `FIX_EQ01_BOREL`）

- `StalksVanishStatement`：加前提 `shKOne F`；
- `AcyclicStalksStatement`：加前提 `emptyDescent F`；
- `StalkwiseInvarianceStatement`：加两端 `emptyDescent`；
- `LongExactSequenceStatement`：三项分别加对应 `shKOne`。

目标文件按名字引用这些陈述，修法落地后 `src/Targets/PR_HA_CECH.lean` 无需改动。
修好后可按 A.4.12 / A.4.9 / A.4.13 / A.4.14 / A.4.16–A.4.20 / A.5.4 重新拆卡；
A.4.14 的完整证明链（`homotopySheafSelf`）已在 `PR_HA_CECH_CONE-drafts/` 中可编译。

## 已完成且未受影响的部分（主线已有，可正常引用）

- `CechPurity/OpenBasics/Proof.lean`：`cech_open_basics`（A.4 覆盖细化、Čech 微分与映射、
  空空间、紧支撑、有限覆盖）；
- `CechPurity/ExtensionByZero/Proof.lean`：`cech_extension_by_zero`（A.4.7）；
- `CechPurity/AlphaComparison/Proof.lean`：`cech_alpha_comparison`（A.4.11）、
  `germCocycle`（A.5 GermCocycle）、`comparison`（A.4.11 OpenCompactComparison）。
这些即汇点目标第一合取项的全部内容，以及第二合取项中的
`GermCocycleStatement` 与 `OpenCompactComparisonStatement`。
