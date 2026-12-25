# PR_HA_DR：锁定目标 `verify_pr_ha_dr` 为假（缺少 Convention A.0.1 假设）

本卡 `PR_HA_DR` 的锁定目标（`src/Targets/PR_HA_DR.lean`, sha256 `9857bf4e...`）要求

```
HA.HomologicalAlgebra ∧ DR.DerivedPairings ∧ pureComparisonAll
```

其 `HA.HomologicalAlgebra` 合取项目前仍含两处缺失前提的假命题（Specs 自上次
`SPLIT_ROLLED_BACK` 以来未修改）：

1. **A.8.1（`Specs/Full/HA/PureDiagramGluing.lean` 第 117–118 行）**
   `∀ (R) [CommRing R] (X S) [TopologicalSpace X] [PartialOrder S] [Fintype S],
   HocolimHomotopyKStatement R X S`，其中 `HocolimHomotopyKStatement` 定义在
   `Specs/Full/HA/IntervalTotalization.lean` 第 137–139 行，缺少
   `[T2Space X] [LocallyCompactSpace X]`。
2. **A.6（`Specs/Full/HA/PureDiagramGluing.lean` 第 94–100 行）**
   `ReliefDuality`（`Specs/Full/HA/RelativeDuality.lean` 第 724–728 行）缺少
   `[T2Space M]`；它逐字包含已机器证伪的 `ReliefHomotopyKSheaf` 与
   `ReliefSheafComparison`（双原点直线反例，jobs `bdd8e163...`、`08133d43...`）。

Pardon（arXiv:1309.2370v6）Convention A.0.1：“In this appendix, by space we mean locally
compact Hausdorff space.”；A.6.1 只放宽第二可数与仿紧性。同文件 A.2 已带
`[T2Space X] [LocallyCompactSpace X]`。

## 本轮机器验证（job `d5dc7c62-57cd-4b50-a790-4c9b8c96cdb1` PASSED）

文件：`docs/shared/notes/PR_HA_DR-refutation/RefutePRHADR.lean`（本次会话
`scratch/RefutePRHADR.lean`）。证明：

* `PRHADRRefute.not_compactContinuity_rat : ∀ {R} [CommRing R] (F : KComplex R ℚ),
  ¬ compactContinuity F`：对任意 `KComplex ℚ`，取 `K = {0}`，`classComparison` 要求
  某 `L : KSet ℚ` 满足 `0 ∈ interior L.1`，与 `Rat.interior_compact_eq_empty` 矛盾；
* `PRHADRRefute.not_hocolim : ¬ HocolimHomotopyKStatement ℤ ℚ (Fin 0)`：`S = Fin 0` 的
  空图 `homKDiagram` 空真，而 `totalKDiagram (emptyDiagram ℤ ℚ)` 是 `KComplex ℤ ℚ`，
  `homK` 的 `compactContinuity` 条款失败；
* `PRHADRRefute.not_homologicalAlgebra : ¬ HA.HomologicalAlgebra`（取第 10 个合取项）；
* `PRHADRRefute.not_verify_pr_ha_dr :
  ¬ (HA.HomologicalAlgebra ∧ DR.DerivedPairings ∧ pureComparisonAll)`，即锁定目标的
  逐字否定。

## 精确修法（需管理员 MAINTENANCE 卡）

* `Specs/Full/HA/IntervalTotalization.lean`：`HocolimHomotopyKStatement` 加
  `[T2Space X] [LocallyCompactSpace X]`（以及 `PureDiagramGluing.lean` A.8.1 合取项）；
* `Specs/Full/HA/RelativeDuality.lean`：`Manifold`/`BoundaryMorphism`/`Relief` 的
  `variable` 给 `M` 加 `[T2Space M]`，并同步 `PureDiagramGluing.lean` A.6 和 A.6.5 合取项；
* `src/Targets/PR_HA_DR.lean`（及仍锁定的相关 HA06/A.8.1 targets）同步补假设。

（`PROOF` 卡无法修改 `Targets/` 与 `Specs/`，故本卡以 `INVALID_STATEMENT` 结束。）


## 第三轮复核（session `aa3499d8-e681-4321-a026-2a35b784dc4d`, 2026-12-25 14:57 UTC）

* 锁定目标 `src/Targets/PR_HA_DR.lean` sha256 `9857bf4e…` 未变；相关 Specs 未变：
  `PureDiagramGluing.lean` sha256 `b110506a…`、
  `IntervalTotalization.lean` sha256 `5513e213…`、
  `RelativeDuality.lean` sha256 `1da6d953…`、
  `HomotopyDescent.lean` sha256 `783f1b27…`。
* 重新把 `docs/shared/notes/PR_HA_DR-refutation/RefutePRHADR.lean` 上传为本会话
  `scratch/RefutePRHADR.lean`（末尾加 `#print axioms`），LEAN 作业
  `8f041220-ab5a-442f-b145-320bea3b0ac4` **PASSED**：
  `'PRHADRRefute.not_hocolim' depends on axioms: [propext, Classical.choice, Quot.sound]`，
  `'PRHADRRefute.not_verify_pr_ha_dr' depends on axioms: [propext, Classical.choice, Quot.sound]`。
* 结论不变：`HA.HomologicalAlgebra` 的 A.8.1 合取项（R = ℤ, X = ℚ, S = Fin 0）与 A.6
  `ReliefDuality`（缺 `[T2Space M]`，双原点直线反例）为假，故锁定目标为假。本卡以
  `INVALID_STATEMENT` 第三次上报；修复仍需管理员 MAINTENANCE 卡：READY 的
  `FIX_HA_HOCOLIM_LOCALLY_COMPACT` 只覆盖 A.8.1，A.6 还需另一张维护卡，并同步更新
  `PureDiagramGluing.lean` 与 `src/Targets/PR_HA_DR.lean` 的合取项。
