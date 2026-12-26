# XT3_FREDHOLM_ANALYSIS：修复后主线仍有的 liftDeriv 缺陷

`Basic.lean` 只做过单文件检查（job 7ac56496-d74d-4a10-a0a6-9ea107a77029，PASSED，公理仅
propext / Classical.choice / Quot.sound），没有提交进主线。

## 缺陷
`FloerEL04Dictionary` 的 core 数据把 0-1 形式取值在 `liftDeriv a y (planeDir 0)` 上
（`TgtCorr`、`tgt_compat`、`FloerLocalCoefficients`），柱面端和 `collar_tgt` 取值在柱面的
`planeDir 0` 上。在 collar 上 `liftDeriv a (change y)` 是 `fderiv change y` 的逆，而
`change` 以 1 为周期，所以 `liftDeriv … ∂0 ≠ ∂0` 在一个开集上成立。

## 机器证的结论
- `weakBridge_vacuous`：靶维数大于 0 时，`FloerDerivativeWeakBridge` 的两个前提
  （`D.Admissible` 与 `d.MatchesDerivative C`）互相矛盾，该陈述为空真。
  它同时是 `FloerThickeningAnalysis` 的第一合取项。
- `bridge_false`：`FloerEL04Bridge` + 任一组实例（靶维数大于 0 的 datum、字典、Admissible 的 D、
  realization `r`、源靶 model）⇒ `False`。靶部分的 `∃!` 唯一性不成立。
  这是条件反例：实例存在性只有纸面论证，没有 Lean 构造。若没有任何实例，该合取项是空真。

## 建议修法（未机器验证）
上述三处 core 的 `liftDeriv a y (planeDir 0)`（`FloerLocalCoefficients` 中为
`floerTS (dlift z (planeDir 0))`）改为柱面的 `planeDir 0`（`floerTS (planeDir 0)`）。
柱面端不变（那里 lift = id）。改完要重新审 `WeakBridge` 与 `EL04Bridge` 的真假。
