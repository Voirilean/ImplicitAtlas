# XT3_FLOER_RESOLUTION 现陈述仍然为假：缺覆盖群阶可逆（dq-worker-9）

## 结论
`verify_XT3_FLOER_RESOLUTION` 的锁定目标对任意交换环 `R` 量化，但没有要求图册覆盖群的阶在 `R` 中可逆。
`ResolutionData` 经 `augData.units` 要求 `GA.UnitsAt (atlas t u).atlas.lab R`（Pardon Convention 4.0.1）。
取覆盖群 ℤ/2（`Equiv.Perm Bool`）、`R = ℤ`，就不存在任何 `ResolutionData`。

`UnitsCounterexample.lean` 中由内核验证（LEAN 单文件检查 PASSED，job 77cd3859，无 sorry/axiom）：

- `CxRes.refutes : ¬ (锁定目标全文)`
- `CxRes.refutes_floer : ¬ FloerTheory`（`Specs/Full/FA/FlowDescent.lean`，其第一个合取项就是这条存在性）

反例：点单纯基，生成元 Bool，一个非零 flow space（一个点），零维角图册，覆盖群 ℤ/2 平凡作用；
等变角图册与相干定向都已实际构造。它与 2 号卡 FIX 前的旧反例（`Counterexample.lean`）无关。

## 建议修复（需管理员改 Targets / Specs）
给 `FloerTheory` 和本卡目标加前提（论文 Convention 4.0.1）：

```lean
(hR : ∀ (t : FlowTriple P) (s : E.X.Strata t), GA.UnitsAt (A.atlas t s).atlas.lab R)
```

拉回图册和有限子图册保持 label，所以这个前提能传到 `augData.units`。
其他对任意 `R` 断言 `ResolutionData` / `ResolutionChainData` 存在的卡也有同样缺口。
