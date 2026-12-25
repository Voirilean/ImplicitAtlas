# XT3_FA_FLOER_SEC 复核（session f831447f，2026-12-25 19:28 UTC）

结论：`ImplicitAtlas.Full.EL.FloerSectionAnalysis` 的第七个合取项 `FloerEL04Bridge` 在当前主线仍然是空真
（退化）命题：对任何满足 `D.Admissible k δb δm` 的 `CylindricalEllipticData`，`FloerEL04Dictionary X D` 无居民。

独立复验：把 `docs/shared/notes/TERMINAL-3-refutation/FloerDictionaryVacuous.lean` 写入本次会话
`scratch/FloerDictionaryVacuous.lean`，在当前主线 `ImplicitAtlas.Specs.Full.EL.FloerSectionModels`
（含 `FIX_ELL_CYL_FLOER_DICTIONARY` 的修正）上运行 LEAN check，job
`281ea07d-f08e-41fc-b867-70a2185eff60`，**PASSED**（leanprover/lean4:v4.16.0，exit 0，warm build
2452/2452 模块）。该文件给出：

- `dictionary_false : FloerEL04Dictionary X D → D.Admissible k δb δm → False`；
- `bridge_vacuous : FloerEL04Bridge`。

矛盾来源：`ValidCollarGluing` 的 collar 是完整周期环带 `0 < distance < w`，`change` 在扩大的
`extCollarStrip w ε` 上光滑且满足 `change y₁ = change y₂ ↔ y₁ = y₂ + m·planeDir 0`；`smooth_lift`
要求 `lift chartIdx` 在整个 `D.puncturedTarget` 上 C^∞；`collar_lift` 给出
`lift (change y) = y + m(y)·planeDir 0`。沿 `y(t) = (start + w/2)·planeDir 1 + t·planeDir 0`
（整条线在 collar 内），`f(t) = lift (change (y t)) 0 - t` 连续且取整数值，但
`change (y 1) = change (y 0)` 给出 `f(1) = f(0) - 1`；中值定理与整数值矛盾。

因此第七个合取项不表达任何 EL04/Floer 模型比较；该卡不能按原目标提交，按规则以
`INVALID_STATEMENT` 上报。若要修复，应该让 `lift` 只在 puncture 核心模 `ℤ·planeDir 0` 上提升
（或改用局部光滑分支的导数），见 `TERMINAL-3-refutation/README.md` 的建议。
