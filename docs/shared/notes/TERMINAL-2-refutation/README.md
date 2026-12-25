# TERMINAL-2：锁定目标 `verify_terminal : ProjectTheorem` 为假

`ProjectTheorem`（Specs/Full/XP/ProjectStatement.lean, sha256 bb1c8384…）的第 10 个合取项是
`HA.HomologicalAlgebra`（Specs/Full/HA/PureDiagramGluing.lean, sha256 b110506a…）。该合取项已被
机器证伪（见 `../PR_HA_DR-target-refutation.md`）：A.8.1 `HocolimHomotopyKStatement ℤ ℚ (Fin 0)`
对任意 `[TopologicalSpace X]` 量化而缺 Pardon Convention A.0.1 的 `[T2Space X] [LocallyCompactSpace X]`；
A.6 `ReliefDuality` 缺 `[T2Space M]`。相关 Specs 自上次回滚以来均未修改。

`RefuteTerminal.lean`（本会话 scratch/RefuteTerminal.lean，LEAN job 774da391-814d-48d6-a3d6-e2c65e1ad857 PASSED）
证明 `PRHADRRefute.not_verify_terminal : ¬ ImplicitAtlas.Full.XP.ProjectTheorem`，
公理仅 `[propext, Classical.choice, Quot.sound]`。

因此 `src/Targets/TERMINAL-2.lean` 的 `verify_terminal` 不可证；拆卡（PR_GW / PR_HAMILTONIAN …）也无法
绕过，因为假合取项在 Specs 中。修复需管理员 MAINTENANCE 卡：补 A.8.1 / A.6 的局部紧 Hausdorff 假设
（见 FIX_HA_HOCOLIM_LOCALLY_COMPACT handoff，并另修 RelativeDuality.lean），同步 PureDiagramGluing.lean
与相关 Targets；另外 FA / EQ / SA / AN 等 Specs 亦有 docs/shared/notes 下的反例文档需一并审计。
