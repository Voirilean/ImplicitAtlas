# PR_ANALYSIS_EL2-LC-R1：表示公式符号写反（INVALID_STATEMENT）

## 卡面陈述（错误）

`rieszRepresentation (g : PlaneCoord → ℝ) (hg : ContDiff ℝ 1 g) (hgcs : HasCompactSupport g) (x)`：

    g x = -(1 / (2 * Real.pi)) * ∫ z, fderiv ℝ g z ((‖x - z‖ ^ 2)⁻¹ • (x - z)) ∂volume

## 反例（左边 1，右边 −1）

取以 `x` 为中心的径向递减 `C¹` 紧支鼓包 `g z = η (‖z - x‖)`，`η 0 = 1`，`η' ≤ 0`。
方向 `x - z` 从 `z` 指向中心，所以 `fderiv ℝ g z ((‖x - z‖²)⁻¹ • (x - z)) = -η'(r)/r ≥ 0`
（`r = ‖x - z‖`）。极坐标下积分为 `2π ∫₀^∞ -η'(r) dr = 2π`。
于是左边 `g x = 1`，卡面右边 `= -1`。

同一结论的一般形式：`div_z K(x - z) = -2πδ_x`（`K w = w/‖w‖²`），
故 `∫ ∇g · K(x - z) dz = 2π g x`。

## 改法

去掉公式最前面的负号，其余不动：

    g x = (1 / (2 * Real.pi)) * ∫ z, fderiv ℝ g z ((‖x - z‖ ^ 2)⁻¹ • (x - z)) ∂volume

## 受影响的卡

* `PR_ANALYSIS_EL2-LC-R2` 的描述在路线里引用了同一公式
  （`fderiv ℝ g w = -(1/2π)∫ K(w - z) · …`），要一起改。R2 的目标是绝对值估计，本身不受影响。
* Morrey 两点不等式 `morreyTwoPoint` 没有问题（与表示公式的符号无关）。

## 现成稿件

`docs/shared/notes/PR_ANALYSIS_EL2-LC-R1-drafts/Basic.lean`：用**正确符号**写好的完整文件，
含 `rieszRepresentation`、`morreyTwoPoint`、`def RieszMorreyAnalysis`、`rieszMorreyAnalysis`。
在会话 8658eec2 上 `check --kind LEAN` 通过（Lean v4.16.0），`#print axioms rieszMorreyAnalysis`
只有 `propext`、`Classical.choice`、`Quot.sound`。没有跑过 `finish` 验收。题目改好后放到
`src/ImplicitAtlas/Impl/Full/XP/TerminalAnalysis/RecoveredFredholm/LocalChart/Riesz/Basic.lean`
即可，另需补 `notes/PR_ANALYSIS_EL2-LC-R1.tex`。

证明路线比卡面短：表示公式用 Mathlib 的球面极坐标分解
（`measurePreserving_homeomorphUnitSphereProd`）；两点估计用反演恒等式
`‖K a - K b‖ = ‖a - b‖/(‖a‖‖b‖)` 加伸缩 `w = ‖x - y‖ u`，不必分远近区分别估 `‖x - y‖` 的幂。
