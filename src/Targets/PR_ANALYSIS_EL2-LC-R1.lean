import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Riesz.Basic

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Riesz
open ImplicitAtlas.Full.EL MeasureTheory
open scoped ENNReal

/-- **PR_ANALYSIS_EL2-LC-R1** · Riesz 表示公式与 Morrey 两点不等式（平面，p > 2）（Pardon, arXiv:1309.2370v6,
Appendix B.1, (B.1.7) 及其后关于 `W^{k,p} ↪ C^ℓ ⇔ (k - ℓ) p > 2` 的讨论）。

表示公式中的核 `(x - z) / ‖x - z‖²` 由 `z` 指向 `x`，系数为**正**的 `(2π)⁻¹`：
对以 `x` 为中心的径向递减紧支鼓包，`∫ ∇g(z) · K(x - z) dz = 2π g x`。
早期陈述把系数写成 `-(2π)⁻¹`，已被维护卡 `FIX_EL_RIESZ_REPRESENTATION_SIGN` 修正
（反例与两种符号的机器验证见 `Riesz/SignRegression.lean`）。论文依据与证明路线见卡片描述。 -/
theorem verify_PR_ANALYSIS_EL2_LC_Riesz :
    (∀ g : PlaneCoord → ℝ, ContDiff ℝ 1 g → HasCompactSupport g → ∀ x : PlaneCoord,
      g x = (1 / (2 * Real.pi)) *
        ∫ z, fderiv ℝ g z ((‖x - z‖ ^ 2)⁻¹ • (x - z)) ∂volume) ∧
    (∀ p : ℝ≥0∞, IsSobolevExponent p → 2 < p →
      ∃ C : ℝ, 0 < C ∧ ∀ g : PlaneCoord → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
        ∀ x y : PlaneCoord,
          ‖g x - g y‖ ≤ C * ‖x - y‖ ^ (1 - 2 / p.toReal) *
            (eLpNorm (fun z => ‖fderiv ℝ g z‖) p volume).toReal) :=
  rieszMorreyAnalysis
