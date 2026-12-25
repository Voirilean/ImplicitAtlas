# PR_ANALYSIS_EL2-ELL-LOC-REG-FOUR · 文献对照与拆卡依据（2026-12-25）

父卡：平面 Plancherel 定理（`planeFourier`，`planeFourier_plancherel`，`planeFourier_fderiv`），Pardon B.5.2（p. 146）：『for p = 2 one can use Fourier analysis (after localizing the problem with a partition of unity)』——只用 `L²` 理论，无需一般 `p` 的奇异积分理论。

## 文献（本地 `docs/shared/papers/` 未含 Fourier 专著 PDF；以下为标准教材定理，条目按其证明结构拆卡）

| 内容 | Folland, *Real Analysis*, 2nd ed. | Grafakos, *Classical Fourier Analysis*, 3rd ed. | Stein–Shakarchi, *Fourier Analysis* |
| --- | --- | --- | --- |
| 一维 Fourier 变换基本性质（线性、反射、共轭、L¹ 有界、连续） | Thm 8.22 (a)(b)(c)(d) | Prop. 2.2.2 | §2.2, Prop. 1.8 |
| 卷积定理 | Thm 8.22 (d) | Thm 2.2.10 | §2.3, Thm 4.1 |
| 导数规则（分部积分） | Thm 8.22 (f) | Prop. 2.2.11 | §2.3, Thm 3.2 |
| 高斯函数是 Fourier 不动点 | Thm 8.24 | Thm 2.2.8 | §2.2, Thm 5.2 |
| 高斯逼近恒等（热核） | Thm 8.26–8.27 | Thm 2.2.15–2.2.16 | §2.3, Thm 5.5 |
| 一维 Plancherel（C_c^∞，酉归一化） | Thm 8.29 | Thm 2.2.14 | Thm 5.8 |
| Tonelli / Fubini | Thm 2.37 / 2.39 | Thorem 2.1.5? (x) | Appendix A |
| 二维情形（迭代一维变换） | Thm 8.29 的证明在高维同理（乘积测度 Fubini） | Thm 2.2.14 (n 维) | Thm 5.8 (n 维) |

Grafakos 卷积定理条目号以 3rd ed. 为准（Prop. 2.2.2 / Thm 2.2.8 / Thm 2.2.10 / Prop. 2.2.11 / Thm 2.2.14–2.2.16）。

## 子卡 DAG（均 PROOF，命名空间 `…Elliptic.Local.Regularity.Fourier`）

- **BASIC**：`fourier1D`、`conv1D` 定义与初等 API；`planeFourier`、`planeDir`、`planePt` 定义（Plane/Defs）。← Folland 8.22 (a)(b)(c)。
- **GAUSS**：`fourier1D_gauss_self`（高斯不动点，`exp(−πx²)`）、`gaussK t`、`gaussH t`、`fourier1D_gaussK/gaussH`、`integral_gaussK`。← Folland 8.24、8.26。
- **CONV**：`conv1D_integrable`、`fourier1D_conv`、`conv1D_gauss`（热核恒等式）。← Folland 8.22 (d)、8.26。
- **APPROXID**：`gaussK_approx_identity`（ε-δ 形式：`∫ f(y) gaussK t (x − y) dy → f(x)`，f 连续紧支撑）。← Folland 8.27 (c)。
- **PL1D**：`fourier1D_plancherel`（一维，复值 C_c^∞）。← Folland 8.29 证明：`F = f * f̃`，`F̂ = |f̂|²`，`F * G_t (0) → F(0)`，`∫ |f̂|² H_t → ∫ |f̂|²`。
- **FUB**：`plane_lintegral_iterated`、`plane_integral_iterated`、`planeFourier_iterated`。← Folland 2.37/2.39 + 8.22 两次。
- **SLICE**：`slice_contDiff`、`slice_compact_support`、`slice_measurable`（部分变换切片）。← Folland 8.29 高维证明中「对每个 ξ₀ 在 b 变量中用一维 Plancherel」所需。
- **PL2D**：`planeFourier_plancherel`（汇点）。← Folland 8.29（二维）。
- **DERIV**：`planeFourier_fderiv`（分部积分或 Mathlib `Real.fourierIntegral_fderiv`）。← Folland 8.22 (f)。
- **父卡**（rewired dependsOn [PL2D, DERIV]）：`Fourier/Basic.lean` 汇聚。

依赖：GAUSS←BASIC；CONV←BASIC,GAUSS；APPROXID←BASIC,GAUSS；PL1D←BASIC,CONV,APPROXID；FUB←BASIC；SLICE←BASIC；PL2D←PL1D,FUB,SLICE；DERIV←BASIC。

## Mathlib v4.16 实测要点（详见各子卡 description 公共段）

无 Plancherel / 反演定理可直接套用（`MeasureTheory.Integrable.fourier_inversion` 存在但针对 `Real.fourierIntegral`，仅作备选）；`Real.fourierIntegral_eq'`、`fourierIntegral_gaussian_pi`、`integral_gaussian_complex`、`MeasureTheory.Measure.pi_eq`、`MeasurableEquiv.piFinTwo`、`EuclideanSpace.volume_preserving_measurableEquiv`、`integral_prod`、`lintegral_prod` 可用；`Tendsto` 仅在 `Filter` 命名空间；大量旧名（`integral_comp_*`、`Complex.conjL`、`integral_ofReal`、`integrable_of_lintegral_norm_lt_top` 等）不存在，须 `search` 确认。
