# XT3_FLOER_TWISTED：目标为假（纸面论证，未在 Lean 里构造实例）

位置：`Specs/Full/FA/DegenerateDescent.lean` 的 `IsNovikovPresentation`（FIX_FA_FLOER_PREMISES 新增），
被 `TwistedResolutionMapStatement` 第 5 项与 `RegularCounting.lean` 的 `CountingDiagramStatement` 用作前提。

## 缺陷
第三条是逐顶点的：`∀ s, ∃ c ∈ R[[H]], ∀ x, e_z (s • x) = c · e_z x`，`c` 可随顶点 z 变化。
论文中 S = R[[H]] 在所有顶点的 R[[P_z]] 上是同一个作用。

## 反证
H 平凡，R = ℤ，S = ℤ[t]（次数全在 0）。取解消顶点 w ≠ w'。
obj z := R[[P_z]]（carrierEquiv = 恒等双射），t 按整数 r_z 作用，r_w = 0，r_{w'} = 1，其余任意。
每个顶点都满足 IsNovikovPresentation（c = r_z(s)·δ_1）。
第 5 项给出 DgNerveDiagram，其边映射 `Htilde.map ρ` 是 S-线性的，并等于 f_ρ。
对 ρ : w → w'：f_ρ(t • x) = t • f_ρ x，即 r_w f_ρ x = r_{w'} f_ρ x，故 f_ρ = 0（在整个 Novikov 模上）。

## 实例（按论文，未形式化）
X = Δ¹，E 为点上恒等型流范畴图（单个生成元 p，X(σ_n,p,p) 为立方体）沿 Δ¹ → Δ⁰ 的拉回。
两端点上方的解消顶点必然不同；命题 7.5.5 给出非退化边上的解消边 ρ，其对角系数为 ±1 ≠ 0。矛盾。

## 建议修法（不弱于论文）
把前提里的 c 提到对顶点一致：
`∀ s, ∃ c ∈ novikovSeries Γ.gr Γ.a, ∀ z x, (e_z (s • x)).1 = novikovAct c (e_z x).1`
（可加、保分次两条不变）。`CountingDiagramStatement` 同改。其余各项（保持 Novikov 模、可加、线性、次数、有界、
(7.6.1)）未发现问题。
