# `XT3_GW_ELS_BT_POINTS` / `XT3_GW_ELS_BT_OP` / `XT3_GW_ELS_BANACH_TRIV` 缺 `φ_i` 连续性反例 A & B 及 `PinnedBanachExistsStage` 替代路线说明

> **重要提示（请协作者先读，勿误领白做）**
> 经严格数学真假审计确认，以下三张旧卡对应的**全称量化**命题在现有契约下均为**假命题**：
> - `XT3_GW_ELS_BT_POINTS`：`EquivariantLocalStageBanachSplit.PointModelFamilyStage`（反例 A）
> - `XT3_GW_ELS_BANACH_TRIV`：`EquivariantLocalStageSplit.PinnedBanachStage`（反例 A）
> - `XT3_GW_ELS_BT_OP`：`EquivariantLocalStageBanachSplit.PinnedBanachCoreStage`（反例 B）
>
> **请勿继续领取或尝试直接证明上述三张旧卡。**
> 兄弟卡 `XT3_GW_ELS_BT_FIBRE`（`SmoothFibreDataStage`）与 `XT3_GW_ELS_PINNED_EXACT`（`PinnedExactStage`）不受这两个反例影响，可继续按原契约复用与推进。项目改走**新增存在性命题 `PinnedBanachExistsStage`**（不回退既有拆分）的替代路线，详见第 4 节。

---

## 1. 共同根源：缺少沿 `tf.Q` 连续的增厚识别族 `Φ_Q` / `φ_Q`

涉及的契约文件为：
- `src/ImplicitAtlas/Specs/Full/GW/SmoothOrientGeometryLocalStages.lean`（`ThreeMarkChartFamily`）
- `src/ImplicitAtlas/Specs/Full/GW/EquivariantLocalStageSplit.lean`（`PointModel`、`PinnedBanachFamily`、`PinnedBanachStage`）
- `src/ImplicitAtlas/Specs/Full/GW/EquivariantLocalStageBanachSplit.lean`（`PointModelFamily`、`PointModelFamilyStage`、`PinnedBanachCore`、`PinnedBanachCoreStage`）

缺陷根源一致：
1. `ThreeMarkChartFamily` 的 `extends_on` 仅要求 `tf.U_Q` 具有 **`C¹`** 正则性（`ContMDiffOn ... 1 G N`），且 `rep_on` 仅约束代表元 `r` 的 `r.classOf`、`nodes = ∅`、`r.val.param = κ_Q v` 以及 `r.val.u c = U_Q (v, (Q.realise (a_Q v) (h.hom c)).val)`，**未携带**任何沿 `tf.Q` 连续的增厚映射读出 `Φ_Q i` 来约束 `r.val.φ i`。
2. `PointModelFamily` 与 `PointModel.hbranch` 同样只约束 `r.val.u`（经由 `tf.U_Q`），**未约束** `(pm z hz).r.val.φ i` 沿 `h_iso` 的连续性。
3. 当增厚指标集非空（`Nonempty ↥A`）时，正则条件 `b.regular` 给出的 `thickAut r = {id}` 是靠增厚识别 `r.val.φ i` 的单射性保证的，**而非仅靠底层映射 `r.val.u` 保证**。因此，正则点处的映射 `u` 完全可以具有非平凡曲线自同构 `τ`（`u ∘ τ = u`），而 `φ_i` 破坏 `τ` 对称性。只要外层全称量化允许输入任意 `tf : ThreeMarkChartFamily e x` 或任意 `pmf : PointModelFamily tf`，攻击者即可用 `τ` 对 `tf.U_Q` 做半空间分支翻转（反例 A）或对 `pmf` 做单点扭转（反例 B），同时满足输入结构的全部字段并使结论为空。

*(注：当 `IsEmpty ↥A` 时，`thickAut r = {id}` 直接作用在 `(C, u)` 上，不存在 `u ∘ τ = u` 的非平凡自同构 `τ`，因此这两个反例均本质依赖 `Nonempty ↥A`。)*

---

## 2. 反例 A：半空间分支翻转（证伪 `PointModelFamilyStage` 与 `PinnedBanachStage`）

### 2.1 目标命题与失效点
`PointModelFamilyStage` 与 `PinnedBanachStage` 均对任意 `tf : ThreeMarkChartFamily e x` 全称量化：
```lean
∀ (e : ChartOf _ β (FinFam data A) m) (x : ↥(locus _ β (FinFam data A))),
  SmoothAt e x → ∀ tf : ThreeMarkChartFamily e x, Nonempty (PointModelFamily tf)
```
下面构造满足 `Statement`、`AtRegular`、`SmoothAt e x` 的正则几何数据以及一个合法的 `tf : ThreeMarkChartFamily e x`，使得中心点处 **`PointModel tf x` 为空**（从而 `PointModelFamily tf` 与 `PinnedBanachFamily tf` 均为空）。

### 2.2 几何数据与局部解空间
- **目标流形**：`V = ℝ⁴ ≅ ℂ²`，`X = ℂℙ¹ × T²`（`T² = ℂ / (ℤ + iℤ)`），取标准乘积辛形式 `W` 与标准可积复结构 `J = J_{ℂℙ¹} × J_{T²}`。
- **离散不变量**：`g = 0`，`n = 0`，`β = 2 [ℂℙ¹ × {pt}] ∈ H₂(X)`，`c₁(β) = 4`。
- **增厚数据**（`A = {i}`，`Nonempty ↥A`）：
  - `r = 4`（`markedRange 0 0 4` 满足 `2·0 + 0 + 4 = 4 > 2`）。
  - 除子 `D : IncidenceDivisor V X` 与中心映射 `u₀(ℂℙ¹)` 横截交于 `4` 个不同点 `{z₁, τ₀(z₁), z₂, τ₀(z₂)}`（例如取类 `2[pt × T²] + [ℂℙ¹ × pt]` 中的光滑除子，避开 `u₁₀` 的两个分支值）。
  - `family : ThickeningFamily 0 0 4`：取 `M_{0,4}` 中的开邻域，群 `Γ = {1}`（任意 4 标记光滑亏格 0 曲线的自同构群均为平凡群）。
  - `obstruction : ObstructionModule {1}`：`E = ℝ`（`dim_ℝ E = 1`）。
  - `perturbation`：令
    $$\lambda(e)(z, (w, (y_1, y_2))) := \bigl(0,\; e \cdot \sin^2(2\pi y_1) \cdot \omega_{\mathrm{odd}}(z)\bigr),$$
    其中 $\omega_{\mathrm{odd}}$ 是 `family.C` 上支集位于小圆盘 $B(z_*, \varepsilon)$ 内的非零光滑 $(0,1)$-形式，且 $B(z_*, \varepsilon)$ 与 4 个标记点以及 $\tau_0(B(z_*, \varepsilon))$ 均不相交（因而 $\omega_{\mathrm{odd}}$ 不是 $\tau_0$-不变的）。
- **中心正则点 `r₀`**：
  取 `r₀ = (ℂℙ¹, (u₁₀, (0, 0)), φ₀, e = 1)`，其中 $u_{10}(z) = z^2$ 具有覆叠对合 $\tau_0(z) = -z$（$\tau_0 \ne \mathrm{id}$，$\tau_0^2 = \mathrm{id}$，$u_{10} \circ \tau_0 = u_{10}$）。
  - 因 $(u_{20})_1 \equiv 0$，有 $\sin^2(0) = 0$，故 `r₀` 精确满足增厚方程 $\bar\partial u_1 = 0$ 与 $\bar\partial u_2 + e \sin^2(2\pi (u_2)_1) \varphi^* \omega_{\mathrm{odd}} = 0$。
  - 又 $(\sin^2)'(0) = 0$，故中心处垂直线性化算子为 $D_{\mathrm{vert}}(\delta u_1, \delta u_2, \delta e) = (\bar\partial \delta u_1, \bar\partial \delta u_2)$，作用在 $u_0^* T X \cong \mathcal{O}(4) \oplus \mathcal{O}(0)$ 上；其上同调 $H^1(\mathbb{C}\mathbb{P}^1, \mathcal{O}(4) \oplus \mathcal{O}(0)) = 0$，从而 **$D_{\mathrm{vert}}$ 满射**。
  - 因 `φ₀` 单射，`thickAut r₀ = {id}`。故 `r₀` 垂直正则，`x = r₀.classOf ∈ locus`，实维数 `m = virtualDimension 0 0 4 4 + 1 = 6 + 1 = 7`。
- **邻域解的对称性与二阶破缺**：
  用局部坐标 $v = (y_1, y_2, e, a_1, a_2, b_1, b_2) \in \mathbb{R}^7$ 参数化 `r₀` 附近的解 $(C_v = \mathbb{C}\mathbb{P}^1, (u_{1,v}, u_{2,v}), \varphi_v, e_v)$，其中 $(y_1, y_2)$ 为 $u_{2,v}$ 在 $T^2$ 上的均值。
  1. 因 $\bar\partial u_{1,v} = 0$ 且 $\deg u_{1,v} = 2$，每个 $u_{1,v} : \mathbb{C}\mathbb{P}^1 \to \mathbb{C}\mathbb{P}^1$ 都是 2 次有理映射，从而携带唯一的非平凡覆叠对合 $\tau_v \in \mathrm{PGL}_2(\mathbb{C})$（$u_{1,v} \circ \tau_v = u_{1,v}$，$\tau_v^2 = \mathrm{id}$），且 $\tau_v$ 随 $v$ 光滑（有理）依赖。
  2. **在余维 1 超平面 $\{y_1 = 0\}$（即 $\{v_0 = 0\}$）上**：常值映射 $u_{2,v} \equiv (0, y_2)$ 精确满足方程；由隐函数定理解的唯一性，在 $\{v_0 = 0\}$ 上恒有 $u_v \circ \tau_v = u_v$。
  3. **沿 $\{v_0 = 0\}$ 的一阶导数**：因 $(\sin^2)'(0) = 0$，有 $\bar\partial(\partial_{y_1}|_{y_1=0} u_{2,v}) = 0$；由 $\mathbb{C}\mathbb{P}^1$ 紧性，全纯函数 $\partial_{y_1}|_{y_1=0} u_{2,v} \equiv (1, 0)$ 为常数，因而恒为 $\tau_v$-偶。
  4. **沿 $\{v_0 = 0\}$ 的二阶导数**：两次求导得 $\bar\partial(\partial_{y_1}^2|_{y_1=0} u_{2,v}) = -8\pi^2 e_v \varphi_v^* \omega_{\mathrm{odd}}$。对 $e_v \approx 1 \ne 0$，右端在 $B(z_*, \varepsilon)$ 上非零而在 $\tau_v(B(z_*, \varepsilon))$ 上为零，故 $\partial_{y_1}^2|_{y_1=0} u_{2,v}$ **不是 $\tau_v$-不变的**。
  5. 由此对所有充分小的 $y_1 \ne 0$，均有 $u_{2,v} \circ \tau_v \ne u_{2,v}$。由于保持 $u_{1,v}$ 的 $\mathbb{C}\mathbb{P}^1$ 自同构仅有 $\{\mathrm{id}, \tau_v\}$，故**对所有充分小的 $v_0 \ne 0$，保持 $u_v$ 的曲线自同构仅有 $\mathrm{id}$**。

### 2.3 构造半空间翻转的 `tf` 并推出 `IsEmpty (PointModel tf x)`
取满足 `SmoothAt e x` 且 $e(x) = 0$、第一坐标为 $v_0 = y_1$ 的图 `e`，并取标准三标记族 `tf₀ : ThreeMarkChartFamily e x`（此处 `tf₀.Q : CurvePatch 0 3` 底空间为单点、`tf₀.Q.T = {*} × ℂℙ¹`、`tf₀.U_Q(v, q) = (u_{1,v}(q), u_{2,v}(q))`）。构造新的 `tf : ThreeMarkChartFamily e x`，除将 `U_Q` 改为下式外其余字段与 `tf₀` 完全相同：
$$\mathrm{tf}.U_Q(v, q) := \begin{cases} \mathrm{tf}_0.U_Q(v, q), & v_0 \ge 0, \\ \mathrm{tf}_0.U_Q(v, \tau_v(q)), & v_0 < 0. \end{cases}$$
逐项验证：
- **`extends_on`**：$f_1(v, q) = \mathrm{tf}_0.U_Q(v, q)$ 与 $f_2(v, q) = \mathrm{tf}_0.U_Q(v, \tau_v(q))$ 均为 $C^\infty$，且由 (2)–(3) 在超平面 $\{v_0 = 0\}$ 上函数值与全部一阶偏导数完全重合，故分段拼接后的 `tf.U_Q` 在整个 $O_Q \times Q.T$ 上为 **$C^1$**。
- **`rep_on`**：对 $v_0 \ge 0$ 取 `(r_v, h_v)`；对 $v_0 < 0$ 取 `(r_v, h_v.trans τ_v)`（因 $n = 0$，$\tau_v$ 是 `dropAux` 后的 `MarkedCurve.Iso`，且 $\tau_v^2 = \mathrm{id}$ 保证 `r_v.val.u c = tf.U_Q(v, (h_v.trans τ_v) c)`）。
- **`r₀, r₀_u, W_T, π_N, ...`**：在 $v = e(x) = 0$ 处有 $v_0 = 0 \ge 0$，与 `tf₀` 完全一致。

现假设存在 `pm : PointModel tf x`。将沿 $v(t) = (t, 0, \dots, 0)$ 的光滑单参数解族 $s(t)$（取 `Q' = tf₀.Q`、`a' t = tf₀.a_Q (v t)`、`h' t = id`，并在 $t = 0$ 处按唯一 `ThickenedMap.Iso r₀ pm.r` 对齐使 `s 0 = pm.r`，其 `u_t` 与 `φ_t` 均连续）代入 `pm.hbranch`，得到邻域 $W \in \mathcal{N}(0)$ 与 $h : \forall t \in W, \mathrm{MarkedCurve.Iso} \dots$。由 (5)：
- 对充分小的 $t > 0$，必有 $(h\ t).\mathrm{hom} = \mathrm{id}$；
- 对充分小的 $t < 0$，由 $u_t(c) = u_t(\tau_t((h\ t).\mathrm{hom}(c)))$ 必有 $(h\ t).\mathrm{hom} = \tau_t$。

取非分支点 $q_0 = 1 \in \mathbb{C}\mathbb{P}^1$（$\tau_0(1) = -1 \ne 1$）与常值截面 $q(t) \equiv q_0$，则 $\lim_{t \to 0^+} = 1 \ne -1 = \lim_{t \to 0^-}$，与 `pm.hbranch` 要求的 `ContinuousAt ... ⟨0, h0⟩` 矛盾。因此 **`PointModel tf x` 为空**，从而 `PointModelFamily tf` 与 `PinnedBanachFamily tf` 均为空，`PointModelFamilyStage` 与 `PinnedBanachStage` 均为假。

*(同时说明：这也指出了早期拆分计划中 `Nonempty ↥A` 分支证明草图的隐含漏洞——`tf.rep_on` 给出的 `r_t.val.φ i ∘ h_t⁻¹` 沿 `tf.Q` 并无连续性，故取极限得到的 `σ = τ₀` 虽保持 `u` 却不保持 `φ i`，不在 `thickAut r` 内。)*

---

## 3. 反例 B：单点 `τ` 扭转（证伪 `PinnedBanachCoreStage`）

### 3.1 目标命题与失效点
`PinnedBanachCoreStage`（`XT3_GW_ELS_BT_OP`）对任意 `pmf : PointModelFamily tf` 全称量化：
```lean
∀ (tf : ThreeMarkChartFamily e x) (fd : SmoothFibreData tf) (pmf : PointModelFamily tf)
  (N₀ : Vertical.Model tf.r₀.val fixedOrder 2) (b₀ : Vertical.Chart N₀),
  b₀.regular → VerticalFredholmPackage tf.r₀ N₀ b₀ →
  Nonempty (PinnedBanachCore tf fd pmf N₀ b₀)
```
（注：对 `SmoothFibreData` 的独立核查确认 `fd.triv` 在中心纤维上的导数可逆性可由 `tf.r₀_smooth : nodes = ∅` 与 `fd.triv_central` 推出；真正失效的是对任意 `pmf : PointModelFamily tf` 的量化缺少 `φ_i` 连续性。）

### 3.2 几何数据与局部解空间
- **目标流形**：`V = ℝ⁴ ≅ ℂ²`，`X = ℂℙ¹ × T²`，标准乘积 Kähler 辛形式 `W` 与可积复结构 `J`。
- **离散不变量**：`g = 2`，`n = 0`，`β = 2[ℂℙ¹ × {pt}]`，`c₁(β) = 4`，`virtualDimension 2 0 4 4 = 10`。
- **中心映射**：取一般光滑亏格 2 曲线 `C₀`（$\mathrm{Aut}(C_0) = \{\mathrm{id}, \tau_{C_0}\}$，$\tau_{C_0}$ 为超椭圆对合）及典范 2 次覆叠 $u_0(c) = (\pi_0(c), \mathrm{pt}_0) : C_0 \to \mathbb{C}\mathbb{P}^1 \times \{\mathrm{pt}_0\}$（$u_0 \circ \tau_{C_0} = u_0$）。
  按 $\tau_{C_0}^*$ 的 $+1 / -1$ 特征空间分解 $u_0^* TX = \pi_0^* T\mathbb{C}\mathbb{P}^1 \oplus \mathcal{O}_{C_0}$ 的上同调：
  - $H^0(C_0, u_0^* TX)^+ = H^0(\mathbb{C}\mathbb{P}^1, \mathcal{O}(2) \oplus \mathcal{O}) \cong \mathbb{C}^4$（实维数 8），$H^0(C_0, u_0^* TX)^- = 0$；
  - $H^1(C_0, u_0^* TX)^+ = 0$，$H^1(C_0, u_0^* TX)^- = H^1(\mathbb{C}\mathbb{P}^1, \mathcal{O}(-1) \oplus \mathcal{O}(-3)) \cong \mathbb{C}^2$（实维数 4）。
- **增厚数据 `α`**（`A = {i₀}`，`r = 2`，`d = 4`）：
  - 取非分支值 $y_0 \in \mathbb{C}\mathbb{P}^1$，使 $\pi_0^{-1}(y_0) = \{p_0, \tau_{C_0}(p_0)\}$，令 $D = \{y_0\} \times T^2$（`markedRange 2 0 2` 满足 `2·2 + 0 + 2 = 6 > 2`）。
  - 取 `(C₀, p₀, τ_{C₀}(p₀))` 附近的 `family : ThickeningFamily 2 0 2`（$\Gamma = S_2$ 交换两标记点，或 $\Gamma = \{1\}$），$E_\alpha = \mathbb{R}^4$（$\Gamma = S_2$ 时取符号表示，$\Gamma = \{1\}$ 时取平凡表示）。
  - 选取光滑的 $\mathbb{R}$-线性扰动 $\lambda_\alpha$（避开标记点与节点，沿超椭圆层 $\tau_C^*$-反不变，取值于 $T T^2 \subset TX$），使 $q_j := \lambda_\alpha(\varphi_0, e_j)$（$j = 1,2,3,4$）满足：
    1. $[q_1], [q_2], [q_3], [q_4]$ 为 $H^1(C_0, \mathcal{O}_{C_0})^- \cong \mathbb{C}^2$ 的 $\mathbb{R}$-基且 $[q_2] = J[q_1]$；
    2. $q_2 - J q_1 = D_{u_0}(v_{\mathrm{extra}})$，其中 $v_{\mathrm{extra}} \in W^{6,2}(C_0, \mathcal{O}_{C_0})^-$ 为**非零**光滑 $\tau_{C_0}^*$-反不变截面（例如取支集避开标记点与 Weierstrass 点的光滑隆起函数 $f$，令 $v_{\mathrm{extra}} = f - \tau_{C_0}^* f$）。
- **局部解空间**：
  $D_{u_0, e}(v, ev) = D_{u_0}(v) + \lambda_\alpha(\varphi_0, ev)$ 满射且 `thickAut r₀ = {id}`（因 $\varphi_0(\tau_{C_0}(p_0)) \ne \varphi_0(p_0)$），故 `r₀` 垂直正则，维数 $m = 10 + 4 = 14$。
  另一方面，$\tau_C$-不变全纯解族 $(C, u, \varphi, 0)$（$C \in \mathcal{M}_2$，$u : C \to \mathbb{C}\mathbb{P}^1 \times \{\mathrm{pt}\}$ 2 次覆叠，$e = 0$）的维数恰为 $6 + 8 = 14 = m$，且 $\ker(D_{u_0, e}) = H^{0,+} \times \{0\}$。由隐函数定理，在 `x` 的某个开邻域 $U_0 \subseteq \mathrm{locus}$ 内**每个解 $z$ 均满足 $e_z = 0$ 且 $u_z \circ \tau_{C_z} = u_z$**。

### 3.3 对抗性 `pmf` 与 `PinnedBanachCore` 为空的证明
在 $U_0$ 上取未扭转的连续族 `pm₁ : PointModelFamily tf`（满足 `(pm₁ x).r = tf.r₀`、`(pm₁ x).h_iso = tf.iso₀`），再构造 `pm₂ : PointModelFamily tf`：
- 对 $z \ne x$，保持 `pm₂.pm z hz := pm₁.pm z hz`；
- 仅在单点 $z = x$ 处将 `h_iso` 替换为 `(pm₂.pm x).h_iso := τ_{C₀}.trans tf.iso₀`，其余字段不变。

验证 `pm₂` 满足 `PointModelFamily tf` 全部字段：
- `hu` 成立（因 $u_0 \circ \tau_{C_0} = u_0$）；
- `hbranch` 成立：对任意通过 `r₀` 的连续族 $(Q', a', s, h')$，取 `pm₁.pm x` 的见证 $h_{\mathrm{untwisted}}(t)$，令 $h_{\mathrm{twisted}}(t) := \tau_{s(t)} \circ h_{\mathrm{untwisted}}(t)$。因超椭圆对合 $\tau$ 沿 $\mathcal{M}_2$ 上的光滑纤维全纯连续变化，且 $U_0$ 上所有解满足 $u_z \circ \tau_{C_z} = u_z$，`h_twisted` 满足 `hbranch` 全部三条结论（`hbranch` 结论不约束 `φ_i`）。

现假设存在 `core : PinnedBanachCore tf fd pm₂ N₀ b₀` 定义在开邻域 $U \subseteq U_0$ 上，取序列 $z_k \in U \setminus \{x\}$ 满足 $z_k \to x$：
1. **仅用 `contD_vert` 得到 $N_0.U$ 中强收敛**：令 $L_z(w) := \mathrm{core}.D_{\mathrm{vert}}\ z\ (w, 0)$。由 `contD_vert`，有 $L_{z_k} \to L_x$（算子范数收敛）。由 `hD_at`（且 $e_z = 0$），$\ker L_z = P_U z(H^{0,+})$（8 维），$\mathrm{range}\,L_z$ 闭且余维 4。固定 $\ker L_x$ 的闭补 $M \subseteq N_0.U$ 与有界投影 $P_Y : N_0.Y \to \mathrm{range}\,L_x$，则 $A_k := P_Y \circ (L_{z_k}|_M)$ 算子范数收敛于 Banach 同构 $L_x|_M$。
   选 $e'_2(z_k) \to e_2$ 使 $[\lambda_\alpha(\varphi_{z_k}, e'_2(z_k))] = J[\lambda_\alpha(\varphi_{z_k}, e_1)]$。由 `hD_at` 与 `hK_at`，$y_k := \mathrm{core}.D_{\mathrm{vert}}\ z_k\ (0, e'_2(z_k)) - \mathrm{core}.K.J(\mathrm{core}.D_{\mathrm{vert}}\ z_k\ (0, e_1)) \in \mathrm{range}\,L_{z_k}$ 收敛于 $y_x \in \mathrm{range}\,L_x$。令 $w_k \in M$ 与 $w_x \in M$ 分别满足 $L_{z_k}(w_k) = y_k$ 与 $L_x(w_x) = y_x$，则 $w_k = A_k^{-1}(P_Y y_k) \to w_x$ 于 $N_0.U$。由 `core.eval_cont`，对任意 $c_0 \in C_0$ 有 $N_0.\xi\, w_k\, c_0 \to N_0.\xi\, w_x\, c_0$。
2. **逐点求值导出矛盾**：在 `hD_at` + `hK_at` 中消去同构 `R z`，得 $(P_U z_k)^{-1} w_k = v_{\mathrm{diff}}(z_k) + h_k$（$v_{\mathrm{diff}}(z_k) \to v_{\mathrm{extra}}$，$h_k \in H^{0,+}$）及 $(P_U x)^{-1} w_x = v_{\mathrm{extra}} + h_x$（$h_x \in H^{0,+}$）。在 $z = x$ 处由 `P_U x` 满射与点求值满射知 `T_map x c₀` 可逆，再由 `core.T_cont` 得 $(T_{\mathrm{map}}\ z_k\ c_0)^{-1} \to (T_{\mathrm{map}}\ x\ c_0)^{-1}$。
   对 $z_k$（未扭转 `h_iso`，$c_k(c_0) \to c_0$）与 $x$（扭转 `h_iso`，对应点为 $\tau_{C_0}(c_0)$）应用 `P_U_eval`，得对任意 $c_0 \in C_0$：
   $$\lim_{k \to \infty} \bigl(v_{\mathrm{diff}}(z_k) + h_k\bigr)(c_k(c_0)) = (v_{\mathrm{extra}} + h_x)(\tau_{C_0} c_0).$$
   因 $H^{0,+}$ 有限维（8 维），故 $h_k \to h_\infty \in H^{0,+}$（满足 $h_\infty \circ \tau_{C_0} = h_\infty$），且对一切 $c_0 \in C_0$：
   $$h_\infty(c_0) = -2 v_{\mathrm{extra}}(c_0) + h_x(c_0).$$
   将 $c_0$ 换为 $\tau_{C_0}(c_0)$（利用 $v_{\mathrm{extra}} \circ \tau_{C_0} = -v_{\mathrm{extra}}$ 与 $h_\infty, h_x$ 为 $\tau_{C_0}$-偶），得
   $$h_\infty(c_0) = +2 v_{\mathrm{extra}}(c_0) + h_x(c_0).$$
   两式相减即得 $4 v_{\mathrm{extra}}(c_0) = 0$，与 $v_{\mathrm{extra}} \ne 0$ 矛盾！故 **`PinnedBanachCore tf fd pm₂ N₀ b₀` 为空**，`PinnedBanachCoreStage` 为假。

---

## 4. 替代修复路线：`PinnedBanachExistsStage`（只新增、不回退既有拆分）

为了同时彻底消除反例 A 与反例 B 且最大化复用既有已通过/推进中的成果，项目采取**“只新增、不修改旧文件、不回退现有拆分”**的修复方案：

1. **新增存在性命题 `PinnedBanachExistsStage`**：
   将 `EquivariantLocalStageSplit.PinnedBanachStage` 的末尾量化从全称改为存在：
   ```lean
   SmoothAt e x → ∃ tf : ThreeMarkChartFamily e x, Nonempty (PinnedBanachFamily tf)
   ```
   其余假设与结构逐字保持不变。这样反例 A 中人为翻转构造的 `tf` 不再构成障碍。
2. **与 `PinnedExactStage` 无缝对接**：
   `EquivariantLocalStageSplit.PinnedExactStage`（`XT3_GW_ELS_PINNED_EXACT`）对任意 `tf : ThreeMarkChartFamily e x` 成立，因此主线归约可直接从 `PinnedBanachExistsStage` 取出 `(tf, BF)` 并把同一个 `tf` 喂给 `PinnedExactStage`，零损失完成 `EquivariantLocalStage`。
3. **`PinnedBanachExistsStage` 的内部一级平铺拆分**：
   - 引入携带沿 `Q` 连续增厚读出 `Φ_Q : ∀ i, Par m × Q.T → (α i).C`（且与 `rep_on`、`r₀` 一致）的 `ThickenedThreeMarkFamily e x` 及其存在性子卡；
   - 定义与 `tf.Φ_Q` 钉死（因而自带连续 `φ_Q`、彻底封死反例 B 单点扭转）的新 `PointModelFamily` 子卡；
   - 算子核心子卡在 `ThickenedThreeMarkFamily` + 钉死 `φ_Q` 的 `PointModelFamily` + **直接复用已有 `XT3_GW_ELS_BT_FIBRE`（`SmoothFibreDataStage`，对任意 `tf` 均成立）** 上构造 `PinnedBanachCore`，并由条件归约拼出 `PinnedBanachExistsStage`。
