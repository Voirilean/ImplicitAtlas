# `XT3_FA2_HOFER_GLUE_NAT_MAP_SELECT` 陈述为假（反例与修复建议）

- **卡片**：`implicit-atlas:XT3_FA2_HOFER_GLUE_NAT_MAP_SELECT`（"C.13.5 · 传输路径上核粘合族的连续选择（点态可稳定化）"）
- **目标陈述**：`ImplicitAtlas.Full.EL.FloerGluingKernelFamilySelection`（定义于 `src/ImplicitAtlas/Specs/Full/EL/FloerGluingNaturalityMapSplit.lean`）
- **机器验证反例**：同目录 `Counterexample.lean`（远程 `vl.sh check --kind LEAN` 作业 `35674df4-89a2-4d9a-b867-09a6723008ff` 通过，`PASSED`，0 错误、0 警告、0 `sorry`、0 新增公理，耗时 33.3s，峰值内存 742 MB）
- **遵循流程**：按 `HANDOFF_ANTIGRAVITY.md` 第 4 节，未运行 `vl.sh refute`，未选 `INVALID_STATEMENT`，未建 `MAINTENANCE` 卡；上传反例与修复建议后以 `giveup --reason-type OTHER` 释放。

---

## 1. 失败原因（两个独立的拓扑障碍）

### 障碍 1（核心障碍，已在 `Counterexample.lean` 形式化证伪）：`GL_m(ℝ)` 不连通导致 `κ₀, κ₁` 存在定向符号障碍

`FloerGluingKernelFamilySelection` 对**任意**端点核同构
$$\kappa_0 : K_1(0) \times K_2(0) \xrightarrow{\sim} K_3(0), \qquad \kappa_1 : K_1(1) \times K_2(1) \xrightarrow{\sim} K_3(1)$$
量化，仅要求 `S₀.n₁ = S₁.n₁`、`S₀.n₂ = S₁.n₂` 以及三条传输路径 `t₁, t₂, t₃` 点态可稳定化，便断定存在连续核粘合族 `FloerGluingKernelFamily d₀ S₀ κ₀ d₁ S₁ κ₁ t₁ t₂ t₃`。

卡片描述中预期利用「`GL_n` 连通性」，但对所有 $m \ge 1$，$\mathrm{GL}_m(\mathbb{R})$ 有**两个**连通分支（$\pi_0(\mathrm{GL}_m(\mathbb{R})) \cong \{\pm 1\}$）。

更精确地，仓库中**已证**的两个定理直接推出矛盾：
1. `HoferGluing.Formula.proved`（`FloerGluingFormulaUnique`）：对任意 `(d, S, κ)`，存在唯一满足 `FloerGluingFormula d S κ Φ` 的定向同构 $\Phi$；当 $\dim K_3 \ge 1$ 时，若把 $\kappa_1$ 替换为 $\mathrm{flip} \circ \kappa_1$（其中 $\det(\mathrm{flip}) = -1$），则对应唯一 $\Phi_1$ 变为 $-\Phi_1$。
2. `HoferGluing.Naturality.DetFamily.proved`（`FloerGluingDetFamilyNatural`）：只要存在任意 `FloerGluingKernelFamily d₀ S₀ κ₀ d₁ S₁ κ₁ t₁ t₂ t₃`，就必有
   $$\Phi_1\bigl(t_1.\mathrm{orientation}\ h\ x_1 \otimes t_2.\mathrm{orientation}\ h\ x_2\bigr) = t_3.\mathrm{orientation}\ h\bigl(\Phi_0(x_1 \otimes x_2)\bigr).$$
   注意该等式完全由 $(d_0, S_0, \kappa_0, d_1, S_1, \kappa_1, t_1, t_2, t_3)$ 决定，与族中 $(L_1, L_2, L_3, G)$ 的选取无关。

因此，取 $d_1 = d_0$、$S_1 = S_0$（满足 $\dim K_3 \ge 1$）、常值传输 $t_1 = t_2 = t_3$，分别对 $\kappa_1 = \kappa_0$ 与 $\kappa_1 = \mathrm{flip} \circ \kappa_0$ 应用 `FloerGluingKernelFamilySelection` 与 `DetFamily.proved`，立得
$$\Phi_0(g \otimes g) = -\Phi_0(g \otimes g),$$
在非零生成元 $g \in m.\mathrm{orientation} \cong \mathbb{Z}$ 上推出 $1 = -1$，矛盾。

### 障碍 2（次级障碍）：端点稳定化 $L_i(0), L_i(1)$ 同样存在余核定向障碍

即使暂不考虑 $G$ 与 $\kappa_0, \kappa_1$，若某条路径上出现 $\dim(\operatorname{coker}(t_i.\mathrm{path}\ \tau).1) = n_i \ge 1$（例如 $D \equiv 0 : 0 \to \mathbb{R}$ 且 $n_i = 1$），则满射稳定化空间 $\mathrm{Surj}(\mathbb{R}^{n_i}, \operatorname{coker} D) \cong \mathrm{GL}_{n_i}(\mathbb{R})$ 同样不连通：$L_i(0) = \mathrm{id}$ 与 $L_i(1) = -\mathrm{id}$ 均满足点态可稳定化，却无法被连续满射族 $L_i : [0,1] \to (\mathrm{Aux}\ n_i \to_L Y)$ 连接（由介值定理必在某点退化）。

---

## 2. 形式化反例说明（`Counterexample.lean`）

`Counterexample.lean` 证明了主定理：
```lean
theorem CounterexampleSelect.not_floerGluingKernelFamilySelection :
    ¬ FloerGluingKernelFamilySelection
```
构造要点：
- 取 0 维闭辛流形 `zeroTarget : FloerTarget`（`E = B = M = Fin 0 → ℝ`，$\omega = 0$，这是 `FloerTarget` 与 `FloerEnd.avoids` 明确允许的合法实例）。
- 取 `zeroEnd`、`zeroPath`、`zeroMap`、`zeroStage`（$k = 6, \delta = 1/2$），由已证的 `FloerDerivative.proved` 得到建模数据 `m : FloerModelledDatum zeroTarget zeroEnd zeroEnd 6 (1 / 2)`，并由 `FloerOperatorFredholm.subsingleton_of_realization` 得 `Subsingleton m.W` 与 `Subsingleton m.Y`。
- 取自粘合图 `mkDiagram m`（`glued = m`）、稳定化 `mkStab m`（$n_1 = 1, n_2 = 0, L_1 = L_2 = L_3 = 0, \mathrm{proj} = \mathrm{id}$）与常值传输 `mkTransport m`。此时 `stabilizedKernel d.glued.op S.L₃ ≃ Aux 1 ≃ ℝ` 为 1 维。
- 取 $\kappa^+ = \mathrm{mk}\kappa\mathrm{Pos}\ m$ 与 $\kappa^- = -\kappa^+$（`mkκNeg m`），验证 `joinedFrame_κNeg` 得行列式为 $-1$，从而 `formula_neg` 推出 `FloerGluingFormula d S κ⁻ (-Φ₀)`。
- 对 `(κ⁺, κ⁺)` 与 `(κ⁺, κ⁻)` 两次调用 `hSel : FloerGluingKernelFamilySelection` 与已证的 `DetFamily.proved`，由 `DeterminantFamily.determinantFamilyAnalysis` 取 `PathLifting`，在 `orientationEvalEquiv` 给出的非零生成元 $g$ 上得到矛盾。

**非退化说明**：该反例绝非 0 维退化情形的特例。对**任意**正维闭辛流形 $T$ 与任意合法建模数据 $(m_1, m_2, d_0, S_0, \kappa_0)$，只要 $\dim K_3 \ge 1$（若原维数为 0，只需给 $S_0$ 加一列零稳定化即可使 $\dim K_3 = 1$），用任一 $\det = -1$ 的自同构 $\mathrm{flip} : K_3 \simeq K_3$ 代替 $-\mathrm{id}$，同一论证完全成立。

---

## 3. 对父卡与兄弟卡的影响

- **父卡 `XT3_FA2_HOFER_GLUE_NAT_MAP`（`FloerGluingMapDeformLocal`）本身在数学上仍为真**（对应 [FH93, Prop. 9 & Thm. 10] 与 Pardon §C.13.5）。
- 问题出在 `src/ImplicitAtlas/Specs/Full/EL/FloerGluingNaturalityMapSplit.lean` 的拆卡边界：
  - 将 `FloerGluingMapDeformLocal` 拆成 `FloerMapDeformLocalPairStabilizable`（子卡 `XT3_FA2_HOFER_GLUE_NAT_MAP_LOCAL`）与 `FloerGluingKernelFamilySelection`（本卡）时，把「沿形变路径 $\tau \in [0,1]$ 的连续几何预粘合核投影族」丢失掉了，仅在两端保留了 `S₀.Glued κ₀`、`S₁.Glued κ₁`，而在中间只保留了点态可稳定化。
  - 注意：**即使在 `FloerGluingKernelFamilySelection` 中补上 `S₀.Glued κ₀` 和 `S₁.Glued κ₁`，该命题也无法仅靠线性代数 / `DeterminantFamily.Correction` 证明**——因为判断 $\kappa_0$ 与 $\kappa_1$ 沿 $(t_1, t_2, t_3)$ 是否落在 $\mathrm{GL}$ 的同一连通分支，在数学上就等价于自然性符号等式 $\Phi_1 \circ (t_1 \otimes t_2) = t_3 \circ \Phi_0$ 本身；丢失了中间的几何预粘合族，就丢失了决定正负号的全部几何信息。

---

## 4. 建议修复方案

建议经用户同意后，调整 `XT3_FA2_HOFER_GLUE_NAT_MAP` 的拆卡接口（参考仓库已有 `ChoiceIndep/Neck`、`Naturality/ModelChange` 与 `Associativity/TripleGeom` 的做法），遵循 [FH93, Prop. 9 & Thm. 10]：

1. **推荐方案（参数化线性粘合拆法，与文献对齐）**：
   不要把「端点预粘合 + 点态可稳定化」与「抽象 `GL_n` 核同构插值」拆开；改为在 $t_0$ 的局部开邻域 $U$ 上直接构造**沿整条形变路径 $\tau \in [0,1]$ 的连续几何粘合族**：
   - **子卡 1（局部一致参数化预粘合与连续平凡化）**：在 $t_0$ 邻域 $U$ 内选取固定管 $A$、在 $U$ 上一致满射的紧支集稳定化 $(C_1, C_2)$（由满射开性得到）、辅助内积 $I$，以及对任意 $s, t \in U$ 和 $L \ge L_0$ 的连续预粘合图族 $d_\tau$（$\tau \in [0,1]$）、对应的传输 $(t_1, t_2, t_3)$ 以及沿 $\tau \in [0,1]$ 连续变化的稳定化 $(L_1(\tau), L_2(\tau), L_3(\tau))$（由 $C_1, C_2$ 经 `floerCut` 粘合而得，自动匹配端点且无需抽象插值 $L_i$）与连续预粘合线性算子族 $\mathrm{preglue}_\tau$。
   - **子卡 2（参数化长颈线性粘合 / 连续核投影同构）**：对足够大的 $L \ge L_0$（关于 $\tau \in [0,1]$ 一致），证明 $L^2$ 正交核投影与预粘合的复合 $G(\tau) = P_\tau \circ \mathrm{preglue}_\tau$ 沿 $\tau \in [0,1]$ 连续且处处双射，且在 $\tau = 0, 1$ 处精确等于端点 `S₀.Glued κ₀`、`S₁.Glued κ₁`，从而直接装配出 `FloerGluingKernelFamily`。

2. **说明（为何不建议仅修补 `FloerGluingKernelFamilySelection`）**：
   若仅对 `FloerGluingKernelFamilySelection` 补假设，需同时加入：（a）保证 $L_i(0)$ 与 $L_i(1)$ 可在满射稳定化空间中连通的条件（如 $n_i > \sup_\tau \dim \operatorname{coker} D_{i,\tau}$ 或显式给定连续满射路径 $L_i(\tau)$）；（b）保证 $\kappa_0$ 与 $\kappa_1$ 沿路径处于同一 $\mathrm{GL}$ 连通分支的定向相容条件（或显式给定连续核投影/近似粘合族）。而条件（b）本身就必须由参数化几何预粘合提供，因此直接按方案 1 拆卡更自然、无循环依赖。
