# XT3_FLOER_AUG_BDRY_CORNER_VALUE 拆卡交接（2026-12-28）

父卡 `XT3_FLOER_AUG_BDRY_CORNER_VALUE`（λ 边界角点取值引理）已按卡面建议平铺直拆为三张
互不依赖的 `PROOF` 子卡。三条陈述都在不可变 spec 文件
`src/ImplicitAtlas/Specs/Full/FA/AugCornerValueParts.lean`，定义与记号仍以
`src/ImplicitAtlas/Impl/Full/FA/AugBoundaryCorner/Defs.lean` 为准（不得改动）。
文献：Pardon arXiv:1309.2370v6 (4.3.1)、§7.2、§7.3 (7.3.3)–(7.3.5)。

| 子卡 | 陈述 | 内容 |
| --- | --- | --- |
| `XT3_FLOER_AUG_BDRY_CORNER_VALUE_CLOSED` | `ClosureStatement` | 对每个 p ≥ 1、每条链 τ（τ last = top，codim (τ 0) = p）与 τ0 开层内点 x，角点分量 `cornerComponent c t p hp τ hc β` 经 `extendMap (le_refl τ0) (τ0 ≤ top)` 扩到 τ0 图册、再 `res (pointK x)` 后是 0 次闭链（`ClosureAt`，纯旗代数）。 |
| `XT3_FLOER_AUG_BDRY_CORNER_VALUE_P1` | `P1Statement` | p = 1 情形 (7.3.3)：在 `ClosureAt` 假设下证 `IsRelValueAt … (cornerSign c t 1 • (1 ⊗ cornerSection …))`，值即 −(−1)^{vdim t}·(ω 沿 τ0 的边界值)。 |
| `XT3_FLOER_AUG_BDRY_CORNER_VALUE_STEP` | `StepStatement` | 归纳步 (7.3.4)–(7.3.5)：`BodyAt … p → BodyAt … (p+1)`（p ≥ 1），每次边界算子贡献 (−1)^p，累积成 cornerSign 的 (−1)^{p(p−1)/2}。 |

父卡归约（`src/ImplicitAtlas/Impl/Full/FA/AugBoundaryCorner/Value/Main.lean`）只是对长度 p 的归纳：
先由 CLOSED 卡在固定的 W、β、κ 处取出 `ClosureAt`，再以 P1 卡为基例、STEP 卡为归纳步
得到 `∀ q ≥ 1, BodyAt … q`。已用 `check --kind LEAN` 验证该归约可由三条子契约类型检查通过。

## 续写须知

- 会话 e83fe188 的草稿副本（已通过远端 LEAN 诊断）：本目录 `Pin.lean`、`Cont.lean`、`Crit.lean`、
  `FaceGerm.lean`、`FaceLine.lean`、`FaceValue.lean`、`Push.lean`、`Slice.lean`、`FaceGen.lean`、
  `FaceStep.lean`，原计划放在 `…/AugBoundaryCorner/Value/`。子卡需把所需文件复制进自己的
  `ownedPaths`（`ClosedValue/`、`P1Value/`、`StepValue/`）并改好 import 与 namespace。
  `FaceStep.lean` 的 `face_step` 是已证完的面步骤；`Crit.lean` 的 `isRelValueAt_of_ptVal`
  把 `IsRelValueAt` 化为 `ptVal` 的计算。
- 主线可复用：`…AugBoundaryCorner.Transport.proved`（ExtendMapValueStatement / FaceVirtualValueStatement /
  GeomReferenceStatement）、`…AugBoundaryCorner.Point.proved`（`relValueUnique`、`exists_rel_rep`、
  `value_eq_of_rep`）、`…AugBoundaryCorner.Coherence.proved`。
- **已知缺口（STEP 卡）**：归纳步要在层恰为 τ0 的点 x 处用 tail τ 那一层的锥类取值，而 x 是 X(τ1)
  的边界点；不能靠 X(τ1) 内点值的连续性延拓（X 是 Kuranishi 零点集，层恰为 τ1 的点不一定在 x
  附近稠密）。正确做法是在图一级做角点切除：∂图 = F1 ∪ F1′，由边界局部类
  H(∂, ∂−y) → H(∂, F1′ ∪ (∂−y)) ≅ H(F1, C ∪ (F1−y)) → ∂ → H(C, C−y) 分出 β_τ1 的值再取边界得
  β_τ0 的值；需要新内容：角点切除的一般引理、它与 pointCross 的相容性、两步边界的定向与符号。
  若最终确认在现有 Defs 下不可证，请以 `INVALID_STATEMENT` 上报并给出依据，不要擅自加强 Defs。
- 经验：直接在具体 `closedA c.data …` 结构上做证明会 whnf/typeclass 超时，先对抽象分层图册证引理
  再代入；E 空间的 T2 用 `t2_E`（FaceGen.lean）。
