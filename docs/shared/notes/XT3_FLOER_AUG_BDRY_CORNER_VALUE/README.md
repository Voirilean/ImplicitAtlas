# XT3_FLOER_AUG_BDRY_CORNER_VALUE 交接

本目录的 .lean 为会话 e83fe188 的草稿副本，对应
`src/ImplicitAtlas/Impl/Full/FA/AugBoundaryCorner/Value/`。下列文件均已通过远端 LEAN 诊断：
Pin, Cont, Crit, FaceGerm, FaceLine, FaceValue, Push, Slice, FaceGen, FaceStep。
TRANSPORT 三张卡已完成，`…AugBoundaryCorner.Transport.proved` 可直接用。

已有：面步骤定理 `face_step`（FaceStep.lean）：锥闭链第一分量是面上相对闭链的推前（带号 σ）、
且 `ptVal` 已知时，推出该相对闭链在 `closedA (τ0 ≤ τ1)` 上的 `IsRelValueAt … (RefValue …)`。

## 状态（2026-12-27 停笔时）

p = 1 所需的零件已齐；p ≥ 2 有一个未解决的缺口，见下。

### 缺口：角点取值不能靠邻近内点的连续性得到

归纳步要在点 x（层恰为 τ0）处使用 τ' = tail τ 那一层的锥类取值，而 x 是 X(τ1) 的边界点。
原设想是由 X(τ1) 的内点值连续延拓（Cont.valueAt_zero_of_accum）。但 X 是 Kuranishi 零点集，
层恰为 τ1 的点不一定在 x 附近稠密（零点可以只出现在角点上）。LocalProjection / 稠密性
（OddOmega.interior_dense）只在图的厚化空间里成立，不传到零点集。

卡面的思路“锥闭链的内点值决定边界值（经 boundary_value）”因此要在图一级做：
在角点图点 y 处，∂图 = F1 ∪ F1'（沿角层 C 相交），由边界局部类
H(∂, ∂−y) → H(∂, F1' ∪ (∂−y)) ≅ H(F1, C ∪ (F1−y)) → ∂ → H(C, C−y)
分出 β_τ1 的值再取边界得 β_τ0 的值。需要的新内容：角点切除的一般引理、它与 pointCross 的
相容性、两步边界的定向与符号（chartLine_of_bd 两次对 c.ω.d 两次）。仓库里现有的
face_step / germ_face 只处理面上的内点，用不到角点上。

### p = 1 路线（零件已齐）

(top) 分量 dβ_top + Σ bdPush β_(s,top) = -W.1；在 τ0 内点 x 取 Wx0 := res_x W + d(-res β_top, 0)，
第一分量为 -push β_τ（σ = -1）。IsConeValueAt 的边界条款加 Pin.key_boundary_loc 读出
ptVal(x,[Wx0]) = θ(sx)，再用 face_step，然后 ExtendMapValueStatement 搬到 le_refl τ0。

### 可复用的现成引理

- `AugBoundaryCorner.Point.exists_rel_rep`、`value_eq_of_rep`（主线）：可由 IsRelValueAt 反推取值。
- `AugBoundaryCorner.Transport.proved`：三张 TRANSPORT 卡已完成。
- `/workspace/dq-scratch/aug-bdry/Strata.lean`、`Algebra.lean`：codim 1 层分类、旗和支撑引理。

建议：把本卡平铺拆成 p=1、角点切除引理、归纳装配三张。

经验：直接在具体 `closedA c.data …` 结构上做证明会 whnf/typeclass 超时；先对抽象分层图册证引理再代入。
E 空间的 T2 用 `t2_E`（FaceGen.lean）。
