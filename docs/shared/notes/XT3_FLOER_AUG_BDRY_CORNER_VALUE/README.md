# XT3_FLOER_AUG_BDRY_CORNER_VALUE 交接

本目录的 .lean 为会话 e83fe188 的草稿副本，对应
`src/ImplicitAtlas/Impl/Full/FA/AugBoundaryCorner/Value/`。下列文件均已通过远端 LEAN 诊断：
Pin, Cont, Crit, FaceGerm, FaceLine, FaceValue, Push, Slice, FaceGen, FaceStep。
TRANSPORT 三张卡已完成，`…AugBoundaryCorner.Transport.proved` 可直接用。

已有：面步骤定理 `face_step`（FaceStep.lean）：锥闭链第一分量是面上相对闭链的推前（带号 σ）、
且 `ptVal` 已知时，推出该相对闭链在 `closedA (τ0 ≤ τ1)` 上的 `IsRelValueAt … (RefValue …)`。

剩余（对 p 归纳，不变量：`extendMap (le_refl τ0) β_τ` 在 τ0 图册上的 `HasRefValueAt`）：
1. 分层引理：codim 差 1 ⇒ `CornerAtlas.FaceIncidence`；`(τ 0).codim = p`、末项为 top ⇒ 饱和。
2. 旗分量方程：投影 `flagD β` 到旗 τ（`flagD_component`）。τ 处只剩
   `(-1)^p dβ_τ + Σ push β_(a::τ)`；顶层列 0 处为 `dβ_top + Σ bdPush β_(s,top) = -W.1`。
3. p = 1：`Wx0 := res_x W + d(-res β_top, 0)`，σ = -1；`ptVal` 由 `IsConeValueAt` 读出。
4. p ≥ 2：`Wx0 := (s·pushTot (res λ), res E'β_τ')`，s = -(-1)^p，`λ = extendMap (τ0≤τ1) …`，
   `E' = extendMap (le_refl τ1) …`；`ptVal` 由内点取值加连续性（Cont.valueAt_zero_of_accum）得到。
   相对推前 `pushTot` 复合边界箭头等于 `relTot`（Push.pushTot_arrow），扩图用 `Coherent.extend_push`。
5. 用 `ExtendMapValueStatement`（f := incIdx τ0，mu 由 ident.restr，HEq 走 c.hc_restr / c.level）
   把值从 `closedA (τ0≤τ1)` 搬到 `closedA (le_refl τ0)`。
6. Main.lean：`proved : CornerValueStatement`；笔记；finish。

经验：直接在具体 `closedA c.data …` 结构上做证明会 whnf/typeclass 超时；先对抽象分层图册证引理再代入。
E 空间的 T2 用 `t2_E`（FaceGen.lean）。
