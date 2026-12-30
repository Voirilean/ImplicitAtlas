# XT3_FA2_HOFER_GLUE_NAT_MAP，683ccb29

原卡是 `FloerGluingMapDeformLocal`，哈希 ac8ad32aa05530f9f4069d1e4cd07c92b1115a0328ad10f7c788c8435f7e4eec。核对 Pardon arXiv:1309.2370v6 §C.13.2 p.193 的 (C.13.5)、pp.197–199 (C.13.22–24)。参考核先预粘合，端点必须匹配 L² 正交投影。旧 SELECT 的两个任意异号端点反例不可用于原目标；旧 LOCAL 给出点态稳定化但没有提供连续的定向比较。

本会话的 Lean 草稿保存为 <文件名>-683ccb29.lean，属于命名空间 HoferGluing.Naturality.MapDeform，下游路径为相应目录下的 <文件名>.lean。完整验收之前均为研究稿。

## 自研技术细节

在三个局部平凡化中，采用 t₀ 稳定化与右逆 Q，使用 P(D) = 1 − Q(DQ)⁻¹D。其核是固定补空间 im Q，像是 ker D。破碎端先用 Pᵢ(Dᵢ(t)) 从参考核 Kᵢ 参数化，逆是固定 Pᵢ(Dᵢ(t₀))。记 K = K₁ × K₂。粘合端以基点预粘合 g : K → V 作试探向量。新端点的预粘合记 u，正交投影记 κ。每个端点只需在该端点实际内积 B 中验证

- c‖x‖ ≤ ‖gx‖_B，
- ‖gx − ux‖_B ≤ (c/16)‖x‖，
- ‖gx − P(D)gx‖_B ≤ (c/16)‖x‖。

则 Z = P(D)g 具有 c/2 的下界，维数比较说明满射。正交投影的最小性给出 R = Z⁻¹κ 距恒等至多 1/2。故可在 K 上线性插值 R₀ 与 R₁，然后用随 τ 变化的 P(D₃(τ))g 送往实际粘合核。无需对随参数变化的 L² 投影证明连续性，更不要求任选 κ 的连续选择。本路线中上述抽象比较对应 Frame、Interp 模块。

## 尚需证明的几何估计

以 t₀ 对应的建模数据和同一个管 A 为基准，目标是复用 ChoiceIndep.Tube.Ctrl.Anal 的 GluedSplitData、exists_uniform_right_inv、exists_preglue_defect_small、exists_uniform_l2_bounds 与 Linear.L2Lower，取得基点与 L 无关的控制。对于变动的映射，建议将局部平凡化中心选为在远端截断到常轨道的参考映射，并让三处实传输使用同一个对角邻域平行移动；算子差由破碎两侧和中间短颈的单位分解得到。破碎两侧用固定双侧模型中连续性控制，短颈使用常轨道模型的收缩/延拓，消掉正负指数权重。此部分尚未形式化。

## 2026-12-30 11:01 UTC 进展

经平台 Lean 检查，Frame、Interp、Leg、Family、Renorm、Endpoint、Assemble 的抽象框架已通过。若 T.E 是次单点，Zero.result_zero 由统一对角邻域得到局部常值，应用 ModelChange.proved。非平凡时，Common、Band、Zone、Window、Metric、Geometry、Comparison 建立共用实传输、截断中心、统一接近性和端点 L² 内积三倍比较。Tails、Blend、Short、NeckContinuity、Join、Translated、ShiftedTail、Stage 给出统一短颈轨道控制和长颈预粘合曲线连续性。Track、Branch、Collar、Joined、Long 证明破碎支与预粘合轨道的传输，eventually_joined 的阈值独立于两端点。Fibers、Align、Casts 将平移区等式传递到支撑在 |s|>1 的实际截断截面，处理辅助维数强制转换。草稿按文件名导入。最近可追踪的编译日志为 8a841ef4（Branch、Collar、Joined、Long 已 Built）、38594ced（Fibers 已 Built）、cdd87a2b（Align、Casts 已 Built），这些批检查中各自另有后继模块当时未过，以上不代表本卡通过。

尚需完成全空间预粘合界、移动算子在 splitW/splitY 范数下的一致小扰动估计、统一右逆与误差阈值、代入两个端点与总组装。关键是移动算子差在颈外由破碎支算子差乘平移截断给出，在短颈由常轨道处根平凡化中两条近常轨道算子差限制/延拓得到。预期分别复用 GluedSplitData、QFactoredDeformFamily 的表示公式与 restrictW、embedY 的互逆指数尺度。

## 2026-12-30 11:22 UTC 进展

平台 job dafe8ec8 显示 Plug、Bound 已 Built。Match、Ambient、Move 已证明参考预粘合全空间界与移动端点预粘合误差。Weak、Pull、Side、Sides、Outer、Outside、Pieces 从弱方程比较得到平移块算子差的外部估计。Core、Inner、NeckError、Plug 将中心截断部分表示成常轨道模型两算子之差的延拓，Embed 给出正指数上界，Bound.inner_bound 抵消 restrictW_le 的负指数，exterior_bound 在 splitY 坐标下给出外部估计。这个论证只控制局部算子差，没有假定任何核泛函的连续选择。

下一步为 Scale、Couple 合并取算子范数；然后用 ChoiceIndep.Tube.Ctrl.Anal 的统一右逆与端点 L² 界在已经证明的 EndpointBounds 定义中代入，验证投影等式，最后接通 assemble 与原卡的 ∀ᶠ L 量词。

## 2026-12-30 11:33 UTC 进展

Scale、Couple、Numbers 的联合检查 c6acf50b-e805-49ce-9e1a-0d76ccd81066 已通过。Reference、Estimate 和 Uniform 也已由远程 Lean Built，固定参考族与足够小的 ε 可先于移动端点选定。Uniform.prepare 统一用于参考族的右逆、L² 上下界、全空间预粘合界及缺陷，Estimate.Reference.endpoint 使用实际 L² 度量证明两个端点的定量条件。余下 Bridge、Connect 和 Basic 正在入口文件复查。

文献定位校正。原任务描述中 C.13.5 是 §C.13.2 的式号，投影比较对应 §C.13.3 命题 C.13.2 证明末尾 (C.13.22) 至 (C.13.24)，Pardon 原文在共享文本第 9128–9167 行。

## 2026-12-30 11:36 UTC 进展

远程 Lean 入口文件 Basic.lean，job 47768dca-ab2f-4ad8-87df-e0ae4b09411f，PASSED。完整的 57 个本卡模块以 Basic.lean 为根，全部可达，另导入已集成 Local.StabilizePad 的标准辅助内积。入口本地 SHA-256 为 e23edd1677b35e1f9189443edab58b92ebd92036a6078d81f85e5be94add358e。最近入口日志中 MapDeform 下唯一警告来自未改动的 Local/StabilizePad.lean 第 68 行。以平台 finish 最终状态为准。
