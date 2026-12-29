# XT3_FA2_HOFER_GLUE_NAT_PATH_L3

锁定接口为 src/Targets/XT3_FA2_HOFER_GLUE_NAT_PATH_L3.lean 中的 verify_XT3_FA2_HOFER_GLUE_NAT_PATH_L3。
入口声明为 ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.proved，类型 FloerPathDeformL3Step。目标原件 SHA256 为 e92f7f07af2b4f387884af6cb85cbab8e0d0c1f25ed1c5a1ec39546230994b12。

## 数学范围

参照 Pardon 1309.2370v6 附录 C.13.5 的 (C.13.21) 及 C.7.2、C.7.4 的近似右逆思路。本卡交付指定稳定化在任意同步形变上的连续代表、两端匹配和所有参数共同的长颈满射阈值。核丛匹配和定向不在本卡内。保留原有 FloerGluingPreglue 和 FloerGluingLinear 前提。统一阈值的证明直接构造局部一致估计，只需前者的第二分量用于选取适配范数的初始稳定化。辅助的 pointwise 引理也检验了原有两项前提给出的逐参数版本。

## 重点复核

- 目标中量词的顺序为先选 L_stab，再取任意充分大的 L，才对闭区间上全部 s 求满射。assemble_local 的有限覆盖依赖 local_neck 提供的邻域内一致估计。
- 支撑先由 UniformCompactStab 的零端基向量经任意运输传到各参数。一般运输的点态连续性本身不足以要求平移严格交换，故先用同阶段比较、带支撑的权重乘子和局部几何平凡化比较代表。两端对所有匹配 S 的等式由几乎处处唯一性得到。
- 权重下界是两侧给定正下界的最小值。降权时用紧支撑靶的稠密性，升权时用核嵌入、指标与边界映射秩。没有把任意低权源直接当作高权源。
- 允许 J 在颈端随参数变化。交换子由固定有界三角乘子和连续拉回算子表示。两片方向相反，截断对 smoothed absolute value 的斜率比均取负号。crossD 给出正向算子的界，coupled_eventually 在非对角处使用负号。wide_incoming 与 cut_output 在代表层面检查几何平移和符号。
- 过渡宽度固定，先选择截断所在的位置 c，再选颈长下界。取乘积最大范数，对角和非对角误差各至多四分之一。中心参数由局部右逆映回的回路参数 s₀ 代表，只要求 γ(s₀)=γ(0)。localize 包括闭区间两个端点。
- 退化情形单独检验了纤维为零空间时的 trivial_target，证明中也不要求辅助维数非零。
- 只修改本卡实现子树与笔记。没有修改规格、目标、工具链或依赖。共享文档中的过程草稿不作依赖。
