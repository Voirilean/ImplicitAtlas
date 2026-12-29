# 固定颈长版本的独立核查

核查对象为 XT3_FA2_HOFER_GLUE_NAT_PATH_KERS_BRIDGE 的锁定目标，源码哈希见同目录 README.md。本文不是正式验收申请。

- 先验排除。零维常值模型中真实投影不会凭空取相反符号。旧 RINV 例的不正则右端没有进入此规格，不能从旧例直接推出本卡反例。
- 新例。维数为二，参数 k=6，权重由 FloerEndAnalysis 选取。平坦环面在平衡点的场导数为 −(π/2)J，按 FloerDerivative.lean 的 trajectory 分支和轴向公式得到 −π/2 零阶系数。第二段坐标 x=s+L 对应 u=L−x=−s，因此截断取 floerCut u。辅助列是光滑紧支集，其支集随选定的 L 移动。
- 模型代表元。三个正标量传输用同一函数，固定模型的常列有两个不同的物理端点。entry'、exit' 取四分之一倍，与 Φ₁、Ψ₁ 互逆。任意代表元与光滑选择几乎处处相等，平移保持零测集，目标载体条件及 ae_rep 给出 glued_rel。Λ_glued 与 e_apply 保证每个匹配稳定化有相同的第三列。
- 核与投影。原始投影为正交投影。两端辅助坐标的比例由一维直线的正交性唯一确定。G 在核上的单射性与第三段未稳定化算子的单射性共同排除中间输出辅助坐标为零。使用候选族自己的 F.L₂，可排除换中间稳定化的尝试。
- 证明边界。没有修改锁定定义或增设前提；仅在 scratch 检查反例各组成引理。尚未在 Lean 内把截面代表、实际线性化、缩放传输、L3Data 和投影完整装配为 ¬ FloerPathKersProjectionBridge，整例依赖 README.md 中的纸面论证。建议恢复对固定稳定化、充分长颈的量词。

完整证据与两个通过作业见 docs/shared/notes/XT3_FA2_HOFER_GLUE_NAT_PATH_KERS_BRIDGE-refutation/README.md。Obstruction.lean、Torus.lean 与该文同目录。
