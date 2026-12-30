# XT3_GROMOV_WITTEN_DM_METRICS 审阅

会话 eaf35e44-b082-4bb4-b255-5dfe5201ef55。作者对冻结稿另行核对，未声称另有第三方复审。

锁定目标 SHA256 为 5410b7d656599f51e2d370c3c9b925f04499e7a131bb7bd5375dc1c7684155f0。
模块 ImplicitAtlas.Impl.Full.GW.DMMetrics.Basic 的 proved 与目标冒号后的命题文本逐字一致。
Basic.lean 的 SHA256 为 9ca210c2ae6231ef0fa5894db635713bf46ac331a9c67c9f24266a16d47075f1。
笔记 SHA256 为 cda98ef8ef9bd6e46b8957baa98d0c93efa44e5c49d146893a29f80af12ee99f。

按 Pardon arXiv:1309.2370v6 定义 9.1.1、式 (B.1.3) 与脚注 32 核对曲线、遗忘稳定化和实际纤维。Lean 中 StableMaps.lean 规定全纯性在纤维正规化上检查，连续性针对到粗通用曲线的实际映射，并不要求其单射。GromovBasis.lean 的三个比较均沿用原定义。

1. 检查边界。稳定范围 2g+n>2 排除 (0,2)，包含 (0,3)、(1,1)、(2,0)。compactDM 使用 Covers.smooth_limits 的原始全稳定范围签名，所需每个 r,d 的有界提升由 all_records 和 prove_record 提供。增点后稳定范围仍成立。
2. 节点与已有标记处的 all_special 是相对稠密集的连续性。continuousAdd 显式使用闭邻域和稠密延拓，再得到闭图。没有把相对连续性直接当作全空间连续性。
3. choose_partial 的亏格谓词取恒真，单次选出 D,A。逐片全纯和两项比较连同所有指标的 ContinuousFibres 均来自同次选择。最后用同一 A 的万有性、all_changes、Label.descend 与 rigid 补出刚化比较。未修改任何契约，未增加假设。
4. 平台单文件 LEAN 作业 dadb8da0-e9f6-4e92-b174-56fa22908d4f 通过，SOURCE 通过。模块只导入上游 CurveFamilies.Basic，无禁用声明或目标导入。正式验收另由平台执行。
