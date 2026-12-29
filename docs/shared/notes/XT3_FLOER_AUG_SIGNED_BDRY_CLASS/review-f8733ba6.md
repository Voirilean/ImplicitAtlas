XT3_FLOER_AUG_SIGNED_BDRY_CLASS · f8733ba6-afb4-4c00-9a6d-a5c229d9e546

本次在平台保留的 splitReductionDraft 基础上复核和适配。Algebra 与 Strata 处理支撑、锥代表和余维一层的编号。Assembly 单独证明对三项几何输入的归约。Main 才导入主线 AugBoundaryStratum.proved、AugBoundaryFace.proved、AugBoundaryProd.proved，逐个应用于 augBoundaryClass_of。三项均从已集成代码取证。正式公开声明 ImplicitAtlas.Full.FA.AugmentedCoherence.augBoundaryClass 的完整类型与锁定目标（SHA256 34a647d23ee66ca0b2411ca54b57511a40e8e75d32e4726b6b1b7fae1dfa065e）忽略空白逐字相同。没有反向导入 Targets、重设约定或新增前提。实现只改卡属目录，未改前置和目标。

原文核对 Pardon 1309.2370v6，项目文本 2453–2454、2476–2499、2740–2760、2841–2910 行。7.5.1 是定义，比较对应命题 7.5.5 证明中选择 λ 的步骤。面和积系数依 (7.2.5)、(7.2.4)、(7.5.1) 分别为 −ε 和 +ε，移位张量在去移位后第二因子次数为 0，额外符号为 1。用锥分量 −μ₀ 推出 dμ₀=0、dx₀=αμ₀，再经锥提升和 ConePinned 识别基本类。对子因子只用原 TransGen 递归假设。余维一层联合检测给出 K−κ₀=dw'，同时 μ₀ 的去移位代表为 iκ₀+dw₀，最终原像取 i w'−w₀ 的逆运输，得到原卡的 μ=μ₀+dw。

退化核验：若无有支撑的面或积，Good 为空，K=0，余维一层由满射性也为空，联合检测仍给出 −κ₀ 的原像。n=0 时不擅自删去可满足严格作用量条件的端点积。任意交换系数环，未约除 2。结论仅覆盖有指定数据、钉定和严格前驱归纳条件的边界类比较，不声称构造了整个解消或证明完整命题 7.5.5。

验证记录：scratch/Verify.lean 用原目标的完整类型直接调用公开声明，并请求打印公理。诊断 eafafbf5-2275-4d6c-b36b-83b5c7e06606 已编过 Algebra、Strata、Assembly（Assembly:876 仅 abel_nf 建议）。其后构建依赖至 7220/7307 时触发后端 1200 秒上限，RESOURCE_FAILED，301153 字节日志没有 error，未执行 scratch 入口。以本次正式验收的锁定目标与公理审计为准。
