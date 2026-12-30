# XT3_ARNOLD_BRIDGE_FLOW 数学与签名审阅

入口 ImplicitAtlas.Full.AT.ArnoldBridgeFlow.proved 的两个合取项、量词和实例顺序均与只读验收声明一致。第二项在 hamiltonFlowExistsUnique 内部取得 ClosedSmoothInput 的四个分量、图内辛性和周期光滑性。未假设非空、正维、连通、解的光滑依赖、整数平移公式、Floer 同调计算或不动点非退化。

对应 Pardon arXiv:1309.2370v6 §10、定义 10.1.2。两种收缩符号按 AT 与 AN 的正式定义校准。ArnoldLocalToGW.proved 构造同一辛形式，at_toHF 对所有提升取 K(x,[t]) = −H(t,x)。M 和 K 在量化候选流之前选定。任意 HF08 全时延拓由 ArnoldTangentCompat.proved 和 at_globalExtension_to_solves 给出 AT 解。

从无条件的 CappedGeometry.Flow.Basic.proved 取单位区间代表，再用 globalFlow_of_flowStatement 取得延拓 g。任意 AT 解 f 由 at_solves_intrinsic 满足同一个内蕴方程。比较 f 与 g 的每条轨道，当 t ≥ 0 时在 [0,t] 用区间唯一性，t ≤ 0 时反向曲线在参数 1 具有相同初值，在 [1,1−t] 比较至终点。t = 0 两法都回到初值，t = −1 的反向区间是 [1,2]。整个论证不取单位区间代表的负时刻值。按函数外延得到 f = g，同时给出唯一性和该函数本身的全时延拓。空空间时逐点比较仍成立。结论范围不含推论 10.7.3 的计数下界。

已回读正式模块和笔记并核对散列。指定文件 LEAN 作业 738db1e0-3868-4c12-94ba-2a12fb011bf9 通过，退出码 0。SOURCE 通过。改动仅 Main.lean 与本卡笔记，未改 Specs 或目标。
