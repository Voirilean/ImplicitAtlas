# XT3_FA2_HOFER_GLUE_NAT_PATH_L3 证明笔记（未完成）

对象是任意 FloerPathDeformGeom 和两侧任意 UniformCompactStab。原验收项是 FloerPathDeformL3Step。Pardon 1309.2370v6 第 C.13.5 节 (C.13.21)，按 [FH93] 的稳定化拼接，参照 C.7.2、C.7.4。原题需对整个闭参数区间统一选定颈长阈值。逐参数已证的长颈界不能直接交换量词。

## 已经远端 Lean 验证的模块

所有源码放在 ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3 下。这里只记录诊断。尚未向主线提交。

* Point.lean 和 Fixed.lean，诊断 4508956c-e70e-4145-86d4-f3ca75d6437f。前者在两侧支撑半径加 3 的上界后构造唯一代表族并自动匹配两端。后者由给定 FloerGluingLinear 和 FloerGluingPreglue 得出逐个参数的满射性。退化目标 [Subsingleton T.E] 由 trivial_target 直接解决。
* Band.lean、Shift.lean、Multiplier.lean、ExpOp.lean、Exp.lean，诊断 80834bf3。固定支撑带在靶 Banach 空间中闭，平移在载体相容时由闭图定理有界。光滑周期乘子在该支撑带有界，指数权重乘子由算子指数给出并范数连续。通过同阶段比较的椭圆自举和 Banach–Steinhaus 得到移动输入下的比较映射强连续性。
* Lower.lean，诊断 31f8ed28-258d-4b9e-aa16-e44e07ff7dc1。将 UnitaryReplacement.WeightLower.Basic 原先用于闭回路的三角交换子计算扩展到端点不同的路径，得到任意正的共同下界权重的固定权运输及代表相容公式。
* Loop.lean，诊断 80c8e5de-707c-4580-b24e-005bed697be2。回路重参数化并且每点存在留在任意给定邻域内、带局部右逆的参数回路。
* Carries.lean，诊断 0a2b9d92。通过上述工具比较两组标架上的同一紧支撑代表。仅有 FloerFibreContinuous 与 tgt_rep 不会给出平移相容。任意路径的两个坐标映射仍可同时乘以一个依参数连续、初值 1 的正标量。真正的比较依据是拉回后算子路径范数连续和同阶段椭圆自举。

## 后续草稿及证明方向

* View.lean 利用固定权几何局部平凡化把紧支撑代表连续性写成标准矩阵 ½(id−J(s)J(a)) 的逆作用，利用指数乘子消除变权。Moving.lean 沿拼接区域将左右部的支撑带平移到拼接部。FamilyCont.lean 用有限维基提升到算子连续性。Uniform.lean 用有限子覆盖拼合局部一致长颈估计，证明最终需要的量词顺序。
* Rank.lean 和 WeightInclusion.lean 的方案是在一个固定低权上做局部一致估计。原权解可降权，紧支撑靶的满射性足够。反向传递用自然核嵌入和 operatorIndex_eq_of_le_weight。稳定化边界映射高权的核包含于低权的核，高权余核维数不大于低权。低权满射推出高权满射。
* Cross.lean 从 TripleLinear.PieceOps 的 crossTailShiftY 代表公式和 TailEst 的导数估计恢复给定统一导数界下的跨颈算子界。Neumann.lean 在断裂两侧的固定靶乘积上求解，相对中心参数取固定右逆。对角扰动与非对角误差各自消耗四分之一范数预算。
* 还需证明实际几何局部一致估计。可先在两片给定低权稳定化，参数中心 a 处选择 AdaptedPiece，各自用固定模型上的规范标架 ½(id−J(s)J(a)) 运输靶，源的几何平凡化为恒等。取中心的稳定化右逆，两对角算子在小邻域内范数连续。颈上 J 在轴向恒定但可随参数变动，需要处理这一变动。可利用 Lower 中的三角交换子 K(s)，由源靶乘子定值且算子路径连续得知 K(s) 局部有界。用 floerWeakEquation_shiftCutoff 验证该交换子在轴向两端正负等于单位斜率交换子。尾部两侧标准矩阵一致，因此带截断导数的 crossTailShiftY 作用于 K(s) 后恰为跨片误差。
* 取 χ₁ 在拼接坐标 −c−1 到 −c 由 0 变 1，χ₂ 在 c 到 c+1 由 1 变 0，c>2 先选足够大，再选 L≫c。跨片误差范数至多 C exp(−2δc)，来自输出侧范围 [L−c−1,L−c]、g=L。目标先只检验紧支撑代表，用平滑分割在 ±1 内分到两边。Neumann 方程校正后，第一侧右端等于原右端减来自第二片在 +c 附近的误差，该区域 χ₁ 恒为 1。第二侧同理。可直接求解整个 broken 乘积，无需辅助投影。余下是用 ShiftComm 的局部弱方程和无穷远端的平移公式把两片截断解相加，再升权。
