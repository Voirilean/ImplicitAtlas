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

## 2026-12-29 07:43 UTC 完整草稿

`CheckComplete.lean`（共享笔记 rev2006）是本次写完的完整数学路线，含拟交付的 `proved : FloerPathDeformL3Step`。目标定义再次核对，SHA e92f7f07af2b4f387884af6cb85cbab8e0d0c1f25ed1c5a1ec39546230994b12。此时尚未通过编译，仍在逐批诊断中。用 aggregate scratch 仅为避免高负载下多层依赖编译超时。其惟一额外卡内 import 是已通过诊断的 ExpOp。正式模块仍须分文件、复验并走服务端 finish。

相对上节有三处变化。中心回路的局部截面在 a 处取值 s₀ 通常并非 0，因此中心估计使用 γ(s₀)=γ(0)；两侧取 χ_b(s) = stepUp(−c−1)(ε_b s)，ε_true=1，ε_false=−1，目标分割为 stepUp 0 和 stepDown 0；截断导数与平滑绝对值导数之比都是负的，交叉项从对角项中减去。通过已经给出的对角范数连续算子对固定乘子 sin ρ、cos ρ 取交换子得到 K(s)，这里 ρ 为平滑绝对值。通过弱方程唯一性表达 G.op 在两个截断输入上的值，再在靶模型中相加，避免额外的全局误差闭包论证。主要草稿的声明是 constant_view、regular_view、continuous_representative、assemble_local、exists_comm、center_surj、crossD、coupled_eventually、source_shift、by_lowering、split_rhs、frame_overlap、comm_shift、wide_diag、cut_output、pair_solve、surj_of_coupled、local_neck、proved。

公式依据没有变更。所有末端误差直接在断裂侧估计，FloerGluingPreglue 的第二部分提供适配范数使用的初始稳定化。完整路线可在不调用 FloerGluingLinear 的情形下推出原合同；该条件保留不动。诊断 60181f63 给出了修正后的三角交换子、维数比较、升降权、Neumann、crossTail_bound 无报错记录，整体仍失败。c05874b9 扩大范围至 coupled_eventually，待结果。不把此处草稿等同于已证结论。

## 2026-12-29 07:55 UTC 远端联查

c05874b9 经 follow 证实 RESOURCE_FAILED。首次完整的 scratch/CheckComplete.lean 由 94204c76-eadc-4c6f-a9e3-aa46e63564e5 检查至约 5172 行，返回 FAILED。10 条错误集中在 LocalFrame 连续性、紧支撑代表的回拉、矩阵重叠、截断交换子、约简和末端记号；见本会话本地 job-94204c76-eadc-4c6f-a9e3-aa46e63564e5.log。改稿见共享 CheckComplete.lean rev2010，b2bcecaf-c588-45a4-8661-0e469b96633b 已送检。笔记和 review 草稿分别存入共享 rev2008 与 rev2009。

本地 nextBundle.py 从分文件草稿顺次组装测试稿，deliver.py 将它们拆成 delivery/ 下 View、Continuity、Weight、Collar、Estimates、Agreement、Equation、Basic 八个后续正式模块。原单独通过的 Point、Band、Loop、Shift、Multiplier、ExpOp、Exp、Lower、Carries、Fixed 保持。前述脚本都只处理对应 session 内的文本。新修改应落在 nextBundle.py 中实际读取的源文件而非自动生成物，例如 View 对应 Expanded.lean，Center 对应 CenterAt.lean，Frame 对应 FrameFull.lean，WeightInclusion 对应 WeightBoth.lean。粘合所有导入前必须按远端文件复核。

## 2026-12-29 08:04 UTC 正式模块诊断

b2bcecaf 返回 FAILED，整份测试稿仅剩 cut_output 中的一次减法改写未闭合。用同一套 sub_eq_add_neg 同步化简平面与向量两处减法，并去掉两条多余 tactic 组合的提示。更新的 CheckComplete.lean 共享 rev2012，SHA 162af8848fe5a0edc8aa6d472dd6c04ee9c815ba91ef801c62e747af733ac0f8。已确认十个首批模块在远端与本地 SHA 完全一致，并写入其余八个模块及 LaTeX 笔记。本地 delivery/ 对应八个新模块。正式模块诊断 4178b8d6-d952-476f-b85d-f79b2bcad723 以本卡实现子树下 Basic.lean 为入口，SHA f7a2da5290f27c59ccadc27978158c18b334136cdebc541db4af4b2f28bb7130。review.md 和 note.tex 均已写好，未正式验收。
