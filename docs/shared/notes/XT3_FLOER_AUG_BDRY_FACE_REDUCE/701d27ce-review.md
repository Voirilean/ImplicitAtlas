# XT3_FLOER_AUG_BDRY_FACE_REDUCE 数学与签名审阅

本卡验证 ImplicitAtlas.Full.FA.AugBoundaryFace.from_corner。唯一外层输入为 AugmentedCoherence.CornerValue.CornerValueStatement，输出为 AugmentedCoherence.AugBoundaryClass.FaceResidueStatement。核对锁定目标 SHA-256 为 7bba889f1551614aaabf76978470d249b679daa94a8208aa3004345b7b7928c2。结论完整保留面、两侧基本类、支撑、提升、闭性、修正及面层不等于顶层条件。没有声称角点取值已成立或乘积残量、无条件面残量已证。

来源为本卡指定的公开资料 XT3_FLOER_AUG_BDRY_FACE/Reduction 五模块。逐文件校验 Checkpoint-v2-c52901ea.md 给出的源稿 SHA-256，比较后仅有四处内部导入路径调整和文件尾空行，Top-v2 对应 Main。未导入私有 Targets 或角点取值结论模块。代码只经原有定义调用几何与支撑引理，未添加结构字段或公理。

核对 Pardon arXiv:1309.2370v6 第 56、58、65–66 页的面定向 (7.2.5)、增广面映射 (7.3.7)、分层比较 (7.5.5)–(7.5.9)，以及定义 7.5.1 的面项负号。faceClosed 只需相对闭性，利用 ν 的支撑把 Df 限制到前沿。residuePoint 的余维条件由面嵌入增加一重余维给出。beta_readout 吸收目标侧 w 后，内部微分在商中消失，首项删除由支撑消失，末项删除留下系数 (-1)^p。readFace_exact 排除源侧恰当项。point_compare 通过定向运输及局部值唯一性在商中消去两项，point_to_exact 恢复逐点正合性。

退化核查包括无检测点时的全称命题、p=0 的源侧顶点直接取值及 p=1 的符号。p=0 时目标旗长为一，未在零长度上使用角点假设。p=1 时两角符号相同而目标读数系数为负。一般 p 由 cornerSign_face 与 ε²=1 化成同一系数 -a_X，无需系数环中二可逆。对 CornerValueStatement 的调用只在长度 p+1 和正长度 p 上发生。

远端 LEAN 作业 79a78436-daae-45ea-96c4-de3caca5c158 通过，日志 214330 字节，SHA-256 f26b5729b91528c493c1d830e0578f9c17e65df67a3029fa714458b00ffebdd8。scratch/Verify.lean 与锁定目标使用相同导入和精确类型，独立 example 及 #check 均通过，五个模块均 Built，卡属文件与测试无警告，其他文件共有 539 条 warning: 记录。#print axioms 给出 [propext, Classical.choice, Quot.sound]。正式提交仅包含 Reduction 下五个实现文件及配套笔记。

## SHA-256
c112598e4a48d161db55f6a43fa2b92ef97122d258acd28f982993256c929f7e  Reduction/Base.lean
d7b7cf5f4a405cb7ca828eb63edb0e145b5f0d4edc6b8bba258ddb90621d9402  Reduction/Combined.lean
dadb42a111b84640242becaf39012a03c4e398ffc726a714c7dabcac1d82088b  Reduction/Main.lean
7da1f182d92921845f19b5e1b8d1766ebcba3a201e1f3ef8aaca7fe0778396c5  Reduction/Support.lean
93a5ba1993bde0eb106ca9005b6f11c087bc80e984872733abceb96a3e2ab50f  Reduction/Values.lean
943aa3a2fcca24338cede68c7509b3661369eb534317d5cbf5689fe89df7a070  Verify.lean
f4e1ab7cf54e6dbcb5e52fcb3e213940b8482208c48b71f6b252f0da4792d049  note.tex
