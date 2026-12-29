# XT3_FLOER_AUG_BDRY_FACE_CORNER 审阅

核对只读目标 74be3c4c…c427 与本卡 Main.lean f03888f6…446e。声明 ImplicitAtlas.Full.FA.AugBoundaryFace.Corner.proved 使用目标原类型 ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue.CornerValueStatement。证明直接引用已集成的 ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Value.proved（Value/Main.lean 第 33–50 行，da556ca3…dcf2），上游先证闭性，再以 p=1 和归纳步覆盖全部正长度。仅引入该实现模块，未更改契约或上游。

核查 AugBoundaryCorner/Defs.lean 65–150 行及 Pardon arXiv:1309.2370v6 (4.3.1)–(4.3.2)、§7.2 和 (7.3.3)–(7.3.5)。两组法向乘积律、顶层取值、κ 等式、旗标起点余维、终点及内部点条件均保留。结论同时要求存在相对循环、其像满足等式及相应的局部取值。p=0 被排除，p=1 和 p=2 的符号相对于虚维符号依次为负、正。空层无需构造点。此卡提供角点输入，面留数归约另行验证。

scratch/Verify.lean 按目标同一组导入和原类型调用，作业 dbbdeda6-09d3-406d-bc56-922849941685 PASSED。传递公理仅 propext、Classical.choice、Quot.sound。诊断日志中的警告未指向本卡代码或验证文件。笔记已核对，未引入额外假设。
