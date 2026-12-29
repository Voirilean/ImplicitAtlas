# XT3_FLOER_AUG_BDRY_PROD_POINT_P0 审查

核对只读目标 SHA256 1fc8b89de8a62bd561f21747e57f33d181ae47fcac80565d7a5bd852d0690aca，声明 point_p0_proved 直接给出 ProdPointZeroStatement。保留所有量词、hT、hA、hB、基本类、边界修正、积映射、旗、余维和开层条件。闭性条件在这个顶点计算中无需调用。最后将商中的等式转换成原目标需要的次数 -1 的余边界见证。没有引入辅助假设、改规格或倒引目标。

原文对照 Pardon arXiv:1309.2370v6，(6.3.2)、(7.2.4)、定义 7.5.1，及 (7.5.5)–(7.5.8) 后的逐层论证。复核了 p=0 仅有一个顶点和空步路径，目标侧追加顶层后长度正好为一。使用已集成的 ClosedValue 和 P1Value，乘积侧使用 CoherenceProd、CoherenceChart 和 Product，最后用 Point 的同值唯一性。虚维移位使 -e_T=e_A e_B，顶层右因子的余维为零，积取值不多出符号。全过程不要求非空开层、点的唯一原像或系数中 2 可逆。

参考共享笔记中 AUG_BDRY_FACE 的 Base、Values、Combined、Top-v2 和 AUG_BDRY_PROD 的 EZCoeff、FComp 草稿，筛选、修正后放入自有命名空间 PZero，并随本文件重新验算。没有导入任何草稿模块或未集成的整条角点定理。交付范围限于零长度旗。
