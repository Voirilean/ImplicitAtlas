核验 XT3_STEENROD_EULER_DATA_HOMOTOPY。比对锁定目标及 SectionEuler.lean 323–348，Homotopy.proved 保持原参数顺序和 VirtualHomotopyStatement 的全部量词。唯一实现文件是 Homotopy/Basic.lean。

原文为 Pardon arXiv:1309.2370v6 命题 5.3.4 证明中的 (5.3.3)，引理 5.2.1、5.2.3 和 5.2.5。对任意给定邻域 U，使用 Smooth.proved 的端部等式、投影落在 U 内和紧性，逐项满足 Case.proved。后者按相反端部定向取和并消去整数单位。两个端点图册、定向、VFC、p+r=n 原样传入。尾部仍对原 U 上全部比较、限制和 HEq 证明量化，没有以新的邻域或唯一性假定代替这些条件。

退化情形检查。零点轨迹为空时允许 U 为空，证明未选取零点。n=r=0 时 p=0，无正维要求。恒定同伦不要求两端的图册或 VFC 定义相等。符号消去不要求系数环中 2 可逆。只涉及原卡的虚类泛函等式，不涉及 Euler 类符号比较或横截扰动。未更动公共定义、目标或任何既有子模块。
