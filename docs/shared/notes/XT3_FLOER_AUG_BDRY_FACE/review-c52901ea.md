# XT3_FLOER_AUG_BDRY_FACE 独立审阅草稿

逐项核过锁定目标与 AugBoundaryInputs.lean 第 184–200 行。量词顺序、IsBasicClass、两个顶层存在性、修正 w、两个提升和 hs 均由原陈述给出。固定的是面残量之和 κ₀ + εf，ε 取 SystemLift.eps T d.k.val。证明中只读取顶层的两个代表及其原有约束，未要求给定的相对零次元在全局闭合。

1. faceClosed 只取闭性模前沿。由 X 的代表和 ν 得 dxX 活在非顶层，推前后严格在面顶层以下。不能据此直接断言残量为零，仍须调用余维一 residuePoint 的第二条逐点条件。
2. 检测用 C⁰ / im(d⁻¹)，反推正合性只需 quotient 为零。比较值时另由 HasRefValueAt 取实际闭链，不能将任意零次元当同调类。
3. 对长度 p 且首项余维 p+1 的旗，T 侧插入顶层后总长 p+1，末删系数为 (−1)^(p+1)，BetaEq 的外负号将其变为 (−1)^p。X 侧 p>0 读取负角点值，p=0 单独以锥限制在内点且局部边界项为零处理。空层检测条件空真。
4. 反算 p=0 时 a_T=−a_X，p=1 时 a_T=a_X，代入 (−1)^p a_T=−a_X 与 (−ε)((−a_X)(−ε)) 相同。一般情形只用 ε²=1。未假设 2 可逆，也未排除零环。
5. 归约 from_corner 显式依赖 CornerValueStatement。只有真实的角点模块落地、无条件 proved 通过原始锁定目标与平台审计后，才具备完整验收条件。

## 本版远端结果

作业 2b4011c6-68b7-4df0-9cc8-04341385b0f3 对 scratch/Stage.lean 返回 PASSED。五个模块已由 Lean 构建。独立调用检验的输入是完整 CornerValueStatement，输出是未改的 FaceResidueStatement。公理输出仅为 propext、Classical.choice、Quot.sound。本卡 Top.lean 第 678–683 行的后两条备选路线未被执行，保留通过检查的原版字节。正式接入真实上游时可删除未执行分支并复验。该作业是 Lean 诊断，未进行正式 finish 或全项目审计。
