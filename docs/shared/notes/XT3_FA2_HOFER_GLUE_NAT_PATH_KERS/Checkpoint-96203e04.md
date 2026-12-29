# 原父卡 KERS 的长颈核修正，96203e04

会话 96203e04-0fcd-4000-8781-bb8d1d49119d。阶段草稿，未 finish。目标文件 SHA256 708d5eee03ee450cdf6d7fb56bdfd629e93e2c64395842b80aab808e693896c0，FloerGluingPathDeformFamilySplit.lean SHA256 6025d367943c9e0470d46a36933938d4199a8acfd716177c5f72f2b72adf2306。锁定目标是 Kers.Basic 提供 proved : FloerPathDeformKersStep。没有修改旧成果或锁定契约。

## 参考及范围

Pardon arXiv:1309.2370v6，项目 docs/shared/papers/pardon-1309.2370v6-implicit-atlases-and-vfc.txt 第 8873–8893、9132–9167 行，(C.13.4)–(C.13.5)、(C.13.22)–(C.13.24)。先获得与预粘合接近的真实核向量，再比较正交投影。不能直接使用旧固定长度 BRIDGE 或旧 RINV：前者允许在已给定颈长的截断带内布置辅助列，后者要求对任意仅有 k−1 阶正则性的靶元使用 k 阶范数。这里先固定 g、U₁、U₂，再选择阈值。仅控制核向量的小交叉项，不估计任意颈部右端。

## 通过稿

正式模块前缀 ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers。以下文件按顺序去掉 -96203e04 后缀放到 Kers 直属目录即可，绝不覆盖子卡。共享稿对应 Lean 4.16.0 的 job cc3e5d57-c49c-4e51-aa02-df0f2c1c4436，LEAN 检查 Approx.lean 通过，日志 sessions/96203e04-0fcd-4000-8781-bb8d1d49119d/job-cc3e5d57-c49c-4e51-aa02-df0f2c1c4436.log（277420 字节，723 处依赖警告，这五个模块无本地警告）。本检查尚非最终审计。

c4f427f4a45f2c63bccbd2ff961b4742a5eeb4bcbfc915f5bafa8a4ac9dba263  Correction.lean
a75e376311ba319e542e428669d7ba766e19afe9fade2b76d9bd87ff6366c0ed  Uniform.lean
dae13635beb891909909214d2b167937af94ac10ab165f2acd21602b2a140647  Actual.lean
5947a2e83bb4ba046a09755a8da9d5d7a085b7dde6cd8bc36bf1fcf458ff8d13  Broken.lean
6437ea3384fea4b321c6dd15100573497d16b65a6364cfe5366588fdeafd7c5c  Approx.lean

- Correction.correct_pair 是乘积最大范数中的 Neumann 估计；glue_coupled 对齐 L3.Equation 的切断与交换子符号，证明齐次耦合解确实给出低权粘合核，并保留真实的宽截断代表。此处 Correction 等表示文件，声明在 Kers 命名空间。
- Uniform.uniform_correction 用两片正交叉界及低权 d>0，先取 c≥2 使 e^(−2dc) 足够小，再在中心取非对角小扰动的统一邻域，要求 L≥R+c+4。对任意 ε>0，校正向量之差 ≤ ε 倍原向量范数。
- Actual.lift_kernel 通过 WeightRay.stabilizedKernelEquiv 在参数 0 升回真正权重，使用给定的稳定化满射，不改变辅助坐标或物理代表。actual_kernel 逐项核对 map_agree、path_agree、frame_overlap 和 H.glued_rel。
- Broken.source_transfer 对相同映射、不同路径及权重重造范数选择，保留截面代表。broken_kernel 用弱方程在真实路径和权重下的唯一性，将原始核向量送入局部固定低权标架的核。
- Approx.local_approximation 是主阶段结果。对任意参数中心先固定公共正权 d=min(minWeight₁,minWeight₂)/2 和两个不随误差改变的标架。对任意 ε>0 可取 c,N，N≥g.L_geom。在中心的某邻域对一切 L≥N、所有给定同步几何与 H、原核向量和代表，构造真实目标核向量，且能用校正后的两个标架向量的宽截断代表。N 还控制支集 +3、图和路径半径、端常映射半径。沿用 L3.Estimates、Equation、Basic 的结构与证明片段，专门用于齐次问题，去除了不需要的右端正则性条件。

还需把逐向量修正与实际两端正交投影相连，证明无退化和连续线性延拓。没有声称逐向量修正本身线性或连续，更没有把这些要求放到输入字段。
