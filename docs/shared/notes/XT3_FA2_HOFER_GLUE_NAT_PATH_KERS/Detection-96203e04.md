# 真实长颈配对非退化，96203e04

项目 implicit-atlas，卡 XT3_FA2_HOFER_GLUE_NAT_PATH_KERS，会话 96203e04-0fcd-4000-8781-bb8d1d49119d。Lean 4.16.0，virtual-fundamental-class revision 212。原锁定目标要求 Kers.Basic 的 proved : FloerPathDeformKersStep。

截至本阶段，以下全部 19 个直属模块构成一个已通过 LEAN 检查的子树（共 2421 行），顶层声明为 Kers.uniform_detection。直接作业 3dabbe16-ad71-4325-af9b-e175089b3ff2，路径 Kers/Detection.lean，PASSED。日志 sessions/96203e04-0fcd-4000-8781-bb8d1d49119d/job-3dabbe16-ad71-4325-af9b-e175089b3ff2.log，285620 字节，748 条依赖警告，本卡模块无警告。仅阶段验证，尚未 finish，未集成。文献和前两阶段细节见本目录 Notes-v3、Checkpoint、Progress 的对应会话版本。

还原时使用同目录带 -96203e04 后缀的 .lean 文本，去后缀放回 Kers 直属目录。不可覆盖已有子卡目录。核验所需路径前缀为 src/ImplicitAtlas/Impl/Full/XP/Completion/FredholmAnalysis/HoferGluing/Naturality/PathDeform/Family/Kers/。
c4f427f4a45f2c63bccbd2ff961b4742a5eeb4bcbfc915f5bafa8a4ac9dba263  Correction.lean
a75e376311ba319e542e428669d7ba766e19afe9fade2b76d9bd87ff6366c0ed  Uniform.lean
dae13635beb891909909214d2b167937af94ac10ab165f2acd21602b2a140647  Actual.lean
5947a2e83bb4ba046a09755a8da9d5d7a085b7dde6cd8bc36bf1fcf458ff8d13  Broken.lean
6437ea3384fea4b321c6dd15100573497d16b65a6364cfe5366588fdeafd7c5c  Approx.lean
8f806c469e8d46a7fa6de3ab4f16ac9d247ceddaba884abec3a04b7030a836bf  Compact.lean
934dab8dca4ac17ea28a0145b7c7530617858ce0a8bbeabab7b0916ffef55317  Gap.lean
e5da61c769c06ed7c54539b23a35c5c6e9bad3947e87bf726531654f129fed85  Metric.lean
5a6332fb04ceec1d9fc754f14e5526c2d727f34c71024649d25d0d20d6bd2c01  Energy.lean
e51eaad5b8a96bbbcee84173b9794fc2e862825a7a8ec9d9fd9a658fb94e596f  Gain.lean
10091200c52acad3ee0186cb6a6540364b2d1e1d8a438e16666426f0837dc0ef  Integrate.lean
916746b8e214994f869d67cc8e8e56da38ff270b104bd6b0d229dc3e8a8dafe4  Pair.lean
3385bc3ab8bb7b7e82edaf60ab75b88f00a4839b9947c15b27df7a6200f4c3c1  Compare.lean
b87ed20a2a52145ccef5f5a314f3777e86dd161a2a2e328822d61bfe0f31d9f6  Positive.lean
8ed36bf56547d59641e769a6f5add77b746f74458215862da245836b582e492b  Scale.lean
cc623b5e6bed42bb672fc31f4ad876b4fde7942c810dfe8a7fb4a9c7dfbfb0ca  Certify.lean
4d58e9619d545fae4e865a807e2f98fec4901b51b26ee826ec754d5677b921d6  Narrow.lean
c45c710d8e4669575a9743c49a087fd2731aac83ddf6c9878fa59416c527e786  Witness.lean
35a096649c207d5f75cd292bf8534ce128e88bf4eec00beac8330575ba88c811  Detection.lean

## 边界

原卡先固定同步几何 g 及 U₁、U₂，再选 N。对所有 L≥N、所有参数 s 和符合真实贴合关系的 F₃、所有 H，原窄截断 P 的代表存在。若原稳定化核向量对非零，则存在某个真实目标核向量 W（包含相应辅助坐标）使 P 与 W 的标准辅助内积加几何 L² 配对严格为正。配对故能检测所有非零向量。此结论独立于失效的 RINV 与 BRIDGE，也没有把 ASSEMBLE 的显式前提当作真值。零向量只要求代表存在。

下一步需构造 G(s) 的连续线性延拓及端点等式。取固定正定形式得到源、靶稳定化核上的连续投影，再证明实际几何配对限制在连续核截面上连续。借助 Gram 矩阵构造有限维投影，非退化来自 uniform_detection，维数相同由一端的 κ 与 kernelChange 传递。最后需验收原目标。

### 公理核验

scratch/Audit.lean 的作业 95e5c74c-0e07-42dc-93f1-7cd3eae02ba9 PASSED，日志 288518 字节、748 条依赖警告。以下摘自原日志。
'ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.local_approximation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.uniform_detection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.actual_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
