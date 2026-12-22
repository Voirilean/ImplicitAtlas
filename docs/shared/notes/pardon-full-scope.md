# Implicit Atlas 全项目验收范围与一次性前置分发

2026-12-21，按项目方对 TERMINAL 回滚后的明确更正整理。以 OVERVIEW.md 所列 Pardon 全文为验收范围。[路线图](../pardon_lean_formalization_roadmap.md) §§11–12 的三个起步定理和[早期定义索引](pardon-stage1.md)仅用于安排先后，不能据此缩小 TERMINAL。文献编号与页码依[项目论文 arXiv:1309.2370v6](../papers/Pardon-1309.2370-ImplicitAtlas.pdf)。

## 验收边界

- 总目标须贯通一般隐式图册、相对及绝对虚上链、VFC 泛函、Steenrod 提升（§§3–5、附录 A），分层与乘积、Floer 型理论、圆作用局部化（§§6–8），以及 Gromov–Witten 和 Hamiltonian Floer 应用、计算及 Arnold 推论（§§9–10、附录 B、C）。核对 §§1–2 的目标和模型，不把展望当作作者已证结论。
- 单列路线图要求的有限维截面模型及与上游 virtual-fundamental-class 修订 212 的邻域类、环境类比较。区分论文结果与项目扩展。不得用有限图册、无边界、平凡群或常定向系数的特例替代一般结论。
- 前置定义一次盘点、一次提交。既有 D01–D38 与已集成的 P 系列先按实际签名复用。全量列出每个最终结论所需的公共类型、映射及定义依赖，统一检查后仅用一份 GENESIS split 分发缺口。证明性引理留在之后的证明任务中。验收须有可展开的数学对象、确切的自然映射和结论，不允许把定理字段、任意给定的比较同构或无约束谓词当作定义。
- 本文是文献及分发规划。实际领卡、拆卡、预检与审批均以中央服务为准。

## 整体交付与复核

本次 GENESIS 一批规划 103 张 SPEC。各卡按真实依赖独立编译，均可在自身范围内继续拆分定义、良定义性和实现。表中横线表示没有本批新增前置，仍可引用既有主线。模块位置为 `src/ImplicitAtlas/Specs/Full/<组别>/<模块末段>.lean`。表内前置已省略可以沿依赖链到达的项。需要跨组转换时，由接收该对象的卡提供转换和相容性陈述。最后由 XP03 统一核对。

- 各组末卡在 `ImplicitAtlas.Full.<组别>` 中给出下表命题。须能展开为对原文对象的完整量化。定义、构造和待证结论要分清，不能用未约束的谓词或任意给定的等价来填充。目标文件检验的公式是必要条件，不能代替卡面列明的其余交付。各卡笔记须能定位原文和对应的 Lean 声明。
- §3 的群、商、正则性、边界和整数虚维须贯穿 §§4–6。按原文分别要求系数环、相关群阶可逆性及定向识别。区分定向局部系数和分次交换符号。核查 §4.2 的群阶倒数、绝对与相对支撑和阻碍推前的定义域。有限子图册的选择无关性必须覆盖原图册。
- §5.4 与 A.9 保留导出逆极限及其到原泛函的投影。路线图的额外比较要求真实截面图册产生的类存在、在每个开邻域给出上游 `VFC.realizes` 指定的值，还要比较环境类。只在相应定向及维数前提下使用上游自然数次同调，负虚维另列。不能把零集奇异同调与邻域逆极限直接等同。
- §§7–8 要求高阶相干数据、取商和局部化的精确适用条件。8.6.1 只断言相应推前消失。8.7.13 保留闭分拆、几乎自由作用和退化时的空性条件。
- §§9–10 必须接入附录 B、C 的实际局部模型与定向。核对 9.3.1–2 的稳定范围、评价与稳定化、参数族，10.7.1 的 MF 计数与 Novikov 模同构，以及 10.7.3 非退化时的可缩轨道不动点下界。展望、猜想及更强的典范性不作为已证定理要求。区分对外部标准结果的引用和在项目中实际需要证明的条件。
- XP01 固定一般纯性、有限覆盖、定向和虚类泛函的量词。XP02 固定截面与上游类的比较。XP03 是唯一总汇点，`ImplicitAtlas.Full.XP.ProjectTheorem` 为无参数的完整命题。其 24 项包括原有 3 项回归、XP01–02 的 5 项及下表 16 项。复核时须展开各项检查原始输入、存在与唯一性、自然映射、几何构造与符号约定，排除空前提或把结论放进结构字段。
- 所有前置集成后，新的 GENESIS 会话逐条审阅实际主线与论文的对应，确认没有缺口后才提交要求无额外假设证明整个 `ImplicitAtlas.Full.XP.ProjectTheorem` 的 TERMINAL。禁止仅要求证明其部分合取项、某个应用或命题自身的展开等式。拆卡预检只检查接口可编译，不能替代正式证明。

## 全项目命题分项


| 公开命题 | 出处 | 交付范围 |
|---|---|---|
| `GA.AtlasGeometry` | §3、§4.1 | 任意指标集上的有限增厚、有限群与表示、商足迹及自由性、正则提升和局部投影，边界图册及诱导定向、子图册、局部可定向与定向层粘合。保留拓扑和光滑条件的区别。 |
| `HA.HomologicalAlgebra` | A.0–A.8 | 一般系数的层与紧集预层、支撑与函子、紧支和相对 Čech、纯性及有限复形的自然比较、Poincaré–Lefschetz 对偶、同伦余极限与张量、A.8.2 的覆盖和粘合条件。 |
| `VA.VirtualCycle` | §§4–6 | 在相应群阶为单位等原文前提下，绝对和相对虚上链、定向系数、纯性、比较同构、边界长正合列、与扩图相容的阻碍推前、VFC 泛函与独立性、边界、配边、分层和乘积公式。 |
| `DR.DerivedPairings` | A.9.12、§5.4 | 导出 Hom、换系数和紧空间对的对偶、自然性与连接箭头，在有限自由茎等原文条件下使用。 |
| `SA.SteenrodAndComparison` | §§5.3–5.4、A.9、路线图 §§6–7 | 一般系数的 Steenrod 提升、导出对偶、投影至原泛函、截面情形的 Euler 配对。另列上游 212 适用条件下自然逐邻域比较及环境类一致性。 |
| `FA.FloerTheory` | §7 | 流范畴图册与相干定向，增广、余纤维替换、分解与链系统。包含全部高阶恒等式，在规定退化条件下下降到同伦范畴，不变性与横截计数。 |
| `EQ.CircleLocalization` | §8 | 带稳定子阶限制的等变虚上链与商空间比较，8.6.1 的推前消失，MF 模型及在 8.7.13 规定闭分拆、几乎自由支和退化空性下的局部化。 |
| `EL.FredholmAnalysis` | B.1、B.4–B.5、C.1、C.4–C.5 | 几何输入的 Sobolev、端谱、Fredholm 与定向线基础命题和合法性条件，包括加权模型与原始线性化的比较。 |
| `AN.GluingAnalysis` | 附录 B、C | 从局部解析输入、带权空间、线性化与右逆估计，经 Newton–Picard、单射与局部满射到拓扑粘合和定向。B.1.1 与 (C.2.1)、C.13.2 的实际几何实例由 GW、HF 对接。 |
| `DM.CurveFamilies` | §9.1、附录 B.1、C.1 | 稳定曲线与泛族的几何、稳定化、邻域基及紧性。自同构非平凡时应保留群作用，勿将粗空间上的纤维误作原曲线。 |
| `GW.GromovWitten` | §9、附录 B | 闭辛流形上的稳定映射、紧性、增厚、正则性、拓扑粘合与定向、图册构造和参数族。稳定范围内沿稳定化与评价的实际推前定义 GW 类，并陈述其选择无关性。 |
| `MC.MorseComparison` | §§10.5–10.7 | 流线紧化、符号、Morse 同调比较和小 Hamiltonian 识别的精确陈述，明确外部结果的适用前提。 |
| `HF.HamiltonianFloer` | §10、附录 C | Hamiltonian Floer 轨线、角面粘合及相干定向、等变修正、Morse 识别及 MF 模型计算。含 10.7.1 的模同构、10.8 的秩论证与 10.7.3 非退化情形可缩轨道不动点下界。 |
| `WT.GWFull` | 9.3.1–2 | 对实际稳定映射图册、定向和虚类进行稳定化与评价推前并比较参数端点。 |
| `AT.arnoldTheorem` | 10.7.3 | 实际辛形式、周期 Hamiltonian 及从恒等出发的流和可缩不动点下界。 |
| `FC.calculationTheorem` | 10.7.1 | 闭辛靶、球面类与实际 Novikov 环、正则顶点和 MF 计数的链复形，以及其同调的模同构。 |

## 子卡与依赖清单

| 编号 | 新增前置 | 论文与交付 | 模块末段 |
|---|---|---|---|
| GA01 | — | Pardon 3.1.1 (i)–(ii)、4.0.1 · 覆盖群与实阻碍表示 | Labels |
| HA01 | — | Pardon A.0.1–4、A.1.1–2、A.2.1 · 一般系数、分次与紧集上的复形 | GradedCoefficients |
| SA01 | — | Pardon Def. A.9.1–4 · 刚性开覆盖、带支撑的 Čech 上链和拉回 | RigidCech |
| SA02 | — | Pardon Def. A.9.5–6、Lemmas A.9.7–8 · 导出逆极限的乘积总复形 | DerivedLimit |
| SA03 | — | Pardon Def. A.9.9、Lemma A.9.10 · 无序分割及闭包覆盖的神经 | PartitionNerve |
| FA01 | — | Pardon Def. 7.1.1–3 · 半单纯指标、分次作用量与流三元组 | FlowIndex |
| EQ01 | — | Pardon §§8.0–8.1、(8.4.1)–(8.4.6) · Borel 空间、Dress 链与 Gysin | BorelDress |
| EQ05 | — | Pardon Def. 8.7.2–6、Lem. 8.7.7 · 带胞腔 PL 流形及 MF 链 | ManifoldFaces |
| AN01 | — | Pardon B.1、C.1.1–6 · GW 与 Floer 局部模问题及反线性投影 | LocalEquations |
| GW02 | — | Pardon Def. 9.1.1、§B.1 · 有标记结点曲线与归一化 | MarkedNodes |
| HF07 | — | Pardon Lemmas 10.8.1–2 · 交换环上自由模的秩与平方零微分 | FreeRankBound |
| EL01 | — | Pardon B.1、B.4、C.1.6 · 二维图内的弱导数与局部 Sobolev 系数 | WeakDerivatives |
| GA02 | GA01 | Pardon 3.1.1 (iii)–(vii)、3.2.1 · 等变增厚空间、零坐标和边界 | Thickenings |
| HA02 | HA01 | Pardon A.1.1–10、A.3.1–6 · 开集层、紧集层与支撑运算 | SheafOperations |
| HA04 | HA01 | Pardon A.2.5–13、A.5.1–5 · 紧集下降、连续性与局部弱消失 | HomotopyDescent |
| HA07 | HA01 | Pardon A.7.1–5、(A.7.1–2) · 区间图、同伦余极限及乘积细分 | HomotopyTensor |
| SA04 | SA02, SA03 | Pardon Def. A.9.11 · Steenrod 链、局部系数、空间对与协变推前 | SteenrodChains |
| FA02 | FA01 | Pardon Def. 7.1.4–7 · F 模乘法、内面、支撑和分层边界 | FlowFactors |
| FA07 | FA01 | Pardon Def. 7.6.1–5、7.7.2 · 分次 Novikov 完备、复形范畴与 dg 神经 | NovikovNerve |
| EQ06 | EQ01, EQ05 | Pardon Def. 8.7.8–9、Lem. 8.7.10 · S¹-MF 主丛和链级乘积 | PrincipalFaces |
| AN02 | AN01 | Pardon B.2–3、C.1.3、C.3 · 结点消解、断点分层和预粘合 | NodeResolution |
| GW01 | AN01 | Pardon §9.1、§10.1 · 闭辛流形与驯服概复结构 | TameGeometry |
| EL02 | EL01 | Pardon (B.1.6–8)、B.4、C.1.6、C.4 · Banach 束、归一化匹配与切约束 | SobolevBundle |
| GA03 | GA02 | Pardon 3.1.1 (i)–(v)、3.2.1 (i) · 商足迹及其边界相容律 | QuotientFootprints |
| HA03 | HA02 | Pardon A.4.1–9、A.4.11 · 开覆盖 Čech 与紧支撑 | OpenCechSupports |
| HA06 | HA02, HA04 | Pardon A.6.1–4、(A.6.3–8) · 相对奇异链、定向层和带边界对偶 | RelativeDuality |
| SA07 | SA04 | Pardon (5.0.1)–(5.0.2)、§5.4 末段与路线图 §7 · 逐开邻域的自然比较 | NeighborhoodShadow |
| FA05 | FA02 | Pardon Def. 7.4.1–5、Lemmas 7.4.6–11 · F 模余纤维替换和积分系数提升 | CofibrantFlow |
| HF01 | GW01 | Pardon Def. 10.1.1–2、10.2.1、10.2.3 · Hamilton 流、封口轨与球面周期 | CappedOrbits |
| DM01 | GW01, GW02 | Pardon Def. 9.1.1、§9.2 脚注 31 · 稳定曲线的同构类与自同构 | CurveIsomorphismClasses |
| AT01 | GW01 | Pardon §10、Def. 10.1.2、§9.1 · 闭辛流形上的局部二形式与粘合律 | ClosedSymplecticForm |
| EL03 | EL02 | Pardon B.5.2、C.1.6、C.11.1 · 柱端加权共轭与渐近算子的谱隙 | EndSpectrum |
| GA04 | GA03 | Pardon 3.1.1 (vi)–(x)、3.1.3、3.2.1 · 正则原像与半空间局部模型 | Atlas |
| HA05 | HA03, HA04 | Pardon A.4.10–21、A.5.4 · 有限紧覆盖总复形、系数变化与典范比较 | CompactCechComparison |
| HF02 | HF01 | Pardon Def. 10.1.3–4、(10.1.1)–(10.1.4) · 延拓参数与标准 Morse 流 | ContinuationSimplex |
| DM02 | DM01 | Pardon Def. 9.2.1(iv)、脚注 32、(B.1.3) · 泛曲线的局部族及等变拉回 | UniversalChart |
| AT02 | AT01 | Pardon Def. 10.1.2、(10.2.1)、§C.11 · 光滑周期 Hamiltonian 与真实流方程 | HamiltonEquation |
| EL04 | EL03 | Pardon Lemma B.5.2、C.5、C.11 · 椭圆正则、Fredholm 指标和加权比较 | EllipticFredholm |
| GA05 | GA04 | Pardon 3.2.3、5.1.1、5.2.1–3 · 边界限制、有限子图册与缩小 | Restriction |
| HA08 | HA05, HA06, HA07 | Pardon A.8.1–2、A.5.4、A.6.4 · 纯同伦紧集层拼接与一般系数比较命题 | PureDiagramGluing |
| MC01 | HF02 | Pardon §10.5、Lemma 10.5.4 · 相容度量、Morse 指标及横截性 | MorseSmale |
| DM03 | DM02 | Pardon §§9.1–2、(B.1.9) · 辅助标记、重排商与稳定化 | ForgetStabilize |
| EL05 | EL04 | Pardon B.13、C.13.2–3 · Fredholm 行列式实线、整数定向和有限维稳定化 | FredholmDeterminant |
| GA06 | GA05, HA06 | Pardon 4.1.1–2、A.6.2 · 阻碍定向线与稳定子作用 | StabilizerOrientation |
| DR01 | HA08 | Pardon A.9.12、(A.9.17) · K 投射模型、拟同构与导出态射 | ProjectiveModels |
| MC02 | MC01 | Pardon Def. 10.5.1、Prop. 10.5.2 · 破碎梯度轨迹与角面紧化 | BrokenMorseLines |
| DM04 | DM03 | Pardon Def. 9.1.3、脚注 30、34 · 刚性化图像邻域和忘却的像 | RigidifiedNeighborhood |
| AN03 | AN02, EL05 | Pardon B.4.1–3、C.1.6、C.4.1–3 · 端与颈的加权 Sobolev 空间 | WeightedSobolev |
| GA07 | GA06 | Pardon 4.1.3、A.6.2、4.4.2 · 虚定向层的下降及相对延零 | VirtualOrientation |
| DR02 | DR01 | Pardon (A.9.11)、(5.4.1) · 导出 Hom 复形与移次代表 | DerivedHom |
| DR03 | DR01 | Pardon A.9.11–12、(A.9.14–17) · 有限自由局部系统与对偶转移 | LocalDual |
| DR04 | DR01 | Pardon Def.4.2.7 末段、Def.5.4.2 · 标量扩张与规范化的张量作用 | ExtensionOfScalars |
| MC03 | MC02 | Pardon (7.8.1)、Prop. 10.6.2(iii)、C.13.2 · Morse 定向与零维计数微分 | SignedMorseDifferential |
| DM05 | DM04 | Pardon Def. 9.1.3 脚注 30、10.2.3(iv) · 邻域基、分离与紧性接口 | GromovBasis |
| AN04 | AN03 | Pardon (B.1.8)、B.5、C.1.6、C.5 · 基点截面、联合正则性与 Fredholm 线性化 | BasedSection |
| VA01 | GA07 | Pardon Def. 4.2.1 · 带群与边界的法锥形变及扩图结构映射 | EquivariantDeformation |
| EQ02 | EQ01, GA07 | Pardon 8.0.1、Def. 8.2.1、8.3.1 · 等变图册与稳定子定向 | CircleAtlas |
| DR05 | DR02, DR03, DR04 | Pardon Lemma A.9.12 相对版、(5.4.2) · 闭对子纤维复形及导出配对 | RelativePairing |
| MC04 | MC03 | Pardon Thm. 10.7.1 末步、(10.7.5) · Morse 与奇异同调的比较输入 | MorseSingularComparison |
| GW03 | DM05 | Pardon Def. 9.1.2–3 · 稳定映射、自同构商与 Gromov 拓扑 | StableMaps |
| GW04 | DM05 | Pardon Def. 9.2.1–2 · 增厚六元组和横截交点 | ThickeningDatum |
| AN05 | AN04 | Pardon B.6–7、C.6–7 · 预粘合误差、近似右逆与 Neumann 修正 | NeumannCorrection |
| VA02 | VA01, HA08 | Pardon 4.2.2、4.2.4–5 · 扭系数不变链、向量空间基本元与部分虚上链 | TwistedPartial |
| VA06 | VA01 | Pardon Def. 6.1.1–2、6.1.6 · 带边界的胞状分层和法定向线 | CellStrata |
| MC05 | MC04 | Pardon §10.5、Lemmas 10.5.3–5 · 小自主 Hamilton 轨及固定圆柱的 Morse 识别 | SmallHamiltonian |
| GW05 | GW03, GW04 | Pardon Def. 9.2.3–4 · 增厚方程、覆盖群和忘却映射 | ThickenedEquation |
| HF03 | HF02, GW04 | Pardon Def. 10.2.2–3、(10.2.1) · 稳定 Floer 轨迹与 π 等变流范畴 | StableTrajectories |
| AN06 | AN05 | Pardon B.8.1、B.9.2、C.8.1、C.9.2 · 一致二次估计与 Newton–Picard 迭代 | NewtonPicard |
| VA03 | VA02 | Pardon Def. 4.2.6–7 · 群阶归一化、同伦余极限与扩图推前 | VirtualTotal |
| HF04 | HF03 | Pardon Def. 10.3.1–2、(10.3.1) · 各层上的增厚轨迹与除子 | FloerThickening |
| AN07 | AN06 | Pardon B.10–12、(C.2.1)、C.10–12 · 投影相容的局部粘合图与颈部衰减 | GluingGerm |
| VA04 | VA03 | Pardon Lemmas 4.3.1–2、Prop. 4.3.3、Thm 4.3.4 与 Prop. 4.4.2 · 定向比较和边界长正合列 | OrientedComparison |
| AN08 | AN07 | Pardon Thm B.1.1、B.13、Prop. C.13.2 · 粘合定向及两套局部图验收命题 | GluingOrientation |
| VA05 | VA04 | Pardon Def. 5.1.1、Lemmas 5.2.1–6 · 相对虚基本类泛函、子图册独立性与边界 | VirtualFunctional |
| VA07 | VA06, VA04 | Pardon Def. 6.2.2、Prop. 6.2.3 · 分层虚上链总复形及典范比较 | StratumTotal |
| GW06 | GW05, AN08 | Pardon Def. 9.2.5、Prop. 9.2.6 与 B.1.1 · 垂直正则性和局部模型 | VerticalRegularity |
| SA05 | SA01, SA04, VA05, DR05 | Pardon Lemma A.9.12、Def. 5.4.2 · 派生对偶和相对 Steenrod 虚类 | DerivedVirtualClass |
| SA06 | SA01, VA05 | Pardon §5.3 (5.3.1)–(5.3.3) · 截面图册、Thom 类和紧支撑 Euler 类 | SectionEuler |
| VA08 | VA05, VA07 | Pardon Def. 6.3.1–2 · 乘积图册、紧支撑外积和虚基本类验收陈述 | AtlasProduct |
| SA08 | SA05, SA06, SA07 | Pardon §5.3–5.4 与路线图 §7 · 定向截面虚类、扰动邻域类及环境类比较 | SectionComparison |
| FA03 | FA02, VA08 | Pardon Def. 7.2.1、7.2.4、7.2.6 · 等变流范畴、角图册与相干定向 | FlowAtlas |
| EQ03 | EQ02, VA08 | Pardon Def. 8.4.2 (8.4.7)–(8.4.16) · 商空间上的等变虚上链 | CircleVirtual |
| GW07 | GW06, VA08 | Pardon Lemmas 9.2.7–9、Thm. 9.2.10 · 域稳定化、覆盖与 GW 图册 | AtlasCoverage |
| XP01 | VA08 | Pardon 4.1–4.4、5.1.1、A.5.4 · 从带群图册到虚类泛函的全称陈述 | GeneralComparison |
| FA04 | FA03 | Pardon Def. 7.3.1–3 · 增广虚上链、边界项与阻碍链 | AugmentedFlow |
| EQ04 | EQ03 | Pardon 8.5.1–3、8.6.1–2 · 商空间 Čech 比较与虚类推前消失 | OrbitComparison |
| GW08 | GW07 | Pardon Def. 9.3.1、Lemma 9.3.2 · GW 有理同调类及其 J 无关性命题 | GromovWitten |
| XP02 | SA08, XP01 | Pardon 5.3.4、5.4.2、路线图 §7 · 实际截面提升与逐邻域类的闭合比较 | PerturbationBridge |
| FA06 | FA04, FA05 | Pardon Def. 7.5.1–3、Prop. 7.5.5 · 链系统、相干选择的解消与全边界提升 | Resolution |
| WT01 | GW08, SA08 | Pardon §9.1、(9.2.4)、Def. 9.3.1 · GW 推前的整类输入和有符号目标 | StableInput |
| FA08 | FA06, FA07 | Pardon §§7.7–7.8 · 解消上的计数、同伦范畴下降、换环和正则比较 | FlowDescent |
| WT02 | WT01 | Pardon Def. 5.1.1、5.4.2、9.3.1 · 指定图册的虚类与实际推前公式 | RepresentedPush |
| EQ07 | EQ06, FA08 | Pardon Prop. 8.7.11、§§8.7.2–4 · F 模的 MF 分解与增广链 | FlowFaceChains |
| HF05 | HF04, AN08, FA08 | Pardon Prop. 10.3.3、Lemma 10.3.4、Thm. 10.3.5、Def. 10.4.1 · 正则图册与 Hamiltonian Floer 对象 | FloerAtlas |
| WT03 | WT02 | Pardon Lemma 9.3.2 与 §§5.2、9.3 · 参数图册和完整 GW 终验命题 | FamilyIndependence |
| EQ08 | EQ04, EQ07 | Pardon Thm 8.7.13 (8.7.36)–(8.7.54) · 闭分拆与同调局部化 | FlowLocalization |
| HF06 | HF05, EQ08, MC05 | Pardon §§10.5–6、(10.5.1)、Prop. 10.6.2 · Morse 不动支和修正的圆等变图册 | MorseLocalization |
| HF08 | HF06, HF07 | Pardon Thm. 10.7.1、Cor. 10.7.3、(10.7.3)–(10.7.6) · Floer 计算和 Arnold 下界 | FloerCalculation |
| AT03 | AT02, HF08 | Pardon Cor. 10.7.3、Def. 10.1.2 · 全称量化的闭辛流形 Arnold 下界 | ArnoldStatement |
| FC01 | AT03, WT03 | Pardon Def. 10.1.1、10.2.3、7.7.2 · 球面类与实际 Novikov 系数环 | SphereCoefficients |
| FC02 | FC01 | Pardon Def. 10.4.1、§8.7.4、(7.7.3) · 真实非退化顶点的 MF 计数 | FloerVertex |
| FC03 | FC02 | Pardon Thm. 10.7.1、(10.7.3)–(10.7.5) · 闭辛靶 Floer 同调模计算 | CalculationStatement |
| XP03 | XP02, FC03 | Pardon §§1–10、附录 A–C 与路线图 §7 · 全项目验收命题及交叉核对 | ProjectStatement |
