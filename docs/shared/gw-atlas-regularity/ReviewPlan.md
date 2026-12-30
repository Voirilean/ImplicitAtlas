# XT3_GROMOV_WITTEN_ATLAS_REG 归约核验

本说明记录条件归约及十一项证明义务。原卡锁定目标 SHA256 a47059351157d210931f1e2f6b07afb13b60843f8f7259824959d5e8364e840a。公共规范 SHA256 b4d770b135903e30be8ff2e7c685990b8cf614bff44da2fb9a4f9efe85779da3。归约的显式输入须分别证明，归约检查不代替最终验收。

## 交付边界

下表中的依赖是显式的数学实参。各证明仅引用公共规范和已集成接口，不直接导入同批其他实现或 Targets。规范文件为 src/ImplicitAtlas/Specs/Full/GW/AtlasRegularityStages.lean，只导入 ImplicitAtlas.Specs.Full.GW.GromovWitten。下表行号及命题名分别相对于该规范和命名空间 ImplicitAtlas.Full.GW.AtlasRegularityStages。

实现目录相对于 src/ImplicitAtlas/Impl/Full/GW/AtlasRegularity/。每个子目录的 Basic.lean 提供本项 proved，父目录的 Basic.lean 留给归约。做不通或认为命题有问题，先告诉 maintain，不要交 INVALID_STATEMENT。XT3_GW_REG_FAMILY 预计要再拆，先交分解方案再写实现。见 docs/shared/gw-atlas-regularity/NeckNormReview.md。

| 项 | 命题 | 参考行 | 实现目录 | 数学上由何处供给输入 |
|---|---|---|---|---|
| 1 | HighOrder | 211–218,226–234,307–317 | HighOrder/ | 历史已集成的 cover、model、coordinates |
| 2 | Change | 237–241,318 | Change/ | 1 的 Construction |
| 3 | SliceComparison | 243–251,319–320 | SliceComparison/ | 1+2 经 charts，拓扑 T2 经 separated |
| 4a | GeometricFamily | 39–138,253–267,321–323 | GeometricFamily/ | 1+2、3、原有点条件 |
| 4b | Neck.Inverse | 141–144,181–187 | Inverse/ | 4a 的同一个 s 与 Input |
| 4c | Neck.Newton | 147–150,189–190 | Newton/ | 4a 和 4b 的 T、Right |
| 4d | Neck.RegularImage | 153–159,192–193 | RegularImage/ | 4a,b,c |
| 4e | Neck.Covering | 195–196 | NeckCovering/ | 4a,b,c,d，映射恰是 s.gluedMap T |
| 4f | Neck.Conclude | 12–17,169–174,198–202 | Conclude/ | 4a 至 4e |
| 5a | SmoothOrientation | 270–303,324–326 | SmoothOrientation/ | 1 至 4f、开性及局部欧氏性 |
| 5b | Across | 20–29 | Across/ | 独立的拓扑命题，只用 4f 的多节点图及已证 T2 |

## 原文及手核

原文为 docs/shared/papers/pardon-1309.2370v6-implicit-atlases-and-vfc.txt，文本文档 sha256 1e45581d63924541f97397d80c875e2e6fd22ba9ad2b3c4085bb19a337a52735。主文 4326–4400，B.1 第 6318–6396 行，B.4 第 6544–6630 行，B.5–7 第 6634–7040 行，B.8–10 第 7044–7333 行，B.11–13 第 7337–7558 行。下列是数学可行性分析及仍需落实的证明，不是 Lean 已证声明。

1. 式 (9.2.3) 取 k 足够大以支持 l 阶代入、联合评价和隐函数定理。有限个横截交点给出光滑局部标签，用邻域内无其他交点和 DM 局部同构得到移动提升。先可缩小坐标半径，再构造 Chart；不能量化任意给定半径并要求在其上延拓。对每个 1<p、k≥3，(k−1)p>2，已证 prepared 用 exists_cover、exists_model、exists_coordinates，后者内部使用 exists_localAddition 和 exists_complexTransport。归约用 max k₀ 3 和 LiftUniqueness.uniqueLift_of_extends，由 Chart.extendsMap 取存在证据。空族时标签依赖为空。
2. 式 (9.2.3)、B.5.2 以光滑代表、椭圆正则和闭像稠密比较核余核。跨代表需要把同构拉回和变动标识的导数一起比较，不能遗漏移动项。此项量化任何实际 Chart，包括原定义许可的较低阶，不把目标缩至大 k。
3. B.1.9 先选最少稳定化标记，给定切片后构造重标记、截断拼装、与原图拓扑相容的真实邻域同胚和带系数商的满射。空族情形须证明不稳定分量存在可截的点，实际所需为 引理 9.2.8 的稳定化步骤。若 B 非空可用给定入射数据。此处仅在原卡指定的 x∈zeroLocus 且 forget x 正则时要求 localModel。ForgetStable 由归约直接调用 forgetStableStatement，不再分配额外困难。DMClassify.Basic.proved.2 给重排连续性，ChartSeparated.Basic.t2_of_topologyFor 同时处理空与非空族。
4a. 这是最大的几何义务。对原卡每个所需的点，实际构造一份 s，其 U 是比较给出的邻域，s.Y 是小模型，s.e 是该模型的同胚。以归一化曲面的真实加权空间、指数图、系数和支撑条件形成 AN.GluingFiber，K 是中心线性化的核。几何参数为 AN.GWChartParameters 节点数和层实维，权重在 (0,1)。s.L 为用基点 K 逆标定的核评价，s.proj 取商后用 remainder 转到 sectionDiff。系数绝对项在零集上消失。Index 含黎曼–罗赫、节点匹配、入射和有限维系数的总指标计算以及满射时核维不变。s.pre、s.forward、s.back 来自有限截断的预粘合和形式反向传输。所有构造只要求原点邻域的性质，图外允许回填中心空间和零向量。

   为了使后续命题对固定输入 s 真实可证，4a 还须直接证明以下几何估计。它们未被当成既有事实。Transport 要求几何双路径有界、保评价，及对规范化中心逆的复合缺陷趋零，证明用 B.7.2–6。Differential 是 B.8.2。Readout 要用节点平滑的局部模型、相同的参数评价以及 B.5.2 正则比较，在小真解上识别参数、系数和节点。CompactSolutions 的 T(r) 是 ‖p‖≤r 且存在范数至多 r 的真解所得到的参数与读出关系。对充分小的 r>0，须给出 0<ρ≤r 和紧集 K 使 T(ρ)⊆K⊆T(r)。可先证相对紧性、真解及读出评价在极限下的兼容性和统一的极限范数界 Cρ，取 C≥1、ρ=r/C、K=closure T(ρ)。有限颈中圈均值的常量项在退化成两个端后要计两次，单就此项可以取 C=√2。CoreTail 对应式 (B.11.21–22) 所定义校正向量与其后第 7482–7508 行的估计，要求每个截断的紧部项趋零、余项可统一任意小。其证据需来自 B.11.1–4 和无扰动颈部。不可只用裸 PregluingBounds 推出这些事实。若 F 恒零而目标非零，则预粘合误差可以为零，但没有右逆。任意良好的牛顿问题也可搭配处处不连续的读出。
4b. 用中心 D 满射、L₀ 限制于 K 是恒等，代入 AN.initialInverse_spec 得规范化 A。具体构造 Tₚ=forwardₚ A backₚ。由 4a 的 Transport 和范数次乘性得 AN.ApproximateEstimates，由 AN.corrected_of_approximate 或几何级数得 AN.CorrectedEstimates 和真右逆 Qₚ。额外结论 im Qₚ=ker Lₚ 需证明，不能只引用 im Qₚ⊆ker Lₚ。因 Lₚ preₚ 为恒等，Lₚ 满射；经 I−QₚDₚ，可见 Lₚ 在 ker Dₚ 上也满射；Index 给维数相等故单射，于是对 ξ∈ker Lₚ 有 ξ−QₚDₚξ=0。
4c. B.8–9 沿小球内线段积分由 Differential 得 UniformQuadraticEstimate。用 AN.residual_tendsto 与 AN.uniformNewton_of_estimates 得 UniformNewtonIteration，再用收缩比 1/2 估计校正量至多为首步变化量的两倍，配合 pre 趋零即得校正解趋零。这里不能把预粘合核向量当作移动核中的元素。
4d. 在统一小半径内，收缩唯一性结合 im Qₚ=ker Lₚ 保证小真解由 (p,Lₚξ) 唯一决定。由 s.trace 读回该对可得单射。先固定 r 不超过牛顿唯一性半径与几何阈值。取 4a 给出的 0<ρ≤r 和紧集 K，再缩小开邻域 O 到 ‖p‖≤ρ 且所选解范数≤ρ。每个 q∈O 满足 (q,G(q))∈T(ρ)⊆K。反之 (q,y)∈K⊆T(r) 的真解在唯一性范围内，故 y=G(q)。将 K 与 Q×F 相交后投影至赋范空间 Q，任一闭集 F 的对应投影为闭，在 O 内给出 G 的原像，故 G 连续。Differential 加真右逆的一致界给出新点导数有右逆，Readout 把几何正则、系数和所有节点坐标相互对应。没有任意函数的连续性假设。
4e. 任意 yᵢ→中心，CoreTail 先固定大截断再令 i→∞ 得 ‖ξᵢ‖→0。由 L 的统一界有 κᵢ→0。由 im Q=ker L，ξᵢ−pre κᵢ 属于真右逆像，牛顿唯一性说明 yᵢ 落在同一映射任意小源邻域之像。Y 第一可数可推出 CoversNeighborhoods。
4f. 用 AN.GluingChartHypotheses' 和 AN.gluingChart_of_hypotheses'（内部转化为 AN.GluingChartHypotheses），对 s.gluedMap T 得真正局部同胚。Index 的满射 l 给 dim K ≥ d，故 m≥0。K 分解为商与核后得 SourceProductStructure，所涉维数为 d、m.toNat。缩小到所有节点判据成立的开域，取坐标乘积小球，再逐复坐标径向同胚到整平面，实坐标同理；每个零面各自满足 AN.CodimensionTwo。节点并集没有被误写成单个平面。无节点时所有坐标非零为空真；若总维数不到 2，节点数强制为零。
5a. 在正则集的小空间呈现上经光滑层复 Fredholm 行列式定向、核与系数空间的取向及辅助入射标记的复法向抵消，得到一个实际连续截面。此项包含小空间呈现的存在，不能从任意小模型上的条件蕴含空推存在。
5b. 每个 NormalAt 邻域的光滑部分为有限多个穿孔复平面与实空间的积，稠密且连通。局部同调平凡化下定向的比较在该部分局部常值，从而在每个邻域上延拓。重叠上比较在稠密光滑部分相同，局部常值推出一致；给定任意定向均唯一。Lean 还须完成实际相对链模型中的局部同调平凡化与 germ 论证。本项只需 Hausdorff 和上述图，不依赖 5a 的存在定理。归约由 5a 取 Y、e，4f 对每个这样的 e 提供 NormalAt，5b 在同一个 Y 和同一个 e '' smoothPart 上实例化。

## 防空真与边界复核

- 1–3、4a、5a 外层 Statement 保持原始 M、atlas、J、β、D、g、n、兼容性、全纯性、Idx、data 的量词。4b–4f 是对同一份 s 的抽象推理。gluing_of_stages 在 4a 实际取出 s，4b 取 T，随后使用同一个 s、T、参数和读取映射。各条输入均有归约中的实际生产者。
- A=B 时 forget_self 对所有族包括空族直接用 Quotient.out_eq。zeroLocus 包含每个点，supported_self 变成 ⊤，dim_self 用空差空间是次单元得到零维。Glued.euclidean 从同一投影图回收开欧氏邻域，manifold_of_patches 给任意小同胚上的局部欧氏性。
- 当零集为空或下层正则轨迹为空时，不要求以假点构造非负维数。仅在有正则点时证明整数 m≥0，再转 m.toNat。若全体正则集为空，小模型可取空空间，定向及延拓在其上均无点要检验。
- 归约通过不证明 4a 可构造。4a 须从几何证明各项估计和双半径紧性。若希望将这些估计进一步拆散，先需有更具体的共同预粘合几何定义，而非对裸 GluingFiber 单独加强结论。
