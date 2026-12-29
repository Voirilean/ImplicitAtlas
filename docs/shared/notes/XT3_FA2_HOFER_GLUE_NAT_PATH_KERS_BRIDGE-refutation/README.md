# 固定颈长桥的反例与修正建议

卡 XT3_FA2_HOFER_GLUE_NAT_PATH_KERS_BRIDGE。针对原目标 FloerPathKersProjectionBridge，规格 SHA256 为 2ca1487be521db334aa20039178fba040d50411708955e0cbf3b6bc51202a8b4，目标文件 SHA256 为 08dcdff44e89aad17df1c2c4e0534e80f0fc70ab5b7b569a997033057c6b2ce2。以下是纸面反例，另附 Lean 局部验证，未把整套二维环面实例形式化为原命题的否定。

## 量词与文献

对照项目 Pardon v6 文本第 8873–8893、9132–9167 行，§C.13.2 式 (C.13.5) 与 §C.13.3 式 (C.13.22)–(C.13.24)。后者在足够小的粘合参数下使用小范数误差估计。规格 FloerPathKersProjectionBridge.lean 第 50–67 行对任意给定的 $L\ge g.L_{\rm geom}$ 断言存在连接两个投影的连续双射核族。几何阈值在选取辅助列之前已经确定，且 FloerGluingPathDeformFamilySplit.lean 第 30–49 行没有要求支集避开固定颈长的截断区域。下面在合法固定 $L$ 使两个端点的实际正交投影非退化且异号。该反例是针对项目固定颈长量词的独立推导，未找到直接文献出处，采用自研路线。

## 1. 常圆柱与可逆算子

取平坦辛二维环面，$J(x,y)=(-y,x)$，哈密顿量在原点附近为 $\pi(x^2+y^2)/4$，用光滑截断延拓。按项目符号 $X_H=(\lambda y,-\lambda x)$，$\lambda=\pi/2$。取同一非退化常轨道 $p=q=r=0$，常路径、常圆柱、$k=6$，选满足 admissible 的 $0<\delta<1$。此几何对象可对照共享 XT3_FA2_HOFER_GLUE_NAT_PATH_KERS_RINV-refutation/Counterexample.lean 第 401–1254、2304–2329 行（SHA256 96200ae3252276f2b9daf153ae5bfb0f6697aeb56318f8b09bee7121304b7e01）。这里只用其几何背景。旧例的非六阶右端及范数取零机制完全不用。

三个线性化相同。按 FloerDerivative.lean 第 100–109 行，以两倍轴向分量识别反线性形式，得
$$D=\partial_s+J\partial_t-JdX_H=\partial_s+J\partial_t-\lambda.$$
这是双射。按复傅里叶模式 $e^{2\pi i n t}$ 分解，轴向算子为 $\partial_s+b_n$，$b_n=-2\pi n-\lambda$，$|b_n|\ge\pi/2>\delta$。正 $b_n$ 从 $-\infty$ 积分，负者从 $+\infty$ 反向积分。用权 $e^{\delta |s|}$ 后卷积核的 $L^1$ 界为 $1/(|b_n|-\delta)$，故同时控制一阶时间导数，再用方程控制轴向导数。对五阶以内各导数同理，先在光滑紧支集上验证再由稠密性延拓，得到带权 $W^{5,2}\to W^{6,2}$ 有界逆。无非零齐次解在两端都衰减。平坦坐标、常映射与常系数使这些带权范数与模型范数等价。

用下列 Lean 构造取上述常圆柱的建模数据 $m$，四个输入均取 $m$。取标准管，选几何阈值 $L_*$ 足够大以保证每个 $\ell\ge L_*$ 都有预粘合图且 L2Sub 为全空间（亦可用 Preglue.proved.1）。两端取相同的图 $d_\ell$，粘合系数仍为常系数，管内插值与两外段都是常映射；故粘合算子也可逆。用真实的单周期 $L^2$ 内积。每个图都按其自身的 Banach 模型计算，截面等式以下均按代表元表述。

## 2. 在选定的一个 L 上放置辅助列

必要时先把阈值增加至至少 5。固定 $L=L_*$。只给第二段加一列，$n_1=0,n_2=1$。写粘合圆柱的轴向坐标为 $s$，第二段的轴向坐标为 $x=s+L$，并令 $u=-s=L-x$。按 FloerHoferOrientation.lean 第 287、321、329、377 行，第二段的截断因子为 $\chi(u)=\operatorname{smoothTransition}(u-1)$。令
$$\beta(u)=\operatorname{smoothTransition}(u+1),\quad
\gamma(u)=\operatorname{smoothTransition}(u-3),\quad E(u)=e^{-\lambda u}.$$
取任一相对于 $\omega(\cdot,J\cdot)$ 的常单位向量 $v$。定义第二段上的 $X(x)=\beta(u)(1-\gamma(u))E(u)v$ 和粘合段上的 $Y(s)=-\gamma(u)E(u)v$。前者紧支，后者在 $u\to+\infty$ 指数衰减，均在规定的源空间中。对这类剖面，$D=-(\partial_u+\lambda)$。由于 $\beta'$ 只在 $(-1,0)$ 有效，此处 $\chi=0$；$\gamma'$ 只在 $(3,4)$ 有效，此处 $\beta=\chi=1$。因此精确有
$$\chi(u)(DX)(s+L)=(DY)(s).$$
等式对完整的反线性形式成立，因为轴向分量决定形式。$DX$ 和 $DY$ 都是光滑紧支集。

记 $P X=\chi(u)X(s+L)$。交叉内积严格为负，
$$B=\langle PX,Y\rangle_{L^2}=-\int_3^4 (1-\gamma(u))\gamma(u)e^{-2\lambda u}\,du<0,\qquad C=\langle Y,Y\rangle_{L^2}>0.$$
取 $a=1/(2\sqrt{-B})$。第二段两端的辅助列分别为 $-aDX,-4aDX$，粘合段对应为 $-aDY,-4aDY$，均按实数线性延拓。任意此类稳定化的满射性来自未稳定化算子的可逆性。

## 3. 验证路径、常辅助列和 L3Data

沿参数 $\tau\in[0,1]$ 令 $c(\tau)=1+3\tau$。对两段和所有粘合段的模型，使用常几何、常权重、常 Banach 空间与常算子路径。在每个 FloerDataFamily 中取 $\Phi_\tau=c(\tau)I$、$\Psi_\tau=c(\tau)I$，源和靶的纤维传输同为该正数倍恒等。entry 和 exit 取恒等，entry' 和 exit' 取 $\tfrac14 I$。这些映射满足 FloerHoferOrientation.lean 第 153–224 行的所有代表元条件，特别是 $\Phi_1\,\mathrm{entry}'=\Psi_1\,\mathrm{exit}'=I$（分别作用在不同空间）。共轭算子为原算子，路径确实常值。纤维连续性来自常映射和连续标量；路径的两个中间端点复结构相同，常几何满足 FloerPathDeformGeom 的全部同步条件，且 gluedData 对所有 $\ell\ge L_*$ 都已给出。

在固定模型里 $U_1.L=0$，$U_2.L=-aDX$ **不随参数变化**，其两端物理辅助列就是上述两列，且 $U_2.R_{\rm supp}=L+5$ 足够。给定这个 $L$，令 L3Data 的模型列恒等于 $-aDY$。任一参数下物理代表元乘同一个 $c(\tau)$，故上面的微分等式给出 glued_rel。换任一代表元仍成立，因平移保持零测集，目标空间按几乎处处等价饱和。对于 match_zero/match_one 所量化的每个匹配稳定化，两段列由 Matches 固定，e_apply 固定辅助拼接，Λ_glued 和代表元唯一性强制第三列相同。两端 exit 分别为恒等及四分之一倍，正好恢复恒定模型列。

## 4. 正交投影异号，任何连续族都不可能存在

在端点 $b=a,4a$，用标准辅助内积。第一段核为零，第二段核由 $(1,bX)$ 生成，粘合段核由 $(1,bY)$ 生成。取实际正交投影到该直线作为 S.proj，作用于预粘合向量 $(1,bPX)$ 得
$$\kappa_b(0,(1,bX))=\frac{1+b^2B}{1+b^2C}(1,bY).$$
分子在两端分别为 $3/4,-3$，分母恒正。这两个正交投影与预粘合的复合在核上均为线性同构，满足 S.Glued。辅助坐标的标号由 Fin.append 固定，未手动翻转任何一张同构。

即使结论中的候选族 F 改选全部中间稳定化，第二段仍有连续非零核向量 $z_\tau=(1,D^{-1}(-F.L_2(\tau)1))$。取 $F.G(\tau)(0,z_\tau)$ 的唯一辅助坐标得到连续实函数。它不可能取零，因为第三段未稳定化算子单射，辅助坐标为零的核元必为零，与 $G$ 在核上单射矛盾。由两个端点公式与 entry、entry' 的定义，该函数一端正另一端负，违反介值定理。

## 建议

恢复 FloerGluingPathDeformFamilySplit.lean 第 141–159 行原有的量词顺序，在给出 $g,U_1,U_2$ 之后选择依赖它们的充分长颈阈值，在该阈值以上证明连续族。仅有几何阈值不能消除截断带内的辅助项。此例的辅助列随所选固定 $L$ 放置，故不否定父卡的“对固定列，充分长颈”版本。对修正后的版本仍需长颈分析证明；不得直接取 $L_{\rm ker}=g.L_{\rm geom}$，也不得调用旧的无正则性右逆陈述。

## 机器检查边界和复核入口

两份附件独立放入 scratch/ 做 LEAN 诊断。均由本次会话 74e3296c-ba06-484c-8a33-cb55e9d0b3de 在平台 Lean 4.16.0 验证。完整日志在该会话目录的 job-<UUID>.log。

- Obstruction.lean  SHA256 ad2bc3b23a195e57ae85e1eeb2bcb508294e589eccdefbc89f01216ae37f5d6c，作业 19cb68a6-13bc-47a4-9fb4-a22275a0acdf，PASSED，1578 字节日志，无警告。FixedNeck.sign_obstruction 直接量化原结构，允许在中间改换所有稳定化。projection_scalar 和 opposite_projections 核验正交标量公式和符号，cut_identity、pairing_density、pairing_vanish、pairing_neg 核验真实 floerCut 的微分恒等式和负交叉项。源码写 X=(β−γ)E，与上文相同，因为 βγ=γ。
- Torus.lean  SHA256 5fdf6c1b84107ecab3135db603d1f5c7a3b7198b93e24fc6cb7818113d50aa7e，作业 7670434a-e0c1-47f0-a705-713a11502227，PASSED，268626 字节日志，回放依赖有 692 行 warning，本文件无警告。复用了上述共享文件中有关环面与坐标的引理，另用 RotationSystem.exists、constOrbit_inj 和 constOrbit_operatorIndex_eq_zero 得 FixedNeckTorus.orbit_bijective，再由 torus_model 给出具体环面的可逆模型、匹配、端常光滑性和充分长颈的全 L² 预粘合图。
- 上列九项 #print axioms 均仅有 propext、Classical.choice、Quot.sound。两份诊断都不等同于正式验收。把标量剖面代入原结构、由这些代表元得到具体算子公式、粘合模型可逆性、缩放传输及匹配、实际端点投影的装配属于本文纸面核验，尚未在 Lean 内连成命题完整否定。没有修改原卡、目标或规格。
