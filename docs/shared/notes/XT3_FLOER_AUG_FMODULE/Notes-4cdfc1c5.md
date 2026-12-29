以下为本卡在验的 TeX 笔记草稿，所列 Lean 声明的通过状态见同目录 Progress-4cdfc1c5.md。

```tex
\section{增广虚拟上链与障碍复形的模结构}

对应声明为
\texttt{ImplicitAtlas.Full.FA.AugmentedCoherence.exists\_fmodules}。
本卡新增的辅助声明位于同一命名空间的 \texttt{FM} 中。
依据 Pardon, arXiv:1309.2370v6, \S 7.3，定义 7.3.1--7.3.3，
公式 (7.3.3)--(7.3.10)，以及定义 7.2.4 中角图册的相容性。
输入为带角图册的流范畴图、各纤维的有限指标及给定的增广数据，系数为任意交换环。

\paragraph{共同的中间复合}
记 $K_t=C^\bullet_{\rm vir}(X_t\ {\rm rel}\ \partial)^+$ 和
$B_t=C^\bullet_{\rm vir}(\partial X_t)^+$，均施加 $-\operatorname{vdim}(t)$
的移位。令 $u_t:B_t\to K_t$ 为增广箭头。
定义 7.3.2 的取面映射与乘积分别为 $f:K_X\to B_T$ 与
$p:K_X\otimes K_Y\to B_T$。每次连接两项操作都在中间插入 $u$。
\texttt{Compositions} 逐项表达乘积结合、两次取面、左因子取面与右因子取面四个等式。
若 $B_t\overset{a_t}{\longrightarrow} L_t\overset{b_t}{\longrightarrow}K_t$
复合为 $u_t$，则把每个输入先送入 $K$，把输出从 $B$ 送入 $L$ 即得
$L$ 的运算。相邻运算中的 $a$ 与 $b$ 复合为 $u$，故四式在 $L$ 上仍成立。
\texttt{factor} 分别用于 $L=K,B$。障碍复形取恒等中间箭头。
\texttt{compareTensor} 和 \texttt{compareAssociative} 将提升宇宙后传回的张量积
与按次数直和的具体张量积逐个纯张量比较，包含结合子。

\paragraph{两层图表}
外层为分层区间 $s\le t$，内层为有限指标子集区间 $I\subseteq J$。
乘积在每一层都先用 Eilenberg--Zilber 洗牌，再取分量映射的全复形并重编指标。
\texttt{ezTriple} 用洗牌结合性把两条路径归约为各区间上的结合律；
混合方块用 \texttt{ActObs.prod\_square}，两次取面用重编指标的复合公式。
\texttt{GrowDiag} 中的 \texttt{growD\_eq} 从 (4.2.14) 的实际传输、
插入闭循环、扩张三步推出内层图表表示。
面与乘积的像都有正余维，故在每个末端区间上，边界箭头是相对复形的恒等传输。
\texttt{facHEq} 和 \texttt{prdHEq} 只在该非顶层条件下识别输出复形。

\paragraph{移位与符号}
设外移位 $a=-\operatorname{vdim}(X)$、内移位 $b=\operatorname{codim}(s)$，
第二因子的内移位为 $b'$、原始次数为 $j$。
取面时 $a$ 减一且 $b$ 加一，乘积时总移位 $a+b$ 可加。
两次张量移位和指定的乘积符号的总指数为
\[
 a(j+b')+bj-ab'=(a+b)j.
\]
\texttt{Degree.paired} 与 \texttt{Degree.ptriple} 因而把外层四式转回原始区间映射，
不更改原数据中的符号。

\paragraph{区间分量}
在扭曲链坐标上，加入新障碍方向是乘以这些方向的固定基本循环。
两次加入时，新指标分成两块；先乘积再加入和先加入再乘积时，
沿角图册给出的指标嵌入比较相应分块。
\texttt{doubleBlocks}、\texttt{ProdNatural.compareBlocks} 与
\texttt{tripleBlocks} 分别处理两次扩张、混合方块和三重乘积。
维数为 $d$、障碍秩为 $r$ 的左因子与维数 $d'$、次数 $j$ 的右因子
在该坐标下的符号指数为 $(d+r)j+rd'$。
若左边先增加秩 $e$，右侧链次数为 $q$、障碍秩为 $r'$，
交换新块带来的指数为 $(q+r')e$。
代入 $j=d'+r'-q$，两种表示的指数差为偶数。
这里同时比较了障碍向量、旧坐标的时间参数、新坐标的零时间和底层图坐标；
最后一项使用取面与乘积的三个方块和结合律。
原始链次数为负的分量为零，任何一步均不需要选取非零生成元。

\paragraph{四律的对应声明}
下表从每个角图册分量沿内层、外层图表向上读，最后一列给出障碍复形的平行比较。
\begin{center}
\begin{tabular}{lllll}
关系 & 图册分量 & 内层 & 外层 & 障碍复形\\
结合 & \texttt{tripleCell} & \texttt{tripleCore} & \texttt{vtriple} & \texttt{tripleProd}\\
两次取面 & \texttt{ffCell} & \texttt{ffCore} & \texttt{vff} & \texttt{obsFaceFace}\\
左取面 & \texttt{leftCell} & \texttt{leftCore} & \texttt{vleft} & \texttt{leftSquare}\\
右取面 & \texttt{rightCell} & \texttt{rightCore} & \texttt{vright} & \texttt{rightSquare}
\end{tabular}
\end{center}
\texttt{raw} 汇合内层各式，\texttt{layers} 通过两次移位将其用于外层，并用
\texttt{normalized} 还原原始全复形上的运算。

\paragraph{装配与范围}
\texttt{obstruction} 对固定循环构成的障碍图表验证同样四式。
\texttt{assemble} 用已给出的取面和乘积相容数据构造边界态射及
(7.3.10) 中的 $s_*$，并逐个对象核对两种指定结构、余纤维性、支撑包含和有限分层。
支撑外的分量为零，因此空支撑与零环也在结论内。
障碍复形的各次数为自由模，故在这里逐次投射。支撑由取面和乘积闭包生成，使用最小性给出包含关系，再把障碍分层嵌入原始有限分层。
本声明只处理上述模结构、态射及其指定性质，不推出额外的拟同构或群作用。
```
