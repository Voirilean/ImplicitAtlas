# Pardon 的 Virtual Fundamental Cycle：Lean 形式化路线图

## 目标与总体策略

现有项目已经完成一个有限维、无边界、紧致 Hausdorff 第二可数定向流形上的
perturbation--regularization VFC：

-   (B)：紧致、Hausdorff、第二可数、无边界的 (C\^`\infty`{=tex})
    定向实 (n) 维流形；
-   (E`\to `{=tex}B)：秩 (r) 的定向光滑实向量丛；
-   (s)：光滑截面；
-   (S=s\^{-1}(0))，允许 (S=`\varnothing`{=tex})；
-   虚维数 (d=n-r)；
-   同调系数为 (`\mathbb `{=tex}Q)，使用 Mathlib 的奇异同调链复形；
-   VFC 不是直接取 (H_d(B;`\mathbb `{=tex}Q))
    中的类，而是定义为所有包含 (S) 的开邻域上的相容类： \[
    `\operatorname{LocalClass}`{=tex}*d(S) =
    `\varprojlim`{=tex}*{S`\subseteq `{=tex}W`\subseteq `{=tex}B}
    H_d(W;`\mathbb `{=tex}Q). \]
-   再通过环境映射得到 (H_d(B;`\mathbb `{=tex}Q)) 中的 ambient class。

建议保留这一实现，不推倒重写。下一阶段的目标是：让一般的多 chart
几何数据产生一个全局 virtual class，并证明它在 section-generated
的特殊情形下恢复现有的 perturbation VFC。

总体路线：

\[ `\text{Implicit Atlas}`{=tex} `\longrightarrow`{=tex}
`\text{Pardon Virtual Cochain Complex}`{=tex} `\longrightarrow`{=tex}
`\text{Pardon VFC}`{=tex} `\longrightarrow`{=tex}
`\text{Steenrod refinement}`{=tex} `\longrightarrow`{=tex}
`\text{Neighborhood comparison}`{=tex}. \]

其中 `Virtual Cochain Complex` 是整个代数构造的核心。

------------------------------------------------------------------------

## 1. 先区分三种同调输出

不要将现有 `LocalClass` 直接定义成 Pardon 的 Steenrod
homology。它们应当是不同的对象，并通过比较映射联系。

### 1.1 现有的 neighborhood class

\[ L_d(S;B) =
`\varprojlim`{=tex}\_{S`\subseteq `{=tex}W`\subseteq `{=tex}B}
H_d(W;`\mathbb `{=tex}Q). \]

它是由环境邻域系统定义的局部支撑型同调模型。可以研究它与 Čech homology
或其他局部同调理论的关系，但不应未经证明就把它等同于 Steenrod homology。

### 1.2 Pardon 的 cohomological VFC

Pardon 的基本构造可表达为一个泛函：

\[ `\operatorname{VFC}`{=tex}*{A} `\in`{=tex}
`\operatorname{Hom}`{=tex}*{`\mathbb `{=tex}Q}
`\bigl`{=tex}(`\check `{=tex}H\^d(X;`\mathfrak `{=tex}o_X),`\mathbb `{=tex}Q`\bigr`{=tex}),
\]

其中 (A) 是 implicit atlas，(`\mathfrak `{=tex}o_X) 是 virtual
orientation sheaf。

### 1.3 Steenrod homology refinement

在适当条件下，Pardon 进一步将 VFC 解释为 Steenrod homology 中的类：

\[ \[X\]\^{`\mathrm{vir}`{=tex}} `\in`{=tex}
`\overline `{=tex}H_d(X;`\mathfrak `{=tex}o_X\^`\vee`{=tex}). \]

这与 Čech cohomology 的对偶存在关系，但从 Steenrod homology 到
neighborhood inverse-limit homology 的映射一般不应预设为同构。

### 1.4 建议的比较结构

\[ `\text{Pardon VFC}`{=tex} `\longrightarrow`{=tex}
`\text{Steenrod VFC}`{=tex} `\longrightarrow`{=tex}
`\text{Neighborhood shadow}`{=tex} `\longrightarrow`{=tex}
`\operatorname{LocalClass}`{=tex}\_d(S). \]

这些箭头应作为独立的自然比较映射和定理来构造；不要把它们直接写成定义上的相等。

------------------------------------------------------------------------

## 2. 最自然的起点：Section-generated implicit atlas

Pardon §5.3 的 section-generated implicit atlas
与现有输入高度吻合。建议先形式化这一特殊情形，再抽象到一般 implicit
atlas。

给定：

\[ s:B`\to `{=tex}E,`\qquad `{=tex}S=s\^{-1}(0) \]

且 (S) 紧致。

### 2.1 Thickening data

对每个有限指标 (`\alpha`{=tex})，选择：

\[
`\alpha`{=tex}=(V\_`\alpha`{=tex},F\_`\alpha`{=tex},`\lambda`{=tex}\_`\alpha`{=tex}),
\]

其中：

-   (V\_`\alpha`{=tex}`\subseteq `{=tex}B) 是开集；
-   (F\_`\alpha`{=tex}) 是有限维实向量空间；
-   (`\lambda`{=tex}*`\alpha`{=tex}:F*`\alpha`{=tex}`\times `{=tex}V\_`\alpha`{=tex}`\to `{=tex}E\|*{V*`\alpha`{=tex}})
    是光滑向量丛映射，且对 (F\_`\alpha`{=tex}) 线性。

注意 (F\_`\alpha`{=tex}) 是 obstruction direction，不是原向量丛 (E)。

对有限集合 (I)，令：

\[ F_I=`\bigoplus`{=tex}*{`\alpha`{=tex}`\in `{=tex}I}F*`\alpha`{=tex}.
\]

定义 thickened space：

\[ X_I= `\left`{=tex}{
(x,(e\_`\alpha`{=tex})*{`\alpha`{=tex}`\in `{=tex}I})
 `\middle`{=tex}\|\
x`\in`{=tex}`\bigcap`{=tex}*{`\alpha`{=tex}`\in `{=tex}I}V\_`\alpha`{=tex},`\quad`{=tex}
s(x)+`\sum`{=tex}*{`\alpha`{=tex}`\in `{=tex}I}`\lambda`{=tex}*`\alpha`{=tex}(x,e\_`\alpha`{=tex})=0
`\right`{=tex}}. \]

特别地：

\[ X\_`\varnothing`{=tex}=S. \]

Kuranishi map 是坐标投影：

\[ s\_`\alpha`{=tex}:X_I`\to `{=tex}F\_`\alpha`{=tex},`\qquad`{=tex}
s\_`\alpha`{=tex}(x,(e\_`\beta`{=tex}))=e\_`\alpha`{=tex}. \]

对于 (I`\subseteq `{=tex}J)，footprint map 由忘记 (J`\setminus `{=tex}I)
中的 obstruction coordinates 给出。

### 2.2 Regular locus

令：

\[ F_I\^{`\mathrm{eq}`{=tex}}(x,e) =
s(x)+`\sum`{=tex}*{`\alpha`{=tex}`\in `{=tex}I}`\lambda`{=tex}*`\alpha`{=tex}(x,e\_`\alpha`{=tex}).
\]

定义 regular locus 为其线性化满射的点：

\[ X_I\^{`\mathrm{reg}`{=tex}} = {(x,e)`\in `{=tex}X_I: D
F_I\^{`\mathrm{eq}`{=tex}}(x,e)`\text{ surjective}`{=tex}}. \]

在局部平凡化下，线性化为：

\[ T_xB`\oplus `{=tex}F_I`\to `{=tex}E_x, \]

\[ (v,(f\_`\alpha`{=tex})) `\mapsto`{=tex} ds_x(v)+
`\sum`{=tex}*{`\alpha`{=tex}`\in `{=tex}I} `\left`{=tex}(
d`\lambda`{=tex}*`\alpha`{=tex}(x,e\_`\alpha`{=tex})(v)
+`\lambda`{=tex}*`\alpha`{=tex}(x,f*`\alpha`{=tex}) `\right`{=tex}). \]

需要证明：

1.  regular locus 是开集；
2.  regular locus 具有预期维数 (d+`\dim `{=tex}F_I) 的光滑结构；
3.  相应坐标投影满足 submersion 条件；
4.  footprint maps 满足 Pardon 的 compatibility axioms。

### 2.3 有限 section-generated atlas 存在性

关键线性代数条件是：

\[
`\operatorname{im}`{=tex}(ds_x)+`\operatorname{im}`{=tex}(`\lambda`{=tex}\_x)=E_x.
\]

在每个 (x`\in `{=tex}S) 处，选择 cokernel 的有限维补空间并局部延拓为光滑
obstruction data。利用满射性的开性和 (S) 的紧致性，提取有限覆盖。

建议将以下定理作为第一个正式里程碑：

\[ `\boxed{
\text{Every compact zero locus of a smooth section}
\Longrightarrow
\text{a finite section-generated implicit atlas}.
}`{=tex} \]

然后证明这个 atlas 的 Pardon VFC 与现有 perturbation VFC 相容。

------------------------------------------------------------------------

## 3. 顶层架构

将项目分成三个核心层次和一个比较层。

### I. Geometric input layer

-   Smooth manifolds and vector bundles；
-   Section-generated implicit atlases；
-   Abstract implicit atlases；
-   Footprints、regular loci、coordinate data；
-   Finite groups and equivariance（初版可令群平凡）。

### II. Algebraic VFC layer

-   Relative singular chain complexes；
-   Chain maps and chain homotopies；
-   Mapping cones；
-   Finite-poset homotopy colimits；
-   Homotopy (`\mathcal `{=tex}K)-presheaves；
-   Pure homotopy (`\mathcal `{=tex}K)-sheaves；
-   Čech cohomology。

### III. Virtual fundamental class layer

-   Deformation to the normal cone；
-   Partial virtual complexes；
-   Global virtual cochain complex；
-   Virtual orientation sheaf；
-   Čech cohomology identification；
-   Pardon VFC functional；
-   Steenrod homology refinement。

### IV. Comparison and applications

-   Steenrod-to-neighborhood comparison；
-   Pardon VFC to `LocalClass`；
-   Section-generated comparison；
-   Perturbation VFC comparison；
-   Ambient class comparison；
-   Later: stratifications、flow categories、Floer and Gromov--Witten
    applications。

------------------------------------------------------------------------

## 4. 建议的 Lean 模块组织

``` text
VirtualGeometry/
  Homology/
    SingularChain
    RelativeChain
    ChainMap
    ChainHomotopy
    Homology
    EilenbergZilber

  ImplicitAtlas/
    Indexing
    Basic
    Footprints
    RegularLocus
    Compatibility
    FiniteSubatlas
    Orientation
    SectionGenerated

  Pardon/
    Geometry/
      DeformationToNormalCone
      DNCMaps
      CompactSupport
      EquivariantSpaces

    Algebra/
      HomotopyDiagram
      HomotopyColimit
      KPresheaf
      HomotopyKSheaf
      PureHomotopyKSheaf
      CechCohomology

    VFC/
      PartialVirtualComplex
      VirtualCochainComplex
      VirtualOrientationSheaf
      VirtualCohomology
      VirtualFundamentalClass
      SubatlasIndependence
      CobordismInvariance

    Steenrod/
      FinitePartitions
      Nerve
      InverseSystem
      DerivedInverseLimit
      SteenrodChainComplex
      SteenrodVFC

  Comparison/
    SteenrodToNeighborhood
    PardonToLocalClass
    SectionGeneratedComparison
    PerturbationComparison
    AmbientComparison
```

### 4.1 ImplicitAtlas.Basic

建议以有限指标类型和 `Finset Index` 表示 obstruction data。将一般
topological implicit atlas 与 smooth implicit atlas 分开：

``` lean
structure ImplicitAtlas ...
structure SmoothImplicitAtlas extends ImplicitAtlas ...
```

抽象 VFC machinery 应尽量只依赖 topological implicit
atlas，不应无必要地依赖 `ContMDiffMap`。

同时预留有限群作用：

\[
`\Gamma`{=tex}*I=`\prod`{=tex}*{`\alpha`{=tex}`\in `{=tex}I}`\Gamma`{=tex}\_`\alpha`{=tex}.
\]

初版可假设所有群平凡，但不要把 API 设计成永远只能处理 trivial isotropy。

### 4.2 RelativeChain

Pardon 需要链级的 relative complexes：

\[ C\_`\bullet`{=tex}(Y,Y`\setminus `{=tex}Z) =
`\operatorname{coker}`{=tex}
`\bigl`{=tex}(C\_`\bullet`{=tex}(Y`\setminus `{=tex}Z)`\to `{=tex}C\_`\bullet`{=tex}(Y)`\bigr`{=tex}).
\]

建议封装：

``` lean
def SingularChainComplex
    (X : TopCat) : ChainComplex ℚ ℕ := ...

def RelativeSingularChainComplex
    (X : TopCat) (A : Set X) : ChainComplex ℚ ℕ := ...
```

实际实现应统一处理整数分次、chain shift、relative maps、mapping cones 和
chain homotopies。

保留现有 simplicial singular-chain pipeline；Pardon 的构造特别重视
Eilenberg--Zilber maps 的链级相容性。

### 4.3 DeformationToNormalCone

对 (I`\subseteq `{=tex}J`\subseteq `{=tex}A)，构造 Pardon 的空间
(X\_{I,J,A})，其元素包含 obstruction coordinates、参数 (t) 和 regular
thickened point，并满足相应的方程：

\[ t\_`\alpha=0`{=tex}`\quad`{=tex}(`\alpha`{=tex}`\notin `{=tex}I), \]

\[
s\_`\alpha`{=tex}(x)=t\_`\alpha `{=tex}e\_`\alpha`{=tex}`\quad`{=tex}(`\alpha`{=tex}`\in `{=tex}J).
\]

再定义 (X\^K\_{I,J,A})，即 (e=0) 且 footprint 落在 compact subset
(K`\subseteq `{=tex}X) 的部分。

需要证明：

-   定义良好；
-   canonical maps；
-   composition laws；
-   equivariance；
-   对 compact subset 的单调性。

### 4.4 HomotopyColimit

建议将 Pardon Appendix A.7 的有限 poset homotopy colimit
做成独立、可复用的 library。

对有限 poset 上的 homotopy diagram (A\^`\bullet`{=tex}\_{s,t})，其 chain
complex 可写成：

\[ `\operatorname{hocolim}`{=tex}*{s`\le `{=tex}t}
A\^`\bullet`{=tex}*{s,t} = `\bigoplus`{=tex}*{p`\ge0`{=tex}}
`\bigoplus`{=tex}*{s_0\<`\cdots`{=tex}\<s_p}
A\^{`\bullet`{=tex}+p}\_{s_0,s_p}. \]

需要证明：

1.  终对象条件下的 quasi-isomorphism 结果；
2.  hocolim 保持 levelwise quasi-isomorphisms；
3.  hocolim 与 tensor products 的相容性。

初版使用有限直和和显式 differential，不必一开始引入完整 derived category
machinery。

### 4.5 HomotopyKSheaf

不要简单地将其等同于 Mathlib 的普通 `Sheaf`。

Pardon 使用 compact subsets 上的 (`\mathcal `{=tex}K)-presheaves：

\[ K`\longmapsto`{=tex}`\mathcal `{=tex}F\^`\bullet`{=tex}(K). \]

建议独立定义：

``` lean
structure KPresheaf (X : Type*) where
  obj : CompactSubsets X → ChainComplex ℚ ℤ
  map : ...
  map_id : ...
  map_comp : ...

structure HomotopyKSheaf extends KPresheaf where
  descent : ...

structure PureHomotopyKSheaf extends HomotopyKSheaf where
  stalkCondition : ...
  weakVanishing : ...
```

核心目标：

\[ `\mathcal `{=tex}F\^`\bullet`{=tex}`\text{ pure}`{=tex}
`\implies`{=tex}
H^`\bullet`{=tex}(`\mathcal `{=tex}F^`\bullet`{=tex}(X)) `\cong`{=tex}
`\check `{=tex}H^`\bullet`{=tex}(X;H^0`\mathcal `{=tex}F\^`\bullet`{=tex}).
\]

这一步是 virtual cochain complex 与 Čech cohomology 联系起来的关键。

------------------------------------------------------------------------

## 5. Virtual cochain complex 与 Pardon VFC

对 finite implicit atlas (A)，先构造 partial complex：

\[ C\^`\bullet`{=tex}*{`\mathrm{vir}`{=tex}}(K;A)*{IJ} =
C\_{d+`\dim `{=tex}F_A-`\bullet`{=tex}} `\left`{=tex}( X\_{I,J,A},
X\_{I,J,A}`\setminus `{=tex}X\^K\_{I,J,A}; `\mathbb `{=tex}Q
`\right`{=tex}), \]

初版假设无边界、trivial isotropy 和 globally oriented，因此 orientation
coefficients 暂时简化为常值 (`\mathbb `{=tex}Q)。

然后通过 finite-poset homotopy colimit 得到：

\[ C\^`\bullet`{=tex}*{`\mathrm{vir}`{=tex}}(K;A) =
`\operatorname{hocolim}`{=tex}*{I`\subseteq `{=tex}J`\subseteq `{=tex}A}
C\^`\bullet`{=tex}*{`\mathrm{vir}`{=tex}}(K;A)*{IJ}. \]

接下来证明它构成 pure homotopy (`\mathcal `{=tex}K)-sheaf，并得到：

\[ H\^`\bullet`{=tex}\_{`\mathrm{vir}`{=tex}}(X;A) `\cong`{=tex}
`\check `{=tex}H\^`\bullet`{=tex}(X;`\mathfrak `{=tex}o_X). \]

在 globally oriented 的特殊情形：

\[ `\mathfrak `{=tex}o_X`\cong`{=tex}`\underline{\mathbb Q}`{=tex}. \]

再构造 chain map：

\[ s\_\*: C\_{`\mathrm{vir}`{=tex}}\^{d+`\bullet`{=tex}}(X;A)
`\longrightarrow`{=tex} C\_{-`\bullet`{=tex}}(F_A). \]

利用 obstruction space 的 canonical orientation class，得到：

\[ `\boxed{
[X]^{\mathrm{vir}}_A
\in
\operatorname{Hom}_{\mathbb Q}
\bigl(\check H^d(X;\mathfrak o_X),\mathbb Q\bigr).
}`{=tex} \]

必须证明：

-   finite subatlas independence；
-   shrinking invariance；
-   disjoint union compatibility；
-   product compatibility；
-   cobordism invariance；
-   boundary compatibility。

其中 subatlas independence 需要证明扩充 obstruction spaces 后，virtual
cochain complex 与 (s\_\*) 一起相容，而不只是两个复形 quasi-isomorphic。

------------------------------------------------------------------------

## 6. Steenrod homology：作为独立的后续模块

完成 cohomological VFC 后，再处理 Pardon §5.4。

对有限 partition：

\[ X=`\bigsqcup`{=tex}\_{i=1}\^n E_i \]

构造 nerve：

\[ N(X;{`\overline `{=tex}E_i}). \]

Refinement 给出 simplicial maps，形成 inverse system。然后构造：

\[ `\overline `{=tex}C\_`\bullet`{=tex}(X) =
R`\varprojlim`{=tex}*{`\mathcal `{=tex}P}
C*`\bullet`{=tex}(N(X;`\mathcal `{=tex}P)). \]

重要的是：

\[ R`\varprojlim`{=tex}`\neq`{=tex}`\varprojlim`{=tex} \]

一般不能用普通 inverse limit 代替 derived inverse limit。

建议顺序：

1.  有限 partitions；
2.  nerve；
3.  refinement maps；
4.  inverse system；
5.  适用于该有限覆盖系统的 derived inverse limit 模型；
6.  与 derived Hom 的比较；
7.  Steenrod VFC。

目标之一是建立适当的 derived duality：

\[
`\overline `{=tex}C\_`\bullet`{=tex}(X;`\mathfrak `{=tex}o_X\^`\vee`{=tex})
`\simeq`{=tex} R`\operatorname{Hom}`{=tex}\_{D(`\mathbb `{=tex}Q)}
`\left`{=tex}(
`\check `{=tex}C\^`\bullet`{=tex}(X;`\mathfrak `{=tex}o_X),`\mathbb `{=tex}Q
`\right`{=tex}). \]

不要一开始就形式化完整 derived category
theory；先实现论文实际使用的子理论。

------------------------------------------------------------------------

## 7. 与现有 LocalClass 的比较

这是整个项目最有价值的 comparison theorem。

现有对象：

\[ L_d(S;B) =
`\varprojlim`{=tex}\_{S`\subseteq `{=tex}W}H_d(W;`\mathbb `{=tex}Q). \]

建议构造自然比较映射：

\[ `\operatorname{neighborhoodShadow}`{=tex}:
`\overline `{=tex}H_d(S;`\mathfrak `{=tex}o_S\^`\vee`{=tex})
`\longrightarrow`{=tex} L_d(S;B), \]

具体定义需要从 Steenrod homology 到 neighborhood homology
的自然映射推出，不能预设为同构。

对于 section-generated atlas，证明：

\[ `\boxed{
\operatorname{neighborhoodShadow}
\bigl([S]^{\mathrm{vir}}_{\mathrm{Pardon}}\bigr)
=
[S]^{\mathrm{vir}}_{\mathrm{perturbation}}.
}`{=tex} \]

证明策略：

1.  对每个开邻域 (W`\supseteq `{=tex}S)，限制原始 section；
2.  使用 Pardon 的 section-generated VFC 描述；
3.  将其与 transverse perturbation VFC 对应；
4.  验证等式与所有邻域包含映射相容；
5.  得到 inverse-limit 中的相等。

建议保留以下独立定理：

-   `pardonVFC_eq_dualCech`
-   `pardonSteenrod_eq_derivedDual`
-   `pardonShadow_eq_localClass`
-   `pardonAmbient_eq_ambient`

最后一个定理是重要的 regression
theorem：它表明新理论在已有有限维情形下恢复原来的结果。

------------------------------------------------------------------------

## 8. 后续扩展：Pardon 论文其余部分

  论文部分        形式化内容                       主要依赖
  --------------- -------------------------------- ------------------------------------
  §3              Implicit atlases                 几何基础
  §4              VFC package                      DNC、chains、K-sheaves
  §5              VFC 和 Steenrod lift             VFC package、derived inverse limit
  §6              Stratifications、products        §3--5、Eilenberg--Zilber
  §7              Flow categories                  §4--6、homotopy algebra
  §8              (S\^1)-localization              equivariant homology
  §9              Gromov--Witten applications      stable map geometry、gluing
  §10             Hamiltonian Floer applications   Floer moduli spaces、gluing
  Appendix B--C   Gluing analysis                  Banach analysis、Fredholm theory

其中 §7 的 flow category 是重要的长期目标。它要求不同 moduli spaces 的
virtual chains 具有 coherent compatibility，最终导出 (d\^2=0) 以及更高的
homotopy identities。

------------------------------------------------------------------------

## 9. 建议的实际阶段路线

### Stage 0 --- Stabilize existing VFC

-   将现有 20k LOC 封装为独立 library；
-   整理 singular chains、dimension shifts 和 orientation conventions；
-   建立 ambient class 的自然性定理。

### Stage 1 --- Section-generated implicit atlas

-   Thickening data；
-   Thickened spaces；
-   Kuranishi maps；
-   Regular loci；
-   Footprints；
-   Compatibility；
-   Finite subatlas existence。

验收：形式化 Pardon §5.3.1 的 section-generated atlas 构造。

### Stage 2 --- Abstract finite implicit atlas

-   General finite index type；
-   Trivial isotropy；
-   Footprint systems；
-   Orientation data；
-   Subatlas and shrinking。

验收：section-generated atlas 成为一般 implicit atlas 的实例。

### Stage 3 --- Chain-level machinery

-   Relative singular chains；
-   Mapping cones；
-   Eilenberg--Zilber；
-   Chain homotopies；
-   Finite-poset homotopy colimits。

验收：形式化 Pardon §2.3.4 的 two-chart construction。

### Stage 4 --- Deformation to normal cone

-   (X\_{I,J,A})；
-   (X\^K\_{I,J,A})；
-   Partial virtual complexes；
-   Structure maps；
-   Global homotopy colimit。

验收：一般有限 implicit atlas 的 `VirtualCochainComplex` 定义。

### Stage 5 --- Homotopy (`\mathcal `{=tex}K)-sheaf theory

-   K-presheaves；
-   Homotopy K-sheaves；
-   Purity；
-   Virtual orientation sheaf；
-   Čech cohomology identification。

验收：

\[ H\^`\bullet`{=tex}\_{`\mathrm{vir}`{=tex}}(X;A) `\cong`{=tex}
`\check `{=tex}H\^`\bullet`{=tex}(X;`\mathfrak `{=tex}o_X). \]

### Stage 6 --- Pardon VFC

-   Chain-level (s\_\*)；
-   VFC functional；
-   Subatlas independence；
-   Shrinking invariance；
-   Cobordism invariance；
-   Boundary formula。

验收：完成 §3--5 的主要 VFC package。

### Stage 7 --- Steenrod refinement

-   Finite partitions；
-   Nerves；
-   Derived inverse limit；
-   Derived duality；
-   Steenrod VFC。

验收：形式化 §5.4。

### Stage 8 --- Comparison with existing VFC

-   Steenrod-to-neighborhood map；
-   Section-generated comparison；
-   Perturbation comparison；
-   Ambient comparison。

验收：

\[ `\operatorname{PardonVFC}`{=tex} `\longrightarrow`{=tex}
`\operatorname{LocalClass}`{=tex} =
`\operatorname{PerturbationVFC}`{=tex}. \]

### Stage 9 --- Advanced applications

-   Stratifications；
-   Products；
-   Flow categories；
-   (A\_`\infty`{=tex})-relations；
-   (S\^1)-localization；
-   Gromov--Witten and Floer applications。

------------------------------------------------------------------------

## 10. 三个重要的技术决策

### 10.1 使用整数分次

虚维数：

\[ d=`\dim `{=tex}B-`\operatorname{rank}`{=tex}E \]

可能为负数。新 library 的核心接口应考虑整数分次，避免将 virtual
dimension 限制为自然数。

### 10.2 Orientation local systems

不要将 globally oriented 当成一般 implicit atlas 的必要条件。

一般情形应处理：

\[ `\mathfrak `{=tex}o_X. \]

初版可以通过 trivialization 简化为常值 (`\mathbb `{=tex}Q)，但 API
应允许之后加入 determinant lines、orientation isomorphisms 和 gluing
orientation formulas。

### 10.3 几何系数与同调系数分离

Obstruction spaces 是有限维实向量空间；chain complexes 使用
(`\mathbb `{=tex}Q)-modules。不要将两者混为一谈。

有限群作用也建议预留接口，初版令所有群平凡，完成基础 VFC 后再加入
equivariant chains 和 invariant complexes。

------------------------------------------------------------------------

## 11. 最值得先完成的三个定理

**第一：Section-generated atlas theorem**

对任意紧致零点集的光滑向量丛截面，构造有限 Pardon implicit atlas。

**第二：Two-chart virtual cochain theorem**

对两个 charts 构造 chain-level virtual cochain
complex，并证明其正确性。这是检验现有 homological infrastructure
的关键实验。

**第三：Pure homotopy K-sheaf theorem**

证明 virtual cochain complex 的 cohomology 计算 Čech cohomology：

\[ H\^`\bullet`{=tex}\_{`\mathrm{vir}`{=tex}}(X;A) `\cong`{=tex}
`\check `{=tex}H\^`\bullet`{=tex}(X;`\mathfrak `{=tex}o_X). \]

这三个目标构成一个合理的第一阶段。

------------------------------------------------------------------------

## 12. 最终建议

建议将现有 perturbation VFC library 定位为 Pardon theory 的独立
comparison model，而不是将它改造成 Pardon theory 的基础实现。

这样项目可以回答两个有独立数学意义的问题：

1.  Pardon 的代数方法能否在 Lean 中完整构造 virtual fundamental class？
2.  在传统有限维正则化情形下，它是否严格恢复
    perturbation--regularization 所构造的 virtual class？

第二个问题尤其重要：它为新理论提供了一个已经独立实现、可以机器验证的数学基准。

第一阶段不必承诺形式化整篇论文。建议先完成 section-generated
atlas、two-chart construction 和 pure homotopy
(`\mathcal `{=tex}K)-sheaf theorem，再根据实际遇到的 API
和证明成本调整后续预算。

## 参考文献

-   John Pardon, *An Algebraic Approach to Virtual Fundamental Cycles on
    Moduli Spaces of Pseudo-holomorphic Curves*, Geometry & Topology 20
    (2016), 779--1034.
-   重点章节：§2.3.4、§3、§4、§5，Appendix A。
-   后续扩展：§6--§10，Appendix B--C。
