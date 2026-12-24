# PRC02A · 几何曲线图谱（GeometricCurveAtlas）参考文献索引

卡片：`implicit-atlas:PRC02A`（Pardon §9.1–9.2，Def. 9.2.1 (iv)，脚注 31–32，(B.1.3)）。
本索引说明拆卡 `PRC02A → PRC02A1 / PRC02A2 / PRC02A4 → PRC02A3` 所依据的文献与具体段落。

## 1. 主论文（已有）

- `docs/shared/papers/Pardon-1309.2370-ImplicitAtlas.pdf` — R. Pardon, *Implicit atlases and virtual fundamental cycles*, arXiv:1309.2370v6.
  - §9.1（pp. 94–96）：`M̄_{g,n}` 与万有曲线 `C̄_{g,n}` 的陈述；Def. 9.1.1 把 `M̄_{g,n}` 定义为紧复解析 orbifold，`C̄_{g,n}` 为其上的复解析万有曲线。
  - §9.2（pp. 96–99）：Def. 9.2.1 (iv) 要求在 `M̄_{g,n}` 每点有复解析图卡 `B_α/Γ_α` 及其上的万有曲线；脚注 31 允许稳定子群无效（ineffective）作用；脚注 32 要求图卡的实际纤维就是稳定曲线本身。
  - (B.1.3)：nodal family 的拉回与等变提升（即 `CurvePatch.compatible` 的解析对应物）。

## 2. 新上传：复解析构造的权威来源

- `docs/shared/papers/Deligne-Mumford-1969-IrreducibilityCurves.pdf` — P. Deligne, D. Mumford, *The irreducibility of the space of curves of given genus*, Publ. Math. IHÉS 36 (1969) 75–109（Numdam `PMIHES_1969__36__75_0`，出版页码 = PDF 页码 + 74）。
  - §1 Lemma (1.3)（p. 79–80）：nodal 曲线 `X` 满足 `Ext²(Ω_X, O_X) = 0`，形变无障碍；给出 `N = dim Ext¹(Ω_X, O_X)` 维的 versal 形式形变，任何形变都由它诱导，一阶诱导唯一。
  - §1 Lemma (1.4)（p. 80–81）：`X` 稳定 ⇒ `Ext⁰(Ω_X, O_X) = 0` ⇒ versal 形变是万有的（诱导态射唯一）。
  - §1 Prop. (1.5)（p. 81–82）：整体 versal 基底到各节点局部 versal 基底乘积的形式光滑性；节点局部形变 `O[[u,v,t]]/(uv − t)`。
  - §1 pp. 82–83：与三典数嵌入稳定曲线的 Hilbert 概形 `H_g` 的关系，`PGL(5g−6)` 在 `x` 处的稳定子群有限且既约。
  - §4（pp. 97–108）：`M̄_g` 的 properness（stack 意义）与不可约性——紧性陈述 `coarseTopologyCompact` 的代数几何来源。
  - **PRC02A1 `versalCurvePatch`** 对应 Lemma (1.3)、(1.4)、Prop. (1.5) 加上解析化（解析 versal 族 = Kuranishi 族）以及 Pardon (B.1.3) 的局部拉回 / 提升性质；**PRC02A2 `coarseTopologyCompact`** 对应 §4 properness ⇒ `M̄_{g,n}` 紧、Hausdorff、第二可数。
- `docs/shared/papers/Gupta-1311.4933-TeichmillerDisks.pdf` — S. Gupta, *On the asymptotic behavior of complex earthquakes and Teichmüller disks*, arXiv:1311.4933v1。
  - §2：以 plumbing 构造打开节点的解析形变（`uv = t` 型参数化），是 PRC02A1 在节点处构造 `CurvePatch` 时最直接的解析参考。

## 3. 对应的 Lean 契约

- `src/ImplicitAtlas/Specs/Full/DM/GeometricCurveAtlas.lean`（本拆卡的 `specFiles`）：`pointedTopology`、`VersalPatch`、`structure GeometricCurveAtlas`。粗拓扑直接复用 `ImplicitAtlas.Full.WT.dmTopology`（`src/ImplicitAtlas/Specs/Full/WT/StableInput.lean:38`，使所有全纯图卡分类映射连续的最细拓扑）。
- 子卡目标：
  - PRC02A1 `versalCurvePatch (g n) (hg : stableRange g n) (A : StableMarked g n) : ∃ P b, VersalPatch P ∧ Nonempty (MarkedCurve.Iso (P.obj b).val A.val)`
  - PRC02A2 `coarseTopologyCompact (g n) (hg) : CompactSpace/StableClasses ∧ T2Space ∧ SecondCountableTopology`（关于 `WT.dmTopology`）
  - PRC02A4 `pointedCoarseTopology (g n) (hg)`：`PointedClasses` 关于 `pointedTopology` 的同样三条
  - PRC02A3（汇点）`geometricCurveAtlas (g n) (hg) : Nonempty (GeometricCurveAtlas g n)`
