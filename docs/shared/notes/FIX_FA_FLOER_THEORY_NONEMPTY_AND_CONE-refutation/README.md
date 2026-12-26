# FIX_FA_FLOER_THEORY_NONEMPTY_AND_CONE：按卡面两处修完后 `FloerTheory` 仍为假

会话 8840a865（2026-12-26，starry-sky-155），以 `INVALID_STATEMENT` 放弃，没有做部分修复。
每条结论都标了验证程度：**Lean** = 已编译；**数学论证** / **纸面推导** = 未机器验证；**读代码** = 只看了定义。
**本文没有 `¬ FloerTheory` 的 Lean 证明。**

MF 版（`EQ/LocalizationStatement.lean`）的对应分析见
[FIX_EQ_MF_CELL_CONE_NORM 的反驳说明](../FIX_EQ_MF_CELL_CONE_NORM-refutation/README.md)。

## ① 平移错误：`-2 * t.vdim` 应为 `-t.vdim`

位置（`Specs/Full/FA/ResolutionChainData.lean`）：`relIso`、`bdIso`、`bdArrow_eq`。

- `FreeResolution.cochainDegree t = -t.vdim`，`(shiftCx k C).X q = C.X (q - k)`。
  所以 `λ_t ∈ relFModule(-vdim)` 经 `relIso` 落在 `augRel` 的 **vdim 次**。
- Pardon Def. 7.5.3 (iv)：`λ` 是 `C_vir(f*X rel ∂;B)⁺` 的 **0 次**链系统，`(μ,λ)` 是映射锥闭链，
  锥同调为 `Ȟ•(f*X;o)`，其类为 `f*ω ∈ Ȟ⁰`。
- 现写法下 `coneIso` 要求 `H^vdim(锥) ≅ R ⊗ Ȟ⁰(f*X;o)`。

**Lean 证据**（job `e2a284bf-006d-428f-8b60-38078493d8c7`，PASSED，只用标准公理）：

```lean
variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]

/-- The degree of `λ` in `relFModule`, read through the shift `-2 * vdim` of `relIso`, is degree
`vdim` of the §7.3 augmented complex (Pardon Def. 7.5.3 (iv) puts `λ` in degree `0`). -/
theorem shift_degree {R : Type} [CommRing R] (t : FlowTriple P) (K : SuperComplex R) :
    (AugmentedFlow.shiftCx (-2 * t.vdim) K).X (FreeResolution.cochainDegree t) = K.X t.vdim := by
  show K.X (FreeResolution.cochainDegree t - -2 * t.vdim) = K.X t.vdim
  congr 1
  unfold FreeResolution.cochainDegree
  omega

/-- The same statement on actual resolution data: the module containing `λ_t` is degree `vdim` of
the augmented relative complex. -/
noncomputable def lambdaModuleIso {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
    {ω : CornerAtlas.EquivariantCoherentOrientation E A} {n : ℕ} {R : Type} [CommRing R]
    (ρ : ResolutionChainData E A ω n R)
    (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) :
    (ρ.relFModule.obj t).X (FreeResolution.cochainDegree t) ≅
      (Resolution.augRelB (ρ.augCoh t)).X t.vdim :=
  HomologicalComplex.Hom.isoApp (ρ.relIso t) _ ≪≫ eqToIso (shift_degree t _)

```

### 反例（数学论证，依赖定理 4.3.4；库里 4.3.4 只是待证命题 `OrientedComparisonStatement`）

- `X` = 单点单纯集；生成元 `p, q`，`gr p = 0`、`gr q = 2`，作用 `a(p) < a(q)`；`H` 平凡群。
- `X(v,p,q)` = 一个点，故 `vdim = 2 - 0 + 0 - 1 = 1`；没有中间生成元，无边界；更高单形上的流空间取空。
- 图册：一张图 `X_α = ℝ²`、`E = ℝ`、`s(x,y) = x² + y²`（`d = 1`，零点集就是那个点）。`ω` = 生成元。
- 则 `H¹_vir(点) = Ȟ¹(点;o) = 0`，而 `R ⊗ Ȟ⁰ = R ≠ 0`。所以 `coneIso` 不存在，
  `ResolutionData E A ω ℤ 0` 是空类型，`FloerTheory` 第一合取项为假。加 `Nonempty (X.cell 0)` 也一样。
- 换任何 `pullbackAtlas` 都不行：`H¹_vir(点)` 与图册无关。

`EQ/LocalizationStatement.lean`（MF 版）写法相同（maintain 已核对）。

## ② `f*A`、`f*ω` 与 `A`、`ω` 无关（读代码；反例为纸面推导）

`ResolutionAtlasData.pullbackAtlas` / `pullbackOrientation` 是自由字段，文件头注释写明没有与 `A`、`ω` 比较
（应按 Rem. 7.5.4 钉住）。后果：

- 取单点单纯集、`gr q - gr p = 1`（`vdim = 0`）、`X(v,p,q)` = 一个正则点、`ω = +1`。
  数据里的 `pullbackOrientation` 取 `-1`（只有一个三元组，相干条件空真），则
  `twistedCoefficient = -1`；取 `+1` 时为 `+1`。
- `MatrixCoefficientStatement` 对**所有** `ρ` 断言 `twistedCoefficient ρ t = regularTripleCount …`，
  `FloerTheory` 里 `orientEval` 是存在量词，没有一个 `orientEval` 能同时满足两者。
  **所以即使修掉 ① 和锥同构缩放，第 7 条结论仍为假。** 这里 `vdim = 0`，不受 ① 影响。
- 顶点上做非上边缘的符号翻转还可能让 `π` 的边界提升失败（未做反例）。

## ③ 其他缺口

- （读代码）`ResolutionFundamentalData` 没有要求 `λ̃` 是 `Q` 上的链系统（论文 (v) 要求 `dλ̃ = μ̃`），
  只要求 `π λ̃ = s_* λ`。`TwistedResolutionMapStatement` 的 dg 关系看来因此推不出（未做反例）。
- （读代码）`relFModule`、`bdFModule`、`obstruction` 的积/面映射没有钉到 §7.3 的 `prodMap`/`faceMap`，
  `sStarData` 也没有要求与积/面相容。
- （纸面推导）FA 版**障碍侧**缩放（MF 版的 `topCompare` 路径，job `3a6386da`）：
  `topVectorCycle` 是 `VectorCycle`，受 `IsVectorFundamental` 约束（对任意 `v` 有 `eval x = v`），不能乘单位；
  单独缩放 `obsIso` 或 `constIso`（并相应改 `const.prod`、`fundamentalMap`）在计数上抵消。没有发现可用的缩放。
- 卡面缺陷 2 的缩放路径确实存在（读代码）：`relIso, bdIso, sStarData, λ̃` 同乘 `u ∈ Rˣ`，
  `λ, μ, coneIso, pair_class` 不变，系数乘 `u`。

## 接手的卡要改什么

| 文件 | 改动 |
| --- | --- |
| `Specs/Full/FA/ResolutionChainData.lean` | `relIso`/`bdIso`/`bdArrow_eq` 平移改为 `-t.vdim`；`coneIso` 归一化（见下） |
| `Specs/Full/FA/ResolutionFundamentalData.lean` | 改平移后 `relFModule.X d = augRel.X (d+vdim)`，`sStar` 变成**不移次数**的链映射：`sStarData t : relFModule.obj t ⟶ obstruction.obj t`，`sStarData ≫ obsIso = relIso ≫ sStarB`；`lamTilde : Q.X (cochainDegree t)`（现在是 0 次，论文 (v) 要求次数 vdim，即上链 -vdim 次）；`pi_lamTilde` 同步；补 `λ̃` 链系统条件 |
| `Specs/Full/FA/DegenerateDescent.lean` | `twistedCoefficient`：`[[E]]` 只在 0 次非零，需按 `vdim = 0` 分情形（非零时系数为 0） |
| `Specs/Full/FA/ResolutionAtlasData.lean` | `f*A`、`f*ω` 钉为 `A`、`ω` 的拉回 |
| `Specs/Full/FA/RegularCounting.lean` 及各 `Impl`、`Targets/FA06*` | 随之核对 |
| `Specs/Full/EQ/LocalizationStatement.lean` | 同样的平移 |

### `coneIso` 归一化的难点（读代码）

自由的 `augConeIso` 字段也能反向缩放，定向同构必须由性质唯一钉住。VA 的
`IsRelativeOrientationIdentification` 需要 **R 系数**的 `O`、`e : OrientationIdentification A R O`，
而数据里只有 ℤ 系数的 `ω`；按名称检索没有找到定向系统的换环构造。接手时要么先做换环，
要么给出只用 ℤ 定向的刻画。最小做法：`vdim = 0` 时只在顶层相对闭链上钉
`coneIso [(0, ι c)] = 1 ⊗ j[c]`（有边界分支上的值由 `dλ = μ` 决定）。此写法尚未编译。

## 附：`Nonempty` 守卫（已编译通过，job `46bc6fbe-75fa-41ae-a63a-9a7e9af9dea4`，未合入）

```diff
--- a/src/ImplicitAtlas/Specs/Full/FA/FlowDescent.lean
+++ b/src/ImplicitAtlas/Specs/Full/FA/FlowDescent.lean
@@ -61,7 +61,9 @@
 For every simplicial base `X`, generator system `P`, group `H`, `H`-equivariant flow category diagram
 `E` over `X` (Def. 7.2.1 hypotheses are fields of `E`), equivariant implicit atlas `A`, equivariant
 coherent orientation `ω`, commutative ring `R` and graded action `Γ` of `H` whose grading and action
-agree with those of the generators of `E`:
+agree with those of the generators of `E`, and provided the simplicial base `X` has at least one
+vertex (for the empty base there is no resolution data at all, since `ResolutionData` contains a map
+`Δⁿ → X`, so conjunct 1 would be false; the paper works with nonempty simplicial sets):
 
 1. (Def. 7.5.3 + Prop. 7.5.5; FA04–FA06) for every `n` there is resolution data `ρ` of dimension `n`
    whose boundary lifting holds (`resolutionBoundaryLifting ρ`).
@@ -101,6 +103,7 @@
     (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
     (R : Type) [CommRing R] (Γ : GradedActionGroup H),
     (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a) →
+    Nonempty (X.cell 0) →
     (∀ n : ℕ, ∃ ρ : ResolutionData E A ω R n, resolutionBoundaryLifting ρ) ∧
     (∃ F : ResolutionFaceData E A ω R, ∃ π : SemiMap (resolutionSemiBase F) X.toSemiBase,
       boundaryLifting π ∧ hornLifting π ∧
--- a/src/ImplicitAtlas/Impl/Full/FA/FlowDescent/Basic.lean
+++ b/src/ImplicitAtlas/Impl/Full/FA/FlowDescent/Basic.lean
@@ -8,7 +8,8 @@
 consume it: the resolution `Z̃• → Z•` with its face data `F` and its map `π` (a trivial Kan fibration,
 Prop. 7.5.5), the twisted resolution maps (Def. 7.7.3), the abstract descent criterion (Lemma 7.7.5),
 the descent to `H⁰(Ch_{R[[H]]})` under the degeneracy conditions (Def. 7.7.6), and the regular counting
-diagram (Prop. 7.8.4).  Everything is a projection; no mathematics is added.
+diagram (Prop. 7.8.4).  Everything is a projection; no mathematics is added.  All accessors assume `Nonempty (X.cell 0)`,
+the guard of `FloerTheory`.
 -/
 
 noncomputable section
@@ -21,19 +22,21 @@
 theorem FloerTheory.resolutionBoundaryLifting (hT : FloerTheory)
     (E : EquivariantFlowCategoryDiagram X.toSemiBase P H) (A : EquivariantCornerAtlas E)
     (ω : CornerAtlas.EquivariantCoherentOrientation E A) (R : Type) [CommRing R]
-    (Γ : GradedActionGroup H) (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a) (n : ℕ) :
+    (Γ : GradedActionGroup H) (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a)
+    (hX : Nonempty (X.cell 0)) (n : ℕ) :
     ∃ ρ : ResolutionData E A ω R n, resolutionBoundaryLifting ρ :=
-  (hT X P H E A ω R Γ hΓ).1 n
+  (hT X P H E A ω R Γ hΓ hX).1 n
 
 /-- Def. 7.5.3 + Prop. 7.5.5 (FA06): the resolution `π : Z̃• → Z•` exists, with face data `F`, and has
 the right lifting property with respect to the boundary inclusions and the horn inclusions. -/
 theorem FloerTheory.trivialKanResolution (hT : FloerTheory)
     (E : EquivariantFlowCategoryDiagram X.toSemiBase P H) (A : EquivariantCornerAtlas E)
     (ω : CornerAtlas.EquivariantCoherentOrientation E A) (R : Type) [CommRing R]
-    (Γ : GradedActionGroup H) (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a) :
+    (Γ : GradedActionGroup H) (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a)
+    (hX : Nonempty (X.cell 0)) :
     ∃ (F : ResolutionFaceData E A ω R) (π : SemiMap (resolutionSemiBase F) X.toSemiBase),
       boundaryLifting π ∧ hornLifting π := by
-  obtain ⟨F, π, hb, hh, -⟩ := (hT X P H E A ω R Γ hΓ).2
+  obtain ⟨F, π, hb, hh, -⟩ := (hT X P H E A ω R Γ hΓ hX).2
   exact ⟨F, π, hb, hh⟩
 
 /-- Def. 7.7.3, (7.7.3), (7.6.1) (FA08-A `TwistedResolutionMapStatement`): on the resolution, for every
@@ -43,7 +46,8 @@
 theorem FloerTheory.twistedResolutionMaps (hT : FloerTheory)
     (E : EquivariantFlowCategoryDiagram X.toSemiBase P H) (A : EquivariantCornerAtlas E)
     (ω : CornerAtlas.EquivariantCoherentOrientation E A) (R : Type) [CommRing R]
-    (Γ : GradedActionGroup H) (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a) (S : Type) [Ring S]
+    (Γ : GradedActionGroup H) (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a)
+    (hX : Nonempty (X.cell 0)) (S : Type) [Ring S]
     (G : GradedRingStr S) :
     ∃ (F : ResolutionFaceData E A ω R) (π : SemiMap (resolutionSemiBase F) X.toSemiBase),
       boundaryLifting π ∧ hornLifting π ∧
@@ -52,7 +56,7 @@
           (obj v).carrier ≃ novikovSubmodule R (P.grade (v.toSemiMap.app 0 (topStdSimplex 0)))
             (P.action (v.toSemiMap.app 0 (topStdSimplex 0)))),
         TwistedResolutionMapStatement E A ω R Γ hΓ F S G obj carrierEquiv := by
-  obtain ⟨F, π, hb, hh, hAll⟩ := (hT X P H E A ω R Γ hΓ).2
+  obtain ⟨F, π, hb, hh, hAll⟩ := (hT X P H E A ω R Γ hΓ hX).2
   exact ⟨F, π, hb, hh, fun obj carrierEquiv => (hAll S G).1 obj carrierEquiv⟩
 
 /-- Lemma 7.7.5 (FA08-A `Lemma775Statement`): the abstract descent criterion holds for every
@@ -60,14 +64,15 @@
 theorem FloerTheory.lemma775 (hT : FloerTheory)
     (E : EquivariantFlowCategoryDiagram X.toSemiBase P H) (A : EquivariantCornerAtlas E)
     (ω : CornerAtlas.EquivariantCoherentOrientation E A) (R : Type) [CommRing R]
-    (Γ : GradedActionGroup H) (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a) (S : Type) [Ring S]
+    (Γ : GradedActionGroup H) (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a)
+    (hX : Nonempty (X.cell 0)) (S : Type) [Ring S]
     (G : GradedRingStr S) :
     ∃ (F : ResolutionFaceData E A ω R) (π : SemiMap (resolutionSemiBase F) X.toSemiBase),
       boundaryLifting π ∧ hornLifting π ∧
       ∀ (Ztilde : SemiBase) (πt : SemiMap Ztilde X.toSemiBase)
         (Ht : DgNerveDiagram.{0, 0, 0} Ztilde S G),
         Lemma775Statement X Ztilde πt Ht := by
-  obtain ⟨F, π, hb, hh, hAll⟩ := (hT X P H E A ω R Γ hΓ).2
+  obtain ⟨F, π, hb, hh, hAll⟩ := (hT X P H E A ω R Γ hΓ hX).2
   exact ⟨F, π, hb, hh, fun Ztilde πt Ht => (hAll S G).2.1 Ztilde πt Ht⟩
 
 /-- Def. 7.7.6 (FA08-A `FlowDescentStatement`): under the degeneracy conditions `degenerateFlowConditions`
@@ -77,7 +82,8 @@
 theorem FloerTheory.flowDescent (hT : FloerTheory)
     (E : EquivariantFlowCategoryDiagram X.toSemiBase P H) (A : EquivariantCornerAtlas E)
     (ω : CornerAtlas.EquivariantCoherentOrientation E A) (R : Type) [CommRing R]
-    (Γ : GradedActionGroup H) (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a) (S : Type) [Ring S]
+    (Γ : GradedActionGroup H) (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a)
+    (hX : Nonempty (X.cell 0)) (S : Type) [Ring S]
     (G : GradedRingStr S) :
     ∃ (F : ResolutionFaceData E A ω R) (π : SemiMap (resolutionSemiBase F) X.toSemiBase),
       boundaryLifting π ∧ hornLifting π ∧
@@ -97,7 +103,7 @@
               (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v))
             (reg v) (orient v)) →
         FlowDescentStatement E A ω R Γ F π S G Htilde carrierEquiv reg orient := by
-  obtain ⟨F, π, hb, hh, hAll⟩ := (hT X P H E A ω R Γ hΓ).2
+  obtain ⟨F, π, hb, hh, hAll⟩ := (hT X P H E A ω R Γ hΓ hX).2
   exact ⟨F, π, hb, hh, fun Htilde carrierEquiv reg orient hdeg => ((hAll S G).2.2 Htilde carrierEquiv reg orient hdeg).1⟩
 
 /-- Prop. 7.8.4, (7.8.1)–(7.8.2) (FA08-B): when all flow spaces are finite and `X = X^reg`, there is an
@@ -107,7 +113,8 @@
 theorem FloerTheory.regularCounting (hT : FloerTheory)
     (E : EquivariantFlowCategoryDiagram X.toSemiBase P H) (A : EquivariantCornerAtlas E)
     (ω : CornerAtlas.EquivariantCoherentOrientation E A) (R : Type) [CommRing R]
-    (Γ : GradedActionGroup H) (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a) (S : Type) [Ring S]
+    (Γ : GradedActionGroup H) (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a)
+    (hX : Nonempty (X.cell 0)) (S : Type) [Ring S]
     (G : GradedRingStr S) :
     ∃ (F : ResolutionFaceData E A ω R) (π : SemiMap (resolutionSemiBase F) X.toSemiBase),
       boundaryLifting π ∧ hornLifting π ∧
@@ -141,7 +148,7 @@
               ∃ Hprime : DgNerveDiagram.{0, 0, 0} X.toSemiBase S G,
                 RegularCountingStatement E A ω orientEval hfin R Γ F π S G Htilde Hdiag cDesc
                   Hprime reg orient) := by
-  obtain ⟨F, π, hb, hh, hAll⟩ := (hT X P H E A ω R Γ hΓ).2
+  obtain ⟨F, π, hb, hh, hAll⟩ := (hT X P H E A ω R Γ hΓ hX).2
   refine ⟨F, π, hb, hh, fun Htilde carrierEquiv reg orient hdeg hfin hreg => ?_⟩
   obtain ⟨orientEval, hm, hc, Hprime, hR⟩ := ((hAll S G).2.2 Htilde carrierEquiv reg orient hdeg).2.2 hfin hreg
   exact ⟨orientEval, hm, hc, fun Hdiag cDesc => ⟨Hprime, hR Hdiag cDesc⟩⟩
```
