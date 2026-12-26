# FIX_EQ_MF_CELL_CONE_NORM：按卡面补锥同构归一化仍不够

会话 229e7c61（2026-12-26，starry-sky-155），以 `INVALID_STATEMENT` 放弃，没有做部分修复，`LocalizationStatement.lean` 未改动。
每条结论标了验证程度：**Lean** = 已编译；**读代码/次数计算** = 只看定义、手算；**纸面推导** = 未机器验证。
**本文没有任何主线陈述的 `¬` 的 Lean 证明。**
FA 版见 [`../FIX_FA_FLOER_THEORY_NONEMPTY_AND_CONE-refutation/README.md`](../FIX_FA_FLOER_THEORY_NONEMPTY_AND_CONE-refutation/README.md)（dq-worker-2）。行号指放弃时主线的 `Specs/Full/EQ/LocalizationStatement.lean`。

## ① 平移错误：`-2 * t.vdim` 应为 `-t.vdim`

位置：`MFAugmentedResolutionCell` 的 `relIso`/`bdIso`/`bdArrow_eq`/`sStar_eq`（441–450、492–497 行）；`MFMixedCell` 的 `pieceRel0/1`、`pieceBd0/1`（845–850 行）。

- **Lean**（job `eaa58440-ef5d-4ef7-bb74-d5ec3d377e91`，附件中 `lambdaModuleIso`）：`cochainDegree t = -vdim`，所以装 `λ_t` 的 `relative^{-vdim}` 经 `relIso` 是 `totalDiagram (relDiag t)` 的 **vdim 次**，不是 0 次。
- **读代码 + 数学论证**：于是 `coneIso` 要求总复形锥的 `H^vdim ≅ R ⊗ Ȟ⁰`。真实虚上链 `H^i ≅ Ȟ^i`（Pardon 定理 4.3.4，库中仍是待证命题），`vdim ≠ 0` 时真实构造一般填不出这个字段。
- **次数计算**（旁证）：非 MF 增广构造的 `facePush`/`prodPush : augRel → shiftCx (-1) augRel` 在总复形 `T` 上升一次。设 `relative_t^q = T_t^{q + k·vdim_t}`，`vdim_omit = vdim_t - 1`，`vdim_t = vdim_l + vdim_r + 1`。`k = 1` 时面和积恰好是 F-模要求的 0 次映射；`k = 2` 时两者都差 1，即现写法下 `relative` 的 F-模结构不可能是几何面/积的搬运。
- 改平移后要跟着改：`sStar` 变成不移次数的链映射 `relative.obj t ⟶ obstruction.obj t`；`sStar_eq` 重新编号；`lamTilde` 放在 `Q.X (cochainDegree t)`（现为 0 次），`pi_lamTilde` 同步；`const` 只在 0 次非零，`mfCoefficient` 要按 `vdim = 0` 分情形；下游随之核对。

## ② 障碍侧缩放（卡面两条路径之外的第三条）

**Lean**（job `3a6386da-39ad-4eb5-80b4-af0fe1c9b3c9`）：`scaleObstruction ρ u` 只改 `topCompare`（乘 `u`）、`fundamentalCycle`（乘 `u⁻¹`）、`constIso`（乘 `u⁻¹`），**全部字段仍成立**，而 `mfCoefficient` 乘以 `u`（`mfCoefficient_scaleObstruction`）。它不碰 `coneIso`/`relIso`/`relTermIso`，所以卡面写的修法（把 `coneIso` 绑到这些比较上）挡不住它；①改完后它依然存在。根因是 `topCompare` 只要求拟同构，没有归一化。

**纸面推导**：所有胞腔都在 `mfResolutionSemiBase` 里，所以缩放后的胞腔也要满足 `CircleLocalizationStatement` 的 dg 关系；对有可复合对的单点流范畴，`c02 = c01·c12` 与整体乘 `u ≠ 1`（`ℤ` 上取 `u = -1`，`ℚ` 上取 `u = 2`）合起来推出 `c02 = 0`，与单点计数 `±1` 矛盾。

## ③ `f*ω` 是自由字段（读代码 + 纸面推导，没有验证完）

`pullbackAtlas`/`pullbackOrientation` 继承自 `FA.ResolutionAtlasData`，没有与 `A`、`ω` 比较。

- FA 版：dq-worker-2 的 README ② 给了 `vdim = 0` 单点翻号的纸面反例。
- MF 版：系数只经 `coneIso`/`pair_class` 读到 `ω`。现在 `coneIso` 自由，`ω` 取反可以被 `coneIso` 取反吸收，系数不变；**一旦 `coneIso` 钉成典范同构，`λ` 就必须跟着 `ω` 翻号**，这个自由字段会重新带来符号自由度。所以应同时钉住 `f*ω`（及 `isOrientation` 里可整体取负的识别）。

## ④ 其他未钉住的数据（读代码）

`relDiag`/`bdDiag`/`obsDiag` 的过渡映射、`bdNatural`；`relative`/`boundary`/`obstruction`/`const` 四个 F-模的积和面映射。

## ⑤ 建议修法（合并卡）

1. 平移改 `-t.vdim`（FA 与 EQ 同一张卡做）。
2. `f*A`、`f*ω` 钉成 `A`、`ω` 的拉回。
3. `coneIso` 由性质唯一钉住（自由的中间同构同样能反向缩放）。
4. 或补 F-模相容性（maintain 提出的 D）：
   - (i) `sStar` 是 `FModule.Hom relative obstruction`。已检验：**改平移之后次数对得上**（次数计算）；改之前字面写不出来（`deg l + deg r = deg t + 1`，两边差 1）。未检验：`totalUnshift` 的 Koszul 符号、真实构造是否满足。
   - (ii) `constIso` 与 `const` 的积、面相容（`1⊗1 ↦ 1`）；`fundamentalCycle`（同调层）、`topCompare` 相应相容。**纸面推导**：设缩放为 `fundamentalCycle ×α_t`、`constIso ×β_t`、`const.prod ×γ`、`fundamentalMap ×δ_t`；`fundamental_to_one` 给 `β = δα`，现有的 `fundamentalMap` 保积给 `γ δ_l δ_r = δ_t`，新条件给 `γ β_l β_r = β_t`，故 `α_t = α_l α_r`。常数缩放只剩 `α = 1`，②被挡住。
   - (ii) 之后仍留下乘性缩放 `α_t = α_l α_r`。底是圆周时它可能不只是换基，而会改变局部系的单值（**未验证**），所以大概仍需要第 3 条。
   - (iii) `coneIso` 与积、面相容：未检验。
   - 未检验：卡面两条路径是否被挡住；下游 `FC/FloerVertex.lean` 的 `VertexComponent.mf` 需要单点计数的真值 `±1` 还是只到换基。

## 附：`MFCellConeRegression.lean`（两个 job 中编译的代码，后一版）

```lean
import ImplicitAtlas.Specs.Full.EQ.LocalizationStatement

/-!
# Rescaling tests for `EQ.MFAugmentedResolutionCell`

`scaleObstruction` rescales the obstruction-side comparison of a resolution cell by a unit.
Every field of the cell still holds and the coefficient is multiplied by the unit.
-/

open CategoryTheory
noncomputable section

namespace ImplicitAtlas.Impl.Full.EQ.FlowLocalization.MFCellConeRegression

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {H : Type} [Group H]
  {E : FA.EquivariantFlowCategoryDiagram Z P H} {A : FA.EquivariantCornerAtlas E}
  {ω : FA.CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R]

theorem homologyMap_smul' {K L : HA.ComplexOf R} (r : R) (f : K ⟶ L) (q : ℤ)
    (a : K.homology q) :
    (HomologicalComplex.homologyMap (r • f) q).hom a =
      r • (HomologicalComplex.homologyMap f q).hom a := by
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ q)).1 inferInstance a
  have hz : HomologicalComplex.cyclesMap (r • f) q = r • HomologicalComplex.cyclesMap f q := by
    rw [← cancel_mono (L.iCycles q), Linear.smul_comp, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.cyclesMap_i, HomologicalComplex.smul_f_apply, Linear.comp_smul]
  have h1 : ∀ g : K ⟶ L, (HomologicalComplex.homologyMap g q).hom ((K.homologyπ q).hom y) =
      (L.homologyπ q).hom ((HomologicalComplex.cyclesMap g q).hom y) := fun g =>
    congrArg (fun m => m.hom y) (HomologicalComplex.homologyπ_naturality g q)
  rw [h1, h1, hz]
  change (L.homologyπ q).hom (r • (HomologicalComplex.cyclesMap f q).hom y) = _
  rw [map_smul]

theorem homologyMap_unit_smul_isIso {K L : HA.ComplexOf R} (u : Rˣ) (f : K ⟶ L) (q : ℤ)
    [IsIso (HomologicalComplex.homologyMap f q)] :
    IsIso (HomologicalComplex.homologyMap ((u : R) • f) q) := by
  have e : HomologicalComplex.homologyMap ((u : R) • f) q =
      (u : R) • HomologicalComplex.homologyMap f q := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact homologyMap_smul' (u : R) f q a
  rw [e]
  refine ⟨((u⁻¹ : Rˣ) : R) • inv (HomologicalComplex.homologyMap f q), ?_, ?_⟩
  · rw [Linear.smul_comp, Linear.comp_smul, IsIso.hom_inv_id, smul_smul, Units.mul_inv, one_smul]
  · rw [Linear.smul_comp, Linear.comp_smul, IsIso.inv_hom_id, smul_smul, Units.inv_mul, one_smul]

/-- Rescale the obstruction-side data of a cell by the unit `u`. -/
def scaleObstruction {n : ℕ} (ρ : MFAugmentedResolutionCell E A ω R n) (u : Rˣ) :
    MFAugmentedResolutionCell E A ω R n :=
  { ρ with
    topCompare := fun t h => (u : R) • ρ.topCompare t h
    topCompare_qi := fun t h q => by
      have := ρ.topCompare_qi t h q
      exact homologyMap_unit_smul_isIso u (ρ.topCompare t h) q
    fundamentalCycle := fun t => ((u⁻¹ : Rˣ) : R) • ρ.fundamentalCycle t
    fundamental_closed := fun t => by rw [map_smul, ρ.fundamental_closed t, smul_zero]
    fundamental_eq := fun t h => by
      obtain ⟨z, c, h1, h2⟩ := ρ.fundamental_eq t h
      refine ⟨((u⁻¹ : Rˣ) : R) • z, c, ?_, ?_⟩
      · change (u : R) • ((ρ.topCompare t h).f 0).hom (((u⁻¹ : Rˣ) : R) • z) = c.val
        rw [map_smul, smul_smul, Units.mul_inv, one_smul, h1]
      · rw [map_smul, map_smul, map_smul, h2]
    constIso := fun t => (LinearEquiv.smulOfUnit u⁻¹).trans (ρ.constIso t)
    fundamental_to_one := fun t w hw => by
      have h1 : ((ρ.replacement.π.app t).f 0).hom ((u : R) • w) = ρ.fundamentalCycle t := by
        rw [map_smul, hw, smul_smul, Units.mul_inv, one_smul]
      have h2 := ρ.fundamental_to_one t _ h1
      rw [map_smul] at h2
      have h3 := congrArg (fun y => ((u⁻¹ : Rˣ) : R) • y) h2
      simp only [smul_smul, Units.inv_mul, one_smul] at h3
      rw [h3]
      change ((u⁻¹ : Rˣ) : R) • (ρ.constIso t) 1 = (ρ.constIso t) (((u⁻¹ : Rˣ) : R) • (1 : R))
      rw [map_smul]
    fundamental_invariant := fun g t w => by
      change (LinearEquiv.smulOfUnit u⁻¹).symm ((ρ.constIso _).symm _) =
        (LinearEquiv.smulOfUnit u⁻¹).symm ((ρ.constIso _).symm _)
      exact congrArg _ (ρ.fundamental_invariant g t w) }

/-- The rescaled cell has all coefficients multiplied by `u`, although every field holds. -/
theorem mfCoefficient_scaleObstruction {n : ℕ} (ρ : MFAugmentedResolutionCell E A ω R n) (u : Rˣ)
    (t : FA.FlowTriple (FA.Generators.pullback ρ.toSemiMap.toHom P)) :
    mfCoefficient (scaleObstruction ρ u) t = (u : R) * mfCoefficient ρ t := by
  change (LinearEquiv.smulOfUnit u⁻¹).symm (mfCoefficient ρ t) = (u : R) * mfCoefficient ρ t
  change (u⁻¹)⁻¹ • mfCoefficient ρ t = (u : R) * mfCoefficient ρ t
  rw [inv_inv]
  rfl

/-- The shift `-2 * vdim` of `relIso` puts the module containing `λ_t` (degree `-vdim` of
`relative`) in degree `vdim`, not degree `0`, of the total relative complex. -/
def lambdaModuleIso {n : ℕ} (ρ : MFAugmentedResolutionCell E A ω R n)
    (t : FA.FlowTriple (FA.Generators.pullback ρ.toSemiMap.toHom P)) :
    (ρ.relative.obj t).X (FA.FreeResolution.cochainDegree t) ≅
      (HA.totalDiagram (ρ.relDiag t)).X t.vdim :=
  HomologicalComplex.Hom.isoApp (ρ.relIso t) _ ≪≫
    eqToIso (by
      change (HA.totalDiagram (ρ.relDiag t)).X
        (FA.FreeResolution.cochainDegree t - -2 * t.vdim) = _
      congr 1
      unfold FA.FreeResolution.cochainDegree
      omega)

end ImplicitAtlas.Impl.Full.EQ.FlowLocalization.MFCellConeRegression
```
