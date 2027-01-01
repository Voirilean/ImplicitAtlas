> **仅供参考（已按最新主线 Spec 编译验证通过；待父卡自动验收因旧归约退回 READY 时可直接参考使用）**

# `XT3_FLOER_THEORY` 总装归约补丁

## 背景（Spec 漂移原因）

- 本卡当前生效的拆分归约生成于 `FIX_FA_FLOER_UNITS` 合入之前。
- `FIX_FA_FLOER_UNITS` 在 `FA.FloerTheory`（`src/ImplicitAtlas/Specs/Full/FA/FlowDescent.lean`）、`Targets/XT3_FLOER_RESOLUTION.lean` 及未完成子卡 `Targets/XT3_FLOER_KAN.lean` 中新增了前提 `(∀ t s, GA.UnitsAt (A.atlas t s).atlas.lab R) →`。
- 当 `XT3_FLOER_KAN` 合入、本卡自动验收因旧归约缺少 `UnitsAt` 绑定而退回 `READY` 后，可用下方已编译通过的总装归约直接完成本卡。

## 退回 `READY` 后的落盘用法

1. 编辑本卡自有文件：`src/ImplicitAtlas/Impl/Full/XP/Completion/FloerTheory/Basic.lean`。
2. 在下方代码基础上：
   - 增加导入：`import ImplicitAtlas.Impl.Full.FA.ResolutionKan.Main`
   - 将命名空间改为 `ImplicitAtlas.Impl.Full.XP.Completion.FloerTheory`
   - 导出：`theorem proved : ImplicitAtlas.Full.FA.FloerTheory := proved_of_kan @ImplicitAtlas.Full.FA.ResolutionKan.exists_trivialKanResolution`。

## 已编译通过的独立归约代码（0 `sorry`）

```lean
import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Impl.Full.FA.ResolutionExistence.Main
import ImplicitAtlas.Impl.Full.FA.TwistedRelations.Main
import ImplicitAtlas.Impl.Full.FA.DescentAlgebra.Main
import ImplicitAtlas.Impl.Full.FA.DiagonalUnit.Main
import ImplicitAtlas.Impl.Full.FA.RegularMatrixCoefficient.Main
import ImplicitAtlas.Impl.Full.FA.CountingDiagram.Main
import ImplicitAtlas.Impl.Full.FA.RegularCountingIso.Main

noncomputable section

open ImplicitAtlas.Full.FA

namespace PatchFloerTheory

/-- Exact post-`FIX_FA_FLOER_UNITS` target type of unfinished child `XT3_FLOER_KAN`. -/
abbrev FloerKanStatement : Prop :=
  ∀ (X : SimpBase.{0}) (P : Generators.{0, 0} X.toSemiBase) (H : Type) [Group H]
    (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
    (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    (R : Type) [CommRing R] (Γ : GradedActionGroup H)
    (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a),
    Nonempty (X.cell 0) →
    (∀ t s, ImplicitAtlas.Full.GA.UnitsAt (A.atlas t s).atlas.lab R) →
    ∃ F : ResolutionFaceData E A ω R, ∃ π : SemiMap (resolutionSemiBase F) X.toSemiBase,
      (∀ {n : ℕ} (ρ : (resolutionSemiBase F).cell n),
        π.app n ρ = ρ.toSemiMap.app n (topStdSimplex n)) ∧
      boundaryLifting π ∧ hornLifting π

/-- Exact target type of `Targets/XT3_FLOER_THEORY.lean`, parameterized by `XT3_FLOER_KAN`. -/
theorem proved_of_kan (hkan : FloerKanStatement) : ImplicitAtlas.Full.FA.FloerTheory := by
  intro X P H _ E A ω R _ Γ hΓ hX hR
  refine ⟨ResolutionExistence.exists_resolutionData X P H E A ω R Γ hΓ hX hR, ?_⟩
  obtain ⟨F, π, hπ, hb, hh⟩ := hkan X P H E A ω R Γ hΓ hX hR
  refine ⟨F, π, hπ, hb, hh, ?_,
    DiagonalUnit.degenerateDiagonalUnit X P H E A ω R Γ hΓ hX F π hπ hb hh⟩
  intro S _ G
  refine ⟨fun obj carrierEquiv =>
      TwistedRelations.twistedResolutionMaps X P H E A ω R Γ hΓ hX F S G obj carrierEquiv,
    fun Ztilde πt Ht => DescentAlgebra.lemma775 X Ztilde πt S G Ht, ?_⟩
  intro Htilde carrierEquiv reg orient _hdeg
  refine ⟨DescentAlgebra.flowDescent X P H E A ω R Γ F π S G Htilde carrierEquiv reg orient, ?_, ?_⟩
  · intro Hdiag cDesc
    refine ⟨fun B sub ωB hω FB πB ι HtildeB HB cB =>
        DescentAlgebra.descent_and_invariance.2.2.1 X P H E B A sub ωB ω hω R Γ FB F πB π ι S G
          HtildeB Htilde HB Hdiag cB cDesc reg orient,
      fun A' shr ω' hω' F' π' sMap Htilde' H' c' =>
        DescentAlgebra.descent_and_invariance.2.2.2.1 X P H E A' A shr ω' ω hω' R Γ F' F π' π sMap
          S G Htilde' Htilde H' Hdiag c' cDesc reg orient,
      fun R' _ φ FR' πR' bMap SR _ GR SR' _ GR' Φ HtildeR HtildeR_bc HtildeR' HR HR' HR_bc bcData
          cR' cBC =>
        DescentAlgebra.descent_and_invariance.2.2.2.2 X P H E A ω R R' φ Γ F FR' π πR' bMap SR GR
          SR' GR' Φ HtildeR HtildeR_bc HtildeR' HR HR' HR_bc bcData cR' cBC reg orient⟩
  · intro hfin hreg
    obtain ⟨orientEval, hmat⟩ :=
      RegularMatrixCoefficient.exists_matrixCoefficient X P H E A ω R Γ hΓ hX hfin hreg
    have hπ' : ∀ (n : ℕ) (ρ : ResolutionData E A ω R n),
        π.app n ρ = ρ.toSemiMap.app n (topStdSimplex n) := fun _ ρ => hπ ρ
    obtain ⟨hrc1, hrc2⟩ :=
      RegularCountingIso.regularCounting X P H E A ω R Γ hΓ hX F π hπ' hb S G Htilde carrierEquiv
        reg orient hfin orientEval
    exact ⟨orientEval, hmat,
      fun obj carrierEquiv =>
        CountingDiagram.countingDiagram X P H E A ω R Γ hΓ hX F π hπ' hb hfin orientEval hmat S G
          obj carrierEquiv,
      hrc1, fun hres => hrc2 hres hreg hmat⟩

end PatchFloerTheory
end
```
