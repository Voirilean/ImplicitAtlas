> **仅供参考（已按最新主线 Spec 编译验证通过；待父卡自动验收因旧归约退回 READY 时可直接参考使用）**

# `XT3_STEENROD` 总装归约补丁

## 背景（Spec 漂移原因）

- 本卡当前生效的拆分归约生成于 `FIX_SA_CHANGE_TRIVIALIZATION` 合入之前。
- `FIX_SA_CHANGE_TRIVIALIZATION` 修改了 `ChangeTrivializationExistenceStatement`（`Specs/Full/SA/LocalNerveSystem.lean`），为 `DerivedDualityStatement` 第 2 项（`LemmaA912Statement`）补充了 `[T2Space X]`，并将第 3 项（`PairSetupExistsStatement` + `RelativeDualityStatement`）调整为紧 Hausdorff 形式（`Specs/Full/SA/SteenrodAndComparisonStatement.lean`），同时在主线合入了对应的证明模块 `Impl/Full/SA/ChangeTrivializationFix/{Basic,Duality}.lean`。
- 当未完成子卡 `XT3_STEENROD_SECTION_COMPARISON` 合入、本卡自动验收因旧归约退回 `READY` 后，可用下方已编译通过的总装归约直接完成本卡。

## 退回 `READY` 后的落盘用法

1. 编辑本卡自有文件：`src/ImplicitAtlas/Impl/Full/XP/Completion/SteenrodAndComparison/Basic.lean`。
2. 在下方代码基础上：
   - 增加导入：`import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Basic`
   - 将命名空间改为 `ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison`
   - 导出：`theorem proved : ImplicitAtlas.Full.SA.SteenrodAndComparison := proved_of_sectionComparison SectionComparisonProof.proved`。

## 已编译通过的独立归约代码（0 `sorry`）

```lean
import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Impl.Full.SA.SteenrodChains.Basic
import ImplicitAtlas.Impl.Full.SA.ChangeTrivializationFix.Basic
import ImplicitAtlas.Impl.Full.SA.ChangeTrivializationFix.Duality
import ImplicitAtlas.Impl.Full.SA.LiftedBoundary.Main
import ImplicitAtlas.Impl.Full.DR.CompactDual.DualSetup
import ImplicitAtlas.Impl.Full.DR.CompactDual.Resolution
import ImplicitAtlas.Impl.Full.DR.CompactDual.KProjective
import ImplicitAtlas.Impl.Full.DR.CompactDual.ChainDuality
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.Dual.Result
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LocalPush.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LocalModels.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.FiniteCW.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualInput.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.Naturality.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.Coefficient.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.KernelSign.Basic

noncomputable section

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison

namespace PatchSteenrod

/-- Exact target type of `Targets/XT3_STEENROD.lean`, parameterized by the unfinished child
`XT3_STEENROD_SECTION_COMPARISON` (`SectionComparisonSummary`). -/
theorem proved_of_sectionComparison (hcomp : SectionComparisonSummary) :
    ImplicitAtlas.Full.SA.SteenrodAndComparison := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. SteenrodModelStatement
    obtain ⟨hTS, hLLE, hLPI, hLPC⟩ := LocalPush.proved
    obtain ⟨hBC, hCM, hRM⟩ := LocalModels.proved
    exact ⟨steenrodChainsConstantStatement ℚ,
      ⟨hTS, hLLE, hLPI, hLPC, hBC,
        fun X _ => ChangeTrivializationFix.changeTrivializationExistence ℚ X, hCM, hRM⟩,
      FiniteCW.proved⟩
  · -- 2. DerivedDualityStatement
    refine ⟨?_, ?_, ChangeTrivializationFix.pairSetupDuality_compact, VirtualInput.proved⟩
    · intro R _ X _ _ _ F M
      exact DR.CompactDual.DualSetup.exists_dualSetup F M
    · intro R _ X _ _ _ F M S hF
      obtain ⟨hEx, hUniq, hQI⟩ := DR.CompactDual.Resolution.proved S hF
      exact ⟨DR.CompactDual.Alpha.proved R X F hF,
        DR.CompactDual.Beta.proved F hF,
        DR.CompactDual.Gamma.proved S hF,
        DR.CompactDual.KProjective.dualSetup_isKProjective S,
        hEx, hUniq, hQI,
        ⟨DR.CompactDual.ChainDuality.thetaIso S,
          DR.CompactDual.ChainDuality.thetaIso_duality S,
          DR.CompactDual.ChainDuality.duality_unique S⟩⟩
  · -- 3. VirtualClassLiftStatement
    exact ⟨VirtualClass.proved, DR.Dual.field_duality⟩
  · -- 4. LiftedInvarianceStatement
    exact ⟨LiftedChoices.proved,
      Naturality.proved.1, Naturality.proved.2.1, Naturality.proved.2.2,
      LiftedBoundary.liftedBoundary, Coefficient.proved⟩
  · -- 5. SectionEulerSummary
    refine ⟨?_, SmoothEuler.proved, EulerData.proved.2⟩
    intro R _ B _ _ n r _ _ E _ _ _ _ _ _ _ ι _ s _ A
    exact ⟨CanonicalOrientation.proved R B n r E ι s A, EulerData.proved.1 R B n r E ι s A⟩
  · -- 6. NeighborhoodShadowSummary
    exact ⟨NeighborhoodShadow.proved, hcomp, KernelSign.proved⟩

end PatchSteenrod
end
```
