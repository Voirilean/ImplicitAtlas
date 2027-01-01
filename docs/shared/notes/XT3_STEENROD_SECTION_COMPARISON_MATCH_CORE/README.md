> **仅供参考（已按最新主线 Spec 编译验证通过；待父卡自动验收因旧归约退回 READY 时可直接参考使用）**

# `XT3_STEENROD_SECTION_COMPARISON_MATCH_CORE` 总装归约补丁

## 背景（Spec 漂移原因）

- 本卡当前生效的拆分归约生成于 `FIX_XT3_SECTION_MATCH_SIGN` 合入之前。
- `FIX_XT3_SECTION_MATCH_SIGN` 将未完成子卡 `XT3_STEENROD_SECTION_COMPARISON_MATCH_CORE_AGREE` 的目标 `SectionMatchAgreementAll`（`src/ImplicitAtlas/Specs/Full/XP/Completion/SectionMatchCoreStatements.lean`）修改为带全局符号函数 `∃ sign : ℕ → ℕ → ℤˣ, SectionMatchAgreementFor sign`，而父卡目标 `Targets/XT3_STEENROD_SECTION_COMPARISON_MATCH_CORE.lean` 保持不变。
- 当 `XT3_STEENROD_SECTION_COMPARISON_MATCH_CORE_AGREE` 合入、本卡自动验收因旧归约类型不匹配退回 `READY` 后，可用下方已编译通过的 `unitSmulComparison` 归约直接完成本卡（上游 `MATCH`、`SECTION_COMPARISON` 均不受影响）。

## 退回 `READY` 后的落盘用法

1. 编辑本卡自有文件：`src/ImplicitAtlas/Impl/Full/XP/Completion/SteenrodAndComparison/SectionComparisonProof/Match/Core/Main.lean`。
2. 在下方代码基础上：
   - 增加导入：`import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Basic`
   - 将命名空间改为 `ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core`
   - 将 `proved_of_agreement` 实例化为 `theorem proved := proved_of_agreement Agreement.proved`（或直接把 `hagree` 替换为 `Agreement.proved`）。

## 已编译通过的独立归约代码（0 `sorry`）

```lean
import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Specs.Full.XP.Completion.SectionMatchCoreStatements
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Data.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Comparison.Basic

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 1000000

namespace PatchMatchCore

private theorem castSteenrodH_zsmul {S : Type} [TopologicalSpace S] {k l : ℤ} (h : k = l) (a : ℤ)
    (z : SteenrodH ℚ S k) : castSteenrodH h (a • z) = a • castSteenrodH h z := by
  subst h; rfl

section Scale

variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ} [ChartedSpace (VFC.Rn n) B]
  [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] {E : B → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} [DecidableEq ι] [Fintype ι]
  (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)] (A : SectionDataAtlas s ι)
  [CompactSpace ↥A.toGA.boundary]
  (h' : GA.UnitsAt A.toGA.lab ℚ) (O' : GA.OrientationSystem ↥(VFC.zeros s) ℚ)
  (I' : VirtualInput A.toGA ℚ h' O') (W : VirtualResolution I')

/-- Rescale a `SectionModelComparison` by a unit `ε : ℤˣ`. -/
def unitSmulComparison (C : SectionModelComparison s A h' O' I' W) (ε : ℤˣ) :
    SectionModelComparison s A h' O' I' W where
  κ k := (ε : ℤ) • C.κ k
  κrel k := (ε : ℤ) • C.κrel k
  iso k := by
    haveI := C.iso k
    refine ⟨(ε : ℤ) • inv (C.κ k), ?_, ?_⟩ <;>
      rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, ← Units.val_mul,
        Int.units_mul_self, Units.val_one, one_zsmul]
    · exact IsIso.hom_inv_id _
    · exact IsIso.inv_hom_id _
  toRelative k := by
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, C.toRelative]

end Scale

/-- Exact target type of `Targets/XT3_STEENROD_SECTION_COMPARISON_MATCH_CORE.lean`,
parameterized by the unfinished child `XT3_STEENROD_SECTION_COMPARISON_MATCH_CORE_AGREE`. -/
theorem proved_of_agreement (hagree : SectionMatchAgreementAll) :
    ∀ (B : Type) [TopologicalSpace B] [T2Space B] (n r : ℕ) [ChartedSpace (VFC.Rn n) B]
    [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] (E : B → Type) [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)) (ι : Type) [DecidableEq ι] [Fintype ι]
    (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)] (A : SectionDataAtlas s ι)
    [CompactSpace ↥A.toGA.boundary],
    VFC.orientedPair oB oE → IsCompact (VFC.zeros s) → VFC.perturbations s →
    ∀ d : ℕ, ∀ hdr : d + r = n,
      ∃ z : SteenrodH ℚ ↥(VFC.zeros s) (d : ℤ), SectionAgreement oB oE s d z ∧
        ∀ (l : HA.RelativeShuffleLeibniz ℚ) (O' : GA.OrientationSystem ↥(VFC.zeros s) ℚ)
          (θ : FibreComparison ℚ s O') (e : GA.OrientationIdentification A.toGA ℚ O'),
          IsStalkComparison ℚ s O' θ → IsCanonicalSectionFrame ℚ s A l O' θ e →
            GA.CompatibleIdentification A.toGA ℚ O' e →
            ∀ (h' : GA.UnitsAt A.toGA.lab ℚ) (I' : VirtualInput A.toGA ℚ h' O') (hI : I'.e = e)
              (W : VirtualResolution I'),
              ∀ z_rel : ↥(relativeSteenrodH ℚ (W.T.lift.pushforward ℚ) ((n : ℤ) - r)),
                IsVirtualClass W z_rel →
                ∃ (C : SectionModelComparison s A h' O' I' W)
                  (z_loc : ↥((localSteenrod ℚ W.S.B).homology (-((n : ℤ) - r)))),
                  steenrodToRelative ℚ (W.T.lift.pushforward ℚ) ((n : ℤ) - r) z_loc = z_rel ∧
                  C.κ ((n : ℤ) - r) z_loc = castSteenrodH (by omega) z := by
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ oB oE ι _ _ s _ A _ hor hcompact hpert d hdr
  obtain ⟨sign, hag⟩ := hagree
  obtain ⟨D⟩ := Match.Core.Data.proved B n r E oB oE ι s A hor hcompact hpert
  refine ⟨((sign n r : ℤ)) • D.z d hdr, hag B n r E oB oE ι s A hor hcompact hpert d hdr D, ?_⟩
  intro l O' θ e hst hcf hci h' I' hI W z_rel hV
  obtain ⟨C, z_loc, hlift, hC⟩ :=
    Match.Core.Comparison.proved B n r E oB oE ι s A hor hcompact hpert d hdr D
      l O' θ e hst hcf hci h' I' hI W z_rel hV
  refine ⟨unitSmulComparison s A h' O' I' W C (sign n r), z_loc, hlift, ?_⟩
  change (sign n r : ℤ) • (C.κ ((n : ℤ) - r) z_loc) =
    castSteenrodH _ ((sign n r : ℤ) • D.z d hdr)
  rw [hC, castSteenrodH_zsmul]

end PatchMatchCore
end
```
