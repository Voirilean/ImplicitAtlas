> **仅供参考** · 本文档记录关于 `LocalBanachFamily` / `LocalBanachStage` 的规范审计结论与替代归约路径，不构成规范变更。

# `LocalBanachFamily` 连续性缺口说明与 `XT3_GW_EQUIVARIANT_LOCAL_STAGE` 归约关系

## 1. `LocalBanachFamily` 不能作为黑盒前提导出 `contFrame`（当 `d > 0` 时）

在 `src/ImplicitAtlas/Specs/Full/GW/SmoothOrientGeometryLocalAnchorStages.lean`（第 34–75 行）中，`LocalBanachFamily e x` 仅要求：
- `contD : ContinuousOn D U`、`contC : ContinuousOn C U`；
- 逐点线性等价 `P : ∀ z, (Base g n × (N z).U × (N z).E × (N z).E) ≃L[ℝ] E` 与 `R : ∀ z, (N z).Y ≃L[ℝ] H` 满足逐点恒等式 `hD_at`、`hJ_at`、`hK_at`。

该结构**未对 `z ↦ P z` 施加任何关于 `z` 的连续性要求**，也未保留构造所依赖的 `ThreeMarkChartFamily e x`。

### 显式反例模型（`d > 0`）
给定任意合法实例 `BF : LocalBanachFamily e x`（且 `d = Module.finrank ℝ (Coeff α) > 0`），取 `U` 中稠密且补集亦稠密的子集 `S ⊆ BF.U`（例如有理坐标子集 `e⁻¹(ℚ^m) ∩ BF.U`），构造 `BF'` 使其除在 `z ∈ S` 处取
- `BF'.P z (u, v, ev, t) := BF.P z (u, -v, -ev, -t)`，
- `BF'.R z y := -BF.R z y`

外，其余字段（`U, E, H, I, K, D, C, r, N, b`）与 `BF` 完全相同。逐项核验：
1. `contD, contC, hD, onto, hC_fred, linear, compact, hC, hclass, hnodes, hreg` 均保持不变；
2. `hD_at`：`D (P(u, -v, -ev, -t)) = R (fderiv b.F (-v, -ev)) = (-R) (fderiv b.F (v, ev))`，成立；
3. `hJ_at`：`I.J (P(u, -v, -ev, -t)) = P(i u, -v', t, -ev) = P'(i u, v', -t, ev)`，且 `ξ (-v') = -ξ v' = J (ξ (-v))`，成立；
4. `hK_at`：`(-R)⁻¹ (K.J (-R y)) = R⁻¹ (K.J (R y))`，成立。

然而对任意非零 `t : Par d`，`hFrame00` 强制要求
`((f z).frame (0, 0, t)).val = BF'.P z (0, 0, 0, (BF.N z).coeff.symm (coeffBasis t))`，
它在 `S` 上取负号、在 `U \ S` 上取正号，在 `U` 上**处处不连续**，从而不可能满足 `ContinuousOn (fun z => ((f z).frame q).val) U`。

结论：**`LocalBanachStage` 不可作为不透明黑盒前提来构造 `LocalFrameData`、`LocalStage` 或 `EquivariantLocalStage`**。若后续需要复用到已实现的 Banach 平凡化代码，应直接引用其具体内部连续平凡化引理（显式保持 `z ↦ P z` 与 `ThreeMarkChartFamily` 的连续绑定），而非仅通过 `LocalBanachFamily` 抽象接口。

## 2. `XT3_GW_EQUIVARIANT_LOCAL_STAGE` 与 `LocalStage` / `LocalAnchoredStage` 的关系

- 新卡 `XT3_GW_EQUIVARIANT_LOCAL_STAGE` 的目标为已合入的 `ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom.EquivariantLocalStage`（`src/ImplicitAtlas/Impl/Full/GW/AtlasOrientGeom/Contract.lean`）。
- 丢弃 `EquivariantLocalModelsAnchored` 中新增的 `γ`-搬运兼容子句即可直接导出原 `SmoothOrient.IndexFrame.GeometryStages.LocalStage` 与 `SmoothOrient.IndexFrame.GeometryLocalStages.LocalAnchoredStage`（无需经过失效的 `ANCHOR_EXACT` / `ANCHOR_FRAME` 拆分）。
