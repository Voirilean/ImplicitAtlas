# PR_ANALYSIS_DM2-CHARTS-SMOOTH-ASM 组装路线（拆卡会话 0648d07e 记录）

论文：Deligne–Mumford 1969 §1，Theorem (1.11)（Isom 有限且非分歧）与 Lemma (1.3)、(1.4)。
拆出的两张子卡对应 (1.11) 的两半：`…ASM-ISOMPROP`（紧性）、`…ASM-ISOMRIG`（恒等附近刚性）。
父卡只需做组装，下面的步骤尚未在 Lean 中验证。

1. 用 KSFAM 假设取 `F, b`；稳定性即 `Finite (MarkedCurve.Aut …)`，故 `G = Aut(F_b)` 有限。
2. 用 UNIV 假设（`Q = F`，`c = b`，`e = γ`）取局部分类 `(f_γ, u_γ, U_γ)`。由芽唯一性得
   `f_1 = id`、`f_{γδ}` 与 `f_γ ∘ f_δ` 在 b 附近相等（`u` 同理；注意 `MarkedCurve.Aut` 的乘法次序
   `σ * τ = τ.trans σ`）。
3. 取 b 的小开邻域 W 使有限多个关系全部成立，`B₀ = {x ∈ W | ∀ γ, f_γ x ∈ W}`，它是 G-不变开集。
   全空间取 `proj ⁻¹' B₀`，作用为 `u_γ`。受限族可参考
   `Impl/Full/DM/Deformation/SchifferFamily/Restriction/Basic` 的 `exists_restriction`。
4. `full` 的存在性：取 ISOMRIG 给出的 `V, W₀`，令
   `W γ = {(p,q) | p ∈ proj ⁻¹' U_γ ∧ (u_γ p, q) ∈ W₀}`，中心纤维上 `u_γ (b,x) = (b,γx)`，故 `W γ`
   含 γ 的图像。ISOMPROP 给 `γ`，再对 `e ∘ (u_γ 在 a 纤维上的同构)⁻¹` 用 ISOMRIG 得
   `f_γ a = c` 且 `u_γ` 在纤维上等于 `e`。需再缩小 `B₀` 使 `a, f_γ a ∈ V`。
5. `full` 的唯一性：不同的 γ 在中心纤维某点取值不同，T 是 Hausdorff（`geom.total_hausdorff`），
   由连续性在邻近纤维上仍不同（紧性用 `proper`）。
6. versal：对受限得到的 `P` 用
   `Charts/Compat/Basic.versalPatch_of_classification`，分类映射由 UNIV 给出后把定义域缩到 `f ⁻¹' B₀`。
