# PR_ANALYSIS · `AN.GluingAnalysis` 第 1 合取项为假（已再次远程编译证伪）

- 日期：2026-12-24，会话 `02b708d7-895a-41f3-8a7e-83feb8d24fb1`，作业 `d82bbf68-758d-4721-948d-d72f3dec1096` PASSED。
- 根因：`Specs/Full/AN/GluingOrientation.lean` 中 `ProductProjectedChart := projectedChart ∧ SourceProductStructure`，
  两个定义里的邻域 `U₁`（投影图卡）与 `U₂`（乘积结构）互无包含关系；而 `TopologicalSubmersionAt` 要求
  `e : ↥U ≃ₜ ℝⁿ×ℝᵐ` 满射且 `φ : ℝⁿ ≃ₗ Z` 线性等价，于是必有 `b(U) = Z`，一般情形下无法推出。
- 反例：`E = EuclideanSpace ℝ (Fin 1)`，`M = E × E`，`Z = E`，`b = Prod.fst`，`reg = {t | t.1 0 ≠ 1}`，`n = m = 1`。
  每点 `x ∈ reg` 取 `Q = M`、`g = id`、`q₀ = x`、`a = Prod.fst`（`projectedChart` 在 `U₁ = reg` 上成立），
  并在 `U₂ = univ` 上取恒等乘积结构（`SourceProductStructure` 成立）。但原点处若存在淹没图卡 `e, φ`，
  则 `t = e.symm (φ.symm v, 0) ∈ U ⊆ reg`，而投影公式强制 `b t = v = (1)`，与 `t ∈ reg` 矛盾。
- 修复建议（需维护卡修改 Specs）：在 `ProductProjectedChart` 中要求乘积结构邻域含于投影图卡邻域（`U₂ ⊆ U₁`），
  或把 `SourceProductStructure` 直接定义在 `projectedChart` 的同一个 `U` 上。

完整 Lean 代码（`scratch/Refute.lean`，仅导入 `ImplicitAtlas.Specs.Full.AN.GluingOrientation`）：

```lean
import ImplicitAtlas.Specs.Full.AN.GluingOrientation

namespace ImplicitAtlas.Full.AN.Impl.TerminalAnalysis

private abbrev E := EuclideanSpace ℝ (Fin 1)

/-- `v = (1) ∈ E`. -/
private def v : E := (fun _ : Fin 1 => (1 : ℝ))

/-- The "regular set" `{t | t₁ ≠ 1}`; it is open and contains the origin. -/
private def reg : Set (E × E) := {t | t.1 0 ≠ 1}

private theorem v_one : v 0 = 1 := rfl

private theorem reg_open : IsOpen reg := by
  show IsOpen ((fun t : E × E => t.1 0) ⁻¹' {y : ℝ | y ≠ 1})
  exact ((continuous_apply 0).comp (continuous_fst : Continuous (Prod.fst : E × E → E))).isOpen_preimage
    {y : ℝ | y ≠ 1} isOpen_ne

private theorem zero_mem_reg : (0, 0) ∈ reg := by
  simp [reg]

/-- The chart `g = id`, `a = b = Prod.fst` on `U = reg` witnesses `projectedChart`. -/
private theorem projected_id (x : E × E) (hx : x ∈ reg) :
    projectedChart (id : E × E → E × E) x x reg Prod.fst Prod.fst := by
  refine ⟨rfl, reg, reg_open, hx, by simpa using reg_open, by simp, fun t _ => rfl, ?_⟩
  refine ⟨Homeomorph.setCongr (Set.image_id reg).symm, fun t => rfl⟩

/-- The identity product structure on `univ` witnesses `SourceProductStructure` for every `x`. -/
private theorem product_id (x : E × E) :
    SourceProductStructure (Prod.fst : E × E → E) x 1 1 := by
  exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, (Homeomorph.Set.univ (E × E)).trans
    (Homeomorph.refl _), LinearEquiv.refl ℝ E, fun _ => rfl⟩

/-- Every point of `reg` is covered by a product-projected chart. -/
private theorem hyp : ∀ x ∈ reg, ∃ Q : Type, ∃ topology : TopologicalSpace Q, ∃ g : Q → E × E,
    ∃ q₀ : Q, ∃ a : Q → E,
      @ProductProjectedChart (E × E) E _ _ _ _ Q topology g q₀ x reg a Prod.fst 1 1 := by
  intro x hx
  exact ⟨E × E, inferInstance, id, x, Prod.fst, projected_id x hx, product_id x⟩

/-- No topological submersion chart at the origin: the point above `v` lies outside `reg`. -/
private theorem not_submersion :
    ¬ TopologicalSubmersionAt (Prod.fst : E × E → E) reg (0, 0) 1 1 := by
  rintro ⟨U, hUo, hU0, hUr, e, φ, hproj⟩
  set t : ↥U := e.symm (φ.symm v, 0) with ht
  have h1 : (t : E × E).1 = φ ((e t).1) := hproj t
  have h2 : e t = (φ.symm v, 0) := by rw [ht]; exact e.apply_symm_apply _
  rw [h2] at h1
  simp only [Prod.fst, φ.symm_apply_apply] at h1
  have hmem : (t : E × E) ∈ reg := hUr (Subtype.prop t)
  simp only [reg, Set.mem_setOf_eq, h1, φ.apply_symm_apply, v_one] at hmem
  exact hmem v_one

/-- First conjunct of `AN.GluingAnalysis` fails for `M = Z = E`, `b = Prod.fst`, `n = m = 1`. -/
theorem regularSetIsManifold_counterexample :
    ¬ RegularSetIsManifold reg (Prod.fst : E × E → E) 1 1 := by
  intro h
  obtain ⟨_, _, hs⟩ := h hyp
  exact not_submersion (hs _ zero_mem_reg)

end ImplicitAtlas.Full.AN.Impl.TerminalAnalysis
```
