/-!
# ⚠ OBSOLETE（已作废，仅作历史记录）

本文件证伪的是 **2026-12-24 19:08 之前** 的 `ImplicitAtlas.Full.AN.TopologicalSubmersionAt`
（旧定义要求 `e : ↥U ≃ₜ ℝⁿ × ℝᵐ` 满同胚到整个乘积，因而强制 `π (U) = Z`）。

维护卡 `FIX_AN_LOCAL_PRODUCT_SUBMERSION` 已于 19:08 COMPLETED，把该定义改为
「`e : ↥U → ℝⁿ × ℝᵐ` 是 `Topology.IsOpenEmbedding`」，并在
`src/ImplicitAtlas/Impl/Full/AN/TerminalAnalysis/RegularSetManifold.lean` 证明了
`regularSetIsManifold`。因此：

* `AN.GluingAnalysis` 第 1 合取项**现在是真的且已在主线证明**；
* 本文件的 `not_submersion` / `regularSetIsManifold_counterexample` / `not_gluingAnalysis` /
  `not_analysis_conjunction` 在当前主线下**不再可编译**（这是预期的）；
* `topologicalSubmersionAt_surjective` 同样只对旧定义成立。

保留本文件仅为记录根因分析与反例构造。审计与交接说明见
`docs/shared/notes/PR_ANALYSIS-target-audit-2026-12-24.md`。
-/

import ImplicitAtlas.Specs.Full.AN.GluingOrientation
import ImplicitAtlas.Specs.Full.EL.FredholmDeterminant
import ImplicitAtlas.Specs.Full.DM.GromovBasis

/-!
Independent re-verification (session `0eeee920`) that the locked target of `PR_ANALYSIS`
(`EL.FredholmAnalysis ∧ AN.GluingAnalysis ∧ DM.CurveFamilies`) is FALSE under the current
mainline specification.

Root cause: the first conjunct of `AN.GluingAnalysis` universally quantifies
`RegularSetIsManifold`, whose hypothesis `ProductProjectedChart = projectedChart ∧
SourceProductStructure` places no inclusion relation between the two neighbourhoods `U₁`
(of the projected chart) and `U₂` (of the source product structure), while the conclusion
`TopologicalSubmersionAt` forces the chart `e : ↥U ≃ₜ ℝⁿ × ℝᵐ` to be onto the *whole* product and
`φ : ℝⁿ ≃ₗ[ℝ] Z` to be a linear equivalence.  As `topologicalSubmersionAt_surjective` below shows,
that conclusion is not a local condition at all: it forces `π` restricted to `S` to be surjective
onto the whole target `Z`.
-/

namespace ImplicitAtlas.Full.AN.Impl.TerminalAnalysis

/-! ### The definition `TopologicalSubmersionAt` is not local -/

/-- Any point at all satisfying `TopologicalSubmersionAt` forces `π '' S = Z`: the conclusion of
B.1.1 (iii) as currently coded is a *global* surjectivity statement, not a local submersion
statement (for a genuine submersion, `π (U)` is only open in `Z`, not all of `Z`). -/
theorem topologicalSubmersionAt_surjective {M Z : Type} [TopologicalSpace M] [AddCommGroup Z]
    [Module ℝ Z] [TopologicalSpace Z] {π : M → Z} {S : Set M} {x : M} {n m : ℕ}
    (h : TopologicalSubmersionAt π S x n m) : ∀ z : Z, ∃ t ∈ S, π t = z := by
  obtain ⟨U, hUo, hx, hUr, e, φ, hproj⟩ := h
  intro z
  have ht : (e.symm (φ.symm z, 0) : M) ∈ U := (e.symm (φ.symm z, 0)).property
  refine ⟨e.symm (φ.symm z, 0), hUr ht, ?_⟩
  have h1 := hproj (e.symm (φ.symm z, 0))
  rw [Homeomorph.apply_symm_apply] at h1
  simpa using h1

/-! ### A concrete counterexample to the first conjunct of `AN.GluingAnalysis` -/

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
  intro h
  obtain ⟨t, ht, hval⟩ := topologicalSubmersionAt_surjective h v
  have : t.1 0 ≠ 1 := ht
  exact this (by simpa [hval, v_one] using rfl)

/-- First conjunct of `AN.GluingAnalysis` fails for `M = Z = E`, `b = Prod.fst`, `n = m = 1`. -/
theorem regularSetIsManifold_counterexample :
    ¬ RegularSetIsManifold reg (Prod.fst : E × E → E) 1 1 := by
  intro h
  obtain ⟨_, _, hs⟩ := h hyp
  exact not_submersion (hs _ zero_mem_reg)

/-- The first conjunct of `AN.GluingAnalysis` is false, hence so is `AN.GluingAnalysis`. -/
theorem not_gluingAnalysis : ¬ AN.GluingAnalysis := by
  intro h
  exact regularSetIsManifold_counterexample (h.1 (E × E) E reg Prod.fst 1 1)

/-- Hence the conjunction required by `src/Targets/PR_ANALYSIS.lean` is false. -/
theorem not_analysis_conjunction :
    ¬ (EL.FredholmAnalysis ∧ AN.GluingAnalysis ∧ DM.CurveFamilies) := by
  rintro ⟨_, h, _⟩
  exact not_gluingAnalysis h

end ImplicitAtlas.Full.AN.Impl.TerminalAnalysis
