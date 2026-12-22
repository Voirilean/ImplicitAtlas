import Mathlib
import ImplicitAtlas.Specs.Full.AN.Floer.MorseSimplex
import ImplicitAtlas.Specs.Full.HF.ContinuationFamilies
import ImplicitAtlas.Specs.Full.HF.BrokenTrajectories

/-!
# Pardon Def. 10.1.3–4, (10.1.1)–(10.1.4) · 延拓参数与标准 Morse 流（汇点模块）

HF02 的汇点模块。它汇集两张子卡的定义与待证陈述，并给出 (10.1.1)–(10.1.2) 的命名接口：

* `ImplicitAtlas.Specs.Full.HF.ContinuationFamilies`（HF02A，Def. 10.1.3、(10.1.1)）：
  延拓光滑族 `H•`、`J•`、`JH•`（`HFamily`、`JFamily`、`HCell`、`JCell`、`JHCell`）、
  面与退化映射 `simplexMap`/`pullback`、可缩 Kan 延拓的量化命题 `FamiliesAreContractibleKan`；
* `ImplicitAtlas.Specs.Full.HF.BrokenTrajectories`（HF02B，Def. 10.1.4、(10.1.2)–(10.1.4)）：
  破碎轨迹 `BrokenTrajectory`、平移等价 `TranslationEquiv`/`BrokenEquiv`、立方体参数
  `CubeParametrization`、乘积与面映射 `FaceMapsStatement`；
* 本模块：有序参数空间 `orderedParameter`（(10.1.1) 去掉恒为 `0` 的 `x₀` 之后的有序单纯形，
  `0 ≤ x₁ ≤ ⋯ ≤ xₙ ≤ 1`）、势能 `simplexPotential`（`f(x) = Σ cos(π xᵢ)`）与
  按 (10.1.2) 取正号的流向量场 `simplexVelocity`（`π sin(π xᵢ)`）。它们是
  `ImplicitAtlas.Full.AN.floerSimplex`、`AN.FloerSimplex.potential`、`AN.FloerSimplex.velocity`
  的命名别名（定义上相等），以便 HF 系列模块不必直接依赖 `AN` 命名空间。
-/

noncomputable section
namespace ImplicitAtlas.Full.HF

/-- The ordered parameter space of (10.1.1) with the redundant initial coordinate `x₀ = 0`
removed: `0 ≤ x₁ ≤ ⋯ ≤ xₙ ≤ 1` (Lean index `j` is the paper coordinate `j + 1`). -/
def orderedParameter (n : ℕ) : Set (Fin n → ℝ) := AN.floerSimplex n

/-- The Morse potential `f(x) = Σᵢ cos(π xᵢ)` of Definition 10.1.4. -/
def simplexPotential {n : ℕ} (x : Fin n → ℝ) : ℝ := AN.FloerSimplex.potential x

/-- The flow vector field of (10.1.2), with the positive sign: the `i`-th component is
`π sin(π xᵢ)`. -/
def simplexVelocity {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ := AN.FloerSimplex.velocity x i

theorem mem_orderedParameter_iff {n : ℕ} (x : Fin n → ℝ) :
    x ∈ orderedParameter n ↔ Monotone x ∧ ∀ i, 0 ≤ x i ∧ x i ≤ 1 := Iff.rfl

theorem orderedParameter_eq (n : ℕ) : orderedParameter n = AN.floerSimplex n := rfl

theorem simplexPotential_eq {n : ℕ} (x : Fin n → ℝ) :
    simplexPotential x = ∑ i : Fin n, Real.cos (Real.pi * x i) := rfl

theorem simplexVelocity_eq {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    simplexVelocity x i = Real.pi * Real.sin (Real.pi * x i) := rfl

end ImplicitAtlas.Full.HF
end
