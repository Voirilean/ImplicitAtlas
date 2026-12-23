# FA06 / FA08-A：解消数据未绑定到 §7.3 的构造，§§7.7–7.8 的若干陈述为假

发现于 FA08（session 9dae7c64-32db-4f01-ba39-634f9d160c52）。对照 Pardon v6 pp.62–73。

## 1. `ResolutionData`（FA06）是欠定的

论文 Def. 7.5.3 中的 `C_vir(f*X rel ∂;B)⁺`、`C_•(E;B)⁺`、`s_*`、`[E_α]` 都是 §7.3 的具体构造。
FA06 里它们（`relFModule`、`bdFModule`、`obstruction`、`sStarData`、`fundamentalCycle`）是自由字段。
因此任意 `ρ` 换成 `sStarData := 0, lamTilde := 0` 后仍是合法数据，
全部 (7.7.3) 系数为 0（下面的 `zeroLambda`、`twisted_zeroLambda`，已编译）。
扭系数不是由流范畴、图册、定向决定的。

另外，FA06 把系数环固定为 ℤ。论文 Convention 7.0.1 使用任意基环 R（要求 `#Γ_α` 在 R 中可逆）。
FA04 的 `AugmentationData.units` 在 `R = ℤ` 时迫使所有覆盖群平凡，
所以即使在 FA08 一侧补一个"典范性"谓词，也只能覆盖平凡覆盖群的情形。

## 2. 受影响的待证陈述

* `MatrixCoefficientStatement`（FA08-B，(7.8.2)）：推出沿每个解消单形的定向计数都是 0
  （`matrixCoefficient_forces_zero`，已编译）。
* `Prop774Statement`（FA08-A）：链映射 `f`、复形 `C` 与解消数据没有任何联系。
  只要有一个位于 `d 1` 上的解消 1-单形且退化条件成立，就推出任意 `(C, f)` 上 `f ≃ id`
  （`prop774_any_map`，已编译）；取 `f = 0`、`C ≠ 0`、`d = 0` 即矛盾。
* `FlowDescentStatement`（FA08-A）：`Htilde : DgNerveDiagram` 是任意的，未要求由 (7.7.3) 给出，
  缺少 Lemma 7.7.5 的条件 (ii)。此条只是读签名所得，没有编译反例。

## 3. 建议的修复（需要维护卡，涉及已锁定的 FA06 / FA08-A / FA08-B 文件）

1. `ResolutionData` 带上基环 `R`，并且复形、`s_*`、基本循环直接取 FA04 的构造
   （或要求与之有相容于乘法、内面的同构）。
2. FA08-A/B 的陈述只对由 (7.7.3) 从 `ρ` 构造出的 `Htilde`、`(C, f)` 量化；
   解消面映射 `ResolutionFaceData` 应要求限制全部数据，而不只是 `toSemiMap`。
3. 修复后 FA08 才能写出忠实的 `FA.FloerTheory`。

## 4. 验证源码（`lake lean`，Lean 4.16.0，job d26a8bff-5462-4c2c-b765-b445bed4ee9e，PASSED）

```lean
import ImplicitAtlas.Specs.Full.FA.RegularCounting

noncomputable section
namespace ImplicitAtlas.Full.FA
namespace FA08Flaw

open scoped Classical

universe uS uM

variable {Z : SemiBase} {P : Generators Z} {H : Type} [Group H]
  {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
  {ω : CornerAtlas.EquivariantCoherentOrientation E A} {n : ℕ}

/-- From any resolution datum one gets another one over the same simplex with `s_* = 0`
and `λ̃ = 0`: every field of `ResolutionData` is still satisfied. -/
def zeroLambda (ρ : ResolutionData E A ω n) : ResolutionData E A ω n :=
  { ρ with
    sStarData := fun _ _ => 0
    sStarData_chain := fun _ _ => by simp
    lamTilde := fun _ => 0
    pi_lamTilde := fun t => by simp
    lamTilde_invariant := fun g t => by
      rw [map_zero] }

theorem zeroLambda_toSemiMap (ρ : ResolutionData E A ω n) :
    (zeroLambda ρ).toSemiMap = ρ.toSemiMap := rfl

/-- All twisted coefficients (7.7.3) of `zeroLambda ρ` vanish. -/
theorem twisted_zeroLambda (ρ : ResolutionData E A ω n)
    (t : FlowTriple (Generators.pullback (zeroLambda ρ).toSemiMap.toHom P)) :
    twistedCoefficient (zeroLambda ρ) t = 0 := by
  have h : (zeroLambda ρ).lamTilde t = 0 := rfl
  unfold twistedCoefficient
  rw [h, map_zero, map_zero]

/-- Consequently `(7.8.2)` as stated (`MatrixCoefficientStatement`) forces every oriented count
of an everywhere regular flow category to vanish along every resolution simplex. -/
theorem matrixCoefficient_forces_zero {Z : SemiBase.{0}} {P : Generators.{0, 0} Z}
    {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
    {ω : CornerAtlas.EquivariantCoherentOrientation E A}
    (orientEval : ∀ (t : FlowTriple P) (h : E.X.Supp t)
      (x : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h)),
      ↥((ω.O t (FModule.Strata.top E.X t h)).fiber x) →ₗ[ℤ] ℤ)
    (hfin : ∀ t : FlowTriple P, Finite ↥(E.X.obj t))
    (hstmt : MatrixCoefficientStatement E A ω orientEval hfin)
    (hreg : IsEverywhereRegular A.toCornerAtlas)
    (ρ : ResolutionData E A ω n)
    (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) :
    regularTripleCount E ω orientEval hfin (t.along ρ.toSemiMap.toHom) = 0 := by
  have h := hstmt hreg (zeroLambda ρ) t
  rw [twisted_zeroLambda] at h
  exact h.symm

/-- `Prop774Statement` concludes that an ARBITRARY chain map `f` of an ARBITRARY dg module is
chain homotopic to the identity, as soon as one resolution 1-simplex lies over `d 1`. -/
theorem prop774_any_map
    (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    {v : Z.cell 0} (d : ∀ i : ℕ, Z.cell i)
    (hv : ∀ i, Z.vertex (d i) = v) (hv' : ∀ i, Z.lastVertex (d i) = v)
    (R : Type*) [CommRing R]
    (reg : ∀ p : P.gen v, Set (degenerateFlowSpace E d hv hv' 1 p p))
    (orient : ∀ p : P.gen v, degenerateFlowSpace E d hv hv' 1 p p → R)
    (hcond : DegenerateSystemConditions E d hv hv' R reg orient)
    (S : Type uS) [Ring S] (G : GradedRingStr S) (C : DgModule.{uS, uM} S G)
    (ρ₁ : ResolutionData E A ω 1) (f : DgModule.ChainMap C C)
    (hEdge : ρ₁.toSemiMap.app 1 (topStdSimplex 1) = d 1)
    (hstmt : ∀ (εFun : (P.gen v → R) → (P.gen v → R)) h,
      Prop774Statement E A ω d hv hv' R reg orient S G C ρ₁ f εFun hEdge h) :
    DgModule.ChainHomotopic f (DgModule.ChainMap.id C) := by
  have h0 : ρ₁.toSemiMap.app 0 ((SemiBase.stdSimplex 1).vertex (topStdSimplex 1)) = v := by
    rw [show (SemiBase.stdSimplex 1).vertex (topStdSimplex 1) =
      (SemiBase.stdSimplex 1).face (topStdSimplex 1) (fun _ => 0) (strictMono_fin_one _) from rfl]
    rw [ρ₁.toSemiMap.comm, hEdge]
    exact hv 1
  have h1 : ρ₁.toSemiMap.app 0 ((SemiBase.stdSimplex 1).lastVertex (topStdSimplex 1)) = v := by
    rw [show (SemiBase.stdSimplex 1).lastVertex (topStdSimplex 1) =
      (SemiBase.stdSimplex 1).face (topStdSimplex 1) (fun _ => Fin.last 1) (strictMono_fin_one _) from rfl]
    rw [ρ₁.toSemiMap.comm, hEdge]
    exact hv' 1
  exact (hstmt (fun x q => x q - ∑ᶠ p : P.gen v,
      x p * (twistedCoefficientAt ρ₁ (topStdSimplex 1)
        (cast (congrArg P.gen h0.symm) p) (cast (congrArg P.gen h1.symm) q) : R))
    (fun _ _ => rfl) hcond).2.1

end FA08Flaw
end ImplicitAtlas.Full.FA
end
```
