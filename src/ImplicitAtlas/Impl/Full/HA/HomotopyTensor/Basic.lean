/-
HA07 · Impl：同伦余极限 / 张量图的基本可证事实 (Pardon A.7)。

* 有限偏序中 "唯一极大元" 即最大元 (A.7.3 假设的等价形式)，及 A.7.3 陈述的 `IsTop` 版本；
* 晶格路径的首末格点；
* 同伦图态射的恒等/复合及其诱导总映射的函子性 (A.7.4 的自然箭头)；
* 张量图的对象/结构映射的定义展开。

本文件只含已证事实，不含 `sorry`；A.7.3、A.7.4、(A.7.2) 链映射性与拟同构性仍留作 Spec 中的待证陈述。
-/
import Mathlib
import ImplicitAtlas.Specs.Full.HA.HomotopyTensor

open CategoryTheory

noncomputable section

namespace ImplicitAtlas.Full.HA

open scoped Classical DirectSum

/-! ## 有限偏序的唯一极大元 -/

section Poset

variable {S : Type} [PartialOrder S] [Finite S]

/-- 有限偏序中每个元素都在某个极大元之下。 -/
theorem exists_isMax_ge (s : S) : ∃ m : S, s ≤ m ∧ IsMax m := by
  obtain ⟨m, hm, hmax⟩ := (wellFounded_gt (α := S)).has_min {m : S | s ≤ m} ⟨s, le_rfl⟩
  refine ⟨m, hm, fun b hb => ?_⟩
  have hsb : s ≤ b := hm.trans hb
  by_contra hne
  exact hmax b hsb (lt_of_le_not_le hb hne)

/-- 有限偏序中 "唯一极大元" 就是最大元。 -/
theorem isTop_of_unique_isMax {top : S} (huniq : ∀ s : S, IsMax s → s = top) : IsTop top := by
  intro s
  obtain ⟨m, hsm, hm⟩ := exists_isMax_ge s
  rw [← huniq m hm]
  exact hsm

end Poset

section Terminal

variable (R : Type) [CommRing R] (S : Type) [PartialOrder S] [Fintype S]

/-- Lemma A.7.3 的陈述等价于其 `IsTop` 形式 (有限偏序中唯一极大元即最大元)。 -/
theorem hocolimTerminalStatement_iff_isTop :
    HocolimTerminalStatement R S ↔
      ∀ (F : Diagram R S) (top : S), IsTop top → RightShrinkQuasiIso F →
        isQuasiIso (vertexIncl F top) := by
  constructor
  · intro H F top htop hF
    refine H F top ?_ ?_ hF
    · intro b _
      exact htop b
    · intro s hs
      exact le_antisymm (htop s) (hs (htop s))
  · intro H F top hmax huniq hF
    exact H F top (isTop_of_unique_isMax huniq) hF

end Terminal

/-! ## 晶格路径的首末格点 -/

section Paths

variable {S T : Type} [PartialOrder S] [PartialOrder T]

omit [PartialOrder S] [PartialOrder T] in
theorem LatticePath.invCount_def {p q : ℕ} (π : LatticePath p q) :
    π.invCount = ∑ k : Fin (p + q),
      if (π.pos k.succ).2.val = (π.pos k.castSucc).2.val + 1 then (π.pos k.castSucc).1.val
      else 0 := rfl

theorem LatticePath.flag_apply {p q : ℕ} (π : LatticePath p q) (σ : BarFlag S p)
    (τ : BarFlag T q) (k : Fin (p + q + 1)) :
    π.flag σ τ k = (σ (π.pos k).1, τ (π.pos k).2) := rfl

/-- 晶格路径的首项是 `(σ₀, τ₀)`。 -/
theorem LatticePath.flag_zero {p q : ℕ} (π : LatticePath p q) (σ : BarFlag S p)
    (τ : BarFlag T q) : π.flag σ τ 0 = (σ 0, τ 0) := by
  rw [LatticePath.flag_apply, π.start]

/-- 晶格路径的末项是 `(σ_p, τ_q)`。 -/
theorem LatticePath.flag_last {p q : ℕ} (π : LatticePath p q) (σ : BarFlag S p)
    (τ : BarFlag T q) : π.flag σ τ (Fin.last (p + q)) = (σ (Fin.last p), τ (Fin.last q)) := by
  rw [LatticePath.flag_apply, π.stop]

end Paths

/-! ## 同伦图态射的函子性 -/

section Functoriality

variable {R : Type} [CommRing R] {S : Type} [PartialOrder S] [Fintype S]

/-- 恒等同伦图态射。 -/
def DiagramHom.id (F : Diagram R S) : DiagramHom F F where
  app _ _ _ := 𝟙 _
  naturality _ _ _ _ := by simp

/-- 同伦图态射的复合。 -/
def DiagramHom.comp {F G H : Diagram R S} (u : DiagramHom F G) (v : DiagramHom G H) :
    DiagramHom F H where
  app a b h := u.app a b h ≫ v.app a b h
  naturality h i l r := by
    rw [← Category.assoc, u.naturality, Category.assoc, v.naturality, Category.assoc]

theorem flagSumMap_id (F : Diagram R S) (q : ℤ) (x : flagSum F q) :
    flagSumMap (DiagramHom.id F) q x = x := by
  have key : flagSumMap (DiagramHom.id F) q = LinearMap.id := by
    refine DirectSum.linearMap_ext R fun p => ?_
    refine DirectSum.linearMap_ext R fun σ => ?_
    refine LinearMap.ext fun y => ?_
    show flagSumMap (DiagramHom.id F) q (flagSumIn F p q (flagIn F p (q + (p : ℤ)) σ y)) =
      flagSumIn F p q (flagIn F p (q + (p : ℤ)) σ y)
    rw [flagSumMap_in, flagColumnMap_in]
    rfl
  exact LinearMap.congr_fun key x

theorem flagSumMap_comp {F G H : Diagram R S} (u : DiagramHom F G) (v : DiagramHom G H) (q : ℤ)
    (x : flagSum F q) :
    flagSumMap (u.comp v) q x = flagSumMap v q (flagSumMap u q x) := by
  have key : flagSumMap (u.comp v) q = (flagSumMap v q).comp (flagSumMap u q) := by
    refine DirectSum.linearMap_ext R fun p => ?_
    refine DirectSum.linearMap_ext R fun σ => ?_
    refine LinearMap.ext fun y => ?_
    show flagSumMap (u.comp v) q (flagSumIn F p q (flagIn F p (q + (p : ℤ)) σ y)) =
      flagSumMap v q (flagSumMap u q (flagSumIn F p q (flagIn F p (q + (p : ℤ)) σ y)))
    rw [flagSumMap_in, flagColumnMap_in, flagSumMap_in, flagColumnMap_in, flagSumMap_in,
      flagColumnMap_in]
    rfl
  exact LinearMap.congr_fun key x

/-- 总映射保持恒等。 -/
theorem totalMap_id (F : Diagram R S) : totalMap (DiagramHom.id F) = 𝟙 (totalDiagram F) := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact flagSumMap_id F q x

/-- 总映射保持复合。 -/
theorem totalMap_comp {F G H : Diagram R S} (u : DiagramHom F G) (v : DiagramHom G H) :
    totalMap (u.comp v) = totalMap u ≫ totalMap v := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact flagSumMap_comp u v q x

end Functoriality

/-! ## 张量图的展开 -/

section TensorUnfold

variable {R : Type} [CommRing R] {S T : Type} [PartialOrder S] [Fintype S]
  [PartialOrder T] [Fintype T]

theorem Diagram.tensor_obj (F : Diagram R S) (G : Diagram R T) (a b : S × T) (h : a ≤ b) :
    (F.tensor G).obj a b h = tensorCx (F.obj a.1 b.1 h.1) (G.obj a.2 b.2 h.2) := rfl

theorem Diagram.tensor_map (F : Diagram R S) (G : Diagram R T) {a b c d : S × T} (h : a ≤ b)
    (i : c ≤ d) (l : a ≤ c) (r : d ≤ b) :
    (F.tensor G).map h i l r =
      tensorMap (F.map h.1 i.1 l.1 r.1) (G.map h.2 i.2 l.2 r.2) := rfl

end TensorUnfold

end ImplicitAtlas.Full.HA

end
