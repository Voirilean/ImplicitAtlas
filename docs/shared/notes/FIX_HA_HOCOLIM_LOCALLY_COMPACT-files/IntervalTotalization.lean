import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.HA.HomotopyDescent
import ImplicitAtlas.Specs.Full.HA.HomotopyTensor
/- 复用 HA07 Impl 中已有的 `DiagramHom.id` / `DiagramHom.comp` 与 `totalMap_id` / `totalMap_comp`
（`Impl/Full/HA/HomotopyTensor/Basic.lean`），避免重复定义造成命名冲突。 -/
import ImplicitAtlas.Impl.Full.HA.HomotopyTensor.Basic

open CategoryTheory CategoryTheory.Limits
open scoped Classical DirectSum

noncomputable section
namespace ImplicitAtlas.Full.HA

/-! ## 同伦图态射的补充引理 -/

section DiagramHomCore
variable {R : Type} [CommRing R] {S : Type} [PartialOrder S] [Fintype S]

/-- 同伦图态射由其逐区间分量决定。 -/
@[ext] theorem DiagramHom.ext {F G : Diagram R S} (u v : DiagramHom F G)
    (h : ∀ a b (h' : a ≤ b), u.app a b h' = v.app a b h') : u = v := by
  obtain ⟨a, ha⟩ := u
  obtain ⟨b, hb⟩ := v
  have hab : a = b := by
    funext x y z
    exact h x y z
  subst hab
  rfl

variable {F G H : Diagram R S}

/-- 链映射与次数迁移映射交换。 -/
theorem castX_app {C D : ComplexOf R} (f : C ⟶ D) {a b : ℤ} (h : a = b) (x : ↥(C.X a)) :
    f.f b (castX C h x) = castX D h (f.f a x) := by
  subst h
  simp [castX]

/-- 顶点包含对同伦图态射自然（旗值层面的交换性）。 -/
theorem flagValue_castX_app (u : DiagramHom F G) (p : ℕ) (σ : BarFlag S p) {a b : ℤ} (h : a = b)
    (x : ↥((flagValue F σ).X a)) :
    (u.app (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))).f b (castX (flagValue F σ) h x)
      = castX (flagValue G σ) h ((u.app (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))).f a x) :=
  castX_app _ h x

/-- 顶点包含对同伦图态射自然。 -/
theorem vertexIncl_naturality (u : DiagramHom F G) (s : S) :
    u.app s s le_rfl ≫ vertexIncl G s = vertexIncl F s ≫ totalMap u := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  show vertexInclAux G s q ((u.app s s le_rfl).f q x) = flagSumMap u q (vertexInclAux F s q x)
  simp only [vertexInclAux, LinearMap.comp_apply]
  rw [flagSumMap_in, flagColumnMap_in]
  exact (congrArg (flagSumIn G 0 q)
    (congrArg (flagIn G 0 (q + ((0 : ℕ) : ℤ)) (vertexFlag s))
      (flagValue_castX_app u 0 (vertexFlag s) (show q = q + ((0 : ℕ) : ℤ) by simp) x))).symm

/-- 恒等律。 -/
theorem DiagramHom.id_comp (u : DiagramHom F G) :
    DiagramHom.comp (DiagramHom.id F) u = u :=
  DiagramHom.ext _ _ fun a b h => by simp [DiagramHom.comp, DiagramHom.id]

theorem DiagramHom.comp_id (u : DiagramHom F G) :
    DiagramHom.comp u (DiagramHom.id G) = u :=
  DiagramHom.ext _ _ fun a b h => by simp [DiagramHom.comp, DiagramHom.id]

end DiagramHomCore

/-! ## A.7.1 / A.8：取值于同伦 K-复形的同伦图 -/

variable {R : Type} [CommRing R] {X S : Type} [TopologicalSpace X] [PartialOrder S] [Fintype S]

/-- Pardon A.7.1 + A.8: homotopy diagram over the finite poset `S` with values in homotopy
K-sheaves on `X`. -/
structure KDiagram (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] (S : Type)
    [PartialOrder S] [Fintype S] where
  obj (a b : S) (h : a ≤ b) : KComplex R X
  map {a b c d : S} (h : a ≤ b) (i : c ≤ d) (l : a ≤ c) (r : d ≤ b) : KArrow (obj a b h) (obj c d i)
  map_id (K : KSet X) {a b : S} (h : a ≤ b) : (map h h le_rfl le_rfl).app K = 𝟙 ((obj a b h).obj K)
  map_comp (K : KSet X) {a b c d e f : S} (h : a ≤ b) (i : c ≤ d) (j : e ≤ f) (l : a ≤ c) (r : d ≤ b)
      (l' : c ≤ e) (r' : f ≤ d) :
      (map h i l r).app K ≫ (map i j l' r').app K = (map h j (l.trans l') (r'.trans r)).app K

/-- 逐区间为同伦 K-复形 (A.8.1 的假设)。 -/
def homKDiagram (F : KDiagram R X S) : Prop := ∀ a b : S, ∀ h : a ≤ b, homK (F.obj a b h)

/-- 逐区间为纯同伦 K-复形 (A.8.2 的假设)。 -/
def pureKDiagram (F : KDiagram R X S) : Prop := ∀ a b : S, ∀ h : a ≤ b, pureK (F.obj a b h)

/-- Objectwise evaluation at `K`: a `Diagram R S` in the sense of A.7.1. -/
def diagramAt (F : KDiagram R X S) (K : KSet X) : Diagram R S where
  obj a b h := (F.obj a b h).obj K
  map h i l r := (F.map h i l r).app K
  map_id h := F.map_id K h
  map_comp h i j l r l' r' := F.map_comp K h i j l r l' r'

/-- The restriction chain maps, assembled into a map of diagrams. -/
def diagramHomAt (F : KDiagram R X S) {K L : KSet X} (h : L.1 ⊆ K.1) :
    DiagramHom (diagramAt F K) (diagramAt F L) where
  app a b h' := (F.obj a b h').res K L h
  naturality hab i l r := ((F.map hab i l r).naturality K L h).symm

/-- 恒等限制同伦图态射。 -/
theorem diagramHomAt_id (F : KDiagram R X S) (K : KSet X) :
    diagramHomAt F (Set.Subset.refl K.1) = DiagramHom.id (diagramAt F K) :=
  DiagramHom.ext _ _ fun a b h' => (F.obj a b h').res_id K

/-- 限制同伦图态射的复合。 -/
theorem diagramHomAt_comp (F : KDiagram R X S) {K L M : KSet X} (h : L.1 ⊆ K.1) (g : M.1 ⊆ L.1) :
    DiagramHom.comp (diagramHomAt F h) (diagramHomAt F g) = diagramHomAt F (g.trans h) :=
  DiagramHom.ext _ _ fun a b h' => (F.obj a b h').res_comp K L M h g

/-- Objectwise totalization (A.7.2). -/
def totalKDiagram (F : KDiagram R X S) : KComplex R X where
  obj K := totalDiagram (diagramAt F K)
  res K L h := totalMap (diagramHomAt F h)
  res_id K := by
    show totalMap (diagramHomAt F (Set.Subset.refl K.1)) = 𝟙 (totalDiagram (diagramAt F K))
    rw [diagramHomAt_id]
    exact totalMap_id _
  res_comp K L M h g := by
    show totalMap (diagramHomAt F h) ≫ totalMap (diagramHomAt F g)
      = totalMap (diagramHomAt F (g.trans h))
    rw [← totalMap_comp, diagramHomAt_comp]

/-- Inclusion of the diagonal vertex `s` into the totalization. -/
def vertexInclK (F : KDiagram R X S) (s : S) : KArrow (F.obj s s le_rfl) (totalKDiagram F) where
  app K := vertexIncl (diagramAt F K) s
  naturality K L h := by
    dsimp only
    exact vertexIncl_naturality (diagramHomAt F h) s

variable (R X S) in
/-- Lemma A.8.1 (under Pardon Convention A.0.1: `X` is locally compact Hausdorff). -/
def HocolimHomotopyKStatement : Prop :=
  ∀ [T2Space X] [LocallyCompactSpace X] (F : KDiagram R X S),
    homKDiagram F → homK (totalKDiagram F)

end ImplicitAtlas.Full.HA
end
