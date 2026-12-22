import ImplicitAtlas.Impl.Full.FA.FModuleCompose.Confluence

/-! # Pardon (7.1.6): composition of a word in an F-module

The auxiliary choice of a first operation is made on the decomposition alone.
The three local commutation laws allow us to replace it by any first operation.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA.FModule
open CategoryTheory MonoidalCategory FlowFactors
open scoped Classical
universe v u
variable {Z : SemiBase} {P : Generators Z} {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {t : FlowTriple P} (W : FModule C P)

/-- At the trivial decomposition the tensor product is a unit followed by
the unique factor, whose indexing triple is propositionally equal to t. -/
def topEvaluation (t : FlowTriple P) : W.tensorFactors (top t) ⟶ W.obj t :=
  (λ_ (W.obj ((top t).factor (Fin.last 0)))).hom ≫
    eqToHom (congrArg W.obj (top_factor t (Fin.last 0)))

private def firstOperation (a : FlowFactors t) (h : a.codim ≠ 0) :
    Σ b : FlowFactors t, {c : Coarsens a b // c.IsProd ∨ c.IsFace} :=
  Classical.choice (by
    obtain ⟨b, c, hc⟩ := a.exists_elementary h
    exact ⟨⟨b, ⟨c, hc⟩⟩⟩)

/-- The composite (7.1.6) of the m − 1 products and n − ℓ face maps. -/
def compose (a : FlowFactors t) : W.tensorFactors a ⟶ W.obj t :=
  if h : a.codim = 0 then
    eqToHom (congrArg W.tensorFactors ((codim_eq_zero_iff a).mp h)) ≫ W.topEvaluation t
  else
    let s := firstOperation a h
    W.elemStep s.2.val s.2.property ≫ compose s.1
termination_by a.codim
decreasing_by
  exact Nat.lt_of_succ_le (le_of_eq (s.2.val.codim_elementary s.2.property))

theorem compose_top (t : FlowTriple P) :
    W.compose (top t) =
      (λ_ (W.obj ((top t).factor (Fin.last 0)))).hom ≫
        eqToHom (congrArg W.obj (top_factor t (Fin.last 0))) := by
  rw [compose, dif_pos (codim_top t), eqToHom_refl, Category.id_comp]
  rfl

/-- Every permissible first operation gives the same composite, including
operations away from the positions chosen in the recursion. -/
theorem elemStep_compose {a b : FlowFactors t} (c : Coarsens a b)
    (hc : c.IsProd ∨ c.IsFace) : W.elemStep c hc ≫ W.compose b = W.compose a := by
  refine W.follows_all_steps W.compose ?_ a c hc
  intro x hx
  let s := firstOperation x hx
  refine ⟨s.1, s.2.val, s.2.property, ?_⟩
  conv => rhs; rw [compose, dif_neg hx]

/-- A complete execution of (7.1.6). The indices count products and faces
separately, and the last index is the actual resulting morphism. -/
inductive Evaluation : (a : FlowFactors t) → ℕ → ℕ → (W.tensorFactors a ⟶ W.obj t) → Prop
  | top : Evaluation (FlowFactors.top t) 0 0 (W.topEvaluation t)
  | prod {a b : FlowFactors t} {p q : ℕ} {f : W.tensorFactors b ⟶ W.obj t}
      (c : Coarsens a b) (h : c.IsProd) (tail : Evaluation b p q f) :
      Evaluation a (p + 1) q (W.elemStep c (Or.inl h) ≫ f)
  | face {a b : FlowFactors t} {p q : ℕ} {f : W.tensorFactors b ⟶ W.obj t}
      (c : Coarsens a b) (h : c.IsFace) (tail : Evaluation b p q f) :
      Evaluation a p (q + 1) (W.elemStep c (Or.inr h) ≫ f)

end ImplicitAtlas.Full.FA.FModule
end
