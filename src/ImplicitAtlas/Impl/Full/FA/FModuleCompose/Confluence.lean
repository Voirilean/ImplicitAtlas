import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdProd.Main
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.FaceFace.Main
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdFace.Main

/-! # From the three local identities to compatibility in Pardon (7.1.6) -/
noncomputable section
namespace ImplicitAtlas.Full.FA.FModule
open CategoryTheory MonoidalCategory FlowFactors
universe v u
variable {Z : SemiBase} {P : Generators Z} {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {t : FlowTriple P} (W : FModule C P)

/-- Interchanging the two branches reverses the comparison of their maps. -/
private theorem flipDiamond {a b b' : FlowFactors t}
    {c : Coarsens a b} {h : c.IsProd ∨ c.IsFace}
    {c' : Coarsens a b'} {h' : c'.IsProd ∨ c'.IsFace}
    (d : W.Diamond c h c' h') : W.Diamond c' h' c h := by
  rcases d with ⟨e, -⟩ | ⟨w, d₁, e₁, d₂, e₂, eq⟩
  · exact Or.inl ⟨e.symm, W.elemStep_congr c' h' c h e.symm⟩
  · exact Or.inr ⟨w, d₂, e₂, d₁, e₁, eq.symm⟩

theorem elemStep_diamond {a b b' : FlowFactors t}
    (c : Coarsens a b) (h : c.IsProd ∨ c.IsFace)
    (c' : Coarsens a b') (h' : c'.IsProd ∨ c'.IsFace) :
    W.Diamond c h c' h' := by
  rcases h with hp | hf <;> rcases h' with hp' | hf'
  · exact W.elemStep_diamond_prod_prod c hp c' hp'
  · exact W.elemStep_diamond_prod_face c hp c' hf'
  · exact W.flipDiamond (W.elemStep_diamond_prod_face c' hp' c hf)
  · exact W.elemStep_diamond_face_face c hf c' hf'

/-- A family compatible with just one first step at every nontrivial word
is compatible with every first step.  No cancellation of morphisms is used. -/
theorem follows_all_steps (f : ∀ a : FlowFactors t, W.tensorFactors a ⟶ W.obj t)
    (one : ∀ a : FlowFactors t, a.codim ≠ 0 →
      ∃ (b : FlowFactors t) (c : Coarsens a b) (h : c.IsProd ∨ c.IsFace),
        W.elemStep c h ≫ f b = f a)
    (a : FlowFactors t) :
    ∀ {b : FlowFactors t} (c : Coarsens a b) (h : c.IsProd ∨ c.IsFace),
      W.elemStep c h ≫ f b = f a := by
  induction a using (measure (fun x : FlowFactors t => x.codim)).wf.induction with
  | h a ih =>
    intro b c h
    have dec := c.codim_elementary h
    obtain ⟨b', c', h', eq⟩ := one a (by omega)
    refine Eq.trans ?_ eq
    rcases W.elemStep_diamond c h c' h' with ⟨e, same⟩ | ⟨w, d₁, e₁, d₂, e₂, sq⟩
    · subst b'
      rw [eqToHom_refl, Category.comp_id] at same
      rw [same]
    · have dec' := c'.codim_elementary h'
      have left := ih b (show b.codim < a.codim by omega) d₁ e₁
      have right := ih b' (show b'.codim < a.codim by omega) d₂ e₂
      rw [← left, ← right, ← Category.assoc, sq, Category.assoc]

end ImplicitAtlas.Full.FA.FModule
end
