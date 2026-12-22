import ImplicitAtlas.Impl.Full.FA.FactorBlocks.Intervals.Main
import ImplicitAtlas.Impl.Full.FA.FactorBlocks.Identity.Main
import ImplicitAtlas.Impl.Full.FA.FactorBlocks.Product.Main
import ImplicitAtlas.Impl.Full.FA.FactorBlocks.Face.Main

/-! Pardon §7.1, (7.1.6)–(7.1.7). Functoriality of the direct block maps. -/
noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory FlowFactors
universe v u
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
  {a b d : FlowFactors t}

namespace FlowFactors.Coarsens

/-- All entries besides the interval word are proofs, so the word
uniqueness theorem makes even the whole interval data canonical. -/
theorem block_unique (c : Coarsens a b) (i : Fin b.m) (B D : c.Block i) : B = D := by
  have h := c.block_word_unique i B D
  cases B
  cases D
  cases h
  rfl

/-- Restriction to the interval between successive retained breakpoints. -/
def intervalBlock (c : Coarsens a b) (i : Fin b.m) : c.Block i :=
  Classical.choice (c.block_exists i)

end FlowFactors.Coarsens

namespace FModule
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (W : FModule C P)

/-- Rebracket the tensor word once, then apply (7.1.6) on each block. -/
def blockArrow (c : Coarsens a b) : W.tensorFactors a ⟶ W.tensorFactors b :=
  W.byBlocks c c.intervalBlock

theorem blockArrow_eq (c : Coarsens a b) (B : ∀ i, c.Block i) :
    W.blockArrow c = W.byBlocks c B :=
  congrArg (W.byBlocks c) (funext fun i => c.block_unique i _ _)

theorem blockArrow_id (a : FlowFactors t) :
    W.blockArrow (Coarsens.refl a) = 𝟙 _ :=
  W.byBlocks_refl a _

theorem step_blockArrow (e : Coarsens a b) (he : e.IsProd ∨ e.IsFace) (c : Coarsens b d) :
    W.elemStep e he ≫ W.blockArrow c = W.blockArrow (e.trans c) := by
  rcases he with hp | hf
  · exact W.byBlocks_prod e hp c _ _
  · exact W.byBlocks_face e hf c _ _

theorem blockArrow_laws (c : Coarsens a b) :
    (W.blockArrow c ≫ W.compose b = W.compose a) ∧
    (∀ {z : FlowFactors t} (f : Coarsens b z),
      W.blockArrow c ≫ W.blockArrow f = W.blockArrow (c.trans f)) :=
  W.diagram_laws_of_steps (fun e => W.blockArrow e) (fun x => W.blockArrow_id x)
    (fun e he f => W.step_blockArrow e he f) c

theorem blockArrow_elem (e : Coarsens a b) (he : e.IsProd ∨ e.IsFace) :
    W.blockArrow e = W.elemStep e he := by
  have h := W.step_blockArrow e he (Coarsens.refl b)
  rw [W.blockArrow_id, Category.comp_id, (e.trans (Coarsens.refl b)).witness_unique e] at h
  exact h.symm

end FModule
end ImplicitAtlas.Full.FA
end
