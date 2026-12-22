import ImplicitAtlas.Impl.Full.FA.FactorBlocks.Product.Naturality.Main
import ImplicitAtlas.Impl.Full.FA.FactorBlocks.Product.Pairing.Main
import ImplicitAtlas.Impl.Full.FA.FactorBlocks.Product.Component.Main

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory FlowFactors TensorBlocks
universe v u
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {a b d : FlowFactors t}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (W : FModule C P)

set_option maxHeartbeats 1600000 in
/-- The block arrow for the boundary diagram (7.1.7) respects a first
product (7.1.1), for arbitrary witnesses of the two block decompositions. -/
theorem FModule.byBlocks_prod (e : Coarsens a b) (he : e.IsProd) (c : Coarsens b d)
    (B : ∀ i, c.Block i) (A : ∀ i, (e.trans c).Block i) :
    W.elemStep e (Or.inl he) ≫ W.byBlocks c B = W.byBlocks (e.trans c) A := by
  -- Extend the paired family solely to feed the prefix construction.
  let X := pairFam (fun j : Fin (b.m + 1) => W.obj (a.factor (j.cast he.1)))
    (e.productPosition he).slot
  let χ := fun n : ℕ => if h : n < b.m then X ⟨n, h⟩ else 𝟙_ C
  have hχ : ∀ j : Fin b.m, X j = χ j.val := by
    intro j
    simp [χ, j.isLt]
  obtain ⟨g, hg, hlocal⟩ := W.product_block_pair e he c χ hχ
  have hn := W.product_block_naturality c X χ hχ (W.productComponent (e.productPosition he))
  -- Slide the component maps past regrouping, then localize the pairing.
  rw [W.elemStep_prod _ (e.productPosition he)]
  unfold FModule.byBlocks FModule.productStep
  dsimp only
  simp only [Category.assoc]
  rw [← Category.assoc (tensorFamMap b.m _), hn]
  simp only [Category.assoc]
  simp only [← Category.assoc] at hg ⊢
  rw [hg]
  -- The arrows now have the same initial regrouping. Compare each block.
  simp only [Category.assoc, tensorFamMap_comp]
  congr 1
  congr 1
  funext i
  exact W.product_block_component e he c B A χ hχ i (g i) (hlocal i)

end ImplicitAtlas.Full.FA
end
