import ImplicitAtlas.Impl.Full.FA.FactorBlocks.Product.Naturality.Main
noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory FlowFactors TensorBlocks
universe v u
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {a b d : FlowFactors t}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (W : FModule C P)
set_option maxHeartbeats 1600000
example (c : Coarsens b d) (X : Fin b.m → C)
    (χ : ℕ → C) (hχ : ∀ j : Fin b.m, X j = χ j.val)
    (f : ∀ j, X j ⟶ W.obj (b.factor j)) :
    tensorFamMap b.m (X := X) (Y := fun j => W.obj (b.factor j)) f ≫ (W.regroup c).hom =
      eqToHom ((congrArg (tensorFam b.m) (funext hχ)).trans
        (congrArg (wordPrefix χ) c.cut_end.symm)) ≫
      (TensorBlocks.group χ c.cut c.cut_zero c.cut_succ_le d.m).hom ≫
      tensorFamMap d.m (X := fun i => parts χ c.cut i.val)
        (Y := fun i => parts (W.blockEntry b) c.cut i.val)
        (fun i => tensorFamMap (c.width i)
        (X := fun k => χ (c.sourceIndex i k).val)
        (Y := fun k => W.blockEntry b (c.sourceIndex i k).val)
        (fun k => eqToHom (hχ (c.sourceIndex i k)).symm ≫
          f (c.sourceIndex i k) ≫ eqToHom (W.blockEntry_at b (c.sourceIndex i k)).symm)) :=
  FModule.product_block_naturality W c X χ hχ f

end ImplicitAtlas.Full.FA
end
