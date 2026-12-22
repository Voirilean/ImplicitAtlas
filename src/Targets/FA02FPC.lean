import ImplicitAtlas.Impl.Full.FA.FactorBlocks.Product.Component.Main
noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory FlowFactors TensorBlocks
universe v u
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {a b d : FlowFactors t}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (W : FModule C P)
set_option maxHeartbeats 1600000
example (e : Coarsens a b) (he : e.IsProd) (c : Coarsens b d)
    (B : ∀ i, c.Block i) (A : ∀ i, (e.trans c).Block i)
    (χ : ℕ → C) (hχ : ∀ j : Fin b.m, (pairFam (fun j : Fin (b.m + 1) => W.obj (a.factor (j.cast he.1))) (e.productPosition he).slot) j = χ j.val)
    (i : Fin d.m) (g : parts (W.blockEntry a) (e.trans c).cut i.val ⟶ parts χ c.cut i.val)
    (hg : ((∃ r : parts (W.blockEntry a) (e.trans c).cut i.val = parts χ c.cut i.val,
          g = eqToHom r) ∧
        ((e.productPosition he).slot.val < c.cut i.val ∨ c.cut (i.val + 1) ≤ (e.productPosition he).slot.val)) ∨
      (∃ k : Fin (c.width i), c.cut i.val + k.val = (e.productPosition he).slot.val ∧
        ∃ r : parts (W.blockEntry a) (e.trans c).cut i.val =
          tensorFam (c.width i + 1) (fun j => W.blockEntry a ((e.trans c).cut i.val + j.val)),
        ∃ s : tensorFam (c.width i) (pairFam
          (fun j => W.blockEntry a ((e.trans c).cut i.val + j.val)) k) = parts χ c.cut i.val,
        g = eqToHom r ≫ tensorPair (c.width i)
          (fun j => W.blockEntry a ((e.trans c).cut i.val + j.val)) k ≫ eqToHom s)) :
    g ≫ tensorFamMap (c.width i)
        (X := fun k => χ (c.sourceIndex i k).val)
        (Y := fun k => W.blockEntry b (c.sourceIndex i k).val)
        (fun k => eqToHom (hχ (c.sourceIndex i k)).symm ≫
          (W.productComponent (e.productPosition he)) (c.sourceIndex i k) ≫ eqToHom (W.blockEntry_at b (c.sourceIndex i k)).symm) ≫
      eqToHom (W.block_tensor c i (B i)) ≫ W.compose (B i).word =
    eqToHom (W.block_tensor (e.trans c) i (A i)) ≫ W.compose (A i).word :=
  FModule.product_block_component W e he c B A χ hχ i g hg

end ImplicitAtlas.Full.FA
end
