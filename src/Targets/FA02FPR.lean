import ImplicitAtlas.Impl.Full.FA.FactorBlocks.Product.Pairing.Main
noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory FlowFactors TensorBlocks
universe v u
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {a b d : FlowFactors t}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (W : FModule C P)
set_option maxHeartbeats 1600000
example (e : Coarsens a b) (he : e.IsProd) (c : Coarsens b d)
    (χ : ℕ → C) (hχ : ∀ j : Fin b.m, (pairFam (fun j : Fin (b.m + 1) => W.obj (a.factor (j.cast he.1))) (e.productPosition he).slot) j = χ j.val) :
    ∃ g : ∀ i : Fin d.m, parts (W.blockEntry a) (e.trans c).cut i.val ⟶ parts χ c.cut i.val,
    (eqToHom (tensorFam_cast he.1 (fun j => W.obj (a.factor j))) ≫
      tensorPair b.m (fun j : Fin (b.m + 1) => W.obj (a.factor (j.cast he.1))) (e.productPosition he).slot ≫
      eqToHom ((congrArg (tensorFam b.m) (funext hχ)).trans
        (congrArg (wordPrefix χ) c.cut_end.symm)) ≫
      (TensorBlocks.group χ c.cut c.cut_zero c.cut_succ_le d.m).hom =
      (W.regroup (e.trans c)).hom ≫
      tensorFamMap d.m (X := fun i => parts (W.blockEntry a) (e.trans c).cut i.val)
        (Y := fun i => parts χ c.cut i.val) g) ∧
    ∀ i, ((∃ r : parts (W.blockEntry a) (e.trans c).cut i.val = parts χ c.cut i.val,
          g i = eqToHom r) ∧
        ((e.productPosition he).slot.val < c.cut i.val ∨ c.cut (i.val + 1) ≤ (e.productPosition he).slot.val)) ∨
      (∃ k : Fin (c.width i), c.cut i.val + k.val = (e.productPosition he).slot.val ∧
        ∃ r : parts (W.blockEntry a) (e.trans c).cut i.val =
          tensorFam (c.width i + 1) (fun j => W.blockEntry a ((e.trans c).cut i.val + j.val)),
        ∃ s : tensorFam (c.width i) (pairFam
          (fun j => W.blockEntry a ((e.trans c).cut i.val + j.val)) k) = parts χ c.cut i.val,
        g i = eqToHom r ≫ tensorPair (c.width i)
          (fun j => W.blockEntry a ((e.trans c).cut i.val + j.val)) k ≫ eqToHom s) :=
  FModule.product_block_pair W e he c χ hχ

end ImplicitAtlas.Full.FA
end
