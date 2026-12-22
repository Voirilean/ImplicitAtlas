import ImplicitAtlas.Impl.Full.FA.FactorBlocks.Product.Pairing.Prefix.Main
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
    ∃ f : ∀ j : ℕ, wordPrefix (W.blockEntry a) ((e.trans c).cut j) ⟶ wordPrefix χ (c.cut j),
    (∀ j : ℕ, c.cut j ≤ (e.productPosition he).slot.val →
      ∃ r : wordPrefix (W.blockEntry a) ((e.trans c).cut j) = wordPrefix χ (c.cut j),
        f j = eqToHom r) ∧
    (∀ j : ℕ, ∀ h : (e.productPosition he).slot.val < c.cut j,
      ∃ r : wordPrefix (W.blockEntry a) ((e.trans c).cut j) =
            tensorFam (c.cut j + 1) (fun v => W.blockEntry a v.val),
      ∃ s : tensorFam (c.cut j) (pairFam (fun v => W.blockEntry a v.val) ⟨(e.productPosition he).slot.val,h⟩) =
            wordPrefix χ (c.cut j),
        f j = eqToHom r ≫ tensorPair (c.cut j) (fun v => W.blockEntry a v.val)
          ⟨(e.productPosition he).slot.val,h⟩ ≫ eqToHom s) ∧
    (f 0 ≫ (TensorBlocks.group χ c.cut c.cut_zero c.cut_succ_le 0).hom =
      (TensorBlocks.group (W.blockEntry a) (e.trans c).cut (e.trans c).cut_zero
        (e.trans c).cut_succ_le 0).hom) ∧
    eqToHom (tensorFam_cast he.1 (fun j => W.obj (a.factor j))) ≫
      tensorPair b.m (fun j : Fin (b.m + 1) => W.obj (a.factor (j.cast he.1))) (e.productPosition he).slot ≫
      eqToHom ((congrArg (tensorFam b.m) (funext hχ)).trans
        (congrArg (wordPrefix χ) c.cut_end.symm)) =
      eqToHom ((W.prefix_end a).symm.trans (congrArg _ (e.trans c).cut_end.symm)) ≫ f d.m :=
  FModule.prefix_pairing W e he c χ hχ

end ImplicitAtlas.Full.FA
end
