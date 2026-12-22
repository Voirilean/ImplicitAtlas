import ImplicitAtlas.Impl.Full.FA.FactorBlocks.Product.Pairing.Earlier.Main
noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory FlowFactors TensorBlocks
universe v u
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {a b d : FlowFactors t}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (W : FModule C P)
set_option maxHeartbeats 1600000
example (e : Coarsens a b) (he : e.IsProd) (c : Coarsens b d)
    (χ : ℕ → C) (hχ : ∀ j : Fin b.m, (pairFam (fun j : Fin (b.m + 1) => W.obj (a.factor (j.cast he.1))) (e.productPosition he).slot) j = χ j.val)
    (f : ∀ j : ℕ, wordPrefix (W.blockEntry a) ((e.trans c).cut j) ⟶ wordPrefix χ (c.cut j))
    (hf : ∀ j : ℕ, ∀ h : (e.productPosition he).slot.val < c.cut j,
      ∃ r : wordPrefix (W.blockEntry a) ((e.trans c).cut j) =
            tensorFam (c.cut j + 1) (fun v => W.blockEntry a v.val),
      ∃ s : tensorFam (c.cut j) (pairFam (fun v => W.blockEntry a v.val) ⟨(e.productPosition he).slot.val,h⟩) =
            wordPrefix χ (c.cut j),
        f j = eqToHom r ≫ tensorPair (c.cut j) (fun v => W.blockEntry a v.val)
          ⟨(e.productPosition he).slot.val,h⟩ ≫ eqToHom s)
    (i : Fin d.m) (hi : (e.productPosition he).slot.val < c.cut i.val) :
    ∃ g : parts (W.blockEntry a) (e.trans c).cut i.val ⟶ parts χ c.cut i.val,
    (f (i.val+1) ≫ (eqToHom (congrArg (wordPrefix χ) (Nat.add_sub_of_le (c.cut_succ_le i.val)).symm) ≫
        (TensorBlocks.split χ (c.cut i.val) (c.cut (i.val+1) - c.cut i.val)).hom) =
      (eqToHom (congrArg (wordPrefix (W.blockEntry a)) (Nat.add_sub_of_le ((e.trans c).cut_succ_le i.val)).symm) ≫
        (TensorBlocks.split (W.blockEntry a) ((e.trans c).cut i.val) ((e.trans c).cut (i.val+1) - (e.trans c).cut i.val)).hom) ≫ (f i.val ⊗ g)) ∧
    ∃ r : parts (W.blockEntry a) (e.trans c).cut i.val = parts χ c.cut i.val, g = eqToHom r :=
  FModule.split_pair_earlier W e he c χ hχ f hf i hi

end ImplicitAtlas.Full.FA
end
