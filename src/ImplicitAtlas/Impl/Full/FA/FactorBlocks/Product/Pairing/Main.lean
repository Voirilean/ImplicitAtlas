import ImplicitAtlas.Specs.Full.FA.FModuleBlocks
import ImplicitAtlas.Impl.Full.FA.FactorBlocks.Product.Pairing.Prefix.Main
import ImplicitAtlas.Impl.Full.FA.FactorBlocks.Product.Pairing.Earlier.Main
import ImplicitAtlas.Impl.Full.FA.FactorBlocks.Product.Pairing.Within.Main
import ImplicitAtlas.Impl.Full.FA.FactorBlocks.Product.Pairing.Later.Main

/-! Pardon §7.1 (7.1.1), (7.1.6)–(7.1.7).
Assembling the adjacent pairing with the re-bracketing by target breakpoints:
the prefix arrows `f j` of the four children are glued interval by interval. -/

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory FlowFactors TensorBlocks
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
set_option maxHeartbeats 1600000

namespace TensorBlocks

/-- Whiskering the right factor after a morphism into a tensor product,
compared on two different families of intervals. -/
private theorem comp_sq {A A' B B' D D' U U' : C}
    (F : A ⟶ A') (s : A ⟶ B ⊗ D) (s' : A' ⟶ B' ⊗ D') (u : B ⟶ B') (v : D ⟶ D')
    (hs : F ≫ s' = s ≫ (u ⊗ v)) (gy : B' ⟶ U') (gx : B ⟶ U) (T : U ⟶ U')
    (hT : u ≫ gy = gx ≫ T) :
    F ≫ (s' ≫ (gy ▷ D')) = (s ≫ (gx ▷ D)) ≫ (T ⊗ v) := by
  have h1 : (u ⊗ v) ≫ (gy ▷ D') = (u ≫ gy) ⊗ v := by
    rw [← tensorHom_id, ← tensor_comp, Category.comp_id]
  have h2 : (gx ▷ D) ≫ (T ⊗ v) = (gx ≫ T) ⊗ v := by
    rw [← tensorHom_id, ← tensor_comp, Category.id_comp]
  rw [← Category.assoc, hs, Category.assoc, Category.assoc, h1, h2, hT]

private theorem group_succ_hom (X : ℕ → C) (p : ℕ → ℕ) (h : p 0 = 0)
    (inc : ∀ i, p i ≤ p (i+1)) (n : ℕ) :
    (group X p h inc (n+1)).hom =
      eqToHom (congrArg (wordPrefix X) (Nat.add_sub_of_le (inc n)).symm) ≫
        (split X (p n) (p (n+1) - p n)).hom ≫ ((group X p h inc n).hom ▷ parts X p n) := rfl

/-- Compatibility of prefix arrows with the iterated regrouping,
by induction over the number of intervals. -/
theorem group_square (X Y : ℕ → C) (p q : ℕ → ℕ) (hp : p 0 = 0) (hq : q 0 = 0)
    (incp : ∀ i, p i ≤ p (i+1)) (incq : ∀ i, q i ≤ q (i+1))
    (f : ∀ n, wordPrefix X (p n) ⟶ wordPrefix Y (q n)) (N : ℕ)
    (G : ∀ i : Fin N, parts X p i.val ⟶ parts Y q i.val)
    (h0 : f 0 ≫ (group Y q hq incq 0).hom = (group X p hp incp 0).hom)
    (hs : ∀ i : Fin N,
      f (i.val+1) ≫ (eqToHom (congrArg (wordPrefix Y) (Nat.add_sub_of_le (incq i.val)).symm) ≫
        (split Y (q i.val) (q (i.val+1) - q i.val)).hom) =
      (eqToHom (congrArg (wordPrefix X) (Nat.add_sub_of_le (incp i.val)).symm) ≫
        (split X (p i.val) (p (i.val+1) - p i.val)).hom) ≫ (f i.val ⊗ G i)) :
    ∀ n (hn : n ≤ N), f n ≫ (group Y q hq incq n).hom =
      (group X p hp incp n).hom ≫
        tensorFamMap n (X := fun i : Fin n => parts X p i.val)
          (Y := fun i : Fin n => parts Y q i.val) (fun i => G (Fin.castLE hn i)) := by
  intro n
  induction n with
  | zero =>
    intro hn
    change _ = _ ≫ 𝟙 _
    rw [Category.comp_id]
    exact h0
  | succ n ih =>
    intro hn
    have ih' := ih (Nat.le_of_succ_le hn)
    have hsn := hs ⟨n, hn⟩
    have := comp_sq _ _ _ _ _ hsn _ _ _ ih'
    rw [group_succ_hom, group_succ_hom]
    simp only [Category.assoc] at this ⊢
    exact this

end TensorBlocks

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {a b d : FlowFactors t} (W : FModule C P)

theorem FModule.product_block_pair (e : Coarsens a b) (he : e.IsProd) (c : Coarsens b d)
    (χ : ℕ → C) (hχ : ∀ j : Fin b.m, (pairFam (fun j : Fin (b.m + 1) => W.obj (a.factor (j.cast he.1))) (e.productPosition he).slot) j = χ j.val) :
    ∃ g : ∀ i : Fin d.m, parts (W.blockEntry a) (e.trans c).cut i.val ⟶ parts χ c.cut i.val,
    (eqToHom (tensorFam_cast he.1 (fun j => W.obj (a.factor j))) ≫
      tensorPair b.m (fun j : Fin (b.m + 1) => W.obj (a.factor (j.cast he.1))) (e.productPosition he).slot ≫
      eqToHom ((congrArg (tensorFam b.m) (funext hχ)).trans (congrArg (wordPrefix χ) c.cut_end.symm)) ≫
      (TensorBlocks.group χ c.cut c.cut_zero c.cut_succ_le d.m).hom =
      (W.regroup (e.trans c)).hom ≫
      tensorFamMap d.m (X := fun i => parts (W.blockEntry a) (e.trans c).cut i.val)
        (Y := fun i => parts χ c.cut i.val) g) ∧
    ∀ i, ((∃ r : parts (W.blockEntry a) (e.trans c).cut i.val = parts χ c.cut i.val, g i = eqToHom r) ∧
        ((e.productPosition he).slot.val < c.cut i.val ∨ c.cut (i.val + 1) ≤ (e.productPosition he).slot.val)) ∨
      (∃ k : Fin (c.width i), c.cut i.val + k.val = (e.productPosition he).slot.val ∧
        ∃ r : parts (W.blockEntry a) (e.trans c).cut i.val =
          tensorFam (c.width i + 1) (fun j => W.blockEntry a ((e.trans c).cut i.val + j.val)),
        ∃ s : tensorFam (c.width i) (pairFam (fun j => W.blockEntry a ((e.trans c).cut i.val + j.val)) k) = parts χ c.cut i.val,
        g i = eqToHom r ≫ tensorPair (c.width i) (fun j => W.blockEntry a ((e.trans c).cut i.val + j.val)) k ≫ eqToHom s) := by
  obtain ⟨f, h₀, h₁, h₂, h₃⟩ := W.prefix_pairing e he c χ hχ
  have key : ∀ i : Fin d.m, ∃ g : parts (W.blockEntry a) (e.trans c).cut i.val ⟶ parts χ c.cut i.val,
      (f (i.val+1) ≫ (eqToHom (congrArg (wordPrefix χ) (Nat.add_sub_of_le (c.cut_succ_le i.val)).symm) ≫
        (TensorBlocks.split χ (c.cut i.val) (c.cut (i.val+1) - c.cut i.val)).hom) =
      (eqToHom (congrArg (wordPrefix (W.blockEntry a)) (Nat.add_sub_of_le ((e.trans c).cut_succ_le i.val)).symm) ≫
        (TensorBlocks.split (W.blockEntry a) ((e.trans c).cut i.val) ((e.trans c).cut (i.val+1) - (e.trans c).cut i.val)).hom) ≫ (f i.val ⊗ g)) ∧
      (((∃ r : parts (W.blockEntry a) (e.trans c).cut i.val = parts χ c.cut i.val, g = eqToHom r) ∧
        ((e.productPosition he).slot.val < c.cut i.val ∨ c.cut (i.val + 1) ≤ (e.productPosition he).slot.val)) ∨
      (∃ k : Fin (c.width i), c.cut i.val + k.val = (e.productPosition he).slot.val ∧
        ∃ r : parts (W.blockEntry a) (e.trans c).cut i.val =
          tensorFam (c.width i + 1) (fun j => W.blockEntry a ((e.trans c).cut i.val + j.val)),
        ∃ s : tensorFam (c.width i) (pairFam (fun j => W.blockEntry a ((e.trans c).cut i.val + j.val)) k) = parts χ c.cut i.val,
        g = eqToHom r ≫ tensorPair (c.width i) (fun j => W.blockEntry a ((e.trans c).cut i.val + j.val)) k ≫ eqToHom s)) := by
    intro i
    by_cases hlt : (e.productPosition he).slot.val < c.cut i.val
    · obtain ⟨g, sq, r, hg⟩ := W.split_pair_earlier e he c χ hχ f h₁ i hlt
      exact ⟨g, sq, Or.inl ⟨⟨r, hg⟩, Or.inl hlt⟩⟩
    by_cases hge : c.cut (i.val+1) ≤ (e.productPosition he).slot.val
    · obtain ⟨g, sq, r, hg⟩ := W.split_pair_later e he c χ hχ f h₀ i hge
      exact ⟨g, sq, Or.inl ⟨⟨r, hg⟩, Or.inr hge⟩⟩
    · obtain ⟨g, sq, k, hk, r, s, hg⟩ := W.split_pair_within e he c χ hχ f h₀ h₁ i
        ⟨not_lt.mp hlt, not_le.mp hge⟩
      exact ⟨g, sq, Or.inr ⟨k, hk, r, s, hg⟩⟩
  choose g hsq hshape using key
  refine ⟨g, ?_, hshape⟩
  have sq := TensorBlocks.group_square (W.blockEntry a) χ (e.trans c).cut c.cut
    (e.trans c).cut_zero c.cut_zero (e.trans c).cut_succ_le c.cut_succ_le f d.m g h₂ hsq d.m le_rfl
  have h₄ := congrArg (· ≫ (TensorBlocks.group χ c.cut c.cut_zero c.cut_succ_le d.m).hom) h₃
  simp only [Category.assoc] at h₄
  have hreg : (W.regroup (e.trans c)).hom =
      eqToHom ((W.prefix_end a).symm.trans
        (congrArg (wordPrefix (W.blockEntry a)) (e.trans c).cut_end.symm)) ≫
        (TensorBlocks.group (W.blockEntry a) (e.trans c).cut (e.trans c).cut_zero
          (e.trans c).cut_succ_le d.m).hom := rfl
  rw [h₄, hreg, Category.assoc, sq]
  try rfl

end ImplicitAtlas.Full.FA
end
