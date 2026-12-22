import ImplicitAtlas.Specs.Full.FA.FModuleBlocks

/-! Pardon §7.1 (7.1.1), (7.1.6)–(7.1.7).
Splitting a block strictly before the adjacent pair. -/

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory FlowFactors TensorBlocks
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace TensorBlocks

private theorem transport_tensor {A A' B B' : C} (e : A = A') (f : B = B') :
    eqToHom (congrArg₂ (fun x y : C => x ⊗ y) e f) = eqToHom e ⊗ eqToHom f := by
  subst A' B'
  simp

/-- Only the factors appended after the cut have to be compared separately. -/
private theorem split_transport (X Y : ℕ → C) (l n : ℕ)
    (p : wordPrefix X l = wordPrefix Y l) (h : ∀ j < n, X (l+j) = Y (l+j)) :
    ∃ (q : wordPrefix X (l+n) = wordPrefix Y (l+n)) (r : part X l n = part Y l n),
      eqToHom q ≫ (split Y l n).hom =
        (split X l n).hom ≫ (eqToHom p ⊗ eqToHom r) := by
  induction n with
  | zero =>
    refine ⟨p, rfl, ?_⟩
    change eqToHom p ≫ (ρ_ _).inv = (ρ_ _).inv ≫ (eqToHom p ⊗ 𝟙 (𝟙_ C))
    simpa only [tensorHom_id] using rightUnitor_inv_naturality (eqToHom p)
  | succ n ih =>
    obtain ⟨q, r, ih'⟩ := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have u := h n (Nat.lt_succ_self n)
    refine ⟨congrArg₂ (fun x y : C => x ⊗ y) q u,
      congrArg₂ (fun x y : C => x ⊗ y) r u, ?_⟩
    rw [transport_tensor, transport_tensor]
    change (eqToHom q ⊗ eqToHom u) ≫
      ((split Y l n).hom ▷ Y (l+n)) ≫ (α_ _ _ _).hom =
      (((split X l n).hom ▷ X (l+n)) ≫ (α_ _ _ _).hom) ≫
        (eqToHom p ⊗ (eqToHom r ⊗ eqToHom u))
    rw [Category.assoc, ← associator_naturality, ← Category.assoc,
      ← Category.assoc, ← tensorHom_id, ← tensorHom_id, ← tensor_comp,
      ← tensor_comp, Category.id_comp, Category.comp_id, ih']

/-- Allow the same endpoints to be presented by two different cut functions. -/
private theorem split_transport_cuts (X Y : ℕ → C) {l l' u u' : ℕ}
    (hl : l = l') (hu : u = u') (hx : l ≤ u) (hy : l' ≤ u')
    (p : wordPrefix X l = wordPrefix Y l') (q : wordPrefix X u = wordPrefix Y u')
    (h : ∀ j < u', X j = Y j) :
    ∃ r : part X l (u-l) = part Y l' (u'-l'),
    eqToHom q ≫ (eqToHom (congrArg (wordPrefix Y) (Nat.add_sub_of_le hy).symm) ≫
        (split Y l' (u'-l')).hom) =
      (eqToHom (congrArg (wordPrefix X) (Nat.add_sub_of_le hx).symm) ≫
        (split X l (u-l)).hom) ≫ (eqToHom p ⊗ eqToHom r) := by
  subst l' u'
  obtain ⟨q', r, e⟩ := split_transport X Y l (u-l) p (fun j hj => h (l+j) (by omega))
  refine ⟨r, ?_⟩
  rw [Category.assoc, ← e, ← Category.assoc, ← Category.assoc,
    eqToHom_trans, eqToHom_trans]

end TensorBlocks

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {a b d : FlowFactors t} (W : FModule C P)

set_option maxHeartbeats 1600000 in
theorem FModule.split_pair_later (e : Coarsens a b) (he : e.IsProd) (c : Coarsens b d)
    (χ : ℕ → C) (hχ : ∀ j : Fin b.m, (pairFam (fun j : Fin (b.m + 1) => W.obj (a.factor (j.cast he.1))) (e.productPosition he).slot) j = χ j.val)
    (f : ∀ j : ℕ, wordPrefix (W.blockEntry a) ((e.trans c).cut j) ⟶ wordPrefix χ (c.cut j))
    (hf : ∀ j : ℕ, c.cut j ≤ (e.productPosition he).slot.val →
      ∃ r : wordPrefix (W.blockEntry a) ((e.trans c).cut j) = wordPrefix χ (c.cut j),
        f j = eqToHom r)
    (i : Fin d.m) (hi : c.cut (i.val+1) ≤ (e.productPosition he).slot.val) :
    ∃ g : parts (W.blockEntry a) (e.trans c).cut i.val ⟶ parts χ c.cut i.val,
    (f (i.val+1) ≫ (eqToHom (congrArg (wordPrefix χ) (Nat.add_sub_of_le (c.cut_succ_le i.val)).symm) ≫
        (TensorBlocks.split χ (c.cut i.val) (c.cut (i.val+1) - c.cut i.val)).hom) =
      (eqToHom (congrArg (wordPrefix (W.blockEntry a)) (Nat.add_sub_of_le ((e.trans c).cut_succ_le i.val)).symm) ≫
        (TensorBlocks.split (W.blockEntry a) ((e.trans c).cut i.val) ((e.trans c).cut (i.val+1) - (e.trans c).cut i.val)).hom) ≫ (f i.val ⊗ g)) ∧
    ∃ r : parts (W.blockEntry a) (e.trans c).cut i.val = parts χ c.cut i.val, g = eqToHom r := by
  have before (j : Fin (d.m+1)) (hj : c.cut j.val ≤ (e.productPosition he).slot.val) :
      (e.trans c).cut j.val = c.cut j.val := by
    rw [c.cut_at] at hj
    rw [(e.trans c).cut_at, c.cut_at]
    exact ((e.productPosition he).skip (c.ιa j)).trans (if_pos hj)
  have pref (k : ℕ) (hk : k < c.cut (i.val+1)) : W.blockEntry a k = χ k := by
    have h := lt_of_lt_of_le hk hi
    let j : Fin b.m := ⟨k, lt_trans h (e.productPosition he).slot.isLt⟩
    have less : j < (e.productPosition he).slot := h
    have eq := hχ j
    rw [pairFam, if_pos less] at eq
    exact (W.blockEntry_at a (j.castSucc.cast he.1)).trans eq
  have lo := (c.cut_succ_le i.val).trans hi
  obtain ⟨p, hp⟩ := hf i.val lo
  obtain ⟨q, hq⟩ := hf (i.val+1) hi
  obtain ⟨r, hr⟩ := split_transport_cuts (W.blockEntry a) χ
    (before i.castSucc lo) (before i.succ hi)
    ((e.trans c).cut_succ_le i.val) (c.cut_succ_le i.val) p q pref
  exact ⟨eqToHom r, by rw [hp, hq]; exact hr, r, rfl⟩

end ImplicitAtlas.Full.FA
end
