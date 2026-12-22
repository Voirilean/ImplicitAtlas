import ImplicitAtlas.Specs.Full.FA.FModuleBlocks

/-! Pardon §7.1 (7.1.1), (7.1.6)–(7.1.7).
An adjacent pair already inside the prefix commutes with splitting off
a later interval of the tensor word. -/

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory FlowFactors TensorBlocks
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
set_option maxHeartbeats 1600000

namespace TensorBlocks.Earlier
variable {X Y : ℕ → C} {k l m : ℕ}

/-- The same prefix arrow can be presented using different length equations. -/
private def Pairs (X Y : ℕ → C) (k l m : ℕ)
    (f : wordPrefix X l ⟶ wordPrefix Y m) : Prop :=
  ∃ (h : k < m) (_ : l = m+1)
    (r : wordPrefix X l = tensorFam (m+1) (fun i => X i.val))
    (s : tensorFam m (pairFam (fun i => X i.val) ⟨k,h⟩) = wordPrefix Y m),
    f = eqToHom r ≫ tensorPair m (fun i => X i.val) ⟨k,h⟩ ≫ eqToHom s

private theorem unique {f g : wordPrefix X l ⟶ wordPrefix Y m}
    (hf : Pairs X Y k l m f) (hg : Pairs X Y k l m g) : f = g := by
  obtain ⟨_, _, _, _, rfl⟩ := hf
  obtain ⟨_, _, _, _, rfl⟩ := hg
  rfl

private theorem eq_tensor {A B D E : C} (r : A = B) (s : D = E) :
    (eqToHom r ⊗ eqToHom s) = eqToHom (congrArg₂ (fun x y : C => x ⊗ y) r s) := by
  subst B E
  simp

/-- Adding an untouched entry threads its identity transport through the
previous pairing. The slot becomes a castSucc, never the last position. -/
private theorem append {f : wordPrefix X l ⟶ wordPrefix Y m}
    (hf : Pairs X Y k l m f) (e : X l = Y m) :
    Pairs X Y k (l+1) (m+1) (f ⊗ eqToHom e) := by
  obtain ⟨h, rfl, r, s, rfl⟩ := hf
  let j : Fin m := ⟨k,h⟩
  let A : Fin (m+2) → C := fun i => X i.val
  have t : tensorFam (m+1) (pairFam A j.castSucc) = wordPrefix Y (m+1) :=
    (pairFam_castSucc m A j).trans (congrArg₂ (fun x y : C => x ⊗ y) s e)
  refine ⟨Nat.lt_succ_of_lt h, rfl, rfl, t, ?_⟩
  change (eqToHom (rfl : wordPrefix X (m+1) = wordPrefix X (m+1)) ≫
      tensorPair m (fun i => X i.val) j ≫ eqToHom s) ⊗ eqToHom e =
    eqToHom (rfl : wordPrefix X (m+2) = wordPrefix X (m+2)) ≫
      tensorPair (m+1) A j.castSucc ≫ eqToHom t
  rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.id_comp]
  conv_rhs => lhs; rw [tensorPair, Fin.lastCases_castSucc]
  rw [Category.assoc, eqToHom_trans]
  rw [← Category.id_comp (eqToHom e), MonoidalCategory.tensor_comp, eq_tensor]
  rfl

private theorem extend {f : wordPrefix X l ⟶ wordPrefix Y m}
    (hf : Pairs X Y k l m f) (n : ℕ) (e : ∀ j < n, X (l+j) = Y (m+j)) :
    ∃ (r : part X l n = part Y m n)
      (F : wordPrefix X (l+n) ⟶ wordPrefix Y (m+n)),
      Pairs X Y k (l+n) (m+n) F ∧
      F ≫ (split Y m n).hom = (split X l n).hom ≫ (f ⊗ eqToHom r) := by
  induction n with
  | zero =>
    refine ⟨rfl, f, hf, ?_⟩
    change f ≫ (ρ_ _).inv = (ρ_ _).inv ≫ (f ⊗ eqToHom (rfl : 𝟙_ C = 𝟙_ C))
    rw [eqToHom_refl, tensorHom_id, rightUnitor_inv_naturality]
  | succ n ih =>
    obtain ⟨r, F, H, sq⟩ := ih (fun j hj => e j (by omega))
    have u := e n (Nat.lt_succ_self n)
    refine ⟨congrArg₂ (fun x y : C => x ⊗ y) r u, F ⊗ eqToHom u, append H u, ?_⟩
    change (F ⊗ eqToHom u) ≫
        ((split Y m n).hom ▷ Y (m+n)) ≫ (α_ _ _ _).hom =
      (((split X l n).hom ▷ X (l+n)) ≫ (α_ _ _ _).hom) ≫
        (f ⊗ eqToHom (congrArg₂ (fun x y : C => x ⊗ y) r u))
    rw [← eq_tensor r u, Category.assoc, ← associator_naturality, ← Category.assoc,
      ← tensorHom_id, ← MonoidalCategory.tensor_comp, sq, Category.comp_id,
      ← Category.assoc, ← tensorHom_id, ← MonoidalCategory.tensor_comp, Category.id_comp]


/-- Transport the two endpoint lengths before splitting. -/
private theorem between {L M n n' : ℕ}
    {f : wordPrefix X l ⟶ wordPrefix Y m} {F : wordPrefix X L ⟶ wordPrefix Y M}
    (hf : Pairs X Y k l m f) (hF : Pairs X Y k L M F)
    (a : L = l + n') (b : M = m + n) (w : n' = n)
    (e : ∀ j < n, X (l+j) = Y (m+j)) :
    ∃ g : part X l n' ⟶ part Y m n,
      (F ≫ (eqToHom (congrArg (wordPrefix Y) b) ≫ (split Y m n).hom) =
        (eqToHom (congrArg (wordPrefix X) a) ≫ (split X l n').hom) ≫ (f ⊗ g)) ∧
      ∃ r : part X l n' = part Y m n, g = eqToHom r := by
  subst n' L M
  obtain ⟨r, G, hG, sq⟩ := extend hf n e
  refine ⟨eqToHom r, ?_, r, rfl⟩
  rw [unique hF hG, eqToHom_refl, Category.id_comp, eqToHom_refl, Category.id_comp]
  exact sq

end TensorBlocks.Earlier

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {a b d : FlowFactors t} (W : FModule C P)
open TensorBlocks.Earlier

/-- Once the paired slot precedes a retained interval, both old cuts have
one extra entry and the interval itself changes only by transport. -/
theorem FModule.split_pair_earlier (e : Coarsens a b) (he : e.IsProd) (c : Coarsens b d)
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
  by
    let p := e.productPosition he
    have shift (j : Fin (d.m+1)) (h : p.slot.val < c.cut j.val) :
        (e.trans c).cut j.val = c.cut j.val + 1 := by
      rw [c.cut_at j] at h
      rw [(e.trans c).cut_at j, c.cut_at j]
      exact (p.skip (c.ιa j)).trans (if_neg (not_le.mpr h))
    have step (j : Fin (d.m+1)) (h : p.slot.val < c.cut j.val) :
        Pairs (W.blockEntry a) χ p.slot.val ((e.trans c).cut j.val) (c.cut j.val) (f j.val) := by
      obtain ⟨r, s, H⟩ := hf j.val h
      exact ⟨h, shift j h, r, s, H⟩
    have hi' : p.slot.val < c.cut (i.val+1) := lt_trans hi (c.cut_lt i)
    have h₀ : (e.trans c).cut i.val = c.cut i.val + 1 := shift i.castSucc hi
    have h₁ : (e.trans c).cut (i.val+1) = c.cut (i.val+1) + 1 := shift i.succ hi'
    refine between (step i.castSucc hi) (step i.succ hi')
      (Nat.add_sub_of_le ((e.trans c).cut_succ_le i.val)).symm
      (Nat.add_sub_of_le (c.cut_succ_le i.val)).symm ?_ ?_
    · rw [h₀, h₁]
      omega
    · intro j hj
      have hend : c.cut (i.val+1) ≤ b.m := by
        change c.cut i.succ.val ≤ b.m
        rw [c.cut_at]
        exact Nat.le_of_lt_succ (c.ιa i.succ).isLt
      let v : Fin b.m := ⟨c.cut i.val + j, by omega⟩
      have hv : p.slot < v := by
        change (e.productPosition he).slot.val < c.cut i.val + j
        omega
      have ev := hχ v
      change pairFam _ p.slot v = χ v.val at ev
      rw [pairFam, if_neg (not_lt.mpr hv.le), if_neg (ne_of_gt hv)] at ev
      have heq : (e.trans c).cut i.castSucc.val + j = (v.succ.cast he.1).val := by
        change (e.trans c).cut i.val + j = c.cut i.val + j + 1
        omega
      exact (congrArg (W.blockEntry a) heq).trans
        ((W.blockEntry_at a (v.succ.cast he.1)).trans ev)

end ImplicitAtlas.Full.FA
end
