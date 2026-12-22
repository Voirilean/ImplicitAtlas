import ImplicitAtlas.Specs.Full.FA.FModuleBlocks

/-! Pardon §7.1 (7.1.1), (7.1.6)–(7.1.7).
Splitting a prefix off a word commutes with pairing two letters inside the suffix. -/
noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory FlowFactors TensorBlocks
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
set_option maxHeartbeats 1600000
namespace TensorBlocks

private theorem tenEq {A B D E : C} (p : A = B) (q : D = E) :
    eqToHom (congrArg₂ (fun x y : C => x ⊗ y) p q) = eqToHom p ⊗ eqToHom q := by
  subst B E
  simp

private theorem append_sq {A B D A' B' D' V V' : C}
    (f : A ⟶ B ⊗ D) (g : A' ⟶ B' ⊗ D') (u : A ⟶ A')
    (v : B ⟶ B') (w : D ⟶ D') (t : V ⟶ V') (h : u ≫ g = f ≫ (v ⊗ w)) :
    (u ⊗ t) ≫ (g ▷ V') ≫ (α_ B' D' V').hom =
    ((f ▷ V) ≫ (α_ B D V).hom) ≫ (v ⊗ (w ⊗ t)) := by
  rw [Category.assoc, ← associator_naturality, ← Category.assoc,
    ← Category.assoc, ← tensorHom_id, ← tensorHom_id, ← tensor_comp,
    ← tensor_comp, Category.id_comp, Category.comp_id, h]

private theorem last_sq {A B D A' B' D' V U T : C}
    (f : A ⟶ B ⊗ D) (g : A' ⟶ B' ⊗ D') (u : A ⟶ A')
    (v : B ⟶ B') (w : D ⟶ D') (t : V ⊗ U ⟶ T) (h : u ≫ g = f ≫ (v ⊗ w)) :
    ((α_ A V U).hom ≫ (u ⊗ t)) ≫ (g ▷ T) ≫ (α_ B' D' T).hom =
    ((((f ▷ V) ≫ (α_ B D V).hom) ▷ U) ≫ (α_ B (D ⊗ V) U).hom) ≫
      (v ⊗ ((α_ D V U).hom ≫ (w ⊗ t))) := by
  have nat := associator_naturality f (𝟙 V) (𝟙 U)
  rw [tensor_id] at nat
  simp only [tensorHom_id] at nat
  have ten : v ⊗ ((α_ D V U).hom ≫ (w ⊗ t)) =
      (B ◁ (α_ D V U).hom) ≫ (v ⊗ (w ⊗ t)) := by
    rw [← id_tensorHom, ← tensor_comp, Category.id_comp]
  rw [Category.assoc, append_sq f g u v w t h, ten, comp_whiskerRight]
  simp only [Category.assoc, pentagon_assoc]
  rw [← Category.assoc, ← nat, Category.assoc]

private def same (X Y : ℕ → C) (n : ℕ) := ∀ j, j < n → X j = Y j

private theorem pre {X Y : ℕ → C} {n : ℕ} (h : same X Y n) :
    wordPrefix X n = wordPrefix Y n :=
  congrArg (tensorFam n) (funext fun j => h j.val j.isLt)

private theorem split_same (X Y : ℕ → C) (l n : ℕ) (h : same X Y (l+n))
    (r : wordPrefix X (l+n) = wordPrefix Y (l+n)) (s : wordPrefix X l = wordPrefix Y l)
    (t : part X l n = part Y l n) :
    eqToHom r ≫ (split Y l n).hom =
      (split X l n).hom ≫ (eqToHom s ⊗ eqToHom t) := by
  induction n with
  | zero =>
    change eqToHom s ≫ (ρ_ _).inv = (ρ_ _).inv ≫ (eqToHom s ⊗ eqToHom (rfl : 𝟙_ C = _))
    simpa only [eqToHom_refl, tensorHom_id] using rightUnitor_inv_naturality (eqToHom s)
  | succ n ih =>
    have h' : same X Y (l+n) := fun j hj => h j (by omega)
    have hp := pre h'
    have ht : part X l n = part Y l n :=
      pre (X := fun j => X (l+j)) (Y := fun j => Y (l+j)) (fun j hj => h (l+j) (by omega))
    have hj := h (l+n) (by omega)
    have a := append_sq (split X l n).hom (split Y l n).hom _ _ _ (eqToHom hj) (ih h' hp ht)
    rw [← tenEq, ← tenEq] at a
    exact a

private def matchAt (X Y : ℕ → C) (n k : ℕ) :=
  ∀ j, j < n → (if j < k then X j else if j = k then X j ⊗ X (j+1) else X (j+1)) = Y j

private theorem matched (X Y : ℕ → C) (n k : ℕ) (hk : k < n) (h : matchAt X Y n k) :
    tensorFam n (pairFam (fun j => X j.val) ⟨k,hk⟩) = wordPrefix Y n := by
  apply congrArg (tensorFam n)
  funext j
  simpa only [pairFam, Fin.lt_def, Fin.ext_iff, Fin.coe_castSucc, Fin.val_succ] using h j.val j.isLt

private def pair (X Y : ℕ → C) (n k : ℕ) (hk : k < n) (h : matchAt X Y n k) :
    wordPrefix X (n+1) ⟶ wordPrefix Y n :=
  tensorPair n (fun j => X j.val) ⟨k,hk⟩ ≫ eqToHom (matched X Y n k hk h)

private theorem pair_last (X Y : ℕ → C) (n : ℕ) (h : matchAt X Y (n+1) n)
    (r : wordPrefix X n = wordPrefix Y n) (s : X n ⊗ X (n+1) = Y n) :
    pair X Y (n+1) n (by omega) h =
    (α_ (wordPrefix X n) (X n) (X (n+1))).hom ≫ (eqToHom r ⊗ eqToHom s) := by
  unfold pair
  change tensorPair (n+1) (fun j => X j.val) (Fin.last n) ≫ eqToHom (matched X Y (n+1) n (by omega) h) = _
  rw [tensorPair, Fin.lastCases_last,
    Category.assoc, eqToHom_trans, ← tenEq]
  rfl

private theorem pair_prev (X Y : ℕ → C) (n k : ℕ) (hk : k < n) (h : matchAt X Y (n+1) k)
    (h' : matchAt X Y n k) (s : X (n+1) = Y n) :
    pair X Y (n+1) k (by omega) h =
    (pair X Y n k hk h' ⊗ eqToHom s) := by
  unfold pair
  change tensorPair (n+1) (fun j => X j.val) (⟨k,hk⟩ : Fin n).castSucc ≫ eqToHom (matched X Y (n+1) k (by omega) h) = _
  rw [tensorPair,
    Fin.lastCases_castSucc, Category.assoc, eqToHom_trans]
  have eq := tensor_comp (tensorPair n (fun j => X j.val) ⟨k,hk⟩) (𝟙 (X (n+1)))
    (eqToHom (matched X Y n k hk h')) (eqToHom s)
  rw [Category.id_comp, ← tenEq] at eq
  exact eq.symm

private theorem local_match {X Y : ℕ → C} {l n k : ℕ} (h : matchAt X Y (l+n) (l+k)) :
    matchAt (fun j => X (l+j)) (fun j => Y (l+j)) n k := by
  intro j hj
  simpa only [Nat.add_lt_add_iff_left, Nat.add_right_inj, Nat.add_assoc] using
    h (l+j) (Nat.add_lt_add_left hj l)

/-- Preserve the leading unit on both sides, including the first block. -/
private theorem pair_split (X Y : ℕ → C) (l n k : ℕ) (hk : k < n)
    (h : matchAt X Y (l+n) (l+k)) (e : wordPrefix X l = wordPrefix Y l) :
    pair X Y (l+n) (l+k) (Nat.add_lt_add_left hk l) h ≫ (split Y l n).hom =
      (split X l (n+1)).hom ≫ (eqToHom e ⊗
        pair (fun j => X (l+j)) (fun j => Y (l+j)) n k hk (local_match h)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with hn | hn
    · subst k
      have b : same X Y (l+n) := by
        intro j hj
        simpa [hj] using h j (by omega)
      have b' : part X l n = part Y l n :=
        pre (X := fun j => X (l+j)) (Y := fun j => Y (l+j))
          (fun j hj => b (l+j) (Nat.add_lt_add_left hj l))
      have t : X (l+n) ⊗ X (l+n+1) = Y (l+n) := by
        simpa using h (l+n) (by omega)
      erw [pair_last X Y (l+n) h (pre b) t, pair_last _ _ n (local_match h) b' t]
      exact last_sq _ _ _ _ _ (eqToHom t) (split_same X Y l n b (pre b) e b')
    · have h' : matchAt X Y (l+n) (l+k) := fun j hj => h j (by omega)
      have t : X (l+n+1) = Y (l+n) := by
        simpa [not_lt.mpr hn.le, hn.ne'] using h (l+n) (by omega)
      erw [pair_prev X Y (l+n) (l+k) (by omega) h h' t,
        pair_prev _ _ n k hn (local_match h) (local_match h') t]
      exact append_sq _ _ _ _ _ (eqToHom t) (ih hn h')

/-- The same diagram with the two sets of retained endpoints. The equalities
are kept explicit because the outer block decomposition uses subtraction. -/
private theorem within (X Y : ℕ → C) (l r l' r' n n' p : ℕ)
    (el : l' = l) (er : r' = r+1) (en : n' = n+1)
    (a : r = l+n) (b : r' = l'+n') (lo : l ≤ p) (hi : p < r)
    (hy : matchAt X Y r p) (s : wordPrefix X l' = wordPrefix Y l)
    (u : wordPrefix X r' = tensorFam (r+1) (fun v => X v.val))
    (v : tensorFam r (pairFam (fun j => X j.val) ⟨p,hi⟩) = wordPrefix Y r) :
    ∃ g : part X l' n' ⟶ part Y l n,
      ((eqToHom u ≫ tensorPair r (fun j => X j.val) ⟨p,hi⟩ ≫ eqToHom v) ≫
        (eqToHom (congrArg (wordPrefix Y) a) ≫ (split Y l n).hom) =
       (eqToHom (congrArg (wordPrefix X) b) ≫ (split X l' n').hom) ≫ (eqToHom s ⊗ g)) ∧
      (∃ k : Fin n, l + k.val = p ∧
        ∃ z : part X l' n' = tensorFam (n+1) (fun j => X (l'+j.val)),
        ∃ w : tensorFam n (pairFam (fun j => X (l'+j.val)) k) = part Y l n,
        g = eqToHom z ≫ tensorPair n (fun j => X (l'+j.val)) k ≫ eqToHom w) := by
  subst l' r' n' r
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le lo
  have hk : k < n := Nat.lt_of_add_lt_add_left hi
  have h' := local_match hy
  refine ⟨pair _ _ n k hk h', ?_, ⟨k,hk⟩, rfl, rfl, matched _ _ n k hk h', ?_⟩
  · change (𝟙 _ ≫ pair X Y (l+n) (l+k) hi hy) ≫ (𝟙 _ ≫ (split Y l n).hom) =
        (𝟙 _ ≫ (split X l (n+1)).hom) ≫ (eqToHom s ⊗ pair _ _ n k hk h')
    simp only [Category.id_comp]
    exact pair_split X Y l n k hk hy s
  · rw [eqToHom_refl, Category.id_comp]
    rfl

end TensorBlocks

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {a b d : FlowFactors t}

private theorem match_prefix (W : FModule C P) (e : Coarsens a b) (he : e.IsProd)
    (χ : ℕ → C) (hχ : ∀ j : Fin b.m, (pairFam (fun j : Fin (b.m + 1) =>
        W.obj (a.factor (j.cast he.1))) (e.productPosition he).slot) j = χ j.val)
    (r : ℕ) (hr : r ≤ b.m) :
    matchAt (W.blockEntry a) χ r (e.productPosition he).slot.val := by
  have hX : (fun j : Fin (b.m+1) => W.obj (a.factor (j.cast he.1))) =
      fun j => W.blockEntry a j.val := by
    funext j
    exact (W.blockEntry_at a (j.cast he.1)).symm
  rw [hX] at hχ
  intro j hj
  simpa only [pairFam, Fin.lt_def, Fin.ext_iff, Fin.coe_castSucc, Fin.val_succ] using
    hχ ⟨j, lt_of_lt_of_le hj hr⟩

/-- For an internal product, split off the preceding factors before or after
pairing. The local position is the global position minus the left cut. -/
theorem FModule.split_pair_within (W : FModule C P) (e : Coarsens a b) (he : e.IsProd) (c : Coarsens b d)
    (χ : ℕ → C) (hχ : ∀ j : Fin b.m, (pairFam (fun j : Fin (b.m + 1) => W.obj (a.factor (j.cast he.1))) (e.productPosition he).slot) j = χ j.val)
    (f : ∀ j : ℕ, wordPrefix (W.blockEntry a) ((e.trans c).cut j) ⟶ wordPrefix χ (c.cut j))
    (hf₀ : ∀ j : ℕ, c.cut j ≤ (e.productPosition he).slot.val →
      ∃ r : wordPrefix (W.blockEntry a) ((e.trans c).cut j) = wordPrefix χ (c.cut j),
        f j = eqToHom r)
    (hf₁ : ∀ j : ℕ, ∀ h : (e.productPosition he).slot.val < c.cut j,
      ∃ r : wordPrefix (W.blockEntry a) ((e.trans c).cut j) =
            tensorFam (c.cut j + 1) (fun v => W.blockEntry a v.val),
      ∃ s : tensorFam (c.cut j) (pairFam (fun v => W.blockEntry a v.val) ⟨(e.productPosition he).slot.val,h⟩) =
            wordPrefix χ (c.cut j),
        f j = eqToHom r ≫ tensorPair (c.cut j) (fun v => W.blockEntry a v.val)
          ⟨(e.productPosition he).slot.val,h⟩ ≫ eqToHom s)
    (i : Fin d.m) (hi : c.cut i.val ≤ (e.productPosition he).slot.val ∧ (e.productPosition he).slot.val < c.cut (i.val+1)) :
    ∃ g : parts (W.blockEntry a) (e.trans c).cut i.val ⟶ parts χ c.cut i.val,
    (f (i.val+1) ≫ (eqToHom (congrArg (wordPrefix χ) (Nat.add_sub_of_le (c.cut_succ_le i.val)).symm) ≫
        (TensorBlocks.split χ (c.cut i.val) (c.cut (i.val+1) - c.cut i.val)).hom) =
      (eqToHom (congrArg (wordPrefix (W.blockEntry a)) (Nat.add_sub_of_le ((e.trans c).cut_succ_le i.val)).symm) ≫
        (TensorBlocks.split (W.blockEntry a) ((e.trans c).cut i.val) ((e.trans c).cut (i.val+1) - (e.trans c).cut i.val)).hom) ≫ (f i.val ⊗ g)) ∧
    (∃ k : Fin (c.width i), c.cut i.val + k.val = (e.productPosition he).slot.val ∧
        ∃ r : parts (W.blockEntry a) (e.trans c).cut i.val =
          tensorFam (c.width i + 1) (fun j => W.blockEntry a ((e.trans c).cut i.val + j.val)),
        ∃ s : tensorFam (c.width i) (pairFam
          (fun j => W.blockEntry a ((e.trans c).cut i.val + j.val)) k) = parts χ c.cut i.val,
        g = eqToHom r ≫ tensorPair (c.width i)
          (fun j => W.blockEntry a ((e.trans c).cut i.val + j.val)) k ≫ eqToHom s) :=
  by
    let p := e.productPosition he
    have cut (j : Fin (d.m+1)) :
        (e.trans c).cut j.val =
          if c.cut j.val ≤ p.slot.val then c.cut j.val else c.cut j.val + 1 := by
      rw [Coarsens.cut_at, Coarsens.cut_at]
      exact p.skip _
    have hL : (e.trans c).cut i.val = c.cut i.val :=
      (cut i.castSucc).trans (if_pos hi.1)
    have hR : (e.trans c).cut (i.val+1) = c.cut (i.val+1) + 1 :=
      (cut i.succ).trans (if_neg (not_le.mpr hi.2))
    have hwidth : (e.trans c).width i = c.width i + 1 := by
      unfold Coarsens.width
      rw [hL, hR]
      have := c.cut_lt i
      omega
    have bound : c.cut (i.val+1) ≤ b.m := by
      change c.cut i.succ.val ≤ b.m
      rw [Coarsens.cut_at]
      exact Nat.le_of_lt_succ (c.ιa i.succ).isLt
    obtain ⟨s, hs⟩ := hf₀ i.val hi.1
    obtain ⟨u, v, hu⟩ := hf₁ (i.val+1) hi.2
    rw [hs, hu]
    exact within (W.blockEntry a) χ _ _ _ _ _ _ p.slot.val hL hR hwidth
      (Nat.add_sub_of_le (c.cut_succ_le i.val)).symm
      (Nat.add_sub_of_le ((e.trans c).cut_succ_le i.val)).symm hi.1 hi.2
      (match_prefix W e he χ hχ _ bound) s u v

end ImplicitAtlas.Full.FA
end
