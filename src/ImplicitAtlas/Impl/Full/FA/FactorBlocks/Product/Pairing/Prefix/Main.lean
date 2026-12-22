import ImplicitAtlas.Specs.Full.FA.FModuleBlocks
noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory FlowFactors TensorBlocks
universe v u
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {a b d : FlowFactors t}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (W : FModule C P)
set_option maxHeartbeats 1600000

/-- A prefix can end only before or after the two entries paired together.
Even the extended cuts past the last block obey this rule. -/
private theorem cut_pair (e : Coarsens a b) (he : e.IsProd) (c : Coarsens b d)
    (j : ℕ) : c.cut j ≤ b.m ∧
    (e.trans c).cut j = if c.cut j ≤ (e.productPosition he).slot.val
      then c.cut j else c.cut j + 1 := by
  by_cases hj : j < d.m + 1
  · let i : Fin (d.m + 1) := ⟨j,hj⟩
    change c.cut i.val ≤ _ ∧ (e.trans c).cut i.val = _
    rw [c.cut_at, (e.trans c).cut_at]
    exact ⟨Nat.le_of_lt_succ (c.ιa i).isLt, (e.productPosition he).skip (c.ιa i)⟩
  · have hk := (e.productPosition he).slot.isLt
    simp only [Coarsens.cut, dif_neg hj, if_neg (not_le_of_gt hk)]
    exact ⟨le_rfl,he.1.symm⟩

/-- Restrict an adjacent pairing to the part of the word that is visible.
The target word has no prescribed values after its last factor. -/
private theorem paired_prefix {n : ℕ} (X Y : ℕ → C) (k : Fin n)
    (hY : ∀ i : Fin n, pairFam (fun v => X v.val) k i = Y i.val)
    (l p : ℕ) (bound : p ≤ n) (hl : l = if p ≤ k.val then p else p + 1) :
    ∃ f : wordPrefix X l ⟶ wordPrefix Y p,
    (p ≤ k.val → ∃ r : wordPrefix X l = wordPrefix Y p, f = eqToHom r) ∧
    (∀ h : k.val < p, ∃ r : wordPrefix X l = wordPrefix X (p+1),
     ∃ s : tensorFam p (pairFam (fun v => X v.val) ⟨k.val,h⟩) = wordPrefix Y p,
       f = eqToHom r ≫ tensorPair p (fun v => X v.val) ⟨k.val,h⟩ ≫ eqToHom s) := by
  by_cases h : p ≤ k.val
  · rw [if_pos h] at hl
    have r : wordPrefix X l = wordPrefix Y p := by
      rw [hl]
      apply congrArg (tensorFam p)
      funext i
      let u : Fin n := ⟨i.val, i.isLt.trans_le bound⟩
      have hu : u < k := i.isLt.trans_le h
      exact (show X i.val = pairFam (fun v => X v.val) k u from
        (if_pos hu).symm).trans (hY u)
    exact ⟨eqToHom r, fun _ => ⟨r,rfl⟩, fun h' => False.elim ((not_le_of_gt h') h)⟩
  · rw [if_neg h] at hl
    have hk := lt_of_not_ge h
    have r := congrArg (wordPrefix X) hl
    have s : tensorFam p (pairFam (fun v => X v.val) ⟨k.val,hk⟩) = wordPrefix Y p := by
      apply congrArg (tensorFam p)
      funext i
      refine Eq.trans ?_ (hY ⟨i.val, i.isLt.trans_le bound⟩)
      simp only [pairFam, Fin.lt_def, Fin.ext_iff, Fin.coe_castSucc, Fin.val_succ]
    exact ⟨eqToHom r ≫ tensorPair p (fun v => X v.val) ⟨k.val,hk⟩ ≫ eqToHom s,
      fun h' => False.elim (h h'), fun _ => ⟨r,s,rfl⟩⟩

private theorem pair_transport {n m : ℕ} {X : Fin (n+1) → C} {Y : Fin (m+1) → C}
    {k : Fin n} {j : Fin m} (h : m = n)
    (hX : ∀ (i : Fin (n+1)) (u : Fin (m+1)), i.val = u.val → X i = Y u)
    (hk : k.val = j.val) {U V : C}
    (r : U = tensorFam (n+1) X) (s : tensorFam n (pairFam X k) = V)
    (r' : U = tensorFam (m+1) Y) (s' : tensorFam m (pairFam Y j) = V) :
    eqToHom r ≫ tensorPair n X k ≫ eqToHom s =
    eqToHom r' ≫ tensorPair m Y j ≫ eqToHom s' := by
  subst m
  have hXY : X = Y := funext fun i => hX i i rfl
  have hkj : k = j := Fin.ext hk
  subst Y j
  rfl

theorem FModule.prefix_pairing (e : Coarsens a b) (he : e.IsProd) (c : Coarsens b d)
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
      eqToHom ((W.prefix_end a).symm.trans (congrArg _ (e.trans c).cut_end.symm)) ≫ f d.m := by
  have hX : (fun j : Fin (b.m+1) => W.obj (a.factor (j.cast he.1))) =
      fun j => W.blockEntry a j.val := by
    funext j
    exact (W.blockEntry_at a (j.cast he.1)).symm
  have hY : ∀ j : Fin b.m, pairFam (fun v => W.blockEntry a v.val)
      (e.productPosition he).slot j = χ j.val := by
    rw [hX] at hχ
    exact hχ
  choose f h₀ h₁ using fun j : ℕ =>
    paired_prefix (W.blockEntry a) χ (e.productPosition he).slot hY
      ((e.trans c).cut j) (c.cut j) (cut_pair e he c j).1 (cut_pair e he c j).2
  refine ⟨f,h₀,h₁,?_,?_⟩
  · obtain ⟨r,hr⟩ := h₀ 0 (by rw [c.cut_zero]; exact Nat.zero_le _)
    rw [hr]
    simp only [TensorBlocks.group, eqToIso.hom, eqToHom_trans]
  · have hk : (e.productPosition he).slot.val < c.cut d.m := by
      rw [c.cut_end]
      exact (e.productPosition he).slot.isLt
    obtain ⟨r,s,hf⟩ := h₁ d.m hk
    rw [hf, ← Category.assoc _ (eqToHom r), eqToHom_trans]
    apply pair_transport c.cut_end _ rfl
    intro i u hi
    exact (congrFun hX i).trans (congrArg (W.blockEntry a) hi)

end ImplicitAtlas.Full.FA
end
