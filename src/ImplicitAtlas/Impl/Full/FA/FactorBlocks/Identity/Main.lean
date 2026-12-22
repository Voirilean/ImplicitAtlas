import ImplicitAtlas.Specs.Full.FA.FModuleBlocks

/-! Pardon (7.1.6)–(7.1.7). Regrouping into singletons inserts one unit per
factor. Evaluating the trivial decompositions removes these units. -/

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory FlowFactors
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace TensorBlocks

/-- Split off one entry and immediately remove its leading unit. -/
private theorem split_one (X : ℕ → C) (n : ℕ) :
    (split X n 1).hom ≫ (𝟙 (wordPrefix X n) ⊗ (λ_ (X n)).hom) =
      𝟙 (wordPrefix X (n+1)) := by
  change (((ρ_ (wordPrefix X n)).inv ▷ X n) ≫
    (α_ (wordPrefix X n) (𝟙_ C) (X n)).hom) ≫ _ = _
  rw [Category.assoc, id_tensorHom, triangle]
  exact ((tensorRight (X n)).mapIso (ρ_ (wordPrefix X n))).inv_hom_id

/-- Keep the three numerical parameters independent so all transports on
the prefix and last piece can be eliminated before applying the triangle. -/
private theorem append_one (X : ℕ → C) {k d j n : ℕ} {V U A : C}
    (hk : k = n) (hd : d = 1) (hj : j = n+1) (e : j = k+d)
    (g : wordPrefix X k ⟶ V) (f : V ⟶ U)
    (eu : wordPrefix X k = U) (ih : g ≫ f = eqToHom eu)
    (q : part X k d ⟶ A) (ha : X n = A)
    (hq : ∃ w : part X k d = 𝟙_ C ⊗ A, q = eqToHom w ≫ (λ_ A).hom)
    (h : wordPrefix X j = U ⊗ A) :
    (eqToHom (congrArg (wordPrefix X) e) ≫ (split X k d).hom ≫
      (g ▷ part X k d)) ≫ (f ⊗ q) = eqToHom h := by
  subst k d j U A
  obtain ⟨w, rfl⟩ := hq
  rw [eqToHom_refl, Category.id_comp, Category.assoc, ← tensorHom_id,
    ← MonoidalCategory.tensor_comp, ih, Category.id_comp, eqToHom_refl]
  have hw : eqToHom w = 𝟙 (part X n 1) := rfl
  rw [hw, Category.id_comp]
  exact split_one X n

/-- A cut sequence need only agree with the identity on the current prefix. -/
theorem group_singletons (X : ℕ → C) (p : ℕ → ℕ) (hz : p 0 = 0)
    (inc : ∀ i, p i ≤ p (i+1)) (n : ℕ) (hp : ∀ j ≤ n, p j = j)
    (Y : Fin n → C) (hy : ∀ i, X i.val = Y i)
    (f : ∀ i : Fin n, parts X p i.val ⟶ Y i)
    (hf : ∀ i, ∃ w : parts X p i.val = 𝟙_ C ⊗ Y i, f i = eqToHom w ≫ (λ_ (Y i)).hom)
    (h : wordPrefix X (p n) = tensorFam n Y) :
    (group X p hz inc n).hom ≫
      tensorFamMap n (X := fun i => parts X p i.val) (Y := Y) f = eqToHom h := by
  induction n with
  | zero =>
    change eqToHom (congrArg (wordPrefix X) hz) ≫ 𝟙 _ = _
    exact Category.comp_id _
  | succ n ih =>
    have eu : wordPrefix X (p n) = tensorFam n (fun i => Y i.castSucc) := by
      rw [hp n (Nat.le_succ n)]
      exact congrArg (tensorFam n) (funext fun i => hy i.castSucc)
    have hprev := ih (fun j hj => hp j (Nat.le.step hj))
      (fun i => Y i.castSucc) (fun i => hy i.castSucc)
      (fun i => f i.castSucc) (fun i => hf i.castSucc) eu
    have hk := hp n (Nat.le_succ n)
    have hj := hp (n+1) le_rfl
    have hd : p (n+1) - p n = 1 := by omega
    exact append_one X hk hd hj (Nat.add_sub_of_le (inc n)).symm
      (group X p hz inc n).hom _ eu hprev
      (f (Fin.last n)) (hy (Fin.last n)) (hf (Fin.last n)) h

end TensorBlocks

namespace FModule
open TensorBlocks
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P} (W : FModule C P)

private theorem cut_identity (x : FlowFactors t) (j : ℕ) (hj : j ≤ x.m) :
    (Coarsens.refl x).cut j = j :=
  (Coarsens.refl x).cut_at ⟨j, Nat.lt_succ_of_le hj⟩

private theorem singleton_top (x : FlowFactors t) (i : Fin x.m)
    (B : (Coarsens.refl x).Block i) : B.word = top (x.factor i) := by
  apply (codim_eq_zero_iff B.word).mp
  have hm : B.word.m = 1 := by
    rw [B.size, Coarsens.width, cut_identity x _ i.isLt, cut_identity x _ i.isLt.le]
    omega
  have hl : B.word.ell = (x.factor i).n := B.length
  rw [codim, hm, hl, Nat.sub_self, Nat.sub_self]

private theorem compose_singleton {a : FlowFactors t} (ha : a = top t)
    {D : C} (hd : D = W.tensorFactors a) :
    ∃ w : D = 𝟙_ C ⊗ W.obj t, eqToHom hd ≫ W.compose a = eqToHom w ≫ (λ_ (W.obj t)).hom := by
  subst a D
  rw [eqToHom_refl, Category.id_comp, W.compose_top]
  have e := top_factor t (Fin.last 0)
  exact ⟨congrArg (fun r => 𝟙_ C ⊗ W.obj r) e, by
    rw [← leftUnitor_naturality]
    congr 1
    exact eqToHom_map (tensorLeft (𝟙_ C)) (congrArg W.obj e)⟩

/-- Identity arrow of the block diagram for the boundary inclusion (7.1.7). -/
theorem byBlocks_refl (x : FlowFactors t) (B : ∀ i, (Coarsens.refl x).Block i) :
    W.byBlocks (Coarsens.refl x) B = 𝟙 (W.tensorFactors x) := by
  let c := Coarsens.refl x
  have e := (congrArg (wordPrefix (W.blockEntry x)) c.cut_end).trans (W.prefix_end x)
  have h := group_singletons (W.blockEntry x) c.cut c.cut_zero c.cut_succ_le x.m
    (cut_identity x) (fun i => W.obj (x.factor i)) (W.blockEntry_at x)
    (fun i => eqToHom (W.block_tensor c i (B i)) ≫ W.compose (B i).word)
    (fun i => W.compose_singleton (singleton_top x i (B i)) (W.block_tensor c i (B i))) e
  unfold byBlocks regroup
  rw [Iso.trans_hom, eqToIso.hom, Category.assoc, h, eqToHom_trans, eqToHom_refl]

end FModule
end ImplicitAtlas.Full.FA
end
