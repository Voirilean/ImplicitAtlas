import ImplicitAtlas.Specs.Full.FA.FModuleBlocks

/-! Pardon §7.1, equations (7.1.1), (7.1.6)–(7.1.7).
Naturality of reassociation along the intervals of retained breaks. -/

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory FlowFactors TensorBlocks
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace TensorBlocks
variable {X Y : ℕ → C} {N : ℕ}
variable (f : ∀ i, i < N → (X i ⟶ Y i))

private def pm (n : ℕ) (h : n ≤ N) : wordPrefix X n ⟶ wordPrefix Y n :=
  tensorFamMap n (X := fun j => X j.val) (Y := fun j => Y j.val)
    (fun j => f j.val (lt_of_lt_of_le j.isLt h))

private def sm (l n : ℕ) (h : l+n ≤ N) : part X l n ⟶ part Y l n :=
  tensorFamMap n (X := fun j => X (l+j.val)) (Y := fun j => Y (l+j.val))
    (fun j => f (l+j.val) (lt_of_lt_of_le (Nat.add_lt_add_left j.isLt l) h))

private theorem pm_transport {n m : ℕ} (e : n = m) (h : n ≤ N) :
    pm f n h ≫ eqToHom (congrArg (wordPrefix Y) e) =
      eqToHom (congrArg (wordPrefix X) e) ≫ pm f m (e ▸ h) := by
  subst m
  simp

private theorem split_natural (l n : ℕ) (h : l+n ≤ N) :
    pm f (l+n) h ≫ (split Y l n).hom =
      (split X l n).hom ≫ (pm f l (by omega) ⊗ sm f l n h) := by
  induction n with
  | zero =>
    change pm f l h ≫ (ρ_ _).inv = (ρ_ _).inv ≫ (pm f l h ⊗ 𝟙 (𝟙_ C))
    simpa only [tensorHom_id] using rightUnitor_inv_naturality (pm f l h)
  | succ n ih =>
    have h' : l+n ≤ N := by omega
    let g := f (l+n) h
    change (pm f (l+n) h' ⊗ g) ≫
        ((split Y l n).hom ▷ Y (l+n)) ≫ (α_ _ _ _).hom =
      (((split X l n).hom ▷ X (l+n)) ≫ (α_ _ _ _).hom) ≫
        (pm f l (by omega) ⊗ (sm f l n h' ⊗ g))
    rw [Category.assoc, ← associator_naturality, ← Category.assoc,
      ← Category.assoc, ← tensorHom_id, ← tensorHom_id, ← tensor_comp,
      ← tensor_comp, Category.id_comp, Category.comp_id, ih h']

private def intervals (p : ℕ → ℕ) (inc : ∀ i, p i ≤ p (i+1)) (n : ℕ) (h : p n ≤ N) :
    wordPrefix (parts X p) n ⟶ wordPrefix (parts Y p) n :=
  tensorFamMap n (X := fun i => parts X p i.val) (Y := fun i => parts Y p i.val)
    (fun i => sm f (p i.val) (p (i.val+1) - p i.val) (by
      rw [Nat.add_sub_of_le (inc i.val)]
      exact (monotone_nat_of_le_succ inc (show i.val+1 ≤ n from i.isLt)).trans h))

private theorem group_natural (p : ℕ → ℕ) (z : p 0 = 0)
    (inc : ∀ i, p i ≤ p (i+1)) (n : ℕ) (h : p n ≤ N) :
    pm f (p n) h ≫ (group Y p z inc n).hom =
      (group X p z inc n).hom ≫ intervals f p inc n h := by
  induction n with
  | zero => exact pm_transport f z h
  | succ n ih =>
    have h' := (inc n).trans h
    let l := p n
    let r := p (n+1) - p n
    have e : p (n+1) = l + r := (Nat.add_sub_of_le (inc n)).symm
    have bound : l + r ≤ N := e ▸ h
    change pm f (p (n+1)) h ≫
        eqToHom (congrArg (wordPrefix Y) e) ≫ (split Y l r).hom ≫
          ((group Y p z inc n).hom ▷ parts Y p n) =
      (eqToHom (congrArg (wordPrefix X) e) ≫ (split X l r).hom ≫
          ((group X p z inc n).hom ▷ parts X p n)) ≫
        (intervals f p inc n h' ⊗ sm f l r bound)
    rw [← Category.assoc, pm_transport f e h, Category.assoc, Category.assoc,
      ← Category.assoc (pm f (l+r) _), split_natural, Category.assoc, Category.assoc,
      ← tensorHom_id, ← tensorHom_id, ← tensor_comp, ← tensor_comp]
    erw [Category.comp_id, Category.id_comp, ih h']

private theorem change_endpoints {n : ℕ} {U V : Fin n → C}
    (g : ∀ i, U i ⟶ V i)
    (hx : ∀ i, U i = X i.val) (hy : ∀ i, V i = Y i.val) :
    tensorFamMap n g ≫ eqToHom (congrArg (tensorFam n) (funext hy)) =
      eqToHom (congrArg (tensorFam n) (funext hx)) ≫
        pm (X := X) (Y := Y) (N := n) (fun i hi =>
          eqToHom (hx ⟨i, hi⟩).symm ≫ g ⟨i, hi⟩ ≫ eqToHom (hy ⟨i, hi⟩)) n le_rfl := by
  have ex : U = fun i => X i.val := funext hx
  have ey : V = fun i => Y i.val := funext hy
  subst U V
  simp [pm]

end TensorBlocks

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {b d : FlowFactors t} (W : FModule C P)
set_option maxHeartbeats 1600000 in
theorem FModule.product_block_naturality (c : Coarsens b d) (X : Fin b.m → C)
    (χ : ℕ → C) (hχ : ∀ j : Fin b.m, X j = χ j.val)
    (f : ∀ j, X j ⟶ W.obj (b.factor j)) :
    tensorFamMap b.m (X := X) (Y := fun j => W.obj (b.factor j)) f ≫ (W.regroup c).hom =
      eqToHom ((congrArg (tensorFam b.m) (funext hχ)).trans
        (congrArg (wordPrefix χ) c.cut_end.symm)) ≫
      (TensorBlocks.group χ c.cut c.cut_zero c.cut_succ_le d.m).hom ≫
      tensorFamMap d.m (X := fun i => parts χ c.cut i.val)
        (Y := fun i => parts (W.blockEntry b) c.cut i.val)
        (fun i => tensorFamMap (c.width i)
        (X := fun k => χ (c.sourceIndex i k).val)
        (Y := fun k => W.blockEntry b (c.sourceIndex i k).val)
        (fun k => eqToHom (hχ (c.sourceIndex i k)).symm ≫
          f (c.sourceIndex i k) ≫ eqToHom (W.blockEntry_at b (c.sourceIndex i k)).symm)) := by
  let Y := W.blockEntry b
  let g : ∀ i, i < b.m → (χ i ⟶ Y i) := fun i hi =>
    eqToHom (hχ ⟨i,hi⟩).symm ≫ f ⟨i,hi⟩ ≫ eqToHom (W.blockEntry_at b ⟨i,hi⟩).symm
  have H := change_endpoints (X := χ) (Y := Y) f hχ
    (fun j => (W.blockEntry_at b j).symm)
  have h := c.cut_end.le
  change tensorFamMap b.m f ≫
      eqToHom ((W.prefix_end b).symm.trans (congrArg (wordPrefix Y) c.cut_end.symm)) ≫
      (group Y c.cut c.cut_zero c.cut_succ_le d.m).hom =
    _ ≫ _ ≫ intervals g c.cut c.cut_succ_le d.m h
  have hx := congrArg (tensorFam b.m) (funext hχ)
  have hy := (W.prefix_end b).symm
  have ex := congrArg (wordPrefix χ) c.cut_end.symm
  have ey := congrArg (wordPrefix Y) c.cut_end.symm
  have cx : eqToHom (hx.trans ex) = eqToHom hx ≫ eqToHom ex := by rw [eqToHom_trans]
  have cy : eqToHom (hy.trans ey) = eqToHom hy ≫ eqToHom ey := by rw [eqToHom_trans]
  have first : tensorFamMap b.m f ≫ eqToHom hy = eqToHom hx ≫ pm g b.m le_rfl := H
  have second : pm g b.m le_rfl ≫ eqToHom ey =
      eqToHom ex ≫ pm g (c.cut d.m) h := pm_transport g c.cut_end.symm le_rfl
  erw [cy, cx, Category.assoc (eqToHom hy), Category.assoc (eqToHom hx),
    ← Category.assoc (tensorFamMap b.m f), first, Category.assoc,
    ← Category.assoc (pm g b.m le_rfl), second, Category.assoc,
    group_natural g c.cut c.cut_zero c.cut_succ_le d.m h]

end ImplicitAtlas.Full.FA
end
