import ImplicitAtlas.Specs.Full.FA.FModuleBlocks

/-! Pardon (7.1.2), (7.1.6). Naturality of the consecutive block
reassociation for the componentwise map which inserts an inner vertex. -/
noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory FlowFactors
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace TensorBlocks
variable {X Y : ℕ → C} (g : ∀ i, X i ⟶ Y i)

def prefixMap (n : ℕ) : wordPrefix X n ⟶ wordPrefix Y n :=
  tensorFamMap n (X := fun i => X i.val) (Y := fun i => Y i.val) (fun i => g i.val)

def intervalMap (l n : ℕ) : part X l n ⟶ part Y l n :=
  prefixMap (X := fun k => X (l+k)) (Y := fun k => Y (l+k)) (fun k => g (l+k)) n

theorem prefixMap_cast {l n : ℕ} (h : l = n) :
    prefixMap g l ≫ eqToHom (congrArg (wordPrefix Y) h) =
      eqToHom (congrArg (wordPrefix X) h) ≫ prefixMap g n := by
  subst n
  simp

/-- Each new block has its own leading unit, even at length zero. -/
theorem split_natural (l n : ℕ) :
    prefixMap g (l+n) ≫ (split Y l n).hom =
      (split X l n).hom ≫ (prefixMap g l ⊗ intervalMap g l n) := by
  induction n with
  | zero =>
    change prefixMap g l ≫ (ρ_ (wordPrefix Y l)).inv =
      (ρ_ (wordPrefix X l)).inv ≫ (prefixMap g l ⊗ 𝟙 (𝟙_ C))
    rw [tensorHom_id, rightUnitor_inv_naturality]
  | succ n ih =>
    change (prefixMap g (l+n) ⊗ g (l+n)) ≫
      ((split Y l n).hom ▷ Y (l+n)) ≫
        (α_ (wordPrefix Y l) (part Y l n) (Y (l+n))).hom =
      (((split X l n).hom ▷ X (l+n)) ≫
        (α_ (wordPrefix X l) (part X l n) (X (l+n))).hom) ≫
        (prefixMap g l ⊗ (intervalMap g l n ⊗ g (l+n)))
    rw [Category.assoc, ← associator_naturality, ← Category.assoc,
      ← tensorHom_id, ← MonoidalCategory.tensor_comp, ih, Category.comp_id,
      ← Category.assoc, ← tensorHom_id, ← MonoidalCategory.tensor_comp, Category.id_comp]

def partsMap (p : ℕ → ℕ) (i : ℕ) : parts X p i ⟶ parts Y p i :=
  intervalMap g (p i) (p (i+1) - p i)

/-- Apply the last split, then regroup only the preceding intervals. -/
theorem group_natural (p : ℕ → ℕ) (hz : p 0 = 0) (inc : ∀ i, p i ≤ p (i+1)) (n : ℕ) :
    prefixMap g (p n) ≫ (group Y p hz inc n).hom =
      (group X p hz inc n).hom ≫ prefixMap (partsMap g p) n := by
  induction n with
  | zero =>
    change prefixMap g (p 0) ≫ eqToHom (congrArg (wordPrefix Y) hz) =
      eqToHom (congrArg (wordPrefix X) hz) ≫ 𝟙 _
    rw [prefixMap_cast g hz]
    rfl
  | succ n ih =>
    let e := (Nat.add_sub_of_le (inc n)).symm
    let r := p (n+1) - p n
    change prefixMap g (p (n+1)) ≫ eqToHom (congrArg (wordPrefix Y) e) ≫
      (split Y (p n) r).hom ≫ ((group Y p hz inc n).hom ▷ parts Y p n) =
      (eqToHom (congrArg (wordPrefix X) e) ≫ (split X (p n) r).hom ≫
        ((group X p hz inc n).hom ▷ parts X p n)) ≫
      (prefixMap (partsMap g p) n ⊗ intervalMap g (p n) r)
    rw [← Category.assoc, prefixMap_cast g e, Category.assoc, ← Category.assoc
        (prefixMap g (p n + r)), split_natural, Category.assoc, Category.assoc,
        Category.assoc, ← tensorHom_id, ← tensorHom_id,
        ← MonoidalCategory.tensor_comp, ← MonoidalCategory.tensor_comp]
    erw [Category.comp_id, Category.id_comp, ih]

/-- The two cut functions may be presented by different embeddings. -/
private theorem group_transport (p q : ℕ → ℕ) (h : p = q)
    (hp : p 0 = 0) (ip : ∀ i, p i ≤ p (i+1))
    (hq : q 0 = 0) (iq : ∀ i, q i ≤ q (i+1)) (n : ℕ)
    {A B : C} (f : A ⟶ B) (ha : A = wordPrefix X (p n)) (hb : B = wordPrefix Y (q n))
    (hf : f ≫ eqToHom hb =
      eqToHom (ha.trans (congrArg (wordPrefix X) (congrFun h n))) ≫ prefixMap g (q n)) :
    f ≫ eqToHom hb ≫ (group Y q hq iq n).hom =
      (eqToHom ha ≫ (group X p hp ip n).hom) ≫
        tensorFamMap n (X := fun i => parts X p i.val) (Y := fun i => parts Y q i.val)
          (fun i => eqToHom (congrArg (fun r => parts X r i.val) h) ≫ partsMap g q i.val) := by
  subst p
  rw [← Category.assoc, hf, Category.assoc, group_natural, Category.assoc]
  simp only [eqToHom_refl, Category.id_comp, prefixMap]

end TensorBlocks

namespace FModule
open TensorBlocks
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {a b d : FlowFactors t} (W : FModule C P)

theorem face_regroup (e : Coarsens a b) (he : e.IsFace) (c : Coarsens b d)
    (h : (e.trans c).cut = c.cut)
    (g : ∀ n, W.blockEntry a n ⟶ W.blockEntry b n)
    (hg : ∀ j : Fin b.m, g j.val =
      eqToHom (W.blockEntry_at a (j.cast he.1)) ≫ W.faceComponent (e.facePosition he) j ≫
      eqToHom (W.blockEntry_at b j).symm) :
    W.elemStep e (Or.inr he) ≫ (W.regroup c).hom =
    (W.regroup (e.trans c)).hom ≫
    tensorFamMap d.m
      (X := fun i => parts (W.blockEntry a) (e.trans c).cut i.val)
      (Y := fun i => parts (W.blockEntry b) c.cut i.val)
      (fun i => eqToHom (congrArg (fun p => parts (W.blockEntry a) p i.val) h) ≫
      tensorFamMap (c.width i)
        (X := fun k => W.blockEntry a (c.cut i.val + k.val))
        (Y := fun k => W.blockEntry b (c.cut i.val + k.val))
        (fun k => g (c.cut i.val + k.val))) :=
  by
    unfold regroup
    rw [Iso.trans_hom, Iso.trans_hom, eqToIso.hom, eqToIso.hom]
    refine group_transport g (e.trans c).cut c.cut h _ _ _ _ d.m _ _ _ ?_
    let ex : (fun j : Fin b.m => W.obj (a.factor (j.cast he.1))) =
        (fun j => W.blockEntry a j.val) :=
      funext fun j => (W.blockEntry_at a (j.cast he.1)).symm
    let ey : (fun j : Fin b.m => W.obj (b.factor j)) = (fun j => W.blockEntry b j.val) :=
      funext fun j => (W.blockEntry_at b j).symm
    have sq := tensorFamMap_congr ex ey (W.faceComponent (e.facePosition he))
      (fun j => g j.val) (by
        intro j
        change _ = eqToHom (congrFun ex j) ≫ g j.val
        rw [hg j, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp])
    rw [W.elemStep_face _ (e.facePosition he), faceStep]
    have ey' := congrArg (tensorFam b.m) ey
    have hb := congrArg (wordPrefix (W.blockEntry b)) c.cut_end.symm
    change (_ ≫ tensorFamMap b.m (W.faceComponent (e.facePosition he))) ≫
      eqToHom (ey'.trans hb) = _
    rw [← eqToHom_trans ey' hb, Category.assoc, ← Category.assoc (tensorFamMap b.m (W.faceComponent (e.facePosition he))),
      sq, Category.assoc]
    change _ ≫ _ ≫ prefixMap g b.m ≫ eqToHom hb = _
    rw [prefixMap_cast g c.cut_end.symm, ← Category.assoc, eqToHom_trans,
      ← Category.assoc, eqToHom_trans]

end FModule
end ImplicitAtlas.Full.FA
end
