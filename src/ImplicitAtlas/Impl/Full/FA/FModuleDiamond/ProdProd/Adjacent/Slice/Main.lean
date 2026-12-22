import ImplicitAtlas.Specs.Full.FA.FModuleStep

/-! # One positioned product on a left-associated tensor word

Pardon, Definition 7.1.4, (7.1.1) and (7.1.6). We expose the two adjacent
factors of a product without changing the leading unit or the chosen datum.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA.FModule.Adjacent
open CategoryTheory MonoidalCategory FlowFactors

universe v u
variable {Z : SemiBase} {P : Generators Z}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- One (7.1.1) at a specified slot, before tensoring. -/
structure Slice {n : ℕ} (X : Fin (n+1) → FlowTriple P)
    (Y : Fin n → FlowTriple P) (k : Fin n) where
  before : ∀ i : Fin n, i < k → Y i = X i.castSucc
  after : ∀ i : Fin n, k < i → Y i = X i.succ
  datum : ProdDatum (Y k) (X k.castSucc) (X k.succ)

variable {n : ℕ} {X : Fin (n+1) → FlowTriple P} {Y : Fin n → FlowTriple P} {k : Fin n}

def Slice.entry (p : Slice X Y k) (W : FModule C P) (i : Fin n) :
    pairFam (fun j => W.obj (X j)) k i ⟶ W.obj (Y i) := by
  unfold pairFam
  split
  · next h => exact eqToHom (congrArg W.obj (p.before i h).symm)
  · next hn =>
      split
      · next h => subst i; exact W.toFModuleData.prodMap p.datum
      · next h =>
          exact eqToHom (congrArg W.obj (p.after i (lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm h))).symm)

def Slice.contract (p : Slice X Y k) (W : FModule C P) :
    tensorFam (n+1) (fun i => W.obj (X i)) ⟶ tensorFam n (fun i => W.obj (Y i)) :=
  tensorPair n (fun j => W.obj (X j)) k ≫
    tensorFamMap n (X := pairFam (fun j => W.obj (X j)) k)
      (Y := fun i => W.obj (Y i)) (p.entry W)

/-- Transport the actual product at the chosen slot into the tensor-word
presentation. The witness uses the original cut and intermediate generator. -/
theorem slice_of_product (W : FModule C P) {t : FlowTriple P} {a b : FlowFactors t}
    {c : Coarsens a b} {h : c.IsProd} (p : c.ProductPosition h)
    {n : ℕ} (ea : n+1 = a.m) (eb : n = b.m) (k : Fin n) (hk : k.val = p.slot.val) :
    ∃ q : Slice (fun i : Fin (n+1) => a.factor (i.cast ea))
        (fun i : Fin n => b.factor (i.cast eb)) k,
      W.productStep p ≫ eqToHom (tensorFam_cast eb (fun j => W.obj (b.factor j))) =
        eqToHom (tensorFam_cast ea (fun j => W.obj (a.factor j))) ≫ q.contract W :=
by
  subst n
  have ek : k = p.slot := Fin.ext hk
  subst k
  refine ⟨⟨p.before, p.after, p.datum⟩, ?_⟩
  exact Category.comp_id _

end ImplicitAtlas.Full.FA.FModule.Adjacent
end
