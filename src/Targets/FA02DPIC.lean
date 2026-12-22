import ImplicitAtlas.Specs.Full.FA.FModuleStep
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdProd.Disjoint.Components

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}

theorem verify_FA02DPIC (W : FModule C P) {a b₁ b₂ : FlowFactors t}
    (c₁ : FlowFactors.Coarsens a b₁) (h₁ : c₁.IsProd)
    (c₂ : FlowFactors.Coarsens a b₂) (h₂ : c₂.IsProd)
    (ord : (c₁.productPosition h₁).slot.val + 1 < (c₂.productPosition h₂).slot.val)
    {w : FlowFactors t}
    (d₁ : FlowFactors.Coarsens b₁ w) (e₁ : d₁.IsProd)
    (d₂ : FlowFactors.Coarsens b₂ w) (e₂ : d₂.IsProd)
    (left : (d₁.productPosition e₁).slot.val + 1 = (c₂.productPosition h₂).slot.val)
    (right : (d₂.productPosition e₂).slot.val = (c₁.productPosition h₁).slot.val) :
    let p₁ := c₁.productPosition h₁
    let p₂ := c₂.productPosition h₂
    let q₁ := d₁.productPosition e₁
    let q₂ := d₂.productPosition e₂
    let X₁ := fun x : Fin (b₁.m+1) => W.obj (a.factor (x.cast h₁.1))
    let X₂ := fun x : Fin (b₂.m+1) => W.obj (a.factor (x.cast h₂.1))
    let Y₁' := fun x : Fin (w.m+1) => pairFam X₁ p₁.slot (x.cast e₁.1)
    let Y₂' := fun x : Fin (w.m+1) => pairFam X₂ p₂.slot (x.cast e₂.1)
    let Z₁' := fun x : Fin (w.m+1) => W.obj (b₁.factor (x.cast e₁.1))
    let Z₂' := fun x : Fin (w.m+1) => W.obj (b₂.factor (x.cast e₂.1))
    ∀ (H : pairFam Y₁' q₁.slot = pairFam Y₂' q₂.slot)
      (g₁ : ∀ i, pairFam Y₁' q₁.slot i ⟶ pairFam Z₁' q₁.slot i)
      (g₂ : ∀ i, pairFam Y₂' q₂.slot i ⟶ pairFam Z₂' q₂.slot i),
      (∀ i : Fin w.m,
          (i < q₁.slot → HEq (g₁ i) (W.productComponent p₁ (i.castSucc.cast e₁.1))) ∧
          (i = q₁.slot → HEq (g₁ i) (W.productComponent p₁ (i.castSucc.cast e₁.1) ⊗ W.productComponent p₁ (i.succ.cast e₁.1))) ∧
          (q₁.slot < i → HEq (g₁ i) (W.productComponent p₁ (i.succ.cast e₁.1)))) →
      (∀ i : Fin w.m,
          (i < q₂.slot → HEq (g₂ i) (W.productComponent p₂ (i.castSucc.cast e₂.1))) ∧
          (i = q₂.slot → HEq (g₂ i) (W.productComponent p₂ (i.castSucc.cast e₂.1) ⊗ W.productComponent p₂ (i.succ.cast e₂.1))) ∧
          (q₂.slot < i → HEq (g₂ i) (W.productComponent p₂ (i.succ.cast e₂.1)))) →
      ∀ i : Fin w.m,
        g₁ i ≫ W.productComponent q₁ i =
          eqToHom (congrFun H i) ≫ g₂ i ≫ W.productComponent q₂ i :=
  Disjoint.product_components W c₁ h₁ c₂ h₂ ord d₁ e₁ d₂ e₂ left right

end ImplicitAtlas.Full.FA
end
