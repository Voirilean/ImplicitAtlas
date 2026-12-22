import ImplicitAtlas.Specs.Full.FA.FModuleStep

noncomputable section
namespace ImplicitAtlas.Full.FA.FModule.Adjacent
open CategoryTheory MonoidalCategory FlowFactors

universe v u
variable {Z : SemiBase} {P : Generators Z}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Pardon (7.1.1), (7.1.6): adjacent products on the final three factors
commute up to the given associators, with any fixed prefix. -/
theorem prefix_assoc (W : FModule C P)
    {L M N K : C} {A B D A' D' T₁ T₂ T : FlowTriple P}
    (lm : L = M) (ln : L = N) (mk : M = K) (nk : N = K)
    (ha : A = A') (hd : D = D')
    (f : ProdDatum T₁ A B) (g : ProdDatum T T₁ D')
    (r : ProdDatum T₂ B D) (s : ProdDatum T A' T₂) :
    (((α_ L (W.obj A) (W.obj B)).hom ≫ (eqToHom lm ⊗ W.toFModuleData.prodMap f)) ⊗
        eqToHom (congrArg W.obj hd)) ≫
      (α_ M (W.obj T₁) (W.obj D')).hom ≫ (eqToHom mk ⊗ W.toFModuleData.prodMap g) =
    (α_ (L ⊗ W.obj A) (W.obj B) (W.obj D)).hom ≫
      (eqToHom (congrArg₂ (fun x y : C => x ⊗ y) ln (congrArg W.obj ha)) ⊗
        W.toFModuleData.prodMap r) ≫
      (α_ N (W.obj A') (W.obj T₂)).hom ≫ (eqToHom nk ⊗ W.toFModuleData.prodMap s) := by
  subst M N K A' D'
  -- Transport disappears and naturality takes both products past the associators.
  simp
  -- Apply the module law inside the prefix, then compare rebracketings.
  rw [← MonoidalCategory.whiskerLeft_comp, W.assoc f g r s,
    MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, pentagon_assoc]

end ImplicitAtlas.Full.FA.FModule.Adjacent
end
