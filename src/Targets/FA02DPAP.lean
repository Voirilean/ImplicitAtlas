import ImplicitAtlas.Specs.Full.FA.FModuleStep
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdProd.Adjacent.Prefix.Main

noncomputable section
namespace ImplicitAtlas.Full.FA.FModule.Adjacent
open CategoryTheory MonoidalCategory FlowFactors

universe v u
variable {Z : SemiBase} {P : Generators Z}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

theorem verify_FA02DPAP (W : FModule C P)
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
      (α_ N (W.obj A') (W.obj T₂)).hom ≫ (eqToHom nk ⊗ W.toFModuleData.prodMap s) :=
  prefix_assoc W lm ln mk nk ha hd f g r s

end ImplicitAtlas.Full.FA.FModule.Adjacent
end
