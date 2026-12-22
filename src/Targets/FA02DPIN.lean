import ImplicitAtlas.Specs.Full.FA.FModuleStep
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdProd.Disjoint.Naturality

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

theorem verify_FA02DPIN {m n : ℕ} (e : n + 1 = m)
    {X Y : Fin m → C} (f : ∀ i, X i ⟶ Y i) (k : Fin n) :
    let X' := fun i : Fin (n+1) => X (i.cast e)
    let Y' := fun i : Fin (n+1) => Y (i.cast e)
    ∃ g : ∀ i, pairFam X' k i ⟶ pairFam Y' k i,
      (∀ i : Fin n,
          (i < k → HEq (g i) (f (i.castSucc.cast e))) ∧
          (i = k → HEq (g i) (f (i.castSucc.cast e) ⊗ f (i.succ.cast e))) ∧
          (k < i → HEq (g i) (f (i.succ.cast e)))) ∧
      tensorFamMap m f ≫ eqToHom (tensorFam_cast e Y) ≫ tensorPair n Y' k =
        eqToHom (tensorFam_cast e X) ≫ tensorPair n X' k ≫
          tensorFamMap n (X := pairFam X' k) (Y := pairFam Y' k) g :=
  Disjoint.pair_natural e f k

end ImplicitAtlas.Full.FA
end
