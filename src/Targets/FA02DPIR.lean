import ImplicitAtlas.Specs.Full.FA.FModuleStep
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdProd.Disjoint.Reassociation

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

theorem verify_FA02DPIR {m k₁ k₂ n : ℕ} (X : Fin m → C)
    (h₁ : k₁ + 1 = m) (h₂ : k₂ + 1 = m) (e₁ : n + 1 = k₁) (e₂ : n + 1 = k₂)
    (i : Fin k₁) (j : Fin k₂) (l r : Fin n)
    (ord : i.val + 1 < j.val) (left : l.val + 1 = j.val) (right : r.val = i.val) :
    let X₁ := fun x : Fin (k₁+1) => X (x.cast h₁)
    let X₂ := fun x : Fin (k₂+1) => X (x.cast h₂)
    let Y₁ := pairFam X₁ i
    let Y₂ := pairFam X₂ j
    let Y₁' := fun x : Fin (n+1) => Y₁ (x.cast e₁)
    let Y₂' := fun x : Fin (n+1) => Y₂ (x.cast e₂)
    ∃ H : pairFam Y₁' l = pairFam Y₂' r,
      eqToHom (tensorFam_cast h₁ X) ≫ tensorPair k₁ X₁ i ≫
        eqToHom (tensorFam_cast e₁ Y₁) ≫ tensorPair n Y₁' l ≫ eqToHom (congrArg (tensorFam n) H) =
      eqToHom (tensorFam_cast h₂ X) ≫ tensorPair k₂ X₂ j ≫
        eqToHom (tensorFam_cast e₂ Y₂) ≫ tensorPair n Y₂' r :=
  Disjoint.pair_reassociate X h₁ h₂ e₁ e₂ i j l r ord left right

end ImplicitAtlas.Full.FA
end
