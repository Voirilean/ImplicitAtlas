import ImplicitAtlas.Specs.Full.FA.FModuleStep
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdProd.Adjacent.Last.Main
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdProd.Adjacent.Suffix.Main
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdProd.Adjacent.Prefix.Main
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdProd.Adjacent.Terminal.Main

noncomputable section
namespace ImplicitAtlas.Full.FA.FModule.Adjacent
open CategoryTheory MonoidalCategory FlowFactors

universe v u
variable {Z : SemiBase} {P : Generators Z}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

theorem verify_FA02DPAT (W : FModule C P) {n : ℕ}
    {X : Fin (n+3) → FlowTriple P} {Y₁ Y₂ : Fin (n+2) → FlowTriple P}
    {U : Fin (n+1) → FlowTriple P}
    (p : Slice X Y₁ (Fin.last n).castSucc) (q : Slice Y₁ U (Fin.last n))
    (r : Slice X Y₂ (Fin.last n).succ) (s : Slice Y₂ U (Fin.last n)) :
    p.contract W ≫ q.contract W = r.contract W ≫ s.contract W :=
  contract_adjacent_last W p q r s

end ImplicitAtlas.Full.FA.FModule.Adjacent
end
