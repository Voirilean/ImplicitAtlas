import ImplicitAtlas.Specs.Full.FA.FModuleStep
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdProd.Adjacent.Slice.Main
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdProd.Adjacent.Suffix.Main

noncomputable section
namespace ImplicitAtlas.Full.FA.FModule.Adjacent
open CategoryTheory MonoidalCategory FlowFactors

universe v u
variable {Z : SemiBase} {P : Generators Z}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

theorem verify_FA02DPAS (W : FModule C P) {n : ℕ}
    {X : Fin (n+2) → FlowTriple P} {Y : Fin (n+1) → FlowTriple P}
    {k : Fin n} (p : Slice X Y k.castSucc) :
    ∃ q : Slice (fun j => X j.castSucc) (fun j => Y j.castSucc) k,
      ∃ e : X (Fin.last (n+1)) = Y (Fin.last n),
        p.contract W = q.contract W ⊗ eqToHom (congrArg W.obj e) :=
  contract_suffix W p

end ImplicitAtlas.Full.FA.FModule.Adjacent
end
