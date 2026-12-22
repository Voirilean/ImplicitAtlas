import ImplicitAtlas.Specs.Full.FA.FModuleStep
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdProd.Adjacent.Slice.Main

noncomputable section
namespace ImplicitAtlas.Full.FA.FModule.Adjacent
open CategoryTheory MonoidalCategory FlowFactors

universe v u
variable {Z : SemiBase} {P : Generators Z}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

theorem verify_FA02DPAR (W : FModule C P) {t : FlowTriple P} {a b : FlowFactors t}
    {c : Coarsens a b} {h : c.IsProd} (p : c.ProductPosition h)
    {n : ℕ} (ea : n+1 = a.m) (eb : n = b.m) (k : Fin n) (hk : k.val = p.slot.val) :
    ∃ q : Slice (fun i : Fin (n+1) => a.factor (i.cast ea))
        (fun i : Fin n => b.factor (i.cast eb)) k,
      W.productStep p ≫ eqToHom (tensorFam_cast eb (fun j => W.obj (b.factor j))) =
        eqToHom (tensorFam_cast ea (fun j => W.obj (a.factor j))) ≫ q.contract W :=
  slice_of_product W p ea eb k hk

end ImplicitAtlas.Full.FA.FModule.Adjacent
end
