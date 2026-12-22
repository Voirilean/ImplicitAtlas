import ImplicitAtlas.Specs.Full.FA.FModuleStep
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdProd.Adjacent.Slice.Main
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdProd.Adjacent.Last.Main

noncomputable section
namespace ImplicitAtlas.Full.FA.FModule.Adjacent
open CategoryTheory MonoidalCategory FlowFactors

universe v u
variable {Z : SemiBase} {P : Generators Z}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

theorem verify_FA02DPAL (W : FModule C P) {n : ℕ}
    {X : Fin (n+2) → FlowTriple P} {Y : Fin (n+1) → FlowTriple P}
    (p : Slice X Y (Fin.last n)) :
    ∃ e : tensorFam n (fun j => W.obj (X j.castSucc.castSucc)) =
          tensorFam n (fun j => W.obj (Y j.castSucc)),
      p.contract W =
        (α_ (tensorFam n (fun j => W.obj (X j.castSucc.castSucc)))
          (W.obj (X (Fin.last n).castSucc)) (W.obj (X (Fin.last n).succ))).hom ≫
          (eqToHom e ⊗ W.toFModuleData.prodMap p.datum) :=
  contract_last W p

end ImplicitAtlas.Full.FA.FModule.Adjacent
end
