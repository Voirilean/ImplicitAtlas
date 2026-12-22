import Mathlib
import ImplicitAtlas.Specs.Full.FA.FlowFactorsCore
import ImplicitAtlas.Specs.Full.FA.DecompositionOrder
import ImplicitAtlas.Specs.Full.FA.FModuleDef
import ImplicitAtlas.Specs.Full.FA.FModuleCompose

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory

universe v u

variable {Z : SemiBase} {P : Generators Z} {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {t : FlowTriple P}

example (m : ℕ) (X : Fin (m + 1) → C) :
    tensorFam m.succ X = tensorFam m (fun i => X i.castSucc) ⊗ X (Fin.last m) := rfl

example (W : FModule C P) (u : FlowFactors t) :
    W.tensorFactors u = tensorFam u.m (fun i => W.obj (u.factor i)) := rfl

example (W : FModule C P) (u : FlowFactors t) : W.tensorFactors u ⟶ W.obj t := W.compose u

example (W : FModule C P) {u u' : FlowFactors t} (c : FlowFactors.Coarsens u u')
    (hc : c.IsProd ∨ c.IsFace) : W.elemStep c hc ≫ W.compose u' = W.compose u :=
  W.elemStep_compose c hc

example (W : FModule C P) (t : FlowTriple P) :
    W.compose (FlowFactors.top t) =
      (λ_ (W.obj ((FlowFactors.top t).factor (Fin.last 0)))).hom ≫
        eqToHom (congrArg W.obj (FlowFactors.top_factor t (Fin.last 0))) :=
  W.compose_top t

end ImplicitAtlas.Full.FA
end
