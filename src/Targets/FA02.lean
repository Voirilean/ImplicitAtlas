import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.FA.FlowIndex
import ImplicitAtlas.Specs.Full.FA.FlowFactors

noncomputable section
namespace ImplicitAtlas.Full.FA

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
example (u : FlowFactors t) : StrictMono u.j ∧ Monotone u.a := ⟨u.j_mono, u.a_mono⟩
example (u : FlowFactors t) : u.codim = (u.m - 1) + (t.n - u.ell) := rfl
example (u : FlowFactors t) (i : Fin u.m) : u.a i.castSucc < u.a i.succ ∨
    P.action _ (u.label i.castSucc) < P.action _ (u.label i.succ) := u.admissible i

end ImplicitAtlas.Full.FA
end
