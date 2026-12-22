import Mathlib
import ImplicitAtlas.Specs.Full.FA.FlowFactorsCore
import ImplicitAtlas.Impl.Full.FA.FaceCoarsening

noncomputable section
namespace ImplicitAtlas.Full.FA.FlowFactors

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}

example {u v : FlowFactors t} (c : Coarsens u v) (hm : v.m = u.m) (h : u.ell < v.ell) :
    ∃ w : FlowFactors t, Nonempty (Coarsens u w) ∧ w.m = u.m ∧ w.ell = u.ell + 1 ∧ Le w v := c.face_step hm h

end ImplicitAtlas.Full.FA.FlowFactors
end
