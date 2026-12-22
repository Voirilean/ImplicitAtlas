import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.GA.Labels
import ImplicitAtlas.Specs.Full.GA.Thickenings

noncomputable section
namespace ImplicitAtlas.Full.GA

variable {ι : Type} {L : Labels ι} (C : Charts L) (I J : Finset ι)
example (g : Gamma L I) (x : C.space I) (a : ↥I) :
    C.coord I a (C.act I g x) = L.ρ a.val (g a) (C.coord I a x) := C.coord_act I a g x
example (y : C.space J) : y ∈ extraZero C I J ↔
    ∀ a : ↥J, a.val ∉ I → C.coord J a y = 0 := Iff.rfl
example : regularZero C I = C.reg I ∩ extraZero C ∅ I := rfl
example : IsClosed (C.bd I) := C.bd_closed I

end ImplicitAtlas.Full.GA
end
