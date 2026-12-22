import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.EQ.ManifoldFaces

noncomputable section
namespace ImplicitAtlas.Full.EQ

example {I : Type} (Y : FaceIndex I) (h : strictFaces Y) (i : I) (s : Y.face i)
    (t : Y.face (Y.child i s)) :
    Y.child (Y.child i s) t = Y.child i (Y.parentFace i s t) := h.2.1 i s t
example {I X : Type} (Y : FaceIndex I) (i : I) (s : Y.face i)
    (f : Y.cell i → X) (x : Y.cell (Y.child i s)) :
    restrictCell Y i s f x = f (Y.incl i s x) := rfl

end ImplicitAtlas.Full.EQ
end
