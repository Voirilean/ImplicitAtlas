import Mathlib
import ImplicitAtlas.Impl.Full.FA.StrataFaceFace.FaceFace

open ImplicitAtlas.Full.FA in
example {Z : SemiBase.{w}} {P : Generators.{w', w} Z} {T X Y V : FlowTriple P}
    (a : FaceDatum T X) (b : FaceDatum T Y) (c : FaceDatum X V) (d : FaceDatum Y V)
    (h1 : a.k.val < b.k.val) (h2 : c.k.val = b.k.val - 1) (h3 : d.k.val = a.k.val)
    (v : FlowFactors V) :
    FlowFactors.insertVertex T a.k a.h0 a.hn
      (cast (congrArg FlowFactors a.omit_eq.symm)
        (FlowFactors.insertVertex X c.k c.h0 c.hn (cast (congrArg FlowFactors c.omit_eq.symm) v))) =
    FlowFactors.insertVertex T b.k b.h0 b.hn
      (cast (congrArg FlowFactors b.omit_eq.symm)
        (FlowFactors.insertVertex Y d.k d.h0 d.hn (cast (congrArg FlowFactors d.omit_eq.symm) v))) :=
  FlowFactors.insertVertex_insertVertex a b c d h1 h2 h3 v
