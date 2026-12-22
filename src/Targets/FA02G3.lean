import Mathlib
import ImplicitAtlas.Impl.Full.FA.StrataProdFace.ProdFace

open ImplicitAtlas.Full.FA in
example {Z : SemiBase.{w}} {P : Generators.{w', w} Z} {T A B A' T' : FlowTriple P}
    (d : ProdDatum T A B) (e : FaceDatum A A') (d' : ProdDatum T' A' B) (e' : FaceDatum T T')
    (h1 : e'.k.val = e.k.val) (h2 : d'.k.val + 1 = d.k.val)
    (α : FlowFactors A') (β : FlowFactors B) :
    FlowFactors.concat T d.k d.q d.hl d.hr
      (cast (congrArg FlowFactors d.left_eq.symm)
        (FlowFactors.insertVertex A e.k e.h0 e.hn (cast (congrArg FlowFactors e.omit_eq.symm) α)))
      (cast (congrArg FlowFactors d.right_eq.symm) β) =
    FlowFactors.insertVertex T e'.k e'.h0 e'.hn
      (cast (congrArg FlowFactors e'.omit_eq.symm)
        (FlowFactors.concat T' d'.k d'.q d'.hl d'.hr
          (cast (congrArg FlowFactors d'.left_eq.symm) α)
          (cast (congrArg FlowFactors d'.right_eq.symm) β))) :=
  FlowFactors.concat_insertVertex_left d e d' e' h1 h2 α β

open ImplicitAtlas.Full.FA in
example {Z : SemiBase.{w}} {P : Generators.{w', w} Z} {T A B B' T' : FlowTriple P}
    (d : ProdDatum T A B) (e : FaceDatum B B') (d' : ProdDatum T' A B') (e' : FaceDatum T T')
    (h1 : d'.k.val = d.k.val) (h2 : e'.k.val = d.k.val + e.k.val)
    (α : FlowFactors A) (β : FlowFactors B') :
    FlowFactors.concat T d.k d.q d.hl d.hr
      (cast (congrArg FlowFactors d.left_eq.symm) α)
      (cast (congrArg FlowFactors d.right_eq.symm)
        (FlowFactors.insertVertex B e.k e.h0 e.hn (cast (congrArg FlowFactors e.omit_eq.symm) β))) =
    FlowFactors.insertVertex T e'.k e'.h0 e'.hn
      (cast (congrArg FlowFactors e'.omit_eq.symm)
        (FlowFactors.concat T' d'.k d'.q d'.hl d'.hr
          (cast (congrArg FlowFactors d'.left_eq.symm) α)
          (cast (congrArg FlowFactors d'.right_eq.symm) β))) :=
  FlowFactors.concat_insertVertex_right d e d' e' h1 h2 α β
