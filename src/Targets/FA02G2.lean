import Mathlib
import ImplicitAtlas.Impl.Full.FA.StrataAssoc.Assoc

open ImplicitAtlas.Full.FA in
example {Z : SemiBase.{w}} {P : Generators.{w', w} Z} {T T1 T2 A B D : FlowTriple P}
    (d1 : ProdDatum T1 A B) (d2 : ProdDatum T T1 D) (d3 : ProdDatum T2 B D)
    (d4 : ProdDatum T A T2) (α : FlowFactors A) (β : FlowFactors B) (δ : FlowFactors D) :
    FlowFactors.concat T d2.k d2.q d2.hl d2.hr
      (cast (congrArg FlowFactors d2.left_eq.symm)
        (FlowFactors.concat T1 d1.k d1.q d1.hl d1.hr
          (cast (congrArg FlowFactors d1.left_eq.symm) α)
          (cast (congrArg FlowFactors d1.right_eq.symm) β)))
      (cast (congrArg FlowFactors d2.right_eq.symm) δ) =
    FlowFactors.concat T d4.k d4.q d4.hl d4.hr
      (cast (congrArg FlowFactors d4.left_eq.symm) α)
      (cast (congrArg FlowFactors d4.right_eq.symm)
        (FlowFactors.concat T2 d3.k d3.q d3.hl d3.hr
          (cast (congrArg FlowFactors d3.left_eq.symm) β)
          (cast (congrArg FlowFactors d3.right_eq.symm) δ))) :=
  FlowFactors.concat_assoc d1 d2 d3 d4 α β δ
