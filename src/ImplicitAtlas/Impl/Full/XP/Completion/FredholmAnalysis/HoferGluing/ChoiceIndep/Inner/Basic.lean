import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.Surj.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Inner.Path

/-!
# C.13.5, C.13.22–24: Auxiliary inner-product independence of kernel gluing

Combines the path-homotopy reduction (`ChoiceIndep.Inner.Path.inner_indep_of_surj`)
with the analytic kernel-approximation estimate (`Linear.Surj.proved`).
-/

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Inner

open ImplicitAtlas.Full.EL

theorem proved : FloerGluingInnerIndep :=
  inner_indep_of_surj
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.Surj.proved

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Inner
