import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Pair.Basic

/-!
# The thickening analysis of the Floer operator (Pardon, C.11 and C.13)
-/

open MeasureTheory ImplicitAtlas.Full.EL

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening

/-- The weak derivative bridge together with the existence, compactness and index formulas of
the thickened operator pairs. -/
theorem proved : FloerThickeningAnalysis :=
  ⟨Bridge.proved, Pair.proved⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening
