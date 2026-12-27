import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Mult.Tail

/-! The multiplier continuity pieces of the norm comparison (C.13). -/

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Mult

open ImplicitAtlas.Full.EL

theorem proved : FloerLocalMultiplierContinuity ∧ FloerTailMultiplierContinuity :=
  ⟨local_continuity, tail_continuity⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Mult
