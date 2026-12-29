import ImplicitAtlas.Specs.Full.EL.FloerEnds

/-! Pure topology helper for `FloerTarget`, kept free of heavy analytic/matrix imports so typeclass
synthesis for `SecondCountableTopology T.M` stays instantaneous. -/

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd

theorem secondCountable_target (T : ImplicitAtlas.Full.EL.FloerTarget) :
    SecondCountableTopology T.M := by
  haveI := T.σ.finite
  haveI : ProperSpace T.E := FiniteDimensional.proper ℝ T.E
  haveI : SecondCountableTopology T.B := T.I.secondCountableTopology
  exact ChartedSpace.secondCountable_of_sigmaCompact T.B T.M

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd
