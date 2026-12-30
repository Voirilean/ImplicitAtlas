import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.FirstExistence
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.NodeMap
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Analytic
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.MatchedTower
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverProof

/-! Stable curve charts and universal families in all genera.
See Pardon, §§9.1–9.2, B.1 and C.1. -/
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

/-- Stable-curve charts, forgetting and local remarking for one global choice
of coarse metrics and charts. -/
theorem proved : ImplicitAtlas.Full.DM.CurveFamilies :=
  Covers.via_records

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
