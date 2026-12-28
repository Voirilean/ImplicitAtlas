import ImplicitAtlas.Specs.Full.EL.FloerPathIndependenceSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.SmoothReduction.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Basic

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop

open ImplicitAtlas.Full.EL

/-- Reduction of the loop-to-unitary-loop statement to the two flat direct children:
the smooth end-constant reduction and the J-complex-linear unitary replacement on a
smooth datum. -/
theorem proved : ∀ h : FamilyDet.PathLifting, FloerLoopReducesToUnitary h := by
  intro h T p q k δ m t
  obtain ⟨δ₀, m₀, hsm, t₀, e, he⟩ := ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.SmoothReduction.proved h T p q k δ m t
  obtain ⟨L, hL⟩ := ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.proved h T p q k δ₀ m₀ hsm t₀
  refine ⟨δ₀, m₀, L, e, ?_⟩
  rw [he, hL]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop
