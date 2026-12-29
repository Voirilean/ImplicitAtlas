import ImplicitAtlas.Specs.Full.EL.FloerPathKersProjectionBridge

open ImplicitAtlas.Full.EL

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Assemble

/-- The geometric threshold already suffices when the projection bridge is
available at every admissible neck length. -/
theorem proved (h : FloerPathKersProjectionBridge) : FloerPathDeformKersStep := by
  intro _ _ T p q r k δ m₁ m₁' m₂ m₂' hm hm' he₁ he₂ hs₁ hs₂ hc₁ hc₂ g U₁ U₂
  refine ⟨g.L_geom, le_rfl, ?_⟩
  intro L hL
  exact h m₁ m₁' m₂ m₂' hm hm' he₁ he₂ hs₁ hs₂ hc₁ hc₂ g U₁ U₂ L hL

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Assemble
