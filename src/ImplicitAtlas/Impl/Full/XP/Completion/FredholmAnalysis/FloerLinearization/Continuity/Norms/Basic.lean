import ImplicitAtlas.Specs.Full.EL.FloerNormContinuityPieces
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Mult.Main
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Comp.Main
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Src.Main
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Tgt.Main

/-!
Continuity of the pulled-back norms: the source and target halves combined.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms

open ImplicitAtlas.Full.EL Filter Topology

theorem proved : FloerGeometricTrivializationNormsContinuous := by
  intro T p q k δ x₀ U hU hx g
  intro x₁ ε hε
  exact (Src.proved Mult.proved.1 Mult.proved.2 T p q k δ x₀ U hU hx g x₁ ε hε).and
    (Tgt.proved Mult.proved.1 Mult.proved.2 Comp.proved T p q k δ x₀ U hU hx g x₁ ε hε)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms
end
