import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Base.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.Basic

/-!
# Interior elliptic regularity in one planar chart

Assembly of the first derivative gain (`REG-BASE`) with the induction step
(`REG-BOOT`): by induction on the order `k ≥ 1`, every weak solution of a smooth
elliptic first-order system, assumed `W^{0,2}_loc` or continuous, with
`W^{k-1,2}_loc` forcing is `W^{k,2}_loc`.
-/

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local

open ImplicitAtlas.Full.EL

/-- Unconditional interior regularity in one chart, for every order `k ≥ 1`. -/
theorem chartInteriorRegularity : ImplicitAtlas.Full.EL.ChartInteriorRegularity := by
  intro ι _ D U hU hD k hk
  induction k, hk using Nat.le_induction with
  | base =>
      intro u η heq hu hη
      exact Regularity.Base.chartInteriorRegularityOne D U hU hD u η heq hu hη
  | succ n hn ih =>
      intro u η heq hu hη
      refine Regularity.Bootstrap.bootstrapStep D U hU hD (k := n + 1) (by omega) ?_ u η heq
        hu hη
      intro v θ hv hv0 hθ
      exact ih v θ hv hv0 hθ

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local
