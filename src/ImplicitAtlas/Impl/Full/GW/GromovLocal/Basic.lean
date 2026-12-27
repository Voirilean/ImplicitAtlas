import ImplicitAtlas.Specs.Full.GW.GromovLocalFacts
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior.Basic
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Decay.Basic
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Compact.Basic
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Removable.Basic
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Neck.Basic

/-!
# The local facts from the interior estimates, the annulus decay and their consequences
-/

namespace ImplicitAtlas.Impl.Full.GW.GromovLocal.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.GW

theorem proved :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
      [ChartedSpace E X] (M : ClosedSymplectic E X) (J : TameJ M), LocalFacts J := by
  intro E X _ _ _ _ M J
  have h : GromovInteriorFacts J := ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior.Basic.proved M J
  have d : GromovAnnulusDecay J := ImplicitAtlas.Impl.Full.GW.GromovLocal.Decay.Basic.proved M J h
  exact
    { meanValue := h.meanValue
      removable := ImplicitAtlas.Impl.Full.GW.GromovLocal.Removable.Basic.proved M J h d
      neck := ImplicitAtlas.Impl.Full.GW.GromovLocal.Neck.Basic.proved M J h d
      compactness := ImplicitAtlas.Impl.Full.GW.GromovLocal.Compact.Basic.proved M J h }

end ImplicitAtlas.Impl.Full.GW.GromovLocal.Basic
