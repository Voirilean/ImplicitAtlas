import ImplicitAtlas.Specs.Full.GW.GromovAnalysis
import ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Basic
import ImplicitAtlas.Impl.Full.GW.GromovEnergyGap.Basic

/-! # Gromov compactness: energy facts (assembly)

McDuff–Salamon Lemma 2.2.1 (energy identity and uniform bound in a fixed
homology class) and Proposition 4.1.4 (energy gap for nonconstant
holomorphic branches). The two fields of `EnergyFacts` are proved in the
independent child cards `..._ENERGY_BOUND` and `..._ENERGY_GAP`. -/

open scoped NNReal ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.GW.GromovEnergy.Basic

theorem proved {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [ChartedSpace E X] (M : ClosedSymplectic E X) (J : TameJ M) :
    EnergyFacts J :=
  { bound := _root_.ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Basic.proved M J
    gap := _root_.ImplicitAtlas.Impl.Full.GW.GromovEnergyGap.Basic.proved M J }

end ImplicitAtlas.Impl.Full.GW.GromovEnergy.Basic
