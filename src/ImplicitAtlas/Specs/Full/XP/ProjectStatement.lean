import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.XP.GeneralComparison
import ImplicitAtlas.Specs.Full.XP.PerturbationBridge
import ImplicitAtlas.Specs.Full.GA.VirtualOrientation
import ImplicitAtlas.Specs.Full.HA.PureDiagramGluing
import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement
import ImplicitAtlas.Specs.Full.DR.RelativePairing
import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Specs.Full.FA.FlowDescent
import ImplicitAtlas.Specs.Full.EQ.LocalizationStatement
import ImplicitAtlas.Specs.Full.EL.FredholmDeterminant
import ImplicitAtlas.Specs.Full.AN.GluingOrientation
import ImplicitAtlas.Specs.Full.DM.GromovBasis
import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Specs.Full.MC.SmallHamiltonian
import ImplicitAtlas.Specs.Full.HF.FloerCalculation
import ImplicitAtlas.Specs.Full.WT.FamilyIndependence
import ImplicitAtlas.Specs.Full.AT.ArnoldStatement
import ImplicitAtlas.Specs.Full.FC.CalculationStatement

/-! The exact closed acceptance proposition for the full Pardon specification.
Each named conjunct is the transparent original construction or theorem
statement from its card. All twenty-three are conclusions of one eventual
proof, not arguments or assumed axioms. No existential choice of an
unrelated abstract Prop substitutes for a branch. -/
noncomputable section
namespace ImplicitAtlas.Full.XP

def ProjectTheorem : Prop :=
  PhaseOne.SectionTheorem ∧
  PhaseOne.TwoChartTheorem ∧
  PhaseOne.PureComparisonTheorem ∧
  pureComparisonAll ∧
  atlasAndLine ∧
  absoluteAndRelative ∧
  universalFunctional ∧
  comparePerturbations ∧
  GA.AtlasGeometry ∧
  HA.HomologicalAlgebra ∧
  VA.VirtualCycle ∧
  DR.DerivedPairings ∧
  SA.SteenrodAndComparison ∧
  FA.FloerTheory ∧
  EQ.CircleLocalization ∧
  EL.FredholmAnalysis ∧
  AN.GluingAnalysis ∧
  DM.CurveFamilies ∧
  GW.GromovWitten ∧
  MC.MorseComparison ∧
  HF.HamiltonianFloer ∧
  WT.GWFull ∧
  AT.arnoldTheorem ∧
  FC.calculationTheorem

end ImplicitAtlas.Full.XP
end
