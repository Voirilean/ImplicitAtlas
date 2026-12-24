import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.XP.PerturbationBridge
import ImplicitAtlas.Specs.Full.FC.CalculationStatement
import ImplicitAtlas.Specs.Full.XP.ProjectStatement

noncomputable section
namespace ImplicitAtlas.Full.XP

example : ProjectTheorem ↔ (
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
  FC.calculationTheorem) := Iff.rfl

end ImplicitAtlas.Full.XP
end
