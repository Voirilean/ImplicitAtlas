import ImplicitAtlas.Specs.Full.XP.ProjectStatement

noncomputable section
namespace ImplicitAtlas.Full.XP

theorem ProjectTheorem.sectionPrototype (H : ProjectTheorem) : PhaseOne.SectionTheorem :=
  H.1

theorem ProjectTheorem.twoChart (H : ProjectTheorem) : PhaseOne.TwoChartTheorem :=
  H.2.1

theorem ProjectTheorem.prototypePure (H : ProjectTheorem) : PhaseOne.PureComparisonTheorem :=
  H.2.2.1

theorem ProjectTheorem.pureComparison (H : ProjectTheorem) : pureComparisonAll :=
  H.2.2.2.1

theorem ProjectTheorem.atlasLine (H : ProjectTheorem) : atlasAndLine :=
  H.2.2.2.2.1

theorem ProjectTheorem.absoluteRelative (H : ProjectTheorem) : absoluteAndRelative :=
  H.2.2.2.2.2.1

theorem ProjectTheorem.vfcFunctional (H : ProjectTheorem) : universalFunctional :=
  H.2.2.2.2.2.2.1

theorem ProjectTheorem.perturbations (H : ProjectTheorem) : comparePerturbations :=
  H.2.2.2.2.2.2.2.1

theorem ProjectTheorem.atlasGeometry (H : ProjectTheorem) : GA.AtlasGeometry :=
  H.2.2.2.2.2.2.2.2.1

theorem ProjectTheorem.homologicalAlgebra (H : ProjectTheorem) : HA.HomologicalAlgebra :=
  H.2.2.2.2.2.2.2.2.2.1

theorem ProjectTheorem.virtualCycle (H : ProjectTheorem) : VA.VirtualCycle :=
  H.2.2.2.2.2.2.2.2.2.2.1

theorem ProjectTheorem.derivedPairings (H : ProjectTheorem) : DR.DerivedPairings :=
  H.2.2.2.2.2.2.2.2.2.2.2.1

theorem ProjectTheorem.steenrod (H : ProjectTheorem) : SA.SteenrodAndComparison :=
  H.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem ProjectTheorem.floerTheory (H : ProjectTheorem) : FA.FloerTheory :=
  H.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem ProjectTheorem.circleLocalization (H : ProjectTheorem) : EQ.CircleLocalization :=
  H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem ProjectTheorem.fredholm (H : ProjectTheorem) : EL.FredholmAnalysis :=
  H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem ProjectTheorem.gluing (H : ProjectTheorem) : AN.GluingAnalysis :=
  H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem ProjectTheorem.curveFamilies (H : ProjectTheorem) : DM.CurveFamilies :=
  H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem ProjectTheorem.gromovWitten (H : ProjectTheorem) : GW.GromovWitten :=
  H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem ProjectTheorem.morse (H : ProjectTheorem) : MC.MorseComparison :=
  H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem ProjectTheorem.hamiltonianFloer (H : ProjectTheorem) : HF.HamiltonianFloer :=
  H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem ProjectTheorem.gwFull (H : ProjectTheorem) : WT.GWFull :=
  H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem ProjectTheorem.arnold (H : ProjectTheorem) : AT.arnoldTheorem :=
  H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem ProjectTheorem.calculation (H : ProjectTheorem) : FC.calculationTheorem :=
  H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem ProjectTheorem.firstStage (H : ProjectTheorem) : PhaseOne.FirstStage :=
  ⟨H.sectionPrototype,H.twoChart,H.prototypePure⟩

theorem ProjectTheorem.generalComparison (H : ProjectTheorem) : GeneralComparison :=
  ⟨H.pureComparison,H.atlasLine,H.absoluteRelative,H.vfcFunctional⟩

end ImplicitAtlas.Full.XP
end
