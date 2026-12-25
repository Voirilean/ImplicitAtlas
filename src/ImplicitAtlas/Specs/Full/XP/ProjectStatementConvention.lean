import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Specs.Full.HA.HomologicalAlgebraConvention

/-!
# Project theorem under Pardon's Convention A.0.1 (locally compact Hausdorff spaces)

See `ImplicitAtlas.Specs.Full.HA.HomologicalAlgebraConvention` for the convention-corrected
homological-algebra conjunct: the locked `HA.HomologicalAlgebra` with the locally compact Hausdorff
hypotheses of Convention A.0.1 restored on its A.6 and A.8.1 quantifiers.

`ProjectTheoremConvention` is the 23-fold project theorem of `ProjectStatement.lean` with its
tenth conjunct replaced by that conjunction.  No other conjunct is touched, and no hypothesis of
the paper is dropped.
-/

noncomputable section
namespace ImplicitAtlas.Full.XP

/-- The project theorem exactly as in Pardon's paper: the 23 conjuncts of `ProjectTheorem`,
with the homological-algebra conjunct read under Convention A.0.1
(`HA.HomologicalAlgebraConvention`). -/
def ProjectTheoremConvention : Prop :=
  PhaseOne.SectionTheorem ∧
  PhaseOne.TwoChartTheorem ∧
  PhaseOne.PureComparisonTheorem ∧
  pureComparisonAll ∧
  atlasAndLine ∧
  absoluteAndRelative ∧
  universalFunctional ∧
  comparePerturbations ∧
  GA.AtlasGeometry ∧
  HA.HomologicalAlgebraConvention ∧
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

/-- Together with a proof of the unguarded locked sink this recovers the locked `ProjectTheorem`
verbatim: the convention-guarded theorem differs from it only in the tenth conjunct. -/
theorem ProjectTheorem.of_convention (H : ProjectTheoremConvention) (hHA : HA.HomologicalAlgebra) :
    ProjectTheorem := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, -, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20,
    c21, c22, c23⟩ := H
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, hHA, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20,
    c21, c22, c23⟩

/-- Conversely the locked `ProjectTheorem` implies the convention-guarded theorem. -/
theorem ProjectTheoremConvention.of_projectTheorem (H : ProjectTheorem) :
    ProjectTheoremConvention := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20,
    c21, c22, c23⟩ := H
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, HA.HomologicalAlgebra.of_unguarded c10, c11, c12, c13,
    c14, c15, c16, c17, c18, c19, c20, c21, c22, c23⟩

end ImplicitAtlas.Full.XP
end
