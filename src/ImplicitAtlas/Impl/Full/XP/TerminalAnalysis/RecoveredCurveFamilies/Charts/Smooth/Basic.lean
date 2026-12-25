import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.Basic

/-!
# The versal holomorphic chart at a smooth stable marked curve

Deligne–Mumford 1969, §1, Lemmas (1.3) and (1.4), restricted to curves without nodes; see also
Arbarello–Cornalba–Griffiths, *Geometry of Algebraic Curves* II, Ch. XI.

This is the meeting point of the three finished inputs: a Kodaira–Spencer injective family through
the curve (`KSFamily.exists_ksFamily`), existence and germ uniqueness of local classifying maps at
such a fibre (`Universality.exists_unique_classification`), and the assembly of the finite group
versal chart from these two facts (`Assembly.versalPatch_of_family`).
-/

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Basic

/-- At a smooth stable marked curve `A` there is a versal (Kuranishi) holomorphic curve chart
whose image in the coarse moduli set contains the class of `A`. -/
theorem exists_versal_smooth (g n : ℕ) (h : stableRange g n) (A : StableMarked g n)
    (hA : A.val.curve.nodes = ∅) :
    ∃ P : CurvePatch g n, VersalPatch P ∧
      DMcoarsePoint (markedRelation g n) A ∈ Set.range P.base :=
  Assembly.versalPatch_of_family g n h A hA KSFamily.exists_ksFamily
    Universality.exists_unique_classification

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Basic

end
