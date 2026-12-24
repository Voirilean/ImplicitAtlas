import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Points.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Gluing.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness.Basic
import ImplicitAtlas.Impl.Full.DM.Deformation.SchifferFamily.Restriction.Basic

/-!
# A Kodaira-Spencer injective family through a smooth stable marked curve

Pardon, arXiv:1309.2370v6, Appendix B.1.3. The assembly of the Schiffer points, the plumbing
family with principal-part extraction, the openness of Kodaira-Spencer injectivity and the
restriction of families to open subsets of the base.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily

theorem exists_ksFamily :
    ∀ (g n : ℕ), stableRange g n → ∀ (A : StableMarked g n), A.val.curve.nodes = ∅ →
      ∃ (F : CurveFamilyData g n) (b : F.B),
        (∀ x : F.B, KSInjective F x ∧ (F.obj x).val.curve.nodes = ∅) ∧
        Nonempty (MarkedCurve.Iso (F.obj b).val A.val) := by
  intro g n hg A hA
  obtain ⟨p, hp, hmark, hind⟩ := chooseMarkedSchifferPoints g n hg A hA
  obtain ⟨F, b, hsmooth, ⟨e⟩, hext⟩ :=
    schifferFamilyWithLiftExtraction g n hg A hA p hp hmark
  have hKS : KSInjective F b := by
    intro v ξ h1 h2 h3 h4
    obtain ⟨η, hreg, hprincipal⟩ := hext v ξ h1 h2 h3 h4
    exact hind v η hreg hprincipal
  obtain ⟨U, hU, hbU, hKSU⟩ := ksInjectiveOpen g n hg F hsmooth b hKS
  exact ⟨DM.Impl.Deformation.restrictData F U hU, ⟨b, hbU⟩,
    fun x => ⟨DM.Impl.Deformation.restrict_KSInjective F U hU x (hKSU x.1 x.2), hsmooth x.1⟩,
    ⟨e⟩⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily

end
