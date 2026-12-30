import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Schiffer
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Openness.Limit.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Openness.Rigid.Basic
import ImplicitAtlas.Impl.Full.DM.Deformation.SchifferFamily.Restriction.Basic

/-! Pardon B.1.3. An everywhere Kodaira–Spencer injective family through
the specified stable nodal fibre. At the centre, independence follows from
the principal-part extraction. Openness uses the compactness of normalized
lifts and vanishing of vertical fields. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily

namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

theorem nodalKS (g n : ℕ) (hg : stableRange g n) (A : StableMarked g n)
    (hA : A.val.curve.nodes.Nonempty) :
    ∃ (F : CurveFamilyData g n) (b : F.B),
      (∀ x : F.B, KSInjective F x) ∧ Nonempty (MarkedCurve.Iso (F.obj b).val A.val) := by
  obtain ⟨hδ, p, hp, hm, hbr, hind⟩ := schiffer g n hg A
  obtain ⟨F, b, e, hnode, hext⟩ :=
    plumbingFamilyWithLiftExtraction g n hg A hA hδ p hp hm hbr
  have hk : KSInjective F b := by
    intro v ξ h1 h2 h3 h4
    obtain ⟨w, hw, η, hreg, hprincipal⟩ := hext v ξ h1 h2 h3 h4
    exact hw (hind w η hreg hprincipal)
  haveI : FirstCountableTopology F.B := ⟨fun x => by
    rw [← (chartAt (BaseModel g n) x).symm_map_nhds_eq (mem_chart_source _ x)]
    infer_instance⟩
  let S := {x : F.B | ¬ KSInjective F x}
  have hb : b ∉ closure S := by
    intro h
    obtain ⟨x, hx, ht⟩ := mem_closure_iff_seq_limit.mp h
    obtain ⟨v, ξ, h1, h2, h3, h4, hne⟩ :=
      Openness.Limit.exists_nonzero_lift_of_tendsto g n hg F b hnode x ht hx
    have hv := hk v ξ h1 h2 h3 h4
    subst v
    rcases hne with hn | ⟨z,hz⟩
    · exact hn rfl
    apply hz
    apply Openness.Rigid.zero_vertical_lift_nodal g n hg F b hnode ξ h1 h2 h3 _ z
    intro i w hw
    rw [h4 i w hw]
    exact map_zero _
  let U := (closure S)ᶜ
  have hU : IsOpen U := isClosed_closure.isOpen_compl
  refine ⟨DM.Impl.Deformation.restrictData F U hU, ⟨b, hb⟩, ?_, e⟩
  intro x
  apply DM.Impl.Deformation.restrict_KSInjective F U hU x
  by_contra h
  exact x.property (subset_closure (show x.val ∈ S from h))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
