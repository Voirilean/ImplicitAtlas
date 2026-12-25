import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Openness.Limit.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Openness.Rigid.Basic

/-!
# Openness of Kodaira–Spencer injectivity at a nodal fibre

Deligne–Mumford 1969, §1, Lemma 1.4; Pardon, arXiv:1309.2370, Appendix B.1.3; Gupta,
arXiv:1311.4933, §2 (plumbing `x * y = t`).

If Kodaira–Spencer injectivity fails at points `a k → b`, each `a k` carries a nonzero lift;
after rescaling, the lifts have a convergent subsequence whose limit is a lift over `b`.
Injectivity at `b` kills the base vector; rigidity of vertical lifts on the stable nodal fibre
kills the limit field, contradicting the unit witness.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Openness.Limit
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Openness.Rigid

/-- A sequence in a node cover tending to its centre may be chosen inside a subset whose closure
contains the centre. -/
private theorem seq_in_node_cover {g n : ℕ} {F : CurveFamilyData g n} {b : F.B}
    (D : NodeCover F b) (S : Set F.B) (_hS : S ⊆ D.U) (hb : b ∈ closure S) :
    ∃ a : ℕ → F.B, (∀ k, a k ∈ S) ∧ Tendsto a atTop (𝓝 b) := by
  have hc : (𝓝 b).IsCountablyGenerated := by
    rw [← (chartAt (BaseModel g n) b).symm_map_nhds_eq (mem_chart_source _ b)]
    infer_instance
  have hne : (𝓝[S] b).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hb
  have : (𝓝[S] b).IsCountablyGenerated := by
    unfold nhdsWithin
    infer_instance
  obtain ⟨a, ha⟩ := exists_seq_tendsto (𝓝[S] b)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ha.eventually self_mem_nhdsWithin)
  exact ⟨fun k => a (k + N), fun k => hN _ (Nat.le_add_left N k),
    (tendsto_nhdsWithin_iff.1 ha).1.comp (tendsto_add_atTop_nat N)⟩

/-- Kodaira–Spencer injectivity is an open condition at a stable nodal fibre. -/
theorem ksInjectiveOpen_nodal :
    ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
      (∀ c : F.T, F.F.proj c = b →
        c ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
        ∃ (k : ℕ) (a : PartialHomeomorph F.T (ℂ × ℂ × (Fin k → ℂ)))
          (β : PartialHomeomorph F.B (ℂ × (Fin k → ℂ))),
          c ∈ a.source ∧ a c = 0 ∧ Set.MapsTo F.F.proj a.source β.source ∧
          ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin k → ℂ)) ω a a.source ∧
          ContMDiffOn 𝓘(ℂ, ℂ × ℂ × (Fin k → ℂ)) 𝓘(ℂ, TotalModel g n) ω a.symm a.target ∧
          ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × (Fin k → ℂ)) ω β β.source ∧
          ContMDiffOn 𝓘(ℂ, ℂ × (Fin k → ℂ)) 𝓘(ℂ, BaseModel g n) ω β.symm β.target ∧
          ∀ y ∈ a.source, β (F.F.proj y) = ((a y).1 * (a y).2.1, (a y).2.2)) →
      KSInjective F b →
      ∃ U : Set F.B, IsOpen U ∧ b ∈ U ∧ ∀ x ∈ U, KSInjective F x := by
  intro g n hg F b hchart hb
  obtain ⟨D⟩ := exists_node_cover g n hg F b hchart
  by_contra hcon
  push_neg at hcon
  let S : Set F.B := {x | x ∈ D.U ∧ ¬ KSInjective F x}
  have hS : b ∈ closure S := by
    rw [mem_closure_iff]
    intro o ho hbo
    obtain ⟨x, hx, hxk⟩ := hcon (o ∩ D.U) (ho.inter D.isOpen) ⟨hbo, D.mem⟩
    exact ⟨x, hx.1, hx.2, hxk⟩
  obtain ⟨a, haS, ha⟩ := seq_in_node_cover D S (fun x hx => hx.1) hS
  have hbad : ∀ k, ∃ (v : BaseModel g n) (ξ : LiftVec F (a k)), v ≠ 0 ∧ IsLift F (a k) v ξ := by
    intro k
    have h := (haS k).2
    rw [ksInjective_iff] at h
    push_neg at h
    obtain ⟨v, ξ, hl, hv⟩ := h
    exact ⟨v, ξ, hv, hl⟩
  obtain ⟨M, v, ξ, _, hξ⟩ := normalize_lifts g n hg F b D a (fun k => (haS k).1) ha hbad
  obtain ⟨w, η, hη, z, hz⟩ := limit_lifts g n hg F b D a (fun k => (haS k).1) ha M v ξ hξ
  have hw : w = 0 := (ksInjective_iff F b).1 hb w η hη
  subst hw
  have hmarks : ∀ i z, ((F.geom.norm b).ν z).val = F.F.mark i b → η z = 0 := by
    intro i z hz
    rw [hη.marks i z hz, map_zero]
  exact hz (zero_vertical_lift_nodal g n hg F b hchart η hη.holo hη.compat hη.proj hmarks z)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
