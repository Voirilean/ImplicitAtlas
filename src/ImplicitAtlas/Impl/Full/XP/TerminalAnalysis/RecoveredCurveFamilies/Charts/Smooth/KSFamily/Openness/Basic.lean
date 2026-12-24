import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness.Rigid
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness.Normalize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness.Limit

/-!
# Openness of Kodaira–Spencer injectivity

Pardon, arXiv:1309.2370v6, Appendix B.1 (openness of the condition that the family induces an
injective Kodaira–Spencer map).  If it failed, there would be points `a k → b` carrying nonzero
base vectors with holomorphic lifts.  Normalised lifts converge (subsequentially) to a lift over
`b` of some `w` which is nonzero somewhere; injectivity at `b` gives `w = 0`, and rigidity of
vertical lifts then forces the limit to vanish, a contradiction.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily

open Openness

/-- Kodaira–Spencer injectivity is an open condition for families with node-free fibres. -/
theorem ksInjectiveOpen :
    ∀ (g n : ℕ) (_hg : stableRange g n) (F : CurveFamilyData g n)
      (_hnodes : ∀ x : F.B, (F.obj x).val.curve.nodes = ∅) (b : F.B), KSInjective F b →
      ∃ U : Set F.B, IsOpen U ∧ b ∈ U ∧ ∀ x ∈ U, KSInjective F x := by
  intro g n hg F hnodes b hb
  obtain ⟨D⟩ := exists_product_cover g n hg F hnodes b
  by_contra hcon
  push_neg at hcon
  let S : Set F.B := {x | x ∈ D.U ∧ ¬ KSInjective F x}
  have hS : b ∈ closure S := by
    rw [mem_closure_iff]
    intro o ho hbo
    obtain ⟨x, hx, hxk⟩ := hcon (o ∩ D.U) (ho.inter D.isOpen) ⟨hbo, D.mem⟩
    exact ⟨x, hx.1, hx.2, hxk⟩
  obtain ⟨a, haS, ha⟩ := seq_in_cover g n F b D S (fun x hx => hx.1) hS
  have hbad : ∀ k, ∃ (v : BaseModel g n) (ξ : LiftVec F (a k)), v ≠ 0 ∧ IsLift F (a k) v ξ := by
    intro k
    have h := (haS k).2
    rw [ksInjective_iff] at h
    push_neg at h
    obtain ⟨v, ξ, hl, hv⟩ := h
    exact ⟨v, ξ, hv, hl⟩
  obtain ⟨M, v, ξ, _, hξ⟩ :=
    normalize_lifts g n hg F hnodes b D a (fun k => (haS k).1) ha hbad
  obtain ⟨w, η, hη, z, hz⟩ :=
    limit_lifts g n hg F hnodes b D a (fun k => (haS k).1) ha M v ξ hξ
  have hw : w = 0 := (ksInjective_iff F b).1 hb w η hη
  subst hw
  exact hz (zero_vertical_lift g n hg F hnodes b η hη z)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily

end
