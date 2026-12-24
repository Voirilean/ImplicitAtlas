import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomRigid.Limit.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomRigid.Kill.Basic

/-!
# Near the identity, fibre isomorphisms of a smooth stable family are identities

Assembly of the two halves of the Kodaira-Spencer rigidity argument
(Deligne-Mumford 1969, Lemma (1.4) and Theorem (1.11), unramifiedness): non-identity
isomorphisms accumulating at the identity of the central fibre yield a nonzero holomorphic
lift along that fibre (`isom_rigid_limit`); injectivity of the Kodaira-Spencer map makes its
base vector vanish, and stability kills the remaining vertical field (`vertical_field_zero`).
-/

noncomputable section
open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomRigid.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

/-- In a family with node-free fibres whose Kodaira-Spencer map is injective at `b`, an
isomorphism between fibres near `b` which is near the identity of the central fibre is the
identity, and the two base points agree. -/
theorem isom_rigid :
  ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    (∀ x : F.B, (F.obj x).val.curve.nodes = ∅) → KSInjective F b →
    ∃ V : Set F.B, IsOpen V ∧ b ∈ V ∧ ∃ W : Set (F.T × F.T), IsOpen W ∧
      (∀ x : (F.obj b).val.curve.C, ((F.realise b x).val, (F.realise b x).val) ∈ W) ∧
      ∀ a ∈ V, ∀ c ∈ V, ∀ e : MarkedCurve.Iso (F.obj a).val (F.obj c).val,
        (∀ x, ((F.realise a x).val, (F.realise c (e.hom x)).val) ∈ W) →
          a = c ∧ ∀ x, (F.realise c (e.hom x)).val = (F.realise a x).val := by
  intro g n hg F b hnodes hks
  refine by_contra fun hcon => ?_
  have hbad : ∀ V : Set F.B, IsOpen V → b ∈ V → ∀ W : Set (F.T × F.T), IsOpen W →
      (∀ x : (F.obj b).val.curve.C, ((F.realise b x).val, (F.realise b x).val) ∈ W) →
      ∃ a ∈ V, ∃ c ∈ V, ∃ e : MarkedCurve.Iso (F.obj a).val (F.obj c).val,
        (∀ x, ((F.realise a x).val, (F.realise c (e.hom x)).val) ∈ W) ∧
        ¬(a = c ∧ ∀ x, (F.realise c (e.hom x)).val = (F.realise a x).val) := by
    intro V hV hbV W hW hWd
    by_contra h
    exact hcon ⟨V, hV, hbV, W, hW, hWd, fun a ha c hc e he => by
      by_contra hne
      exact h ⟨a, ha, c, hc, e, he, hne⟩⟩
  obtain ⟨v, ξ, hholo, hcompat, hproj, hmarks, hne⟩ :=
    Limit.Basic.isom_rigid_limit g n hg F b hnodes hbad
  have hv : v = 0 := hks v ξ hholo hcompat hproj hmarks
  subst hv
  have hz : ∀ z, ξ z = 0 :=
    Kill.Basic.vertical_field_zero g n hg F b (hnodes b) ξ hholo hproj fun i z h => by
      rw [hmarks i z h]
      exact map_zero _
  rcases hne with h | ⟨z, h⟩
  · exact h rfl
  · exact h (hz z)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomRigid.Basic
