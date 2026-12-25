import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomRigid.Limit.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomRigid.Kill.Basic

/-!
# Near the identity, fibre isomorphisms of a nodal stable family are identities

Assembly of the two halves of the Kodaira-Spencer rigidity argument for a family of stable
curves with nodes (Deligne-Mumford 1969, Theorem (1.11), unramifiedness): non-identity
isomorphisms accumulating at the identity of the central fibre yield a nonzero holomorphic
lift along that fibre (`Limit.Basic.isom_rigid_limit_nodal`); injectivity of the
Kodaira-Spencer map forces its base vector to vanish, and stability of the nodal fibre
kills the remaining vertical field (`Kill.Basic.vertical_field_zero_nodal`).

This is the nodal analogue of
`Charts.Smooth.Assembly.IsomRigid.Basic.isom_rigid`: no hypothesis that the fibres be
node-free is needed.
-/

noncomputable section
open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomRigid

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

/-- In a family of stable curves whose Kodaira-Spencer map is injective at `b`, an
isomorphism between fibres near `b` which is near the identity of the central fibre is the
identity, and the two base points agree. Nodes are allowed in every fibre. -/
theorem isom_rigid_nodal :
  ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B), KSInjective F b →
    ∃ V : Set F.B, IsOpen V ∧ b ∈ V ∧ ∃ W : Set (F.T × F.T), IsOpen W ∧
      (∀ x : (F.obj b).val.curve.C, ((F.realise b x).val, (F.realise b x).val) ∈ W) ∧
      ∀ a ∈ V, ∀ c ∈ V, ∀ e : MarkedCurve.Iso (F.obj a).val (F.obj c).val,
        (∀ x, ((F.realise a x).val, (F.realise c (e.hom x)).val) ∈ W) →
          a = c ∧ ∀ x, (F.realise c (e.hom x)).val = (F.realise a x).val := by
  intro g n hg F b hks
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
    Limit.Basic.isom_rigid_limit_nodal g n hg F b hbad
  have hv : v = 0 := hks v ξ hholo hcompat hproj hmarks
  subst hv
  have hz : ∀ z, ξ z = 0 :=
    Kill.Basic.vertical_field_zero_nodal g n hg F b ξ hholo hcompat hproj fun i z h => by
      rw [hmarks i z h]
      exact map_zero _
  rcases hne with h | ⟨z, h⟩
  · exact h rfl
  · exact h (hz z)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomRigid
