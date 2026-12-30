import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.JointNodes
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.InnerImm

/-! Agreement between singularity of the projection and the nodes of the attached curve. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Tail
open Pad Move Blowup
variable {g n : ℕ} {F : CurveFamilyData g n}
variable {a : F.B} {i : Fin n}
namespace Tube
variable (S : Tube F a i) (hg : stableRange g n)
open Attach Attach.Joint
variable (b : S.Base hg)

variable (hb : S.value hg b = 0)

theorem inner_regular (p : (S.attach hg b).Glued) :
    S.innerMap hg b hb p ∈ S.smooth hg ↔ p ∉ (S.attach hg b).nodeSet := by
  let A := S.attach hg b
  by_cases he : A.proj p = A.x
  · obtain ⟨s,rfl⟩ := (A.proj_eq_x_iff p).mp he
    rw [pole_node (S.original hg b) i s]
    have h : S.innerRight hg b hb s ∉ S.smooth hg ↔ s = s0 :=
      S.singular_centre hg (S.right_centre hg b hb s)
    exact not_not.symm.trans (not_congr h)
  have hoff : S.down hg (S.innerMap hg b hb p) ∉ (S.window hg).centre := by
    intro h
    have ht := ((S.centre_iff hg b (S.inner_proj hg b hb p)).mp h).2
    exact he (S.atOld_inj hg b (ht.trans (S.atOld_mark hg b i).symm))
  rw [S.smooth_off hg hoff,old_node A p he]
  exact S.old_regular hg b _

end Tube
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Tail

