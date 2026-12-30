import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Realize
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.OuterFibre

/-! Away from the collision, the normalization immersion lifts along an open embedding. -/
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

open Immerse
variable (b : S.Base hg)

def oldMap (z : (S.original hg b).val.curve.N) := S.atOld hg b ((S.original hg b).val.curve.ν z)

theorem old_write : S.oldMap hg b = Pad.nu (res F S.V) hg S.U b ∘ F.norm (S.basePt hg b) :=
  funext (S.old_descent hg b)

theorem oldMap_hol :
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,TotalModel g (n+1)) ω (S.oldMap hg b) := by
  rw [S.old_write]
  exact (Pad.nu_hol _ _ _ _).comp (F.norm (S.basePt hg b)).contMDiff

theorem oldMap_inj : inj (TotalModel g (n+1)) (S.oldMap hg b) := by
  let e := F.norm (S.basePt hg b)
  have i₁ := chart_inj e.contMDiff e.symm.contMDiff e.symm_apply_apply
  rw [S.old_write]
  intro z u v h
  rw [mfderiv_comp z ((contMDiff_real (Pad.nu_hol _ _ _ _) _).mdifferentiableAt (by simp))
    ((contMDiff_real e.contMDiff z).mdifferentiableAt (by simp))] at h
  exact i₁ z (((S.outer_geom hg).norm b).immersion (e z) h)

variable (hb : S.value hg b ≠ 0)
def outerMap (z : (S.original hg b).val.curve.N) :=
  (S.outerHomeo hg b hb ((S.original hg b).val.curve.ν z)).val

theorem outerMap_hol :
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,TotalModel g (n+1)) ω (S.outerMap hg b hb) := by
  intro z
  have h := S.inverse_hol hg (x := S.oldMap hg b z) (S.away hg b hb (S.atOld_proj hg b _))
  exact h.comp z (S.oldMap_hol hg b z)

theorem outerMap_inj : inj (TotalModel g (n+1)) (S.outerMap hg b hb) := by
  apply through (π := S.down hg) (S.outerMap_hol hg b hb) (fun _ => S.down_hol hg _)
  have e : S.down hg ∘ S.outerMap hg b hb = S.oldMap hg b :=
    funext fun z => S.outer_down hg b hb _
  rw [e]
  exact S.oldMap_inj hg b

theorem outer_regular (x : (S.original hg b).val.curve.C) :
    (S.outerHomeo hg b hb x).val ∈ S.smooth hg ↔ x ∉ (S.original hg b).val.curve.nodes := by
  have h : S.down hg (S.outerHomeo hg b hb x).val ∉ (S.window hg).centre := by
    rw [S.outer_down]
    exact S.away hg b hb (S.atOld_proj hg b _)
  rw [S.smooth_off hg h,S.outer_down,S.old_regular]

end Tube
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Tail

