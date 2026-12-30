import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.OuterImm
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.ExceptionalMarks

/-! The two branches at the attachment are immersed. The original surface is
detected by the blow-down. On the sphere, use its projective coordinate. -/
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

open Immerse AN
variable (hb : S.value hg b = 0)

def innerLeft (z : (S.original hg b).val.curve.N) :=
  S.innerMap hg b hb ((S.attach hg b).pt (Sum.inl z))

def innerRight (w : RiemannSphere) :=
  S.innerMap hg b hb ((S.attach hg b).pt (Sum.inr w))

theorem left_hol : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,TotalModel g (n+1)) ω (S.innerLeft hg b hb) := by
  intro z
  apply (S.frame hg).hol
  refine ⟨S.oldMap_hol hg b z, fun _ => ?_⟩
  change ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (S.line hg ∘ S.innerLeft hg b hb) z
  rw [show S.line hg ∘ S.innerLeft hg b hb = fun _ => s0 from
    funext (sphere_inl (S.original hg b) i)]
  exact contMDiffAt_const

theorem left_inj : inj (TotalModel g (n+1)) (S.innerLeft hg b hb) :=
  through (π := S.down hg) (S.left_hol hg b hb) (fun _ => S.down_hol hg _) (S.oldMap_inj hg b)

theorem right_hol : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,TotalModel g (n+1)) ω (S.innerRight hg b hb) := by
  intro z
  apply (S.frame hg).hol
  exact ⟨contMDiffAt_const (c := S.atOld hg b ((S.original hg b).val.mark i)),
    fun _ => contMDiffAt_id⟩

theorem right_centre (w : RiemannSphere) :
    S.down hg (S.innerRight hg b hb w) ∈ (S.window hg).centre :=
  (S.centre_iff hg b (S.inner_proj hg b hb _)).mpr ⟨hb,S.atOld_mark hg b i⟩

theorem right_inj : inj (TotalModel g (n+1)) (S.innerRight hg b hb) := by
  apply through (π := S.line hg) (S.right_hol hg b hb)
    (fun z => (S.frame hg).hol_line ((S.window hg).centre_inner (S.right_centre hg b hb z)))
  change inj ℂ (id : RiemannSphere → RiemannSphere)
  intro z u v h
  rw [mfderiv_id] at h
  exact h

def innerFull (z : (S.original hg b).val.curve.N ⊕ RiemannSphere) :=
  S.innerMap hg b hb ((S.attach hg b).pt z)

theorem inner_immersion :
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,TotalModel g (n+1)) ω (S.innerFull hg b hb) ∧
      inj (TotalModel g (n+1)) (S.innerFull hg b hb) :=
  on_sum (u := S.innerFull hg b hb) (S.left_hol hg b hb) (S.left_inj hg b hb)
    (S.right_hol hg b hb) (S.right_inj hg b hb)

end Tube
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Tail

