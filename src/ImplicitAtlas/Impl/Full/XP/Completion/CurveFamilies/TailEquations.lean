import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.TailFamily

/-! Product and node equations in the two charts of the exceptional sphere. -/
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

def rad (b : S.Base hg) := chartAt (BaseModel g n) a (S.basePt hg b)
def param (p : S.Total hg) := S.value hg (S.proj hg p)
def pos (p : S.Total hg) := (S.window hg).z (S.down hg p)
def pole (p : S.Total hg) := S.down hg p ∈ (S.window hg).centre ∧ S.line hg p = OnePoint.infty

def region (j : Bool) : Set (S.Total hg) := Frame.near (S.window hg) j

def localChart (j : Bool) : PartialHomeomorph (S.Total hg) (Plane (BaseModel g n)) :=
  (S.frame hg).exceptional j

theorem local_hol (j : Bool) : ContMDiffOn 𝓘(ℂ,TotalModel g (n+1))
    𝓘(ℂ,Plane (BaseModel g n)) ω (S.localChart hg j) (S.localChart hg j).source :=
  fun _ hp => ((S.frame hg).hol_read j hp).contMDiffWithinAt

theorem local_inv (j : Bool) : ContMDiffOn 𝓘(ℂ,Plane (BaseModel g n))
    𝓘(ℂ,TotalModel g (n+1)) ω (S.localChart hg j).symm (S.localChart hg j).target :=
  fun _ hp => ((S.frame hg).hol_make j hp).contMDiffWithinAt

theorem local_base {j : Bool} {p : S.Total hg} (hp : p ∈ S.region hg j) :
    (S.localChart hg j p).1 = S.rad hg (S.proj hg p) :=
  (S.center.1.2.2.2.2 _ (show S.down hg p ∈ (S.window hg).inner from hp.1).1).2

theorem finite_eq {p : S.Total hg} (hp : p ∈ S.region hg false) :
    S.baseChart hg (S.proj hg p) =
      ((S.localChart hg false p).2.1,(S.localChart hg false p).1) :=
  Prod.ext rfl (S.local_base hg hp).symm

theorem infinite_eq {p : S.Total hg} (hp : p ∈ S.region hg true) :
    S.baseChart hg (S.proj hg p) =
      ((S.localChart hg true p).2.1 * (S.localChart hg true p).2.2,
        (S.localChart hg true p).1) := by
  apply Prod.ext _ (S.local_base hg hp).symm
  exact ((inc_inf hp.2).mp ((S.frame hg).inc_at hp.1)).trans (mul_comm _ _)

theorem pole_at {p : S.Total hg} (hp : S.pole hg p) :
    p ∈ S.region hg true ∧ S.localChart hg true p = (S.rad hg (S.proj hg p),0,0) := by
  have hv : S.line hg p ∈ AN.RiemannSphere.chartInf.source := by
    rw [hp.2, AN.RiemannSphere.mem_chartInf_source]
    exact OnePoint.infty_ne_coe _
  have he : p ∈ S.region hg true := ⟨(S.window hg).centre_inner hp.1,hv⟩
  refine ⟨he,Prod.ext (S.local_base hg he) (Prod.ext hp.1.2.1 ?_)⟩
  change AN.RiemannSphere.chartInf (S.line hg p) = 0
  rw [hp.2]
  rfl

end Tube
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Tail
