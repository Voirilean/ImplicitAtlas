import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.TailEquations
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.LocalRank

/-! All finite slopes are regular. The attaching point at infinity is singular. -/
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

theorem derivative (j : Bool) : (S.localChart hg j).MDifferentiable
    𝓘(ℝ,TotalModel g (n+1)) 𝓘(ℝ,Plane (BaseModel g n)) := by
  constructor
  · intro p hp
    exact ((contMDiffAt_real ((S.frame hg).hol_read j hp)).mdifferentiableAt
      (by simp)).mdifferentiableWithinAt
  intro z hz
  exact ((contMDiffAt_real ((S.frame hg).hol_make j hz)).mdifferentiableAt
    (by simp)).mdifferentiableWithinAt

theorem base_derivative : (S.baseChart hg).MDifferentiable
    𝓘(ℝ,BaseModel g (n+1)) 𝓘(ℝ,ℂ × BaseModel g n) := by
  constructor
  · intro p hp
    have h := (S.base_chart_hol hg).contMDiffAt ((S.baseChart hg).open_source.mem_nhds hp)
    exact ((contMDiffAt_real h).mdifferentiableAt (by simp)).mdifferentiableWithinAt
  intro z hz
  have h := (S.base_chart_inv hg).contMDiffAt ((S.baseChart hg).open_target.mem_nhds hz)
  exact ((contMDiffAt_real h).mdifferentiableAt (by simp)).mdifferentiableWithinAt

theorem finite_smooth {p : S.Total hg} (hp : p ∈ S.region hg false) : p ∈ S.smooth hg := by
  have he : S.baseChart hg ∘ S.proj hg =ᶠ[𝓝 p] planeMap (BaseModel g n) ∘ S.localChart hg false :=
    mem_of_superset ((S.localChart hg false).open_source.mem_nhds hp) (fun _ h => S.finite_eq hg h)
  exact (local_rank (a := S.localChart hg false) (b := S.baseChart hg) (f := S.proj hg) hp (S.base_domain hg _) ((contMDiff_real (S.hol hg) p).mdifferentiableAt (by simp))
    (S.derivative hg false) (S.base_derivative hg) (planeMap _).differentiableAt he).mpr
      (plane_surj _ _)

theorem pole_singular {p : S.Total hg} (hp : S.pole hg p) : p ∉ S.smooth hg := by
  obtain ⟨hr,hp'⟩ := S.pole_at hg hp
  have he : S.baseChart hg ∘ S.proj hg =ᶠ[𝓝 p] nodeMap (BaseModel g n) ∘ S.localChart hg true :=
    mem_of_superset ((S.localChart hg true).open_source.mem_nhds hr) (fun _ h => S.infinite_eq hg h)
  intro h
  have hh := (local_rank (a := S.localChart hg true) (b := S.baseChart hg) (f := S.proj hg) hr (S.base_domain hg _) ((contMDiff_real (S.hol hg) p).mdifferentiableAt
    (by simp)) (S.derivative hg true) (S.base_derivative hg) (node_diff _ _) he).mp h
  rw [hp'] at hh
  exact node_not_surj _ _ hh

end Tube
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Tail
