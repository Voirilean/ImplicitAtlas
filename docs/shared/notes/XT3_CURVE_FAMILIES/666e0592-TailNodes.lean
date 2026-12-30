import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.TailRank
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.OuterFamily
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Rotate

/-! The unique new singularity is the ordinary attaching node at infinity. -/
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

theorem pole_chart {p : S.Total hg} (hp : S.pole hg p) : (S.family hg).HasNodeChart
    𝓘(ℝ,BaseModel g (n+1)) 𝓘(ℝ,TotalModel g (n+1)) p := by
  let b := S.rad hg (S.proj hg p)
  obtain ⟨h,e⟩ := S.pole_at hg hp
  refine ⟨3*g+n-3,(S.localChart hg true).transHomeomorph (Blowup.rotate b),
    (S.baseChart hg).transHomeomorph (Blowup.origin b),h,?_,fun _ _ => S.base_domain hg _,
    changed (S.local_hol hg true) (rotate_hol b), changed_inv (S.local_inv hg true) (rotate_inv b),
    changed (S.base_chart_hol hg) (origin_hol b),changed_inv (S.base_chart_inv hg) (origin_inv b),?_⟩
  · change Blowup.rotate b (S.localChart hg true p) = 0
    rw [e]
    exact Prod.ext rfl (Prod.ext rfl (sub_self b))
  intro q hq
  exact congrArg (Blowup.origin b) (S.infinite_eq hg hq)

theorem split_centre {p : S.Total hg} (hp : S.down hg p ∈ (S.window hg).centre) :
    S.pole hg p ∨ p ∈ S.region hg false := by
  by_cases he : S.line hg p = OnePoint.infty
  · exact Or.inl ⟨hp,he⟩
  exact Or.inr ⟨(S.window hg).centre_inner hp,(AN.RiemannSphere.mem_chart0_source _).mpr he⟩

theorem singular_centre {p : S.Total hg} (hp : S.down hg p ∈ (S.window hg).centre) :
    p ∉ S.smooth hg ↔ S.line hg p = OnePoint.infty := by
  refine ⟨fun h => ?_,fun h => S.pole_singular hg ⟨hp,h⟩⟩
  exact ((S.split_centre hg hp).resolve_right (fun h' => h (S.finite_smooth hg h'))).2

theorem nodes (p : S.Total hg) (hp : p ∉ S.smooth hg) : (S.family hg).HasNodeChart
    𝓘(ℝ,BaseModel g (n+1)) 𝓘(ℝ,TotalModel g (n+1)) p := by
  by_cases h : S.down hg p ∈ (S.window hg).centre
  · exact S.pole_chart hg ⟨h,(S.singular_centre hg h).mp hp⟩
  exact S.old_nodes hg h hp

theorem open_smooth : IsOpen (S.smooth hg) := by
  have he : S.smooth hg = (S.exterior hg).source ∩ S.down hg ⁻¹' S.regular hg ∪
      S.region hg false := by
    ext p
    constructor
    · intro h
      by_cases he : S.down hg p ∈ (S.window hg).centre
      · exact Or.inr ((S.split_centre hg he).resolve_left (fun h' => S.pole_singular hg h' h))
      exact Or.inl ⟨he,(S.smooth_off hg he).mp h⟩
    rintro (⟨he,h⟩|h)
    · exact (S.smooth_off hg he).mpr h
    exact S.finite_smooth hg h
  rw [he]
  exact ((S.exterior hg).open_source.inter
    ((S.outer_geom hg).open_smooth.preimage (S.down_hol hg).continuous)).union
      (S.localChart hg false).open_source

end Tube
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Tail
