import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.TailFamily

/-! The old projection over the enlarged base. Away from the collision the two
projections are related by a local biholomorphism. -/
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

theorem injective_old (b : S.Base hg) : Function.Injective (fun j => S.old hg j b) :=
  fun _ _ e => F.F.distinct (S.basePt hg b) (congrArg (S.drop hg) e)

def outer : AN.NodalCurveFamily (S.Base hg) (S.Old hg) n :=
  Pad.family (res F S.V) hg S.U (S.old hg) (S.old_hol hg) (S.old_proj hg) (S.injective_old hg)

def outer_geom : AN.NodalGeometry (S.outer hg)
    𝓘(ℝ,BaseModel g (n+1)) 𝓘(ℝ,TotalModel g (n+1)) :=
  Pad.geom (res F S.V) hg S.U (S.old hg) (S.old_hol hg) (S.old_proj hg) (S.injective_old hg)

abbrev regular := (S.outer hg).smoothLocus
  𝓘(ℝ,BaseModel g (n+1)) 𝓘(ℝ,TotalModel g (n+1))

def exterior : PartialHomeomorph (S.Total hg) (S.Old hg) := (S.window hg).exterior

theorem inverse_hol {x : S.Old hg} (hx : x ∈ (S.exterior hg).target) :
    ContMDiffAt 𝓘(ℂ,TotalModel g (n+1)) 𝓘(ℂ,TotalModel g (n+1)) ω (S.exterior hg).symm x :=
  (S.frame hg).hol_lift hx

theorem derivative_exterior : (S.exterior hg).MDifferentiable
    𝓘(ℝ,TotalModel g (n+1)) 𝓘(ℝ,TotalModel g (n+1)) :=
  ⟨fun p _ => ((contMDiff_real (S.down_hol hg) p).mdifferentiableAt (by simp)).mdifferentiableWithinAt,
   fun _ h => ((contMDiffAt_real (S.inverse_hol hg h)).mdifferentiableAt
     (by simp)).mdifferentiableWithinAt⟩

theorem smooth_off {p : S.Total hg} (hp : S.down hg p ∉ (S.window hg).centre) :
    p ∈ S.smooth hg ↔ S.down hg p ∈ S.regular hg := by
  have h := mfderiv_comp p
    ((contMDiff_real (S.proj_hol hg) (S.down hg p)).mdifferentiableAt (by simp))
    ((contMDiff_real (S.down_hol hg) p).mdifferentiableAt (by simp))
  have he := (S.derivative_exterior hg).mfderiv_bijective (x := p) hp
  change Function.Surjective (mfderiv 𝓘(ℝ,TotalModel g (n+1)) 𝓘(ℝ,BaseModel g (n+1))
    (S.project hg ∘ S.down hg) p) ↔ Function.Surjective (mfderiv 𝓘(ℝ,TotalModel g (n+1))
      𝓘(ℝ,BaseModel g (n+1)) (S.project hg) (S.down hg p))
  rw [h]
  exact ⟨fun hs y => by obtain ⟨u,hu⟩ := hs y;exact ⟨_,hu⟩,fun hs => hs.comp he.2⟩

theorem old_nodes {p : S.Total hg} (hp : S.down hg p ∉ (S.window hg).centre)
    (h : p ∉ S.smooth hg) : (S.family hg).HasNodeChart
      𝓘(ℝ,BaseModel g (n+1)) 𝓘(ℝ,TotalModel g (n+1)) p := by
  obtain ⟨k,u,v,hu,hu0,hm,hu',hi,hv,hj,he⟩ :=
    (S.outer_geom hg).nodes (S.down hg p) (fun hs => h ((S.smooth_off hg hp).mpr hs))
  refine ⟨k,(S.exterior hg).trans u,v,⟨hp,hu⟩,hu0,fun _ hy => hm hy.2,?_,?_,hv,hj,fun _ hy => he _ hy.2⟩
  · exact hu'.comp (contMDiff_real (S.down_hol hg)).contMDiffOn (fun _ hy => hy.2)
  intro w hw
  exact ((contMDiffAt_real (S.inverse_hol hg hw.2)).comp w
    (hi.contMDiffAt (u.open_target.mem_nhds hw.1))).contMDiffWithinAt

end Tube
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Tail
