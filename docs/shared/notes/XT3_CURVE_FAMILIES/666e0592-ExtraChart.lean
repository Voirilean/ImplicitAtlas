import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.SubChart

/-! Product of a holomorphic chart with the coordinate of a single new mark. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Tail
open Pad Blowup

variable {E H D M : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ω M]

variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K]
  (Λ : (E × Coord 1) ≃L[ℂ] H) (U : Opens (Coord 1)) (u : U)
  (e : PartialHomeomorph M D) (L : (D × Coord 1) ≃L[ℂ] K)

def extra : PartialHomeomorph (Box Λ U M) K :=
  (e.prod (chartAt (Coord 1) u)).transHomeomorph L.toHomeomorph

theorem extra_hol (he : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,D) ω e e.source) :
    ContMDiffOn 𝓘(ℂ,H) 𝓘(ℂ,K) ω (extra Λ U u e L) (extra Λ U u e L).source := by
  intro p hp
  have hx := he.contMDiffAt (e.open_source.mem_nhds (show left Λ U p ∈ e.source from hp.1))
  have hf := hx.comp p (left_hol Λ U p)
  have hs : ContMDiffAt 𝓘(ℂ,H) 𝓘(ℂ,Coord 1) ω
      (fun q : Box Λ U M => (Pad.right Λ U q).val) p :=
    (contMDiff_subtype_val (U := U)).contMDiffAt.comp p (right_hol Λ U p)
  exact (L.contDiff.contMDiff.contMDiffAt.comp p (pair_at hf hs)).contMDiffWithinAt

theorem extra_inv (he : ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ,E) ω e.symm e.target) :
    ContMDiffOn 𝓘(ℂ,K) 𝓘(ℂ,H) ω (extra Λ U u e L).symm (extra Λ U u e L).target := by
  have h : ContMDiffOn 𝓘(ℂ,K) 𝓘(ℂ,E × Coord 1) ω
      (fun v => (e.symm (L.symm v).1,(chartAt (Coord 1) u).symm (L.symm v).2))
      (extra Λ U u e L).target := by
    rw [modelWithCornersSelf_prod]
    exact (he.comp L.symm.contDiff.fst.contMDiff.contMDiffOn (fun _ hv => hv.1)).prod_mk
      ((contMDiffOn_chart_symm (I := 𝓘(ℂ,Coord 1)) (x := u)).comp
        L.symm.contDiff.snd.contMDiff.contMDiffOn (fun _ hv => hv.2))
  exact (toRe_hol Λ (M × U)).comp_contMDiffOn h

variable (E) [FiniteDimensional ℂ E]
def addPoint : ((E × ℂ) × Coord 1) ≃L[ℂ] Plane E :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (x.1.1,x.1.2,x.2 0)
      invFun := fun y => ((y.1,y.2.1),fun _ => y.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => by
        refine Prod.ext rfl (funext fun i => ?_)
        have : i = 0 := Subsingleton.elim _ _
        subst i
        rfl
      right_inv := fun _ => rfl }

def addBase : (E × Coord 1) ≃L[ℂ] (ℂ × E) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (x.2 0,x.1)
      invFun := fun y => (y.2,fun _ => y.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => by
        refine Prod.ext rfl (funext fun i => ?_)
        have : i = 0 := Subsingleton.elim _ _
        subst i
        rfl
      right_inv := fun _ => rfl }

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Tail
