import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BoxDeriv

/-! Holomorphic maps and their differentials after adjoining parameters. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad

variable {E H W M : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ω M]
  (Λ : (E × W) ≃L[ℂ] H) (U : Opens W)

variable {D N : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace N] [ChartedSpace D N]

theorem djoin {f : N → M} {u : N → U}
    (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ω f) (hu : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,W) ω u)
    (x : N) (v : D) :
    (show H from mfderiv 𝓘(ℂ,D) 𝓘(ℂ,H) (fun y => join Λ U (f y) (u y)) x v) =
      Λ (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x v, mfderiv 𝓘(ℂ,D) 𝓘(ℂ,W) u x v) := by
  let j := fun y => join Λ U (f y) (u y)
  have hd : MDifferentiableAt 𝓘(ℂ,D) 𝓘(ℂ,H) j x :=
    (join_hol Λ U hf hu x).mdifferentiableAt le_top
  apply Λ.symm.injective
  rw [Λ.symm_apply_apply]
  apply Prod.ext
  · rw [← dleft Λ U (j x)]
    exact (DFunLike.congr_fun (mfderiv_comp x
      ((left_hol Λ U (j x)).mdifferentiableAt le_top) hd) v).symm
  · rw [← dright Λ U (j x)]
    exact (DFunLike.congr_fun (mfderiv_comp x
      ((right_hol Λ U (j x)).mdifferentiableAt le_top) hd) v).symm

variable [IsManifold 𝓘(ℂ,D) ω N]
  {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K]
  (Γ : (D × W) ≃L[ℂ] K)

def map (f : M → N) (x : Box Λ U M) : Box Γ U N :=
  join Γ U (f (left Λ U x)) (right Λ U x)

theorem map_hol {f : M → N} (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,D) ω f) :
    ContMDiff 𝓘(ℂ,H) 𝓘(ℂ,K) ω (map Λ U Γ f) :=
  join_hol Γ U (hf.comp (left_hol Λ U)) (right_hol Λ U)

theorem dmap {f : M → N} (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,D) ω f)
    (x : Box Λ U M) (v : H) :
    (show K from mfderiv 𝓘(ℂ,H) 𝓘(ℂ,K) (map Λ U Γ f) x v) =
      Γ (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,D) f (left Λ U x) (Λ.symm v).1,(Λ.symm v).2) := by
  refine (djoin Γ U (hf.comp (left_hol Λ U)) (right_hol Λ U) x v).trans ?_
  have h := mfderiv_comp x ((hf (left Λ U x)).mdifferentiableAt le_top)
    ((left_hol Λ U x).mdifferentiableAt le_top)
  rw [h]
  exact congrArg Γ (Prod.ext
    (congrArg (fun y : E => (show D from mfderiv 𝓘(ℂ,E) 𝓘(ℂ,D) f (left Λ U x) y))
      (dleft Λ U x v)) (dright Λ U x v))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad
