import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BoxMap

/-! Adding passive parameters preserves and reflects regular points. -/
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
  [TopologicalSpace N] [ChartedSpace D N] [IsManifold 𝓘(ℂ,D) ω N]
  {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K]
  (Γ : (D × W) ≃L[ℂ] K)

theorem dmapR {f : M → N} (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,D) ω f)
    (x : Box Λ U M) (v : H) :
    (show K from mfderiv 𝓘(ℝ,H) 𝓘(ℝ,K) (map Λ U Γ f) x v) =
      Γ (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) f (left Λ U x) (Λ.symm v).1,(Λ.symm v).2) := by
  rw [derive (map_hol Λ U Γ hf), dmap Λ U Γ hf]
  exact congrArg (fun y : D => Γ (y,(Λ.symm v).2)) (derive hf (left Λ U x) (Λ.symm v).1).symm

theorem dmap_surj {f : M → N} (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,D) ω f)
    (x : Box Λ U M) :
    Function.Surjective (mfderiv 𝓘(ℝ,H) 𝓘(ℝ,K) (map Λ U Γ f) x) ↔
      Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) f (left Λ U x)) := by
  constructor
  · intro h v
    obtain ⟨w,hw⟩ := h (Γ (v,0))
    exact ⟨(Λ.symm w).1,congrArg Prod.fst
      (Γ.injective ((dmapR Λ U Γ hf x w).symm.trans hw))⟩
  intro h v
  obtain ⟨w,hw⟩ := h (Γ.symm v).1
  refine ⟨Λ (w,(Γ.symm v).2), (dmapR Λ U Γ hf x _).trans ?_⟩
  rw [Λ.symm_apply_apply]
  exact (congrArg (fun y : D => Γ (y,(Γ.symm v).2)) hw).trans (Γ.apply_symm_apply v)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad
