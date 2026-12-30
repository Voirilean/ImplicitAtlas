import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BoxReal

/-! Extend a real chart by translating the added parameter to zero. -/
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

variable {D K : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [NormedAddCommGroup K] [NormedSpace ℂ K]
  (a : PartialHomeomorph M D) (w : U) (L : (D × W) ≃L[ℂ] K)

def chart : PartialHomeomorph (Box Λ U M) K :=
  (a.prod (offset U w)).transHomeomorph L.toHomeomorph

theorem chart_smooth (ha : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ a a.source) :
    ContMDiffOn 𝓘(ℝ,H) 𝓘(ℝ,K) ∞ (chart Λ U a w L) (chart Λ U a w L).source := by
  have h : ContMDiff 𝓘(ℝ,D × W) 𝓘(ℝ,K) ∞ L := (L.contDiff.restrict_scalars ℝ).contMDiff
  apply h.comp_contMDiffOn
  exact pair_real (ha.comp (contMDiff_real (left_hol Λ U)).contMDiffOn (fun _ h' => h'.1))
    ((offset_smooth U w).comp (contMDiff_real (right_hol Λ U)).contMDiffOn (fun _ h' => h'.2))

theorem chart_inv (ha : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ a.symm a.target) :
    ContMDiffOn 𝓘(ℝ,K) 𝓘(ℝ,H) ∞ (chart Λ U a w L).symm (chart Λ U a w L).target := by
  have h : ContDiff ℝ ∞ L.symm := L.symm.contDiff.restrict_scalars ℝ
  exact join_real Λ U (ha.comp h.fst.contMDiff.contMDiffOn (fun _ h' => h'.1))
    ((offset_inv U w).comp h.snd.contMDiff.contMDiffOn (fun _ h' => h'.2))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad
