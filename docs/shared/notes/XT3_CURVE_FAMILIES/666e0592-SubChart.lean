import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.AnalyticFrame
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Box

/-! Restrict a holomorphic coordinate chart to an open submanifold. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Tail
open Pad Blowup
open ImplicitAtlas.Full.DM.Impl.Deformation

variable {E H D M : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [TopologicalSpace M] [ChartedSpace E M]

variable (V : Opens M) (hV : Nonempty V) (e : PartialHomeomorph M D)

def cut := (V.partialHomeomorphSubtypeCoe hV).trans e

theorem cut_hol (he : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,D) ω e e.source) :
    ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,D) ω (cut V hV e) (cut V hV e).source :=
  he.comp contMDiff_subtype_val.contMDiffOn (fun _ h => h.2)

theorem cut_inv (he : ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ,E) ω e.symm e.target) :
    ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ,E) ω (cut V hV e).symm (cut V hV e).target := by
  intro w hw
  let c := V.partialHomeomorphSubtypeCoe hV
  exact (contMDiffWithinAt_opens_iff V _ _ w).2
    (((he.mono inter_subset_left) w hw).congr (fun _ h => c.right_inv h.2) (c.right_inv hw.2))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Tail
