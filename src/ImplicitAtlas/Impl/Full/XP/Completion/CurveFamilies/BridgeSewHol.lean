import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeSew

/-! Analyticity on an open chart is checked after composition with the chart inverse. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace Sew
variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace ℂ N]
  [IsManifold 𝓘(ℂ,ℂ) ω N] {m d : ℕ} {S : Setup N m} {br : Fin d × Bool → N} {ρ : ℝ}
  {t : S.B} {σ : Fin d → ℂ} (H : Discs S br ρ) (Q : Nrm S br ρ t σ)
  {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
  (f : Fib S t → T) (w : Fin d → ℂ → T)


variable
  (left : ∀ (j : Fin d) (z : ℂ), ρ / 2 < ‖z‖ → ‖z‖ < ρ →
    w j z = f (show Fib S t from (nodeChart S (br (j,true))).symm z))
  (right : ∀ (j : Fin d) (z : ℂ), ρ / 2 < ‖z‖ → ‖z‖ < ρ →
    w j (σ j / z) = f (show Fib S t from (nodeChart S (br (j,false))).symm z))


theorem hol_local {A B : Type} [TopologicalSpace A] [ChartedSpace ℂ A]
    [TopologicalSpace B] [ChartedSpace ℂ B]
    (g : B → T) (u : A → T) (c : PartialHomeomorph A B)
    (hc : ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω c.symm c.target)
    (hu : ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω u c.source)
    (he : ∀ a ∈ c.source, g (c a) = u a)
    {y : B} (hy : y ∈ c.target) : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω g y := by
  apply ((hu.contMDiffAt (c.open_source.mem_nhds (c.map_target hy))).comp y
    (hc.contMDiffAt (c.open_target.mem_nhds hy))).congr_of_eventuallyEq
  filter_upwards [c.open_target.mem_nhds hy] with p hp
  exact (congrArg g (c.right_inv hp).symm).trans (he _ (c.map_target hp))

include H left right in
theorem hol
    (hf : ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f Q.f.source)
    (hw : ∀ j, ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (w j.val) (Q.h j).source) :
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (glue Q f w) := by
  intro y
  rcases reps Q y with h|⟨j,h⟩
  · exact hol_local _ f Q.f Q.f_symm_hol hf (fun _ => glue_f Q f w) h
  exact hol_local _ _ (Q.h j) (Q.h_symm_hol j) (hw j)
    (fun _ => glue_h H Q f w left right j) h

end Sew

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

