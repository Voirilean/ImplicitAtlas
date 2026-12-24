import ImplicitAtlas.Specs.Full.EL.StabilizationCharts
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Chart.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Naturality.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Sum.Basic

/-!
# StabilizationAnalysis: assembly of the fibrewise stabilization assertions

Pardon, Appendix B.13 and (C.13.2)–(C.13.3), (C.13.21). The auxiliary directions come
first. This file collects the determinant line ranks, the stabilized index formula, the
chart assertions (independence of choices, permutation sign, surjective case), naturality
and compatibility with direct sums, proven in the `Core`, `Chart`, `Naturality` and `Sum`
modules.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization

open ImplicitAtlas.Full.EL DetFrame
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Chart
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Naturality
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Sum

/-- **PR_ANALYSIS_EL2-STA** · Pardon B.13 / C.13.21 · `StabilizationAnalysis`: the
fibrewise determinant assertions for finite dimensional stabilizations, in the
auxiliary-first convention of (C.13.21). -/
theorem stabilizationAnalysis : ImplicitAtlas.Full.EL.StabilizationAnalysis := by
  refine ⟨forms_rank, ?_⟩
  intro W Y instW₁ instW₂ instY₁ instY₂ F instF₁ instF₂ instF₃ D L h hs
  refine ⟨determinantModel_rank D h, stabilizedModel_rank D L h, stabilized_dimension D L h hs,
    chartChoices_spec D L h hs, chartPermutation_spec D L h hs, chartOnto_spec D L h hs, ?_⟩
  intro V Z instV₁ instV₂ instZ₁ instZ₂ G instG₁ instG₂ instG₃ D' M h' ht
  refine ⟨chartNaturality_spec D L h hs D' M h' ht, ?_⟩
  intro U T instU₁ instU₂ instT₁ instT₂ H instH₁ instH₂ instH₃ D'' N h'' hu
  exact chartSum_spec D L h hs D' M h' ht D'' N h'' hu

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization
