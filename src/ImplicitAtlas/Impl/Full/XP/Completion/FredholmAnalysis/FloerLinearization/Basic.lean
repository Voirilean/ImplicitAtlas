import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Frame.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Norm.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerDerivative.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index.Basic

/-! Pardon C.13: the analysis of the linearized Floer equation. All blocks except the
continuity of the linearizations and the invariance of the index are proved earlier. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm

theorem proved : FloerLinearizationAnalysis :=
  ⟨FloerEndMap.floerEndAnalysis, FloerEndMap.floerMapAnalysis, floerRelativeAnalysis,
    FloerConnectionSection.Connection.floerConnectionAnalysis,
    ⟨fun x => FloerConnectionSection.Norm.floerNormChoice_nonempty x.raw,
      FloerModels.proved.1, FloerModels.proved.2.1, FloerModels.proved.2.2.1,
      FloerModels.proved.2.2.2, FloerConnectionSection.Norm.floerTransitionLaw,
      FloerBridge.proved⟩,
    FloerDerivative.proved, FloerThickening.proved,
    Continuity.proved, Index.proved Continuity.proved⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization
