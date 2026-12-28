import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Core.Reduce
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreJet.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst.Basic

/-!
# The patch part of the difference of the pulled-back linearizations (C.13.2)
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Core

theorem proved : ImplicitAtlas.Full.EL.FloerOperatorDifferenceCore :=
  of_parts ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreJet.proved ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst.proved

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Core
end
