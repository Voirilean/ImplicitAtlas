import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.LeviCivita.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.Pointwise.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.Corrected.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.Variation.Basic

/-!
Pardon, arXiv:1309.2370, C.13.2 and C.13.4: the canonical connection on a Floer cylinder is
legal and computes the first variation of the Floer equation.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN

/-- The local geometric obligations of C.13.4 hold for every Floer cylinder. -/
theorem floerConnectionAnalysis : FloerConnectionAnalysis := by
  intro F
  obtain ⟨hne, huniq⟩ := leviCivita_exists_unique F
  refine ⟨⟨hne, huniq, fun C => ?_⟩, variationCorrespondence F⟩
  obtain ⟨hs, hc⟩ := corrected_smooth_changes F C
  exact ⟨hs, hc, fun z a y hy => pointwise_identities F C z a y hy⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
