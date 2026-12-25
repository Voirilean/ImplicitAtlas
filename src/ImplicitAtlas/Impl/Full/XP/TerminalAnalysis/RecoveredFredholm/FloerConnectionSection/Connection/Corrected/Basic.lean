import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.Corrected.SymbolSmooth.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.Corrected.Change.Basic

/-!
Pardon, arXiv:1309.2370, C.13.2: the corrected connection has smooth symbols and obeys the
change of coordinates law.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN

/-- The corrected Christoffel symbols are smooth and form a connection. -/
theorem corrected_smooth_changes :
    ∀ (F : FloerCylinderInput) (C : FloerConnectionData F),
      F.SmoothSymbols C.corrected ∧ F.ChangesCoordinates C.corrected :=
  fun F C => ⟨corrected_symbols_smooth F C, corrected_changes_coordinates F C⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
