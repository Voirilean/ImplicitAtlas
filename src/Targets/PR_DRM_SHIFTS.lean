import ImplicitAtlas.Specs.Full.DR.ProjectiveModels
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.Shifts.Result

open CategoryTheory ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR

namespace ImplicitAtlas.Full.DR.Shifts

theorem verify_pr_drm_shifts (R : Type) [CommRing R] :
    ShiftKProjectiveStatement R ∧ ShiftQuasiIsoStatement R ∧ ShiftKHomStatement R ∧
      KProjectiveAllShiftsStatement R :=
  shifts_main R

end ImplicitAtlas.Full.DR.Shifts