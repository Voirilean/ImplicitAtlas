import ImplicitAtlas.Specs.Full.DR.ProjectiveModels
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.KProjective.Result

open CategoryTheory ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR

namespace ImplicitAtlas.Full.DR.KProjective

theorem verify_pr_drm_kproj (R : Type) [CommRing R] :
    KProjectiveQuasiIsoStatement R ∧ ModelComparisonStatement R ∧ DerivedCompositionStatement R ∧
      DerivedFunctorialityStatement R :=
  kproj_main R

end ImplicitAtlas.Full.DR.KProjective