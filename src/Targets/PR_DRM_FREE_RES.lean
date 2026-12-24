import ImplicitAtlas.Specs.Full.DR.ProjectiveModels
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.FreeResolution.Result

open CategoryTheory ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR

namespace ImplicitAtlas.Full.DR.FreeResolution

theorem verify_pr_drm_free_res (R : Type) [CommRing R] :
    ∀ (C : Cochains R) (N : ℤ), (∀ i > N, Subsingleton ↥(C.X i)) →
      ∃ (Q : Cochains R) (π : Q ⟶ C),
        (∀ i > N, Subsingleton ↥(Q.X i)) ∧ (∀ i, Module.Free R ↥(Q.X i)) ∧
          (∀ i, Function.Surjective (π.f i)) ∧ HA.isQuasiIso π :=
  freeResolution_main R

end ImplicitAtlas.Full.DR.FreeResolution