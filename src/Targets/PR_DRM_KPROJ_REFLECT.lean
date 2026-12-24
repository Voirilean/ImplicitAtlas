import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.KProjective.ConeReflect

open CategoryTheory ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR

namespace ImplicitAtlas.Full.DR.KProjective

variable {R : Type} [CommRing R]

theorem verify_pr_drm_kproj_reflect {P Q C : Cochains R}
    (hP : isKProjective P) (s : Q ⟶ C) (hs : HA.isQuasiIso s) (g : P ⟶ Q) :
    nullChain (g ≫ s) → nullChain g :=
  reflect_null_chain hP s hs g

end ImplicitAtlas.Full.DR.KProjective
