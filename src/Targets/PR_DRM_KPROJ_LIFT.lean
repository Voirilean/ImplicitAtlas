import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.KProjective.ConeLift

open CategoryTheory ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR

namespace ImplicitAtlas.Full.DR.KProjective

variable {R : Type} [CommRing R]

theorem verify_pr_drm_kproj_lift {P Q C : Cochains R}
    (hP : isKProjective P) (s : Q ⟶ C) (hs : HA.isQuasiIso s) (f : P ⟶ C) :
    ∃ g : P ⟶ Q, Homotopic (g ≫ s) f :=
  lift_chain_map hP s hs f

end ImplicitAtlas.Full.DR.KProjective
