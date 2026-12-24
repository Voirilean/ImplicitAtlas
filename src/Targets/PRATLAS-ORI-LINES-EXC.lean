import ImplicitAtlas.Impl.Full.HA.LocalExcision.Basic

noncomputable section
open CategoryTheory
open ImplicitAtlas.Full
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

theorem verify_PRATLAS_ORI_LINES_EXC (R : Type) [CommRing R] :
    HA.PointExcision R :=
  ImplicitAtlas.Full.HA.Impl.LocalExcision.pointExcision R

end
