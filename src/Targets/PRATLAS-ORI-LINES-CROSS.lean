import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic

noncomputable section
open CategoryTheory
open ImplicitAtlas.Full
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

theorem verify_PRATLAS_ORI_LINES_CROSS (R : Type) [CommRing R] :
    HA.PointCrossLocalIso R :=
  ImplicitAtlas.Full.HA.Impl.LocalCross.pointCrossLocalIso R

end
