import ImplicitAtlas.Impl.Full.HA.ShuffleLeibniz.Basic

noncomputable section
open CategoryTheory
open ImplicitAtlas.Full
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

theorem verify_PRATLAS_ORI_LINES_SHUF (R : Type) [CommRing R] :
    HA.RelativeShuffleLeibniz R :=
  ImplicitAtlas.Full.HA.Impl.ShuffleLeibniz.relativeShuffleLeibniz R

end
