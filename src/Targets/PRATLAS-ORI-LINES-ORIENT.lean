import ImplicitAtlas.Impl.Full.GA.ScalarOrient.Basic

noncomputable section
open CategoryTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.GA
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

theorem verify_PRATLAS_ORI_LINES_ORIENT (ι : Type) [DecidableEq ι] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (d : ℤ) (A : Atlas X ι d) (R : Type) [CommRing R] :
    ScalarExtensionStatement A R :=
  ImplicitAtlas.Full.GA.Impl.ScalarOrient.scalarExtension ι X d A R

end
