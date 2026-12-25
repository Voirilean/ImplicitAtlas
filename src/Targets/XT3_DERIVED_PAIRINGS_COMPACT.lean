import ImplicitAtlas.Specs.Full.DR.RelativePairing
import ImplicitAtlas.Impl.Full.DR.CompactDuality.Proof

theorem verify_XT3_DERIVED_PAIRINGS_COMPACT :
    ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
      (F : ImplicitAtlas.Full.HA.OnCompacts R X) (M : ModuleCat.{0} R)
      (p : ImplicitAtlas.Full.DR.ClosedPair F), ImplicitAtlas.Full.DR.compactDuality p M :=
  ImplicitAtlas.Full.DR.CompactDuality.proved
