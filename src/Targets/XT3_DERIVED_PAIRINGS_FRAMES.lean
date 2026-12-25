import ImplicitAtlas.Specs.Full.DR.RelativePairing
import ImplicitAtlas.Impl.Full.DR.FramedPartitions.Proof

theorem verify_XT3_DERIVED_PAIRINGS_FRAMES :
    ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
      (F : ImplicitAtlas.Full.HA.OnCompacts R X),
      ImplicitAtlas.Full.DR.frameExistence F ∧ ImplicitAtlas.Full.DR.frameComparison F :=
  ImplicitAtlas.Full.DR.FramedPartitions.proved
