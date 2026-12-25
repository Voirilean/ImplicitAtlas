import ImplicitAtlas.Specs.Full.DR.RelativePairing
import ImplicitAtlas.Impl.Full.DR.DualNaturality.Proof

theorem verify_XT3_DERIVED_PAIRINGS_NATURALITY :
    ∀ (R : Type) [CommRing R],
      ImplicitAtlas.Full.DR.triangleNaturality R ∧ ImplicitAtlas.Full.DR.pairNaturality R :=
  ImplicitAtlas.Full.DR.DualNaturality.proved
