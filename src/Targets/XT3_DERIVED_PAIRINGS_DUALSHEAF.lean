import ImplicitAtlas.Specs.Full.DR.RelativePairing
import ImplicitAtlas.Impl.Full.DR.DualSheaf.Proof

theorem verify_XT3_DERIVED_PAIRINGS_DUALSHEAF :
    ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
      (F : ImplicitAtlas.Full.HA.OnCompacts R X) (M : ModuleCat.{0} R),
      ImplicitAtlas.Full.DR.dualStalkStatement F M ∧
      ∀ p : ImplicitAtlas.Full.DR.ClosedPair F, ImplicitAtlas.Full.DR.closedDualComparison p M :=
  ImplicitAtlas.Full.DR.DualSheaf.proved
