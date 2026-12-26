import ImplicitAtlas.Specs.Full.SA.DerivedLimit
import ImplicitAtlas.Impl.Full.SA.DerivedLimitCofinality.Basic

theorem verify_XT3_STEENROD_SECTION_COMPARISON_MODEL_COFINAL :
    ∀ (R I J : Type) [CommRing R] [Preorder I] [Preorder J],
      ImplicitAtlas.Full.SA.DerivedLimitCofinality R I J :=
  ImplicitAtlas.Impl.Full.SA.DerivedLimitCofinality.proved
