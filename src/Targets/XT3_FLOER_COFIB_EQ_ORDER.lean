import ImplicitAtlas.Impl.Full.FA.CofibrantExists.Order

noncomputable section
open ImplicitAtlas.Full.FA
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

theorem verify_XT3_FLOER_COFIB_EQ_ORDER :
    ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {R : Type} [CommRing R]
      (W : FModule (SuperComplex R) P), W.replacementOrder_stmt :=
  @ImplicitAtlas.Full.FA.CofibrantExists.replacementOrder

end
