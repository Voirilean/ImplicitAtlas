import ImplicitAtlas.Impl.Full.FA.CofibrantExists.Props.Main

noncomputable section
open ImplicitAtlas.Full.FA
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

theorem verify_XT3_FLOER_COFIB_EQ_PROPS :
    ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {R : Type} [CommRing R]
      (W Q : FModule (SuperComplex R) P) (π : Q ⟶ W),
      W.ReplacementInput → FModule.ReplacementEquations W Q π →
      FModule.ReplacementProperties W Q π ∧
        ∀ (u : FlowTriple P) (hu : W.Supp u)
          [HasColimit (FModule.replacementBoundary W Q u hu)],
          Cofibrant R (colimit (FModule.replacementBoundary W Q u hu)) :=
  @ImplicitAtlas.Full.FA.CofibrantExists.replacement_properties

end
