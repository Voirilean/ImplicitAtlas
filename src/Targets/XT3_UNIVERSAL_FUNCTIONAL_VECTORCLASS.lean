import ImplicitAtlas.Specs.Full.VA.VectorFundamental
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClass

open ImplicitAtlas.Full ImplicitAtlas.Full.VA

theorem verify_XT3_UNIVERSAL_FUNCTIONAL_VECTORCLASS :
    ∀ (R : Type) [CommRing R] (ι : Type) (L : GA.Labels.{0,0} ι) (I : Finset ι),
      VectorClassStatement R L I :=
  ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.vectorClass
