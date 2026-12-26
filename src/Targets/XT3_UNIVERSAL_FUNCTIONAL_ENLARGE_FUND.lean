import ImplicitAtlas.Specs.Full.VA.VirtualTotal
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Fundamental

open ImplicitAtlas.Full ImplicitAtlas.Full.VA

theorem verify_XT3_UNIVERSAL_FUNCTIONAL_ENLARGE_FUND :
    ∀ (R : Type) [CommRing R] (ι : Type) [DecidableEq ι] [Fintype ι]
      (L : GA.Labels.{0,0} ι) (S : Set ι) [Fintype ↥S],
      EnlargementFundamentalStatement R L S :=
  ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.enlargementFundamental
