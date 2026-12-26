import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Fundamental.Basic

/-!
The fundamental classes of the old and the new obstruction coordinates multiply to the
fundamental class of the whole obstruction space (Pardon, arXiv:1309.2370v6, (4.2.13)).
The argument — the product cycle equals one pure tensor, namely the product of the bases of the
two orientation lines times the product of the dual bases — is the one carried out in
`VirtualCycle.Total.EnlargementFundamental.core`, which proves exactly this statement.
-/

open ImplicitAtlas.Full ImplicitAtlas.Full.VA

namespace ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional

theorem enlargementFundamental :
    ∀ (R : Type) [CommRing R] (ι : Type) [DecidableEq ι] [Fintype ι]
      (L : GA.Labels.{0,0} ι) (S : Set ι) [Fintype ↥S],
      EnlargementFundamentalStatement R L S :=
  fun R _ _ _ _ L S _ => Fundamental.product R L S

end ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional
