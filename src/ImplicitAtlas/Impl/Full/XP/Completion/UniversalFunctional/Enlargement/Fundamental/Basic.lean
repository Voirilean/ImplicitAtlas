import ImplicitAtlas.Specs.Full.VA.VirtualTotal
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.EnlargementFundamental.Basic

/-!
The product of the fundamental classes of the two obstruction factors, with the labels and the
subset of old indices as variables (Pardon, arXiv:1309.2370v6, (4.2.13)).
-/

open ImplicitAtlas.Full ImplicitAtlas.Full.VA

namespace ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Fundamental

theorem product (R : Type) [CommRing R] {ι : Type} [DecidableEq ι] [Fintype ι]
    (L : GA.Labels.{0,0} ι) (S : Set ι) [Fintype ↥S] :
    EnlargementFundamentalStatement R L S :=
  VirtualCycle.Total.EnlargementFundamental.core R L S

end ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Fundamental
