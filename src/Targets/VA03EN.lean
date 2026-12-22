import ImplicitAtlas.Impl.Full.VA.ShufflePairNaturality

open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 1000000
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
example (R : Type) [CommRing R] :
    HA.RelativeShuffleNaturality R := by
  exact adjoin_shuffle_natural R

end ImplicitAtlas.Full.VA
end
