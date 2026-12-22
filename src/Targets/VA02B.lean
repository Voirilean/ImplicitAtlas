import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.GA.StabilizerOrientation
import ImplicitAtlas.Specs.Full.VA.EquivariantDeformation
import ImplicitAtlas.Specs.Full.HA.PureDiagramGluing
import ImplicitAtlas.Specs.Full.HA.RelativeShuffle
import ImplicitAtlas.Specs.Full.VA.BoundaryPartial

open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 1000000
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (I J : Finset ι)

example (K : KSet X) :
    boundarySupport A I J K = Subtype.val ⁻¹' supp A I J K := rfl
example (K : KSet X) :
    (boundaryK A R I J).obj K =
    (HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).obj (boundaryChains A R I J K) := rfl
example : partialAbs A R I J = HA.kCone (boundaryArrow A R I J) := rfl
example (K : KSet X) :
    (partialIncl A R I J).app K = HA.coneIncl ((boundaryArrow A R I J).app K) := rfl
example {I' J' : Finset ι} (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J) (K : KSet X) :
    (partialIncl A R I J).app K ≫ (absTransfer A R I J a b c).app K =
      (relTransfer A R I J a b c).app K ≫ (partialIncl A R I' J').app K :=
  incl_transfer A R I J a b c K

end ImplicitAtlas.Full.VA
end
