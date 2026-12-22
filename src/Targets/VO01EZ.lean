import ImplicitAtlas.Specs.Full.HA.RelativeShuffle
import ImplicitAtlas.Specs.Full.HA.PointTransport
import ImplicitAtlas.Specs.Full.HA.HomotopyTensor

noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace ImplicitAtlas.Full.HA
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

example (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (A : Set X) (B : Set Y) (p q : ℕ) : ((singularPair R A).X p) →ₗ[R] ((singularPair R B).X q) →ₗ[R] ((singularPair R ((A ×ˢ (Set.univ : Set Y)) ∪ ((Set.univ : Set X) ×ˢ B))).X (p + q)) := relativeShuffle R A B p q
example (R : Type) [CommRing R] : Prop := RelativeShuffleLeibniz R

end ImplicitAtlas.Full.HA
end
