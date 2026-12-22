import ImplicitAtlas.Impl.Full.VA.ShuffleFaces.OnGenerators
open CategoryTheory AlgebraicTopology
open scoped Classical
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 1000000
example (R : Type) [CommRing R] :
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (A : Set X) (B : Set Y),
    ∀ (p q : ℕ) (σ : C(HA.stdSimplex (p+1), X)) (τ : C(HA.stdSimplex (q+1), Y)) (u v : R),
    let a : ↑((HA.singularPair R A).X (p+1)) := ((HA.singularPairProj R A).f (p+1)).hom' (Finsupp.single σ u);
    let b : ↑((HA.singularPair R B).X (q+1)) := ((HA.singularPairProj R B).f (q+1)).hom' (Finsupp.single τ v);
        ((HA.singularPair R (HA.relativeShuffleSet A B)).d (p + 1 + (q + 1)) (p + 1 + q)).hom'
          ((((-1 : R) ^ (((p + 1) : ℕ) * (q + 1))) • HA.relativeShuffle R A B (p + 1) (q + 1)) a b)
        = (HA.relCast R (congrArg (HA.singularPair R ((A ×ˢ (Set.univ : Set Y)) ∪ ((Set.univ : Set X) ×ˢ B))).X
              ((Nat.add_assoc p q 1).symm.trans (Nat.add_right_comm p 1 q).symm))
            ((((-1 : R) ^ ((p : ℕ) * (q + 1))) • HA.relativeShuffle R A B p (q + 1)) (((HA.singularPair R A).d (p + 1) p).hom' a) b) :
            ↑((HA.singularPair R ((A ×ˢ (Set.univ : Set Y)) ∪ ((Set.univ : Set X) ×ˢ B))).X (p + 1 + q)))
          + (-1 : R) ^ (p + 1) •
            (((-1 : R) ^ (((p + 1) : ℕ) * q)) • HA.relativeShuffle R A B (p + 1) q) a (((HA.singularPair R B).d (q + 1) q).hom' b) := by
  exact shuffle_positive_generators R

end ImplicitAtlas.Full.VA
end
