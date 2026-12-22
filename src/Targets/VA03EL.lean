import ImplicitAtlas.Impl.Full.VA.ShuffleAlternatingFaces

open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 1000000
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
example (R : Type) [CommRing R] :
    ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (A : Set X) (B : Set Y),
    (∀ (p q : ℕ) (a : ↑((HA.singularPair R A).X (p + 1))) (b : ↑((HA.singularPair R B).X (q + 1))),
        ((HA.singularPair R (HA.relativeShuffleSet A B)).d (p + 1 + (q + 1)) (p + 1 + q)).hom'
          ((((-1 : R) ^ (((p + 1) : ℕ) * (q + 1))) • HA.relativeShuffle R A B (p + 1) (q + 1)) a b)
        = (HA.relCast R (congrArg (HA.singularPair R ((A ×ˢ (Set.univ : Set Y)) ∪ ((Set.univ : Set X) ×ˢ B))).X
              ((Nat.add_assoc p q 1).symm.trans (Nat.add_right_comm p 1 q).symm))
            ((((-1 : R) ^ ((p : ℕ) * (q + 1))) • HA.relativeShuffle R A B p (q + 1)) (((HA.singularPair R A).d (p + 1) p).hom' a) b) :
            ↑((HA.singularPair R ((A ×ˢ (Set.univ : Set Y)) ∪ ((Set.univ : Set X) ×ˢ B))).X (p + 1 + q)))
          + (-1 : R) ^ (p + 1) •
            (((-1 : R) ^ (((p + 1) : ℕ) * q)) • HA.relativeShuffle R A B (p + 1) q) a (((HA.singularPair R B).d (q + 1) q).hom' b))
    ∧ (∀ (q : ℕ) (a : ↑((HA.singularPair R A).X 0)) (b : ↑((HA.singularPair R B).X (q + 1))),
        ((HA.singularPair R (HA.relativeShuffleSet A B)).d (0 + (q + 1)) (0 + q)).hom'
          ((((-1 : R) ^ ((0 : ℕ) * (q + 1))) • HA.relativeShuffle R A B 0 (q + 1)) a b)
        = (((-1 : R) ^ ((0 : ℕ) * q)) • HA.relativeShuffle R A B 0 q) a (((HA.singularPair R B).d (q + 1) q).hom' b))
    ∧ (∀ (p : ℕ) (a : ↑((HA.singularPair R A).X (p + 1))) (b : ↑((HA.singularPair R B).X 0)),
        ((HA.singularPair R (HA.relativeShuffleSet A B)).d (p + 1 + 0) p).hom'
          ((((-1 : R) ^ (((p + 1) : ℕ) * 0)) • HA.relativeShuffle R A B (p + 1) 0) a b)
        = HA.relCast R (congrArg (HA.singularPair R ((A ×ˢ (Set.univ : Set Y)) ∪ ((Set.univ : Set X) ×ˢ B))).X (Nat.add_zero p))
            ((((-1 : R) ^ ((p : ℕ) * 0)) • HA.relativeShuffle R A B p 0) (((HA.singularPair R A).d (p + 1) p).hom' a) b)) := by
  exact adjoin_shuffle_boundary R

end ImplicitAtlas.Full.VA
end
