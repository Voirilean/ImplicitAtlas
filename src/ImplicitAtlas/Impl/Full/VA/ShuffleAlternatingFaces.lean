import ImplicitAtlas.Impl.Full.VA.ShuffleFaces.OnGenerators
import ImplicitAtlas.Impl.Full.VA.ShuffleFaces.ZeroDegree

/-!
# Pardon, Remark 4.2.2 and (4.2.13): the alternating boundary of the lattice-path product

With `Sh'_{p,q} = (-1)^{pq} Sh_{p,q}` (the correction of the sign convention of
`HA.relativeShuffle`, whose `invCount` counts horizontal steps before each vertical step)

`∂ Sh'(a, b) = Sh'(∂a, b) + (-1)^p Sh'(a, ∂b)`

for all relative chains `a` of degree `p` and `b` of degree `q`, including `p = 0` or `q = 0`.
The positive-degree case is proved on projected simplices in `shuffle_positive_generators` and
extended here by bilinearity; the cases with a point factor are `shuffle_zero_faces`.
-/

open CategoryTheory AlgebraicTopology
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 1000000

/-- Pardon (4.2.13): the corrected lattice-path product satisfies the Leibniz rule. -/
theorem adjoin_shuffle_boundary (R : Type) [CommRing R] :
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
  intro X Y _ _ A B
  refine ⟨fun p q a b => ?_, (shuffle_zero_faces R A B).1, (shuffle_zero_faces R A B).2⟩
  obtain ⟨wa, rfl⟩ := HA.singularPairProj_surjective R A (p+1) a
  obtain ⟨wb, rfl⟩ := HA.singularPairProj_surjective R B (q+1) b
  induction wa using Finsupp.induction_linear with
  | h0 => simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero]
  | hadd f g hf hg =>
    simp only [map_add, LinearMap.add_apply, smul_add]
    rw [hf, hg]
    abel
  | hsingle σ u =>
    induction wb using Finsupp.induction_linear with
    | h0 => simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero]
    | hadd f g hf hg =>
      simp only [map_add, LinearMap.add_apply, smul_add]
      rw [hf, hg]
      abel
    | hsingle τ v => exact shuffle_positive_generators R A B p q σ τ u v

end ImplicitAtlas.Full.VA
end
