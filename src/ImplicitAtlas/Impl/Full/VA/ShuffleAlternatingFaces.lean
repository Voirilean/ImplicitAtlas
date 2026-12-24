import ImplicitAtlas.Impl.Full.VA.ShuffleFaces.OnGenerators
import ImplicitAtlas.Impl.Full.VA.ShuffleFaces.ZeroDegree

/-!
# Pardon, Remark 4.2.2 and (4.2.13): the alternating boundary of the lattice-path product

With `Sh'_{p,q} = (-1)^{pq} ShReverse_{p,q}` (the now standard public `HA.relativeShuffle`)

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
    HA.RelativeShuffleLeibniz R := by
  intro X Y _ _ A B
  refine ⟨fun p q a b => ?_, ?_, ?_⟩
  rotate_left
  · simpa only [Nat.zero_mul, pow_zero, one_smul] using (shuffle_zero_faces R A B).1
  · simpa only [Nat.mul_zero, pow_zero, one_smul] using (shuffle_zero_faces R A B).2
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
