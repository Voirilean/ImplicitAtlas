import ImplicitAtlas.Impl.Full.VA.ShuffleComparison.Coefficients

/-! Relative Eilenberg–Zilber comparison. Pardon, Remark 4.2.2 and p.37. -/
open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.VA

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 1000000

section Associator
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def ezAssocMap : C((X × Y) × Z, X × Y × Z) :=
  ⟨fun x => (x.1.1, x.1.2, x.2), by fun_prop⟩

theorem ezAssoc_mem_iff (A : Set X) (B : Set Y) (D : Set Z) (x : (X × Y) × Z) :
    ezAssocMap x ∈ HA.relativeShuffleSet A (HA.relativeShuffleSet B D) ↔
      x ∈ HA.relativeShuffleSet (HA.relativeShuffleSet A B) D := by
  simp [ezAssocMap, HA.relativeShuffleSet, or_assoc]

theorem ezAssocMapsTo (A : Set X) (B : Set Y) (D : Set Z) :
    Set.MapsTo ezAssocMap (HA.relativeShuffleSet (HA.relativeShuffleSet A B) D)
      (HA.relativeShuffleSet A (HA.relativeShuffleSet B D)) :=
  fun {x} => (ezAssoc_mem_iff A B D x).mpr

end Associator

variable (R : Type) [CommRing R]

/-- Both orders give the same triple product after reassociating support and degree. -/
def ShuffleAssociativity : Prop := (∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (A : Set X) (B : Set Y) (D : Set Z) (p q r : ℕ) (a : (HA.singularPair R A).X p)
    (b : (HA.singularPair R B).X q) (c : (HA.singularPair R D).X r),
    HA.relativeChainMap R _ _ ezAssocMap (ezAssocMapsTo A B D) (p+q+r)
      (HA.relativeShuffle R (HA.relativeShuffleSet A B) D (p+q) r
        (HA.relativeShuffle R A B p q a b) c) =
    HA.relCast R (congrArg (HA.singularPair R (HA.relativeShuffleSet A (HA.relativeShuffleSet B D))).X
      (Nat.add_assoc p q r).symm)
      (HA.relativeShuffle R A (HA.relativeShuffleSet B D) p (q+r) a
        (HA.relativeShuffle R B D q r b c)))

/-- The coefficient comparison on all pairs, with no flatness requirement. -/
def ShuffleCoefficients : Prop := (∀ {S : Type} [CommRing S] (f : R →+* S) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set X) (B : Set Y) (p q : ℕ) (a : (HA.singularPair R A).X p) (b : (HA.singularPair R B).X q),
    ezCoeff R f (HA.relativeShuffleSet A B) (p+q) (HA.relativeShuffle R A B p q a b) =
    HA.relativeShuffle S A B p q (ezCoeff R f A p a) (ezCoeff R f B q b))

/-- The symmetry term uses the graded flip with sign (-1)^(p*q). -/
def ShuffleLaws : Prop := (HA.RelativeShuffleLeibniz R ∧ HA.RelativeShuffleNaturality R ∧ HA.RelativeShuffleSymmetry R ∧
    ShuffleAssociativity R ∧ ShuffleCoefficients R)


/-- Check base change on the signed lattice-path formula before extending by additivity. -/
theorem shuffleCoefficients : ShuffleCoefficients R := by
  intro S _ f X Y _ _ A B p q a b
  obtain ⟨x, rfl⟩ := HA.singularPairProj_surjective R A p a
  obtain ⟨y, rfl⟩ := HA.singularPairProj_surjective R B q b
  induction x using Finsupp.induction_linear with
  | h0 => simp
  | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | hsingle σ s =>
    induction y using Finsupp.induction_linear with
    | h0 => simp
    | hadd y y' hy hy' => simp only [map_add, hy, hy']
    | hsingle τ t =>
      rw [HA.relativeShuffle_apply_single, map_sum, ezCoeff_single, ezCoeff_single,
        HA.relativeShuffle_apply_single]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [ezCoeff_single, map_mul, map_mul, map_pow, map_neg, map_one]

end ImplicitAtlas.Full.VA
end
