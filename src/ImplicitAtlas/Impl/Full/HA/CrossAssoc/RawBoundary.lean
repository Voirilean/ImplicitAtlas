import ImplicitAtlas.Impl.Full.HA.ShuffleLeibniz.Basic
import ImplicitAtlas.Impl.Full.HA.SmallChains.Chains

/-!
# Raw (unnormalized) Leibniz rule for the lattice-path shuffle product

The internal `shuffleChain R p q` sums the lattice-path products `shuffleChainRaw R π`
with the raw sign `(-1) ^ π.invCount`.  The public standard product is
`relativeShuffle R A B p q = (-1) ^ (p * q) • relativeShuffleReverse R A B p q`, whose
Leibniz rule `RelativeShuffleLeibniz R` is proved in `ShuffleLeibniz/Basic.lean`
(`relativeShuffleLeibniz`).  Specializing that theorem to `A = B = ∅`, where the three
projections `singularPairProj` are injective (`singularPairProj_eq_of_isEmpty`), and
multiplying by `(-1) ^ ((p + 1) * (q + 1))` yields the raw boundary formula

`bd R ((p+1)+q) (shuffleChain R (p+1) (q+1) a b) = (-1)^(q+1) • cast _ (shuffleChain R p (q+1) (bd R p a) b) + shuffleChain R (p+1) q a (bd R q b)`

(`shuffleChain_bd`).  The two degree-zero formulas `shuffleChain_bd_zero_left/right` are
unchanged.  See `notes/FIX_HA_EZ_RAW_LEIBNIZ.tex`.
-/

open CategoryTheory
open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.Impl.ShuffleLeibniz
open ImplicitAtlas.Full.HA.SmallChains (Pt single bd chain_induction vertexPt)

noncomputable section
namespace ImplicitAtlas.Full.HA.Impl.CrossAssoc.RawBoundary

variable (R : Type) [CommRing R]

/-! ### Powers of `-1` -/

theorem neg_one_pow_two_mul (k : ℕ) : (-1 : R) ^ (2 * k) = 1 := by
  rw [pow_mul, neg_one_sq, one_pow]

theorem neg_one_pow_smul_smul (k : ℕ) {M : Type} [AddCommGroup M] [Module R M] (z : M) :
    (-1 : R) ^ k • ((-1 : R) ^ k • z) = z := by
  rw [smul_smul, ← pow_add, show k + k = 2 * k by omega, neg_one_pow_two_mul, one_smul]

/-! ### The projection commutes with the differential -/

theorem singularPairProj_bd {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ)
    (x : singularChain R X (n + 1)) :
    ((singularPair R A).d (n + 1) n).hom' (((singularPairProj R A).f (n + 1)).hom' x)
      = ((singularPairProj R A).f n).hom' (bd R n x) :=
  ConcreteCategory.congr_hom ((singularPairProj R A).comm (n + 1) n) x

/-! ### The projection commutes with index transports -/

theorem singularPairProj_cast {X : Type} [TopologicalSpace X] {m n : ℕ} (h : m = n) (A : Set X)
    (z : singularChain R X m) :
    ((singularPairProj R A).f n).hom' (cast (congrArg (singularChain R X) h) z)
      = relCast R (congrArg (singularPair R A).X h) (((singularPairProj R A).f m).hom' z) := by
  subst h
  rfl

/-! ### The standard product is the normalized raw product -/

theorem relativeShuffle_proj {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set X) (B : Set Y) (p q : ℕ) (x : singularChain R X p) (y : singularChain R Y q) :
    relativeShuffle R A B p q (((singularPairProj R A).f p).hom' x)
        (((singularPairProj R B).f q).hom' y)
      = (-1 : R) ^ (p * q) • (((singularPairProj R (relativeShuffleSet A B)).f (p + q)).hom'
          (shuffleChain R p q x y)) := by
  have key : ∀ (σ : C(Pt p, X)) (a : R) (τ : C(Pt q, Y)) (b : R),
      relativeShuffle R A B p q (((singularPairProj R A).f p).hom' (Finsupp.single σ a))
          (((singularPairProj R B).f q).hom' (Finsupp.single τ b))
        = (-1 : R) ^ (p * q) • (((singularPairProj R (relativeShuffleSet A B)).f (p + q)).hom'
            (shuffleChain R p q (Finsupp.single σ a) (Finsupp.single τ b))) := by
    intro σ a τ b
    rw [relativeShuffle_apply_single, shuffleChain_apply_single, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [← map_smul, Finsupp.smul_single, smul_eq_mul, pow_add]
    congr 2 <;> ring
  refine chain_induction R p (P := fun x =>
      relativeShuffle R A B p q (((singularPairProj R A).f p).hom' x)
          (((singularPairProj R B).f q).hom' y)
        = (-1 : R) ^ (p * q) • (((singularPairProj R (relativeShuffleSet A B)).f (p + q)).hom'
            (shuffleChain R p q x y))) ?_ ?_ ?_ x
  · simp only [map_zero, LinearMap.zero_apply, smul_zero]
  · intro x x' hx hx'
    simp only [map_add, LinearMap.add_apply, smul_add, hx, hx']
  · intro σ a
    refine chain_induction R q (P := fun y =>
        relativeShuffle R A B p q (((singularPairProj R A).f p).hom' (single R σ a))
            (((singularPairProj R B).f q).hom' y)
          = (-1 : R) ^ (p * q) • (((singularPairProj R (relativeShuffleSet A B)).f (p + q)).hom'
              (shuffleChain R p q (single R σ a) y))) ?_ ?_ ?_ y
    · simp only [map_zero, LinearMap.zero_apply, smul_zero]
    · intro τ τ' hy hy'
      simp only [map_add, LinearMap.add_apply, smul_add, hy, hy']
    · intro τ b
      exact key σ a τ b

/-! ### Injectivity of the projection for empty subsets -/

theorem singularPairProj_eq_zero_of_isEmpty {X : Type} [TopologicalSpace X] (A : Set X)
    (hA : IsEmpty ↥A) (n : ℕ) {x : singularChain R X n}
    (h : ((singularPairProj R A).f n).hom' x = 0) : x = 0 := by
  obtain ⟨z, rfl⟩ := singularPairProj_ker_le_range R A n x h
  have he : IsEmpty (C(Pt n, ↥A)) := ⟨fun f => hA.false (f (vertexPt (n := n) 0))⟩
  have hz : z = 0 := by
    have : Subsingleton (singularChain R ↥A n) :=
      inferInstanceAs (Subsingleton (C(Pt n, ↥A) →₀ R))
    exact Subsingleton.elim _ _
  rw [hz, map_zero]

theorem singularPairProj_eq_of_isEmpty {X : Type} [TopologicalSpace X] (A : Set X)
    (hA : IsEmpty ↥A) (n : ℕ) {x y : singularChain R X n}
    (h : ((singularPairProj R A).f n).hom' x = ((singularPairProj R A).f n).hom' y) : x = y := by
  refine sub_eq_zero.mp (singularPairProj_eq_zero_of_isEmpty R A hA n ?_)
  rw [map_sub, h, sub_self]

/-- The relative shuffle set of two empty sets is empty. -/
theorem isEmpty_relativeShuffleSet_empty_empty {X Y : Type} :
    IsEmpty ↥(relativeShuffleSet (∅ : Set X) (∅ : Set Y)) :=
  ⟨fun ⟨_, hz⟩ => by simp [relativeShuffleSet] at hz⟩

/-! ### The raw Leibniz rule -/

/-- Raw Leibniz rule for the unnormalized lattice-path shuffle product:
`∂ sh(a, b) = (-1)^(q+1) • sh(∂a, b) + sh(a, ∂b)`. -/
theorem shuffleChain_bd {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : ℕ) (a : singularChain R X (p + 1)) (b : singularChain R Y (q + 1)) :
    bd R ((p + 1) + q) (shuffleChain R (p + 1) (q + 1) a b)
      = (-1 : R) ^ (q + 1) • cast (congrArg (singularChain R (X × Y))
          ((Nat.add_assoc p q 1).symm.trans (Nat.add_right_comm p q 1)))
          (shuffleChain R p (q + 1) (bd R p a) b)
        + shuffleChain R (p + 1) q a (bd R q b) := by
  have hs1 : (-1 : R) ^ (p * (q + 1)) = (-1 : R) ^ ((p + 1) * (q + 1)) * (-1 : R) ^ (q + 1) := by
    rw [← pow_add, show (p + 1) * (q + 1) + (q + 1) = p * (q + 1) + 2 * (q + 1) by ring,
      pow_add, neg_one_pow_two_mul, mul_one]
  have hs2 : (-1 : R) ^ (p + 1) * (-1 : R) ^ ((p + 1) * q) = (-1 : R) ^ ((p + 1) * (q + 1)) := by
    rw [← pow_add, show p + 1 + (p + 1) * q = (p + 1) * (q + 1) by ring]
  refine singularPairProj_eq_of_isEmpty R (relativeShuffleSet (∅ : Set X) (∅ : Set Y))
    (isEmpty_relativeShuffleSet_empty_empty) _ ?_
  rw [map_add, map_smul]
  have L := (relativeShuffleLeibniz R (∅ : Set X) (∅ : Set Y)).1 p q
    (((singularPairProj R (∅ : Set X)).f (p + 1)).hom' a)
    (((singularPairProj R (∅ : Set Y)).f (q + 1)).hom' b)
  have hbd : ((singularPair R (relativeShuffleSet (∅ : Set X) (∅ : Set Y))).d (p + 1 + (q + 1))
      (p + 1 + q)).hom' (((singularPairProj R (relativeShuffleSet (∅ : Set X) (∅ : Set Y))).f
        (p + 1 + (q + 1))).hom' (shuffleChain R (p + 1) (q + 1) a b))
    = ((singularPairProj R (relativeShuffleSet (∅ : Set X) (∅ : Set Y))).f (p + 1 + q)).hom'
        (bd R (p + 1 + q) (shuffleChain R (p + 1) (q + 1) a b)) :=
    singularPairProj_bd R (relativeShuffleSet (∅ : Set X) (∅ : Set Y)) (p + 1 + q)
      (shuffleChain R (p + 1) (q + 1) a b)
  rw [singularPairProj_bd R (∅ : Set X) p a, singularPairProj_bd R (∅ : Set Y) q b,
    relativeShuffle_proj R (∅ : Set X) (∅ : Set Y) (p + 1) (q + 1) a b,
    relativeShuffle_proj R (∅ : Set X) (∅ : Set Y) p (q + 1) (bd R p a) b,
    relativeShuffle_proj R (∅ : Set X) (∅ : Set Y) (p + 1) q a (bd R q b),
    map_smul, map_smul, hbd, hs1, ← mul_smul, hs2, mul_smul, ← smul_add] at L
  have key : (-1 : R) ^ ((p + 1) * (q + 1)) •
      ((singularPairProj R (relativeShuffleSet (∅ : Set X) (∅ : Set Y))).f (p + 1 + q)).hom'
        (bd R (p + 1 + q) (shuffleChain R (p + 1) (q + 1) a b))
      = (-1 : R) ^ ((p + 1) * (q + 1)) •
          ((-1 : R) ^ (q + 1) •
              (relCast R (congrArg (singularPair R (relativeShuffleSet (∅ : Set X) (∅ : Set Y))).X
                ((Nat.add_assoc p q 1).symm.trans (Nat.add_right_comm p 1 q).symm)))
                (((singularPairProj R (relativeShuffleSet (∅ : Set X) (∅ : Set Y))).f
                  (p + (q + 1))).hom' (shuffleChain R p (q + 1) (bd R p a) b))
            + ((singularPairProj R (relativeShuffleSet (∅ : Set X) (∅ : Set Y))).f (p + 1 + q)).hom'
                (shuffleChain R (p + 1) q a (bd R q b))) := L
  rw [singularPairProj_cast R ((Nat.add_assoc p q 1).symm.trans (Nat.add_right_comm p q 1)) _ _]
  have h2 := congrArg ((-1 : R) ^ ((p + 1) * (q + 1)) • ·) key
  simp only [neg_one_pow_smul_smul] at h2
  exact h2

/-- Degree-zero left factor: `∂ sh(c, b) = sh(c, ∂b)` (unchanged by the sign fix). -/
theorem shuffleChain_bd_zero_left {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (q : ℕ) (a : singularChain R X 0) (b : singularChain R Y (q + 1)) :
    bd R (0 + q) (shuffleChain R 0 (q + 1) a b) = shuffleChain R 0 q a (bd R q b) := by
  refine singularPairProj_eq_of_isEmpty R (relativeShuffleSet (∅ : Set X) (∅ : Set Y))
    (isEmpty_relativeShuffleSet_empty_empty) _ ?_
  rw [← singularPairProj_bd R _ (0 + q) (shuffleChain R 0 (q + 1) a b)]
  have L2 := (relativeShuffleLeibniz R (∅ : Set X) (∅ : Set Y)).2.1 q
    (((singularPairProj R (∅ : Set X)).f 0).hom' a)
    (((singularPairProj R (∅ : Set Y)).f (q + 1)).hom' b)
  rw [relativeShuffle_proj R (∅ : Set X) (∅ : Set Y) 0 (q + 1) a b, map_smul,
    singularPairProj_bd R (∅ : Set Y) q b,
    relativeShuffle_proj R (∅ : Set X) (∅ : Set Y) 0 q a (bd R q b)] at L2
  simp only [zero_mul, pow_zero, one_smul] at L2
  exact L2

/-- Degree-zero right factor: `∂ sh(a, c) = sh(∂a, c)` (unchanged by the sign fix). -/
theorem shuffleChain_bd_zero_right {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p : ℕ) (a : singularChain R X (p + 1)) (b : singularChain R Y 0) :
    bd R p (shuffleChain R (p + 1) 0 a b) = shuffleChain R p 0 (bd R p a) b := by
  refine singularPairProj_eq_of_isEmpty R (relativeShuffleSet (∅ : Set X) (∅ : Set Y))
    (isEmpty_relativeShuffleSet_empty_empty) _ ?_
  rw [← singularPairProj_bd R _ p (shuffleChain R (p + 1) 0 a b)]
  have L3 := (relativeShuffleLeibniz R (∅ : Set X) (∅ : Set Y)).2.2 p
    (((singularPairProj R (∅ : Set X)).f (p + 1)).hom' a)
    (((singularPairProj R (∅ : Set Y)).f 0).hom' b)
  rw [relativeShuffle_proj R (∅ : Set X) (∅ : Set Y) (p + 1) 0 a b,
    singularPairProj_bd R (∅ : Set X) p a,
    relativeShuffle_proj R (∅ : Set X) (∅ : Set Y) p 0 (bd R p a) b] at L3
  simp only [mul_zero, pow_zero, one_smul] at L3
  refine L3.trans ?_
  exact (singularPairProj_cast R (show p + 0 = p from rfl) _ _).symm

end ImplicitAtlas.Full.HA.Impl.CrossAssoc.RawBoundary
