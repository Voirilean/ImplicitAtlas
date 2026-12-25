import ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy.Barycentric
import ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy.Signs
import ImplicitAtlas.Impl.Full.HA.CrossAssoc.EZ.Basic

/-!
# Associativity of the raw shuffle product

The two ways of bracketing a triple shuffle product of singular chains agree on the nose
(Pardon Rem. 4.2.2 / A.7.2; Mac Lane, *Homology* §VIII.8): the pairs of lattice paths are
reindexed by `pathEquiv_exists`, the signs agree by `invCount_assoc` and the simplices by
`simplex_assoc`. Hence the relative homotopy and the boundary term can both be taken to be zero.
-/

noncomputable section
open CategoryTheory
open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.SmallChains (Pt push bd single)
open ImplicitAtlas.Impl.Full.HA.CrossAssoc.EZ (relCycles supportedOn)

namespace ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy

variable (R : Type) [CommRing R]

/-- Transport of chains along an equality of degrees, as a linear map. -/
def castChain (W : Type) [TopologicalSpace W] {m n : ℕ} (h : m = n) :
    singularChain R W m →ₗ[R] singularChain R W n :=
  h ▸ LinearMap.id

theorem castChain_eq_cast (W : Type) [TopologicalSpace W] {m n : ℕ} (h : m = n)
    (c : singularChain R W m) :
    cast (congrArg (singularChain R W) h) c = castChain R W h c := by
  subst h
  rfl

theorem castChain_single (W : Type) [TopologicalSpace W] {m n : ℕ} (h : m = n)
    (σ : C(ImplicitAtlas.Full.HA.stdSimplex m, W)) (a : R) :
    castChain R W h (Finsupp.single σ a) =
      Finsupp.single (cast (congrArg (fun n => C(ImplicitAtlas.Full.HA.stdSimplex n, W)) h) σ)
        a := by
  subst h
  rfl

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem push_finsupp_single {V W : Type} [TopologicalSpace V] [TopologicalSpace W] (n : ℕ)
    (f : C(V, W)) (σ : C(ImplicitAtlas.Full.HA.stdSimplex n, V)) (a : R) :
    push R n f (Finsupp.single σ a) = Finsupp.single (f.comp σ) a :=
  SmallChains.push_single R n f σ a

/-- The identity on generators. -/
theorem assoc_single (p q r : ℕ) (σ : C(ImplicitAtlas.Full.HA.stdSimplex p, X))
    (τ : C(ImplicitAtlas.Full.HA.stdSimplex q, Y))
    (ρ : C(ImplicitAtlas.Full.HA.stdSimplex r, Z)) (α β γ : R) :
    push R (p+q+r) (assocMap X Y Z)
        (shuffleChain R (p+q) r
          (shuffleChain R p q (Finsupp.single σ α) (Finsupp.single τ β))
          (Finsupp.single ρ γ)) =
      castChain R (X × (Y × Z)) (Nat.add_assoc p q r).symm
        (shuffleChain R p (q+r) (Finsupp.single σ α)
          (shuffleChain R q r (Finsupp.single τ β) (Finsupp.single ρ γ))) := by
  obtain ⟨e, he⟩ := pathEquiv_exists p q r
  have hL : push R (p+q+r) (assocMap X Y Z)
        (shuffleChain R (p+q) r
          (shuffleChain R p q (Finsupp.single σ α) (Finsupp.single τ β))
          (Finsupp.single ρ γ)) =
      ∑ l : LeftPaths p q r, push R (p+q+r) (assocMap X Y Z)
        (Finsupp.single (shuffleSimplex l.2 (shuffleSimplex l.1 σ τ) ρ)
          (α * β * (-1) ^ l.1.invCount * γ * (-1) ^ l.2.invCount)) := by
    rw [shuffleChain_apply_single, map_sum, LinearMap.sum_apply, map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [shuffleChain_apply_single, map_sum]
  have hR : shuffleChain R p (q+r) (Finsupp.single σ α)
        (shuffleChain R q r (Finsupp.single τ β) (Finsupp.single ρ γ)) =
      ∑ s : RightPaths p q r,
        Finsupp.single (shuffleSimplex s.2 σ (shuffleSimplex s.1 τ ρ))
          (α * (β * γ * (-1) ^ s.1.invCount) * (-1) ^ s.2.invCount) := by
    rw [shuffleChain_apply_single, map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ρ1 _ => ?_
    exact shuffleChain_apply_single R p (q+r) σ _ α _
  rw [hL, hR, map_sum, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hcoef : α * β * (-1 : R) ^ l.1.invCount * γ * (-1) ^ l.2.invCount =
      α * (β * γ * (-1) ^ (e l).1.invCount) * (-1) ^ (e l).2.invCount := by
    have h : (-1 : R) ^ l.1.invCount * (-1) ^ l.2.invCount =
        (-1) ^ (e l).1.invCount * (-1) ^ (e l).2.invCount := by
      rw [← pow_add, ← pow_add, invCount_assoc p q r l (e l) (he l)]
    linear_combination (α * β * γ) * h
  rw [push_finsupp_single, castChain_single, hcoef,
    simplex_assoc p q r l (e l) σ τ ρ (he l)]

/-- **The raw shuffle product is associative** (after reassociating the product). -/
theorem push_assoc_shuffle (p q r : ℕ) (a : singularChain R X p) (b : singularChain R Y q)
    (c : singularChain R Z r) :
    push R (p+q+r) (assocMap X Y Z) (shuffleChain R (p+q) r (shuffleChain R p q a b) c) =
      castChain R (X × (Y × Z)) (Nat.add_assoc p q r).symm
        (shuffleChain R p (q+r) a (shuffleChain R q r b c)) := by
  refine SmallChains.chain_induction R p (P := fun a =>
    push R (p+q+r) (assocMap X Y Z) (shuffleChain R (p+q) r (shuffleChain R p q a b) c) =
      castChain R (X × (Y × Z)) (Nat.add_assoc p q r).symm
        (shuffleChain R p (q+r) a (shuffleChain R q r b c))) ?_ ?_ ?_ a
  · simp only [map_zero, LinearMap.zero_apply]
  · intro x y hx hy
    simp only [map_add, LinearMap.add_apply, hx, hy]
  intro σ α
  refine SmallChains.chain_induction R q (P := fun b =>
    push R (p+q+r) (assocMap X Y Z)
        (shuffleChain R (p+q) r (shuffleChain R p q (single R σ α) b) c) =
      castChain R (X × (Y × Z)) (Nat.add_assoc p q r).symm
        (shuffleChain R p (q+r) (single R σ α) (shuffleChain R q r b c))) ?_ ?_ ?_ b
  · simp only [map_zero, LinearMap.zero_apply]
  · intro x y hx hy
    simp only [map_add, LinearMap.add_apply, hx, hy]
  intro τ β
  refine SmallChains.chain_induction R r (P := fun c =>
    push R (p+q+r) (assocMap X Y Z)
        (shuffleChain R (p+q) r (shuffleChain R p q (single R σ α) (single R τ β)) c) =
      castChain R (X × (Y × Z)) (Nat.add_assoc p q r).symm
        (shuffleChain R p (q+r) (single R σ α) (shuffleChain R q r (single R τ β) c))) ?_ ?_ ?_ c
  · simp only [map_zero, LinearMap.zero_apply]
  · intro x y hx hy
    simp only [map_add, LinearMap.add_apply, hx, hy]
  intro ρ γ
  exact assoc_single R p q r σ τ ρ α β γ

/-- **The relative associativity statement**: homotopy and boundary term vanish. -/
theorem assocHomotopy (R : Type) [CommRing R] {X Y Z : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (x : X) (y : Y) (z : Z) (p q r : ℕ)
    (a : singularChain R X p) (b : singularChain R Y q) (c : singularChain R Z r)
    (_ha : a ∈ relCycles R ({x}ᶜ : Set X) p) (_hb : b ∈ relCycles R ({y}ᶜ : Set Y) q)
    (_hc : c ∈ relCycles R ({z}ᶜ : Set Z) r) :
    ∃ h : singularChain R (X × (Y × Z)) (p+q+r+1),
    ∃ B : singularChain R (X × (Y × Z)) (p+q+r),
      bd R (p+q+r) h + B =
        push R (p+q+r) (assocMap X Y Z)
          (shuffleChain R (p+q) r (shuffleChain R p q a b) c) -
        cast (congrArg (singularChain R (X × (Y × Z))) (Nat.add_assoc p q r).symm)
          (shuffleChain R p (q+r) a (shuffleChain R q r b c))
      ∧ B ∈ supportedOn R ({(x,(y,z))}ᶜ : Set (X × (Y × Z))) (p+q+r) := by
  refine ⟨0, 0, ?_, Submodule.zero_mem _⟩
  rw [map_zero, add_zero, castChain_eq_cast, push_assoc_shuffle, sub_self]

end ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy

end
