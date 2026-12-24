import Mathlib
import ImplicitAtlas.Specs.Full.HA.RelativeShuffle
import ImplicitAtlas.Impl.Full.HA.GenericShuffle.Main

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.HA
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 1000000

theorem verify_va03eox :
  ∀ (R : Type) [CommRing R] (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (p q : ℕ) (_ : Module.finrank ℝ E = p) (_ : Module.finrank ℝ F = q),
    ∃ (v : Fin (p+1) → E) (w : Fin (q+1) → F) (σ : C(stdSimplex p, E)) (τ : C(stdSimplex q, F))
      (a : stdSimplex p) (b : stdSimplex q) (π : LatticePath p q) (c : stdSimplex (p+q)),
      AffineIndependent ℝ v ∧ AffineIndependent ℝ w ∧
      (∀ u : stdSimplex p, σ u = ∑ i, ((u.val i : NNReal) : ℝ) • v i) ∧
      (∀ u : stdSimplex q, τ u = ∑ i, ((u.val i : NNReal) : ℝ) • w i) ∧
      (∀ i, a.val i ≠ 0) ∧ σ a = 0 ∧ (∀ i, b.val i ≠ 0) ∧ τ b = 0 ∧
      (∀ i, c.val i ≠ 0) ∧ shuffleSimplex π σ τ c = 0 ∧
      AffineIndependent ℝ (fun k : Fin (p+q+1) => (v (π.pos k).1, w (π.pos k).2)) ∧
      (∀ u : stdSimplex (p+q), shuffleSimplex π σ τ u =
        ∑ k : Fin (p+q+1), ((u.val k : NNReal) : ℝ) • (v (π.pos k).1, w (π.pos k).2)) ∧
      relativeShuffle R ({0}ᶜ : Set E) ({0}ᶜ : Set F) p q
          (((singularPairProj R ({0}ᶜ : Set E)).f p).hom' (Finsupp.single σ (1 : R)))
          (((singularPairProj R ({0}ᶜ : Set F)).f q).hom' (Finsupp.single τ (1 : R))) =
        (-1 : R) ^ (p*q + π.invCount) •
          ((singularPairProj R (relativeShuffleSet ({0}ᶜ : Set E) ({0}ᶜ : Set F))).f (p+q)).hom'
            (Finsupp.single (shuffleSimplex π σ τ) (1 : R)) :=
  genericShuffleSimplex

end ImplicitAtlas.Full.HA
end
