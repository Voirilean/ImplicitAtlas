import Mathlib
import ImplicitAtlas.Specs.Full.HA.RelativeShuffle
import ImplicitAtlas.Impl.Full.HA.SmallChains.Main

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.HA
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 1000000

theorem verify_va03eos :
  ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] (κ : Type) (U : κ → Set X)
    (_ : ∀ k, IsOpen (U k)) (_ : ∀ x : X, ∃ k, x ∈ U k) (n : ℕ)
    (c : singularChain R X (n+1)),
    (((singularFunctor R).obj (TopCat.of X)).d (n+1) n).hom' c ∈
      Submodule.span R {y : singularChain R X n | ∃ σ : C(stdSimplex n, X),
        (∃ k, Set.range σ ⊆ U k) ∧ y = Finsupp.single σ (1 : R)} →
    ∃ s ∈ Submodule.span R {y : singularChain R X (n+1) | ∃ σ : C(stdSimplex (n+1), X),
        (∃ k, Set.range σ ⊆ U k) ∧ y = Finsupp.single σ (1 : R)},
      ∃ b : singularChain R X (n+2),
        c = s + (((singularFunctor R).obj (TopCat.of X)).d (n+2) (n+1)).hom' b :=
  smallSimplices_boundary

end ImplicitAtlas.Full.HA
end
