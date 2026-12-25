import ImplicitAtlas.Specs.Full.HA.RelativeDuality
import ImplicitAtlas.Impl.Full.XP.Completion.PairVanish.Basic

open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas ImplicitAtlas.PhaseOne ImplicitAtlas.Full.HA

theorem verify_XT3_TWO_CHART_VANISH :
    (∀ (R : Type) [CommRing R] (m : ℕ) (C : Set (EuclideanSpace ℝ (Fin m))),
      IsCompact C → Convex ℝ C → ∀ y : EuclideanSpace ℝ (Fin m), ∀ hy : y ∈ C, ∀ k : ℕ,
        Function.Bijective (HomologicalComplex.homologyMap
          (pairMap R Cᶜ ({y} : Set (EuclideanSpace ℝ (Fin m)))ᶜ (ContinuousMap.id _)
            (fun x (hx : x ∈ Cᶜ) (h : x = y) => hx (h ▸ hy))) k)) ∧
    (∀ (R : Type) [CommRing R] (m : ℕ) (P : Type) [TopologicalSpace P],
      (∀ p : P, ∃ U : Set P, IsOpen U ∧ p ∈ U ∧
        ∃ (W : Set (EuclideanSpace ℝ (Fin m))) (i : C(U, W)) (r : C(W, U)),
          IsOpen W ∧ r.comp i = ContinuousMap.id U) →
      ∀ Q : Set P, IsOpen Q → ∀ k : ℕ, m + 2 ≤ k →
        Subsingleton ↥((singularPair R Q).homology k)) :=
  ImplicitAtlas.Impl.Full.XP.Completion.PairVanish.proved
