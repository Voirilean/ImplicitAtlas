import Mathlib
import ImplicitAtlas.Specs.Full.HA.RelativeShuffle
import ImplicitAtlas.Impl.Full.HA.PointHomology.Main

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.HA
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 1000000

theorem verify_va03eol :
  ∀ (R : Type) [CommRing R] (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ) (_ : Module.finrank ℝ E = n)
    (v : Fin (n+1) → E) (_ : AffineIndependent ℝ v)
    (σ : C(stdSimplex n, E)) (_ : ∀ u : stdSimplex n, σ u = ∑ i, ((u.val i : NNReal) : ℝ) • v i)
    (w : stdSimplex n) (_ : ∀ i, w.val i ≠ 0) (_ : σ w = 0),
    ∃ z : (singularPair R ({0}ᶜ : Set E)).cycles n,
      (singularPair R ({0}ᶜ : Set E)).iCycles n z =
        ((singularPairProj R ({0}ᶜ : Set E)).f n).hom' (Finsupp.single σ (1 : R)) ∧
      Function.Bijective (fun r : R => r • (singularPair R ({0}ᶜ : Set E)).homologyπ n z) :=
  affineSimplex_generates

end ImplicitAtlas.Full.HA
end
