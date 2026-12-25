import ImplicitAtlas.Specs.Full.XP.Completion.PurityParts
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.LocalModels.ZeroDim
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.LocalModels.Euclidean
import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Chains

/-!
# Local homology of `ℝⁿ` at the origin is concentrated in degree `n`

The computation in `EuclideanSpace` (dimension zero, and the barycentric cover of the punctured
space in positive dimensions) is transported to `Fin n → ℝ`.
-/

open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas.Full ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.GA.Impl.ReliefStalk

namespace ImplicitAtlas.Impl.Full.XP.Completion.PCPurityEuclid

theorem vanish_euclideanSpace (n q : ℕ) (h : q ≠ n) :
    Subsingleton ((singularPair ℚ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n)))).homology q) := by
  cases n with
  | zero => exact ImplicitAtlas.Full.XP.LocalModels.zero_dim_vanish ℚ q h
  | succ m => exact ImplicitAtlas.Full.XP.LocalModels.euclidean_zero_vanish ℚ m q h

theorem proved : ImplicitAtlas.Full.XP.PurityParts.EuclideanLocalHomologyStatement := by
  intro n q hq
  let e : (Fin n → ℝ) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph
  have h0 : e 0 = 0 := map_zero (EuclideanSpace.equiv (Fin n) ℝ).symm
  have hmem : ∀ x, x ∈ ({0}ᶜ : Set (Fin n → ℝ)) ↔
      e x ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := by
    intro x
    exact ⟨fun hx h => hx (e.injective (h.trans h0.symm)),
      fun hx h => hx (show e x = 0 by rw [show x = 0 from h, h0])⟩
  have hb := homeo_bij (R := ℚ) e _ _ hmem (fun x hx => (hmem x).mp hx) q
  haveI := vanish_euclideanSpace n q hq
  haveI : Subsingleton ((singularPair ℚ ({0}ᶜ : Set (Fin n → ℝ))).homology q) :=
    hb.1.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

end ImplicitAtlas.Impl.Full.XP.Completion.PCPurityEuclid
