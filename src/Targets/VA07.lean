import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.VA.CellStrata
import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Specs.Full.VA.StratumTotal

noncomputable section
namespace ImplicitAtlas.Full.VA

variable {X S : Type} [TopologicalSpace X] [PartialOrder S] [Fintype S]
  (σ : Stratification X S) (d : ℤ)
open scoped Classical
example {M N : Type} [AddCommMonoid M] [AddCommMonoid N]
    (b : S → M) (a : S → N) :
    strataProjection σ d b a =
      (∑ s ∈ Finset.univ.filter (fun s => s ∈ σ.boundary ∧ σ.dim s = d - 1), b s,
       ∑ s ∈ Finset.univ.filter (fun s => σ.dim s = d), a s) := rfl
open scoped DirectSum TensorProduct
example (R : Type) [CommRing R] (Y : Type) [Fintype Y]
    (F : Y → CochainComplex (ModuleCat.{0} R) ℤ) (O : Y → ModuleCat.{0} R) (q : ℤ) :
    stratumTerm R Y F O q = (⨁ s : Y, (↥((F s).X q) ⊗[R] ↥(O s))) := rfl

end ImplicitAtlas.Full.VA
end
