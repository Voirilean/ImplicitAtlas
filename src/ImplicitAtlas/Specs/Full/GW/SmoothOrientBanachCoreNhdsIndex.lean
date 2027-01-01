import ImplicitAtlas.Specs.Full.GW.SmoothOrientBanachCoreStages

/-!
# Riemann–Roch Kernel Dimension Lower Bound for Smooth Vertical Charts

Provides the single remaining analytic input for `SmoothBanachCoreNhds`:
at any smooth regular point `a ∈ locus J β (FinFam data A)`, for any Sobolev order `k`,
there exists a high-order Hilbert vertical chart `(M₀, f₀)` at regularity `(k₀, 2)` with
`max (k + 2) 6 ≤ k₀` whose linearized vertical operator `fderiv ℝ f₀.F f₀.center` has
kernel dimension at least `(1 - g) * dim ℝ V + 2 * c + dim ℝ (Coeff (FinFam data A))`.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.SmoothOrient
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreStages

namespace ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreNhdsIndex

section Item

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W}
  {Idx : Type} [DecidableEq Idx] (data : Idx → ThickeningDatum g n atlas J)
  (β : H₂ X)

/-- At a smooth regular point `a ∈ locus J β (FinFam data A)`, there is a high-order `(k₀, 2)`
vertical chart `(M₀, f₀)` with `max (k + 2) 6 ≤ k₀` whose linearized kernel dimension satisfies
the Riemann–Roch lower bound `(1 - g) * dim V + 2c + dim Coeff ≤ dim ker (D f₀.F)`. -/
def SmoothVerticalKerLowerBoundAt : Prop :=
  (∀ A, ChartObligations _ β (FinFam data A)) →
  ∀ (c : ℤ), FirstChernNumber J β c →
    ∀ (A : Finset Idx) (a : StableThickened J β (FinFam data A)),
      a.classOf ∈ locus J β (FinFam data A) →
      a.val.domain.curve.nodes = ∅ →
      ∀ (k : ℕ),
        ∃ (k₀ : ℕ), max (k + 2) 6 ≤ k₀ ∧
          ∃ (M₀ : Model a.val k₀ 2) (f₀ : Chart M₀),
            (1 - (g : ℤ)) * (Module.finrank ℝ V : ℤ) + 2 * c +
              (Module.finrank ℝ (Coeff (FinFam data A)) : ℤ) ≤
              (Module.finrank ℝ (LinearMap.ker (fderiv ℝ f₀.F f₀.center)) : ℤ)

end Item

/-- Global contract for the smooth vertical kernel dimension lower bound. -/
def SmoothVerticalKerLowerBound : Prop :=
  Statement (fun data β _ => SmoothVerticalKerLowerBoundAt data β)

end ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreNhdsIndex
end
