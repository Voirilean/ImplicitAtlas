import ImplicitAtlas.Specs.Full.GW.AtlasFamilyResidualDiff

/-!
# Split Interface for `UniformNeckDiff` (Pardon B.8.2)

Decomposes `ImplicitAtlas.Full.GW.AtlasFamilyResidualDiff.UniformNeckDiff` into three independent
parallel sub-problems on the neck/end cylinders `g.neckForm` (where the perturbation `lam` vanishes
on `g.c.middle p 1`):
1. `UniformNeckDiffExist`: `CylSq false (g.D.k - 1) g.D.δ (p.1 j)` existence for `diffForm w p ξ ζ`.
2. `UniformNeckDiffLip`: Lipschitz difference bound `∑ j, b j ≤ C * ‖ξ‖ ^ 2 * ‖ζ‖ ^ 2` for
   `diffForm w p ξ ζ - w.form p ((w.f p).D ζ)`.
3. `UniformNeckDiffRem`: quadratic Fréchet remainder bound `∑ j, b j ≤ C * ‖h‖ ^ 4` for
   `w.form p ((w.f p).F (ξ + h)) - w.form p ((w.f p).F ξ) - diffForm w p ξ h`.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyResidualDiff
open Topology Filter AN EL

namespace ImplicitAtlas.Full.GW.AtlasFamilyResidualNeck

/-- Neck/end `CylSq` existence for the directional derivative `diffForm w p ξ ζ`. -/
def NeckDiffExist (I : Context) (g : G I) (w : W g) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : (w.f p).X, ‖ξ‖ ≤ R →
    ∀ ζ : (w.f p).X,
      ∃ b : Fin g.D.N → ℝ,
        ∀ j, CylSq false (g.D.k - 1) g.D.δ (p.1 j) (g.neckForm p (diffForm w p ξ ζ) j) 0 (b j)

/-- Neck/end `CylSq` existence and Lipschitz difference bound for
`diffForm w p ξ ζ - w.form p ((w.f p).D ζ)`. -/
def NeckDiffLip (I : Context) (g : G I) (w : W g) : Prop :=
  ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : (w.f p).X, ‖ξ‖ ≤ R →
    ∀ ζ : (w.f p).X,
      ∃ b : Fin g.D.N → ℝ,
        (∀ j, CylSq false (g.D.k - 1) g.D.δ (p.1 j)
          (g.neckForm p (fun z v => diffForm w p ξ ζ z v - w.form p ((w.f p).D ζ) z v) j) 0 (b j)) ∧
        ∑ j, b j ≤ C * ‖ξ‖ ^ 2 * ‖ζ‖ ^ 2

/-- Neck/end `CylSq` existence and quadratic Fréchet remainder bound for
`w.form p ((w.f p).F (ξ + h)) - w.form p ((w.f p).F ξ) - diffForm w p ξ h`. -/
def NeckDiffRem (I : Context) (g : G I) (w : W g) : Prop :=
  ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : (w.f p).X, ‖ξ‖ ≤ R →
    ∀ h : (w.f p).X, ‖h‖ ≤ R →
      ∃ b : Fin g.D.N → ℝ,
        (∀ j, CylSq false (g.D.k - 1) g.D.δ (p.1 j)
          (g.neckForm p (fun z v =>
            w.form p ((w.f p).F (ξ + h)) z v - w.form p ((w.f p).F ξ) z v - diffForm w p ξ h z v) j)
          0 (b j)) ∧
        ∑ j, b j ≤ C * ‖h‖ ^ 4

/-- Child 1 target: uniform neck/end `CylSq` existence for `diffForm`. -/
def UniformNeckDiffExist : Prop :=
  ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good → NeckDiffExist I g w

/-- Child 2 target: uniform neck/end Lipschitz difference bound. -/
def UniformNeckDiffLip : Prop :=
  ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good → NeckDiffLip I g w

/-- Child 3 target: uniform neck/end quadratic Fréchet remainder bound. -/
def UniformNeckDiffRem : Prop :=
  ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good → NeckDiffRem I g w

end ImplicitAtlas.Full.GW.AtlasFamilyResidualNeck
