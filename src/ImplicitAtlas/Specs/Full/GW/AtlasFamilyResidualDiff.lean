import ImplicitAtlas.Specs.Full.GW.AtlasFamilyResidual

/-!
# Split Interface for `UniformDifferentialBound` (Pardon B.8.2)

Decomposes `ImplicitAtlas.Full.GW.AtlasFamilyResidual.UniformDifferentialBound` into four
independent parallel sub-problems:
1. `UniformMovingPoints`: uniform `C^2` core-chart coordinates for the moving marked points.
2. `UniformPointwiseDiff`: domain membership, `ℝ`-linearity, and algebraic `TargetSq` properties
   of the pointwise directional derivative `diffForm`.
3. `UniformCoreDiff`: `CompactSq (g.D.k - 1)` existence, Lipschitz difference bound, and quadratic
   Fréchet remainder bound on the core disks.
4. `UniformNeckDiff`: `CylSq false (g.D.k - 1) g.D.δ (p.1 j)` existence, Lipschitz difference
   bound, and quadratic Fréchet remainder bound on the necks/ends (independent of `MovingPoints`).
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyResidual
open Topology Filter AN EL

namespace ImplicitAtlas.Full.GW.AtlasFamilyResidualDiff

/-- Pointwise directional derivative of the moving residual `w.form p ((w.f p).F _)` at `ξ` in
direction `ζ`. -/
def diffForm {I : Context} {g : G I} (w : W g) (p : g.D.P) (ξ ζ : (w.f p).X) : g.Form p :=
  fun z v => deriv (fun t : ℝ => w.form p ((w.f p).F (ξ + t • ζ)) z v) 0

/-- Uniform `C^2` parameterization of the moving marked points `w.pts p ξ i` in fixed core charts
for `p` near `0` and `ξ` in a uniform ball. -/
def MovingPoints (I : Context) (g : G I) (w : W g) : Prop :=
  ∃ (R C : ℝ) (idx : Fin I.r → Fin g.c.m), 0 < R ∧ 0 < C ∧
    ∀ᶠ p in 𝓝 (0 : g.D.P),
      ∃ ζ : Fin I.r → (w.f p).X → PlaneCoord,
        ∀ i : Fin I.r,
          ContDiffOn ℝ 2 (ζ i) (Metric.ball 0 (2 * R)) ∧
          ∀ ξ ∈ Metric.ball (0 : (w.f p).X) (2 * R),
            ζ i ξ ∈ disk 1 ∧
            w.pts p ξ i = g.c.pos p (idx i) (ζ i ξ) ∧
            ‖fderiv ℝ (ζ i) ξ‖ ≤ C ∧
            ‖iteratedFDeriv ℝ 2 (ζ i) ξ‖ ≤ C

/-- Pointwise domain membership, `ℝ`-linearity in `ζ`, and algebraic `TargetSq` conditions for
`diffForm w p ξ ζ`. -/
def PointwiseDiff (I : Context) (g : G I) (w : W g) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : (w.f p).X, ‖ξ‖ ≤ R →
    ξ ∈ w.dom p ∧
    (∀ (ζ₁ ζ₂ : (w.f p).X) (z : g.D.Riem p) (v : ℂ),
      diffForm w p ξ (ζ₁ + ζ₂) z v = diffForm w p ξ ζ₁ z v + diffForm w p ξ ζ₂ z v) ∧
    (∀ (c : ℝ) (ζ : (w.f p).X) (z : g.D.Riem p) (v : ℂ),
      diffForm w p ξ (c • ζ) z v = c • diffForm w p ξ ζ z v) ∧
    ∀ (ζ : (w.f p).X) (z : (g.D.norm p).surface.carrier),
      let q := (g.D.norm p).ν z
      (∃ l : ℂ →ₗ[ℝ] I.V, diffForm w p ξ ζ z = ⇑l) ∧
      (q.val ∉ g.D.reg → diffForm w p ξ ζ z = 0) ∧
      ∀ v : ℂ, diffForm w p ξ ζ z (Complex.I * v) = -(I.J.ac.endo (g.u p q)) (diffForm w p ξ ζ z v)

/-- Core-chart `CompactSq (g.D.k - 1)` existence, Lipschitz difference bound, and quadratic Fréchet
remainder bound for `diffForm w p ξ`. -/
def CoreDiff (I : Context) (g : G I) (w : W g) : Prop :=
  ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : (w.f p).X, ‖ξ‖ ≤ R →
    (∀ ζ : (w.f p).X,
      ∃ a : Fin g.c.m → ℝ, ∀ i, CompactSq (g.D.k - 1) (g.coreForm p (diffForm w p ξ ζ) i) (a i)) ∧
    (∀ ζ : (w.f p).X,
      ∃ a : Fin g.c.m → ℝ,
        (∀ i, CompactSq (g.D.k - 1)
          (g.coreForm p (fun z v => diffForm w p ξ ζ z v - w.form p ((w.f p).D ζ) z v) i) (a i)) ∧
        ∑ i, a i ≤ C * ‖ξ‖ ^ 2 * ‖ζ‖ ^ 2) ∧
    (∀ h : (w.f p).X, ‖h‖ ≤ R →
      ∃ a : Fin g.c.m → ℝ,
        (∀ i, CompactSq (g.D.k - 1)
          (g.coreForm p (fun z v =>
            w.form p ((w.f p).F (ξ + h)) z v - w.form p ((w.f p).F ξ) z v - diffForm w p ξ h z v) i)
          (a i)) ∧
        ∑ i, a i ≤ C * ‖h‖ ^ 4)

/-- Neck/end `CylSq false (g.D.k - 1) g.D.δ (p.1 j)` existence, Lipschitz difference bound, and
quadratic Fréchet remainder bound for `diffForm w p ξ`. -/
def NeckDiff (I : Context) (g : G I) (w : W g) : Prop :=
  ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : (w.f p).X, ‖ξ‖ ≤ R →
    (∀ ζ : (w.f p).X,
      ∃ b : Fin g.D.N → ℝ,
        ∀ j, CylSq false (g.D.k - 1) g.D.δ (p.1 j) (g.neckForm p (diffForm w p ξ ζ) j) 0 (b j)) ∧
    (∀ ζ : (w.f p).X,
      ∃ b : Fin g.D.N → ℝ,
        (∀ j, CylSq false (g.D.k - 1) g.D.δ (p.1 j)
          (g.neckForm p (fun z v => diffForm w p ξ ζ z v - w.form p ((w.f p).D ζ) z v) j) 0 (b j)) ∧
        ∑ j, b j ≤ C * ‖ξ‖ ^ 2 * ‖ζ‖ ^ 2) ∧
    (∀ h : (w.f p).X, ‖h‖ ≤ R →
      ∃ b : Fin g.D.N → ℝ,
        (∀ j, CylSq false (g.D.k - 1) g.D.δ (p.1 j)
          (g.neckForm p (fun z v =>
            w.form p ((w.f p).F (ξ + h)) z v - w.form p ((w.f p).F ξ) z v - diffForm w p ξ h z v) j)
          0 (b j)) ∧
        ∑ j, b j ≤ C * ‖h‖ ^ 4)

/-- Child 1 target: uniform `C^2` moving marked point parameterization. -/
def UniformMovingPoints : Prop :=
  ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good → MovingPoints I g w

/-- Child 2 target: pointwise linearity and algebraic `TargetSq` properties of `diffForm`. -/
def UniformPointwiseDiff : Prop :=
  ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good → MovingPoints I g w → PointwiseDiff I g w

/-- Child 3 target: core-chart `CompactSq` existence, Lipschitz, and quadratic remainder bounds. -/
def UniformCoreDiff : Prop :=
  ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good → MovingPoints I g w → CoreDiff I g w

/-- Child 4 target: neck/end `CylSq` existence, Lipschitz, and quadratic remainder bounds. -/
def UniformNeckDiff : Prop :=
  ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good → NeckDiff I g w

end ImplicitAtlas.Full.GW.AtlasFamilyResidualDiff
