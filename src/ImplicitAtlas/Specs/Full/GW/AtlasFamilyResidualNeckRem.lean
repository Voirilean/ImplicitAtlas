import ImplicitAtlas.Specs.Full.GW.AtlasFamilyResidualNeck
import ImplicitAtlas.Specs.Full.GW.AtlasFamilyNeck

/-!
# Split Interface for `UniformNeckDiffRem` (Pardon B.8.2)

Decomposes `ImplicitAtlas.Full.GW.AtlasFamilyResidualNeck.UniformNeckDiffRem` into two
independent flat `PROOF` sub-problems on the neck/end cylinders:
1. `UniformNeckRemFormula`: constructs a uniform smooth local 1-jet operator `Ψ` on a compact
   base-jet neighborhood `K j × closedBall 0 ρ ⊆ U j` and shows that the neck quadratic Fréchet
   remainder `g.neckForm p (remForm w p ξ h) j b` is continuous on `{y | valid (p.1 j) (y 1)}`,
   periodic on `kind.region`, and equals `remOp (Ψ j)` on `AtlasFamilyNeck.interior (p.1 j)`.
2. `UniformNeckRemSobolev`: given any `R, Ψ` satisfying `NeckRemFormula I g w R Ψ`, derives
   the uniform weighted Sobolev remainder estimate `NeckDiffRem I g w` (`∑ j, b j ≤ C * ‖h‖ ^ 4`).
-/

noncomputable section

open scoped ContDiff Topology Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyResidualDiff
open ImplicitAtlas.Full.GW.AtlasFamilyResidualNeck
open Filter AN EL

namespace ImplicitAtlas.Full.GW.AtlasFamilyResidualNeckRem

/-- 1-jet of the base preglued map `position g p j b` in the node log chart. -/
abbrev JetBase (I : Context) := I.V × (PlaneCoord →L[ℝ] I.V)

/-- 1-jet of a neck vector field `g.neckField p (w.fld p ξ) j b` in the node frame. -/
abbrev JetField (I : Context) := I.R × (PlaneCoord →L[ℝ] I.R)

/-- Pointwise quadratic Fréchet remainder of the moving residual `w.form p ((w.f p).F _)`. -/
def remForm {I : Context} {g : G I} (w : W g) (p : g.D.P) (ξ h : (w.f p).X) : g.Form p :=
  fun z v =>
    w.form p ((w.f p).F (ξ + h)) z v - w.form p ((w.f p).F ξ) z v - diffForm w p ξ h z v

/-- Quadratic Taylor remainder of a local 1-jet operator `Ψ` in the field-jet variables. -/
def remOp {I : Context} (Ψ : JetBase I × JetField I → AtlasFamilyNeck.Values I)
    (xb : JetBase I) (u v : JetField I) : AtlasFamilyNeck.Values I :=
  Ψ (xb, u + v) - Ψ (xb, u) - fderiv ℝ (fun q : JetField I => Ψ (xb, q)) u v

/-- Pointwise smooth 1-jet representation of the neck/end quadratic Fréchet remainder. -/
def NeckRemFormula (I : Context) (g : G I) (w : W g) (R : ℝ)
    (Ψ : Fin g.D.N → JetBase I × JetField I → AtlasFamilyNeck.Values I) : Prop :=
  0 < R ∧
  ∃ (K : Fin g.D.N → Set (JetBase I)) (U : Fin g.D.N → Set (JetBase I × JetField I)) (ρ : ℝ),
    0 < ρ ∧
    (∀ j, IsCompact (K j) ∧ IsOpen (U j) ∧
      Set.prod (K j) (Metric.closedBall (0 : JetField I) ρ) ⊆ U j ∧
      ContDiffOn ℝ ∞ (Ψ j) (U j)) ∧
    ∀ᶠ p in 𝓝 (0 : g.D.P),
      (∀ j b, ∀ y ∈ AtlasFamilyNeck.interior (p.1 j),
        (AtlasFamilyNeck.position g p j b y,
          fderiv ℝ (AtlasFamilyNeck.position g p j b) y) ∈ K j) ∧
      ∀ ξ : (w.f p).X, ‖ξ‖ ≤ R → ∀ h : (w.f p).X, ‖h‖ ≤ R → ∀ j b,
        let kind := if p.1 j = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length (p.1 j))
        let x := AtlasFamilyNeck.position g p j b
        let u := g.neckField p (w.fld p ξ) j b
        let v := g.neckField p (w.fld p h) j b
        ContinuousOn (g.neckForm p (remForm w p ξ h) j b) {y | valid (p.1 j) (y 1)} ∧
        IsPeriodicIn kind.region (g.neckForm p (remForm w p ξ h) j b) ∧
        ∀ y ∈ AtlasFamilyNeck.interior (p.1 j),
          g.neckForm p (remForm w p ξ h) j b y =
            remOp (Ψ j) (x y, fderiv ℝ x y) (u y, fderiv ℝ u y) (v y, fderiv ℝ v y)

/-- Child 1 target: uniform pointwise smooth 1-jet formula for the neck quadratic remainder. -/
def UniformNeckRemFormula : Prop :=
  ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good →
    ∃ R Ψ, NeckRemFormula I g w R Ψ

/-- Child 2 target: uniform weighted Sobolev quadratic remainder estimate from the 1-jet formula. -/
def UniformNeckRemSobolev : Prop :=
  ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good →
    ∀ R Ψ, NeckRemFormula I g w R Ψ → NeckDiffRem I g w

end ImplicitAtlas.Full.GW.AtlasFamilyResidualNeckRem
