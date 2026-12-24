import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The local Cousin problem of a classifying map

Two families with matched unit product charts near a smooth central fibre, written in base
coordinates centred at the two central points. Kodaira–Spencer, Acta Math. 100 (1958),
completeness theorem (statement: Manetti, arXiv:math/0507286, Thm. I.50).
-/

noncomputable section
open Set Metric Filter
open scoped Topology

namespace ImplicitAtlas.Full.DM

/-- Transition functions of the matched charts. `g i j z s` is the coordinate in chart `j` of the
point with coordinate `z` in chart `i` over the base point `s` (first family); `g'` is the same for
the second family. `Ω i j` is the overlap on the common central fibre. -/
structure CousinDatum (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (m : ℕ) where
  Ω : Fin m → Fin m → Set ℂ
  g : Fin m → Fin m → ℂ → E → ℂ
  g' : Fin m → Fin m → ℂ → E → ℂ
  marked : Fin m → Prop
  isOpen : ∀ i j, IsOpen (Ω i j)
  subset : ∀ i j, Ω i j ⊆ ball 0 1
  diag : ∀ i, Ω i i = ball 0 1
  analytic : ∀ i j, ∀ z ∈ Ω i j, AnalyticAt ℂ (fun p : ℂ × E => g i j p.1 p.2) (z, 0)
  analytic' : ∀ i j, ∀ z ∈ Ω i j, AnalyticAt ℂ (fun p : ℂ × E => g' i j p.1 p.2) (z, 0)
  self : ∀ i, ∀ z ∈ ball (0 : ℂ) 1, ∀ᶠ p in 𝓝 (z, (0 : E)),
    g i i p.1 p.2 = p.1 ∧ g' i i p.1 p.2 = p.1
  central : ∀ i j, ∀ z ∈ Ω i j,
    g' i j z 0 = g i j z 0 ∧ g i j z 0 ∈ Ω j i ∧ g j i (g i j z 0) 0 = z
  cocycle : ∀ i j k, ∀ z ∈ Ω i j, g i j z 0 ∈ Ω j k → z ∈ Ω i k ∧
    ∀ᶠ p in 𝓝 (z, (0 : E)), g i k p.1 p.2 = g j k (g i j p.1 p.2) p.2 ∧
      g' i k p.1 p.2 = g' j k (g' i j p.1 p.2) p.2
  cover : ∀ i, ∀ z ∈ ball (0 : ℂ) 1, ∃ j, z ∈ Ω i j ∧ g i j z 0 ∈ ball (0 : ℂ) (1 / 2)
  compact : ∀ i j, ∀ r < (1 : ℝ),
    IsCompact {z | z ∈ closedBall (0 : ℂ) r ∧ z ∈ Ω i j ∧ g i j z 0 ∈ closedBall (0 : ℂ) r}
  marked_notMem : ∀ i j, marked i → j ≠ i → (0 : ℂ) ∉ Ω i j

namespace CousinDatum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ} (D : CousinDatum E m)

/-- The central overlap of the discs of radius `r`. -/
def overlap (r : ℝ) (i j : Fin m) : Set ℂ :=
  {z | z ∈ ball (0 : ℂ) r ∧ z ∈ D.Ω i j ∧ D.g i j z 0 ∈ ball (0 : ℂ) r}

/-- The Kodaira–Spencer cocycle of a base tangent vector. -/
def KS (i j : Fin m) (v : E) (z : ℂ) : ℂ :=
  fderiv ℂ (fun s => D.g i j z s) 0 v / deriv (fun x => D.g i j x 0) z

/-- The Čech coboundary of vertical vector fields. -/
def δ (w : Fin m → ℂ → ℂ) (i j : Fin m) (z : ℂ) : ℂ :=
  w j (D.g i j z 0) / deriv (fun x => D.g i j x 0) z - w i z

/-- Holomorphic vector fields on the discs of radius `r`, vanishing at the marked origins. -/
def VF (r : ℝ) (w : Fin m → ℂ → ℂ) : Prop :=
  (∀ i, DifferentiableOn ℂ (w i) (ball (0 : ℂ) r)) ∧ (∀ i, D.marked i → w i 0 = 0)

/-- The linearisation `KS + δ` is an isomorphism onto bounded holomorphic cocycles, with
bounds, on every radius in `[3/4, 1)`. -/
def LinearSolvable : Prop :=
  ∀ r : ℝ, 3 / 4 ≤ r → r < 1 → ∃ C : ℝ, 0 < C ∧
    (∀ (M : ℝ) (θ : Fin m → Fin m → ℂ → ℂ),
      (∀ i j, DifferentiableOn ℂ (θ i j) (D.overlap r i j)) →
      (∀ i j, ∀ z ∈ D.overlap r i j, ‖θ i j z‖ ≤ M) →
      (∀ i j k, ∀ z ∈ D.overlap r i j, z ∈ D.overlap r i k →
        θ i k z = θ i j z + θ j k (D.g i j z 0) / deriv (fun x => D.g i j x 0) z) →
      ∃ (v : E) (w : Fin m → ℂ → ℂ), D.VF r w ∧ ‖v‖ ≤ C * M ∧
        (∀ i, ∀ z ∈ ball (0 : ℂ) r, ‖w i z‖ ≤ C * M) ∧
        ∀ i j, ∀ z ∈ D.overlap r i j, θ i j z = D.KS i j v z + D.δ w i j z) ∧
    (∀ (v : E) (w : Fin m → ℂ → ℂ), D.VF r w →
      (∀ i j, ∀ z ∈ D.overlap r i j, D.KS i j v z + D.δ w i j z = 0) →
      v = 0 ∧ ∀ i, ∀ z ∈ ball (0 : ℂ) r, w i z = 0)

/-- A holomorphic classifying map `f` with fibre coordinate changes `u`. -/
def Solvable : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ (f : E → E) (u : Fin m → ℂ → E → ℂ),
    f 0 = 0 ∧ AnalyticOnNhd ℂ f (ball 0 ρ) ∧
    (∀ i, AnalyticOnNhd ℂ (fun p : ℂ × E => u i p.1 p.2)
      (ball (0 : ℂ) (7 / 8) ×ˢ ball (0 : E) ρ)) ∧
    (∀ i, ∀ z ∈ ball (0 : ℂ) (7 / 8), ∀ t ∈ ball (0 : E) ρ, u i z t ∈ ball (0 : ℂ) 1) ∧
    (∀ i, ∀ z ∈ ball (0 : ℂ) (7 / 8), u i z 0 = z) ∧
    (∀ i, D.marked i → ∀ t ∈ ball (0 : E) ρ, u i 0 t = 0) ∧
    (∀ i j, ∀ z ∈ D.overlap (4 / 5) i j, ∀ t ∈ ball (0 : E) ρ,
      D.g i j (u i z t) (f t) = u j (D.g' i j z t) t)

end CousinDatum

end ImplicitAtlas.Full.DM

end
