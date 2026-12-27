import ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth.Holder
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The properties of the Cauchy and Beurling transforms used by the bootstrap
-/

noncomputable section
open Set Metric Complex MeasureTheory
open scoped ContDiff

namespace ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth

/-- The model space `ℂⁿ`. -/
abbrev Cn (n : ℕ) : Type := EuclideanSpace ℂ (Fin n)

/-- `w` is `β`-Hölder with constant `C` and vanishes outside the disc of radius `R`. -/
structure Adm {n : ℕ} (β : ℝ) (w : ℂ → Cn n) (C R : ℝ) : Prop where
  pos : 0 < β
  lt_one : β < 1
  one_le : 1 ≤ R
  hol : HolBd β w C
  supp : ∀ z, R < ‖z‖ → w z = 0

/-- A solution operator `T` for `∂̄` on compactly supported Hölder functions, together with
`S = ∂ ∘ T`. -/
structure CauchyOps (n : ℕ) where
  T : (ℂ → Cn n) → ℂ → Cn n
  S : (ℂ → Cn n) → ℂ → Cn n
  contDiff : ∀ {w : ℂ → Cn n} {β C R : ℝ}, Adm β w C R → ContDiff ℝ 1 (T w)
  pd_one : ∀ {w : ℂ → Cn n} {β C R : ℝ}, Adm β w C R → ∀ z, pd 1 (T w) z = S w z + w z
  pd_I : ∀ {w : ℂ → Cn n} {β C R : ℝ}, Adm β w C R → ∀ z,
    pd Complex.I (T w) z = Complex.I • (S w z - w z)
  S_bound : ∀ β R : ℝ, 0 < β → β < 1 → 1 ≤ R → ∃ K : ℝ, 0 ≤ K ∧
    ∀ (w : ℂ → Cn n) (C : ℝ), Adm β w C R → HolBd β (S w) (K * C)
  S_sub : ∀ {w₁ w₂ : ℂ → Cn n} {β C₁ C₂ R : ℝ}, Adm β w₁ C₁ R → Adm β w₂ C₂ R →
    ∀ z, S (fun x => w₁ x - w₂ x) z = S w₁ z - S w₂ z
  S_smul : ∀ {w : ℂ → Cn n} {β C R : ℝ}, Adm β w C R → ∀ (c : ℝ) z,
    S (fun x => c • w x) z = c • S w z
  S_shift : ∀ {w : ℂ → Cn n} {β C R : ℝ}, Adm β w C R → ∀ h z : ℂ,
    S (fun x => w (x + h)) z = S w (z + h)
  decay : ∀ {w : ℂ → Cn n} {β C R : ℝ}, Adm β w C R → ∃ K : ℝ, ∀ z : ℂ, 2 * R ≤ ‖z‖ →
    ‖T w z‖ ≤ K / ‖z‖ ∧ ‖S w z‖ ≤ K / ‖z‖ ^ 2
  l2 : ∀ d : ℂ → Cn n, ContDiff ℝ 1 d → HasCompactSupport d →
    ∫ z : ℂ, ‖pd 1 d z + Complex.I • pd Complex.I d z‖ ^ 2 =
      ∫ z : ℂ, ‖pd 1 d z - Complex.I • pd Complex.I d z‖ ^ 2

end ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth
end
