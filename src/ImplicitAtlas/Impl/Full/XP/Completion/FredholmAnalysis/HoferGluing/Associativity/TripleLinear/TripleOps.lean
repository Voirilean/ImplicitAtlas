import ImplicitAtlas.Specs.Full.EL.FloerGluingAssocSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.OrthoProjCont
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.TailEst
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.AdaptedNorm
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.ShiftComm
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.PieceOps

/-!
# Three-piece cut, glue, approximate right inverse `T₀`, and contraction error `E_Z`

For a smooth end-constant triple `D : SmoothTripleData T p q r s k δ`, constructs:
1. Fixed adapted models `P₁, P₂, P₃` and fixed Banach space `Z := P₁.Y × P₂.Y × P₃.Y`.
2. Smooth partition of unity `χ₁, χ₂, χ₃` and wide cutoffs `γ₁, γ₂, γ₃` for centers `c = F.c τ`.
3. Algebraic `CutY : Y_τ →ₗ[ℝ] Z`, `GlueY : Z →ₗ[ℝ] Y_τ` (`GlueY ∘ CutY = id`),
   continuous `PZ : Z →L[ℝ] Z` realizing `CutY ∘ GlueY`, algebraic approximate right inverse
   `T0 : Z →ₗ[ℝ] Aux D.n × F.W`, and continuous error `EZ : Z →L[ℝ] Z` satisfying:
   - `CutY (F.family.Ψ τ (stabilizedValue (F.path τ).val (F.M τ) (T0 u))) = PZ u + EZ u`,
   - `PZ (EZ u) = EZ u`,
   - `‖EZ‖ ≤ A.C_err * Real.exp (-δ * min g₁₂ g₂₃)`,
   - `gluedL2Norm (F.inner τ) (T0 u) ≤ A.C_D * ‖u‖`,
   where `A.C_err` and `A.C_D` depend ONLY on `D`.
-/

noncomputable section

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear

open MeasureTheory Filter Topology Set
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Full.AN (FloerTime)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open scoped unitInterval Manifold ContDiff ENNReal

section TripleCutoffs

/-- Partition of unity `χ₁, χ₂, χ₃` transitioning in width-1 intervals around `mid₁₂` and `mid₂₃`. -/
def chi1 (c : ℝ × ℝ × ℝ) (s : ℝ) : ℝ := stepUp ((c.1 + c.2.1) / 2 - 1 / 2) s
def chi3 (c : ℝ × ℝ × ℝ) (s : ℝ) : ℝ := stepDown ((c.2.1 + c.2.2) / 2 - 1 / 2) s
def chi2 (c : ℝ × ℝ × ℝ) (s : ℝ) : ℝ := 1 - chi1 c s - chi3 c s

/-- Wide cutoffs `γ₁, γ₂, γ₃` equal to `1` on `supp χᵢ` and transitioning halfway into the adjacent necks. -/
def gam1 (c : ℝ × ℝ × ℝ) (s : ℝ) : ℝ := stepUp (c.2.1 + (c.1 - c.2.1) / 4) s
def gam2 (c : ℝ × ℝ × ℝ) (s : ℝ) : ℝ :=
  stepUp (c.2.2 + (c.2.1 - c.2.2) / 4) s - stepUp (c.1 - (c.1 - c.2.1) / 4 - 1) s
def gam3 (c : ℝ × ℝ × ℝ) (s : ℝ) : ℝ := stepDown (c.2.1 - (c.2.1 - c.2.2) / 4 - 1) s

theorem contDiff_chi1 (c : ℝ × ℝ × ℝ) : ContDiff ℝ ∞ (chi1 c) := contDiff_stepUp _
theorem contDiff_chi3 (c : ℝ × ℝ × ℝ) : ContDiff ℝ ∞ (chi3 c) := contDiff_stepDown _
theorem contDiff_chi2 (c : ℝ × ℝ × ℝ) : ContDiff ℝ ∞ (chi2 c) :=
  (contDiff_const.sub (contDiff_chi1 c)).sub (contDiff_chi3 c)
theorem contDiff_gam1 (c : ℝ × ℝ × ℝ) : ContDiff ℝ ∞ (gam1 c) := contDiff_stepUp _
theorem contDiff_gam2 (c : ℝ × ℝ × ℝ) : ContDiff ℝ ∞ (gam2 c) :=
  (contDiff_stepUp _).sub (contDiff_stepUp _)
theorem contDiff_gam3 (c : ℝ × ℝ × ℝ) : ContDiff ℝ ∞ (gam3 c) := contDiff_stepDown _

theorem chi_sum_one (c : ℝ × ℝ × ℝ) (s : ℝ) : chi1 c s + chi2 c s + chi3 c s = 1 := by
  unfold chi2; ring

theorem chi1_zero_of_le (c : ℝ × ℝ × ℝ) {s : ℝ} (h : s ≤ (c.1 + c.2.1) / 2 - 1 / 2) :
    chi1 c s = 0 := stepUp_zero_of_le h

theorem chi1_one_of_le (c : ℝ × ℝ × ℝ) {s : ℝ} (h : (c.1 + c.2.1) / 2 + 1 / 2 ≤ s) :
    chi1 c s = 1 := stepUp_one_of_le (by linarith)

theorem chi3_one_of_le (c : ℝ × ℝ × ℝ) {s : ℝ} (h : s ≤ (c.2.1 + c.2.2) / 2 - 1 / 2) :
    chi3 c s = 1 := stepDown_one_of_le h

theorem chi3_zero_of_le (c : ℝ × ℝ × ℝ) {s : ℝ} (h : (c.2.1 + c.2.2) / 2 + 1 / 2 ≤ s) :
    chi3 c s = 0 := stepDown_zero_of_le (by linarith)

theorem chi2_zero_of_le (c : ℝ × ℝ × ℝ) {s : ℝ} (hgap : 2 ≤ c.1 - c.2.2)
    (h : s ≤ (c.2.1 + c.2.2) / 2 - 1 / 2) : chi2 c s = 0 := by
  unfold chi2
  rw [chi1_zero_of_le c (by linarith), chi3_one_of_le c h]; ring

theorem chi2_zero_of_ge (c : ℝ × ℝ × ℝ) {s : ℝ} (hgap : 2 ≤ c.1 - c.2.2)
    (h : (c.1 + c.2.1) / 2 + 1 / 2 ≤ s) : chi2 c s = 0 := by
  unfold chi2
  rw [chi1_one_of_le c h, chi3_zero_of_le c (by linarith)]; ring

theorem chi2_one_of_mem (c : ℝ × ℝ × ℝ) {s : ℝ}
    (h1 : (c.2.1 + c.2.2) / 2 + 1 / 2 ≤ s) (h2 : s ≤ (c.1 + c.2.1) / 2 - 1 / 2) :
    chi2 c s = 1 := by
  unfold chi2
  rw [chi1_zero_of_le c h2, chi3_zero_of_le c h1]; ring

theorem gam1_zero_of_le (c : ℝ × ℝ × ℝ) {s : ℝ} (h : s ≤ c.2.1 + (c.1 - c.2.1) / 4) :
    gam1 c s = 0 := stepUp_zero_of_le h

theorem gam1_one_of_le (c : ℝ × ℝ × ℝ) {s : ℝ} (h : c.2.1 + (c.1 - c.2.1) / 4 + 1 ≤ s) :
    gam1 c s = 1 := stepUp_one_of_le h

theorem gam2_zero_of_le (c : ℝ × ℝ × ℝ) {s : ℝ} (hgap₁₂ : 8 ≤ c.1 - c.2.1)
    (hgap₂₃ : 8 ≤ c.2.1 - c.2.2) (h : s ≤ c.2.2 + (c.2.1 - c.2.2) / 4) : gam2 c s = 0 := by
  unfold gam2
  rw [stepUp_zero_of_le h, stepUp_zero_of_le (by linarith)]; ring

theorem gam2_zero_of_ge (c : ℝ × ℝ × ℝ) {s : ℝ} (hgap₁₂ : 8 ≤ c.1 - c.2.1)
    (hgap₂₃ : 8 ≤ c.2.1 - c.2.2) (h : c.1 - (c.1 - c.2.1) / 4 ≤ s) : gam2 c s = 0 := by
  unfold gam2
  rw [stepUp_one_of_le (by linarith), stepUp_one_of_le (by linarith)]; ring

theorem gam2_one_of_mem (c : ℝ × ℝ × ℝ) {s : ℝ}
    (h1 : c.2.2 + (c.2.1 - c.2.2) / 4 + 1 ≤ s) (h2 : s ≤ c.1 - (c.1 - c.2.1) / 4 - 1) :
    gam2 c s = 1 := by
  unfold gam2
  rw [stepUp_one_of_le h1, stepUp_zero_of_le h2]; ring

theorem gam3_one_of_le (c : ℝ × ℝ × ℝ) {s : ℝ} (h : s ≤ c.2.1 - (c.2.1 - c.2.2) / 4 - 1) :
    gam3 c s = 1 := stepDown_one_of_le h

theorem gam3_zero_of_le (c : ℝ × ℝ × ℝ) {s : ℝ} (h : c.2.1 - (c.2.1 - c.2.2) / 4 ≤ s) :
    gam3 c s = 0 := stepDown_zero_of_le (by linarith)

theorem gam1_abs_le_one (c : ℝ × ℝ × ℝ) (s : ℝ) : |gam1 c s| ≤ 1 := by
  unfold gam1; rw [abs_of_nonneg (stepUp_nonneg _ _)]; exact stepUp_le_one _ _

theorem gam3_abs_le_one (c : ℝ × ℝ × ℝ) (s : ℝ) : |gam3 c s| ≤ 1 := by
  unfold gam3; rw [abs_of_nonneg (stepDown_nonneg _ _)]; exact stepDown_le_one _ _

theorem gam2_abs_le_one (c : ℝ × ℝ × ℝ) (hgap₁₂ : 8 ≤ c.1 - c.2.1) (hgap₂₃ : 8 ≤ c.2.1 - c.2.2)
    (s : ℝ) : |gam2 c s| ≤ 1 := by
  unfold gam2
  have h0 : 0 ≤ stepUp (c.2.2 + (c.2.1 - c.2.2) / 4) s - stepUp (c.1 - (c.1 - c.2.1) / 4 - 1) s := by
    by_cases hs : s ≤ c.1 - (c.1 - c.2.1) / 4 - 1
    · rw [stepUp_zero_of_le hs, sub_zero]; exact stepUp_nonneg _ _
    · rw [stepUp_one_of_le (by linarith)]; linarith [stepUp_le_one (c.1 - (c.1 - c.2.1) / 4 - 1) s]
  rw [abs_of_nonneg h0]
  linarith [stepUp_le_one (c.2.2 + (c.2.1 - c.2.2) / 4) s,
    stepUp_nonneg (c.1 - (c.1 - c.2.1) / 4 - 1) s]

end TripleCutoffs

section TripleAdaptedSetup

variable {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Fixed adapted Banach models and uniform constants depending ONLY on `D`. -/
structure TripleAdapted (D : SmoothTripleData T p q r s k δ) : Type 1 where
  P₁ : AdaptedPiece D.m₁ D.C₁ D.R₀ (D.m₁.src.choice.tube true) D.A_q
  P₂ : AdaptedPiece D.m₂ D.C₂ D.R₀ D.A_q D.A_r
  P₃ : AdaptedPiece D.m₃ D.C₃ D.R₀ D.A_r (D.m₃.src.choice.tube false)
  C₂₁ : ℝ
  C₁₂ : ℝ
  C₃₂ : ℝ
  C₂₃ : ℝ
  C₂₁_nn : 0 ≤ C₂₁
  C₁₂_nn : 0 ≤ C₁₂
  C₃₂_nn : 0 ≤ C₃₂
  C₂₃_nn : 0 ≤ C₂₃
  hComm₂₁ : ∀ (g u v B : ℝ), 0 ≤ B → (D.R₀ : ℝ) + 2 ≤ u → u ≤ v → (D.R₀ : ℝ) + 2 ≤ 2 * g - v →
    ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ →
      (∀ t : ℝ, t < u ∨ v < t → deriv φ t = 0) →
      (∀ r ≤ k - 1, ∀ t : ℝ, |iteratedDeriv r (deriv φ) t| ≤ B) →
      ∃ op : P₁.W →L[ℝ] P₂.Y,
        ‖op‖ ≤ C₂₁ * ((k : ℝ) * ((2 : ℝ) ^ (k - 1) * B) * Real.exp (2 * δ * (v - g))) ∧
        ∀ w ξ, P₁.ms.rel w ξ →
          P₂.mt.rel (op w) (commForm D.m₂.stage.includeData.1.raw φ (fun y => ξ (y - !₂[0, 2 * g])))
  hComm₁₂ : ∀ (g u v B : ℝ), 0 ≤ B → (D.R₀ : ℝ) + 2 ≤ u → u ≤ v → (D.R₀ : ℝ) + 2 ≤ 2 * g - v →
    ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ →
      (∀ t : ℝ, -t < u ∨ v < -t → deriv φ t = 0) →
      (∀ r ≤ k - 1, ∀ t : ℝ, |iteratedDeriv r (deriv φ) t| ≤ B) →
      ∃ op : P₂.W →L[ℝ] P₁.Y,
        ‖op‖ ≤ C₁₂ * ((k : ℝ) * ((2 : ℝ) ^ (k - 1) * B) * Real.exp (2 * δ * (v - g))) ∧
        ∀ w ξ, P₂.ms.rel w ξ →
          P₁.mt.rel (op w) (commForm D.m₁.stage.includeData.1.raw φ (fun y => ξ (y - !₂[0, -(2 * g)])))
  hComm₃₂ : ∀ (g u v B : ℝ), 0 ≤ B → (D.R₀ : ℝ) + 2 ≤ u → u ≤ v → (D.R₀ : ℝ) + 2 ≤ 2 * g - v →
    ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ →
      (∀ t : ℝ, t < u ∨ v < t → deriv φ t = 0) →
      (∀ r ≤ k - 1, ∀ t : ℝ, |iteratedDeriv r (deriv φ) t| ≤ B) →
      ∃ op : P₂.W →L[ℝ] P₃.Y,
        ‖op‖ ≤ C₃₂ * ((k : ℝ) * ((2 : ℝ) ^ (k - 1) * B) * Real.exp (2 * δ * (v - g))) ∧
        ∀ w ξ, P₂.ms.rel w ξ →
          P₃.mt.rel (op w) (commForm D.m₃.stage.includeData.1.raw φ (fun y => ξ (y - !₂[0, 2 * g])))
  hComm₂₃ : ∀ (g u v B : ℝ), 0 ≤ B → (D.R₀ : ℝ) + 2 ≤ u → u ≤ v → (D.R₀ : ℝ) + 2 ≤ 2 * g - v →
    ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ →
      (∀ t : ℝ, -t < u ∨ v < -t → deriv φ t = 0) →
      (∀ r ≤ k - 1, ∀ t : ℝ, |iteratedDeriv r (deriv φ) t| ≤ B) →
      ∃ op : P₃.W →L[ℝ] P₂.Y,
        ‖op‖ ≤ C₂₃ * ((k : ℝ) * ((2 : ℝ) ^ (k - 1) * B) * Real.exp (2 * δ * (v - g))) ∧
        ∀ w ξ, P₃.ms.rel w ξ →
          P₂.mt.rel (op w) (commForm D.m₂.stage.includeData.1.raw φ (fun y => ξ (y - !₂[0, -(2 * g)])))
  B_d : ℝ
  B_d_nn : 0 ≤ B_d
  hB_d : ∀ a : ℝ, ∀ r ≤ k - 1, ∀ t : ℝ, |iteratedDeriv r (deriv (stepUp a)) t| ≤ B_d

namespace TripleAdapted

variable {D : SmoothTripleData T p q r s k δ} (A : TripleAdapted D)

/-- The fixed product Banach space `P₁.Y × P₂.Y × P₃.Y`. -/
abbrev Z : Type := A.P₁.Y × A.P₂.Y × A.P₃.Y

/-- Uniform contraction constant for `‖E_Z‖ ≤ C_err * exp (-δ * min g₁₂ g₂₃)`. -/
def C_err : ℝ :=
  (A.C₁₂ * ‖A.P₂.Q‖ + A.C₂₁ * ‖A.P₁.Q‖ + A.C₂₃ * ‖A.P₃.Q‖ + A.C₃₂ * ‖A.P₂.Q‖) *
    ((k : ℝ) * ((2 : ℝ) ^ (k - 1) * A.B_d) * Real.exp (2 * δ))

theorem C_err_nonneg : 0 ≤ A.C_err := by
  unfold C_err
  have h1 : 0 ≤ A.C₁₂ * ‖A.P₂.Q‖ + A.C₂₁ * ‖A.P₁.Q‖ + A.C₂₃ * ‖A.P₃.Q‖ + A.C₃₂ * ‖A.P₂.Q‖ :=
    add_nonneg (add_nonneg (add_nonneg (mul_nonneg A.C₁₂_nn (norm_nonneg _))
      (mul_nonneg A.C₂₁_nn (norm_nonneg _))) (mul_nonneg A.C₂₃_nn (norm_nonneg _)))
      (mul_nonneg A.C₃₂_nn (norm_nonneg _))
  have h2 : 0 ≤ (k : ℝ) * ((2 : ℝ) ^ (k - 1) * A.B_d) * Real.exp (2 * δ) := by
    have := A.B_d_nn; positivity
  exact mul_nonneg h1 h2

/-- Uniform `L²` bound constant for `gluedL2Norm (F.inner τ) (T0 u) ≤ C_D * ‖u‖`. -/
def C_D : ℝ :=
  Real.sqrt
    (((D.C₁.n : ℝ) + 3 * A.P₁.C_L2) * ‖A.P₁.Q‖ ^ 2 +
     ((D.C₂.n : ℝ) + 3 * A.P₂.C_L2) * ‖A.P₂.Q‖ ^ 2 +
     ((D.C₃.n : ℝ) + 3 * A.P₃.C_L2) * ‖A.P₃.Q‖ ^ 2)

theorem C_D_nonneg : 0 ≤ A.C_D := Real.sqrt_nonneg _

end TripleAdapted

private theorem end_HJ_match_12 (D : SmoothTripleData T p q r s k δ) :
    ∀ s₁ s₂ : ℝ, (D.R₀ : ℝ) < -s₁ → (D.R₀ : ℝ) < s₂ →
      D.m₂.stage.path.H s₂ = D.m₁.stage.path.H s₁ ∧
      D.m₂.stage.path.J s₂ = D.m₁.stage.path.J s₁ := by
  intro s₁ s₂ h1 h2
  have h1R : s₁ ≤ -(D.m₁.R : ℝ) := by
    have hR : (D.m₁.R : ℝ) ≤ D.R₀ := by exact_mod_cast D.hR₁
    linarith
  have h2R : (D.m₂.R : ℝ) ≤ s₂ := by
    have hR : (D.m₂.R : ℝ) ≤ D.R₀ := by exact_mod_cast D.hR₂
    linarith
  have hL := D.m₁.stage.left s₁ h1R
  have hR := D.m₂.stage.right s₂ h2R
  exact ⟨by rw [hR.1, hL.1], by rw [hR.2, hL.2, D.h₁₂]⟩

private theorem end_HJ_match_23 (D : SmoothTripleData T p q r s k δ) :
    ∀ s₁ s₂ : ℝ, (D.R₀ : ℝ) < -s₁ → (D.R₀ : ℝ) < s₂ →
      D.m₃.stage.path.H s₂ = D.m₂.stage.path.H s₁ ∧
      D.m₃.stage.path.J s₂ = D.m₂.stage.path.J s₁ := by
  intro s₁ s₂ h1 h2
  have h1R : s₁ ≤ -(D.m₂.R : ℝ) := by
    have hR : (D.m₂.R : ℝ) ≤ D.R₀ := by exact_mod_cast D.hR₂
    linarith
  have h2R : (D.m₃.R : ℝ) ≤ s₂ := by
    have hR : (D.m₃.R : ℝ) ≤ D.R₀ := by exact_mod_cast D.hR₃
    linarith
  have hL := D.m₂.stage.left s₁ h1R
  have hR := D.m₃.stage.right s₂ h2R
  exact ⟨by rw [hR.1, hL.1], by rw [hR.2, hL.2, D.h₂₃]⟩

/-- Construct `TripleAdapted D` for any smooth end-constant triple `D`. -/
def mkTripleAdapted (D : SmoothTripleData T p q r s k δ) : TripleAdapted D := by
  let P₁ := mkAdaptedPiece D.m₁ D.C₁ D.R₀ D.hR₁ D.hSmooth₁ (D.m₁.src.choice.tube true) D.A_q
  let P₂ := mkAdaptedPiece D.m₂ D.C₂ D.R₀ D.hR₂ D.hSmooth₂ D.A_q D.A_r
  let P₃ := mkAdaptedPiece D.m₃ D.C₃ D.R₀ D.hR₃ D.hSmooth₃ D.A_r (D.m₃.src.choice.tube false)
  have h21 := exists_crossCommWY_const D.m₁ D.C₁ D.m₂ D.C₂ D.R₀ P₁ P₂ D.hSmooth₁ D.hSmooth₂ true
    rfl (by show HEq (P₁.c.tube false) (P₂.c.tube true); rw [P₁.tube_false, P₂.tube_true])
    (fun s₁ s₂ h1 h2 => end_HJ_match_12 D s₁ s₂
      (by simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] using h1)
      (by simpa only [↓reduceIte] using h2))
  have h12 := exists_crossCommWY_const D.m₂ D.C₂ D.m₁ D.C₁ D.R₀ P₂ P₁ D.hSmooth₂ D.hSmooth₁ false
    rfl (by show HEq (P₂.c.tube true) (P₁.c.tube false); rw [P₂.tube_true, P₁.tube_false])
    (fun s₁ s₂ h1 h2 => by
      have h := end_HJ_match_12 D s₂ s₁
        (by simpa only [Bool.false_eq_true, ↓reduceIte] using h2)
        (by simpa only [Bool.not_false, ↓reduceIte] using h1)
      exact ⟨h.1.symm, h.2.symm⟩)
  have h32 := exists_crossCommWY_const D.m₂ D.C₂ D.m₃ D.C₃ D.R₀ P₂ P₃ D.hSmooth₂ D.hSmooth₃ true
    rfl (by show HEq (P₂.c.tube false) (P₃.c.tube true); rw [P₂.tube_false, P₃.tube_true])
    (fun s₁ s₂ h1 h2 => end_HJ_match_23 D s₁ s₂
      (by simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] using h1)
      (by simpa only [↓reduceIte] using h2))
  have h23 := exists_crossCommWY_const D.m₃ D.C₃ D.m₂ D.C₂ D.R₀ P₃ P₂ D.hSmooth₃ D.hSmooth₂ false
    rfl (by show HEq (P₃.c.tube true) (P₂.c.tube false); rw [P₃.tube_true, P₂.tube_false])
    (fun s₁ s₂ h1 h2 => by
      have h := end_HJ_match_23 D s₂ s₁
        (by simpa only [Bool.false_eq_true, ↓reduceIte] using h2)
        (by simpa only [Bool.not_false, ↓reduceIte] using h1)
      exact ⟨h.1.symm, h.2.symm⟩)
  have hBd := exists_deriv_stepUp_bound (k - 1)
  exact
    { P₁ := P₁, P₂ := P₂, P₃ := P₃
      C₂₁ := Classical.choose h21, C₁₂ := Classical.choose h12,
      C₃₂ := Classical.choose h32, C₂₃ := Classical.choose h23,
      C₂₁_nn := (Classical.choose_spec h21).1, C₁₂_nn := (Classical.choose_spec h12).1,
      C₃₂_nn := (Classical.choose_spec h32).1, C₂₃_nn := (Classical.choose_spec h23).1,
      hComm₂₁ := fun g u v B hB hu huv hv φ hφ hsupp hφB =>
        (Classical.choose_spec h21).2 g u v B hB hu huv hv φ hφ
          (fun t ht => hsupp t (by simpa only [↓reduceIte] using ht)) hφB,
      hComm₁₂ := fun g u v B hB hu huv hv φ hφ hsupp hφB =>
        (Classical.choose_spec h12).2 g u v B hB hu huv hv φ hφ
          (fun t ht => hsupp t (by simpa only [Bool.false_eq_true, ↓reduceIte] using ht)) hφB,
      hComm₃₂ := fun g u v B hB hu huv hv φ hφ hsupp hφB =>
        (Classical.choose_spec h32).2 g u v B hB hu huv hv φ hφ
          (fun t ht => hsupp t (by simpa only [↓reduceIte] using ht)) hφB,
      hComm₂₃ := fun g u v B hB hu huv hv φ hφ hsupp hφB =>
        (Classical.choose_spec h23).2 g u v B hB hu huv hv φ hφ
          (fun t ht => hsupp t (by simpa only [Bool.false_eq_true, ↓reduceIte] using ht)) hφB,
      B_d := Classical.choose hBd, B_d_nn := (Classical.choose_spec hBd).1,
      hB_d := (Classical.choose_spec hBd).2 }

end TripleAdaptedSetup

section TripleOperators

variable {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
  {D : SmoothTripleData T p q r s k δ} {L₁ L₂ L'₂ L'₁ : ℝ}
  {gL : LeftIteratedGluing D L₁ L₂} {gR : RightIteratedGluing D L'₂ L'₁}

scoped instance instNormedFamilyYs
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L₁ L₂ L'₂ L'₁ : ℝ}
    {gL : LeftIteratedGluing D L₁ L₂} {gR : RightIteratedGluing D L'₂ L'₁}
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR) (τ : Interval) :
    NormedAddCommGroup (F.family.Ys τ) := F.family.normedYs τ

scoped instance instSpaceFamilyYs
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L₁ L₂ L'₂ L'₁ : ℝ}
    {gL : LeftIteratedGluing D L₁ L₂} {gR : RightIteratedGluing D L'₂ L'₁}
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR) (τ : Interval) :
    NormedSpace ℝ (F.family.Ys τ) := F.family.spaceYs τ

scoped instance instNormedFamilyWs
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L₁ L₂ L'₂ L'₁ : ℝ}
    {gL : LeftIteratedGluing D L₁ L₂} {gR : RightIteratedGluing D L'₂ L'₁}
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR) (τ : Interval) :
    NormedAddCommGroup (F.family.Ws τ) := F.family.normedWs τ

scoped instance instSpaceFamilyWs
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L₁ L₂ L'₂ L'₁ : ℝ}
    {gL : LeftIteratedGluing D L₁ L₂} {gR : RightIteratedGluing D L'₂ L'₁}
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR) (τ : Interval) :
    NormedSpace ℝ (F.family.Ws τ) := F.family.spaceWs τ

/-- Type-normalizing view of a `FloerForms X` with `X.target = T` as `PlaneCoord → PlaneCoord →L[ℝ] T.E`. -/
private def toForm (T : FloerTarget) (η : PlaneCoord → PlaneCoord →L[ℝ] T.E) :
    PlaneCoord → PlaneCoord →L[ℝ] T.E := η

/-- Derivative of a pointwise negated real function. -/
private theorem deriv_neg_fun (f : ℝ → ℝ) (x : ℝ) : deriv (fun s => -f s) x = -deriv f x := by
  by_cases hd : DifferentiableAt ℝ f x
  · exact hd.hasDerivAt.neg.deriv
  · rw [deriv_zero_of_not_differentiableAt hd, neg_zero]
    exact deriv_zero_of_not_differentiableAt fun h => hd (by simpa using h.neg)

/-- Bundled triple cut/glue/approximate-inverse/error operators at a single parameter `τ`. -/
structure TripleLinearOps (A : TripleAdapted D)
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR) (τ : Interval) : Type 1 where
  CutY : F.family.Ys τ →ₗ[ℝ] A.Z
  GlueY : A.Z →ₗ[ℝ] F.family.Ys τ
  glue_cut : ∀ y, GlueY (CutY y) = y
  PZ : A.Z →L[ℝ] A.Z
  PZ_eq : ∀ u, PZ u = CutY (GlueY u)
  T0 : A.Z →ₗ[ℝ] Aux D.n × F.W
  EZ : A.Z →L[ℝ] A.Z
  EZ_range : ∀ u, PZ (EZ u) = EZ u
  cut_apply_T0 : ∀ u,
    CutY (F.family.Ψ τ (stabilizedValue (F.path τ).val (F.M τ).toLinearMap (T0 u))) =
      PZ u + EZ u
  EZ_norm_le : ‖EZ‖ ≤ A.C_err * Real.exp (-δ * min (((F.c τ).1 - (F.c τ).2.1) / 2)
    (((F.c τ).2.1 - (F.c τ).2.2) / 2))
  T0_l2_le : ∀ u, gluedL2Norm (F.inner τ) (T0 u) ≤ A.C_D * ‖u‖
  CutY_rep : ∀ y η, (F.family.tgt τ).rel y η →
    A.P₁.mt.rel (CutY y).1 (fun z => chi1 (F.c τ) (z 1 + (F.c τ).1) • η (z + !₂[0, (F.c τ).1])) ∧
    A.P₂.mt.rel (CutY y).2.1 (fun z => chi2 (F.c τ) (z 1 + (F.c τ).2.1) • η (z + !₂[0, (F.c τ).2.1])) ∧
    A.P₃.mt.rel (CutY y).2.2 (fun z => chi3 (F.c τ) (z 1 + (F.c τ).2.2) • η (z + !₂[0, (F.c τ).2.2]))

/-- Helper: pointwise 3-term quadratic bound for any symmetric positive-semidefinite form. -/
private theorem three_sum_quad_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hsymm : ∀ u v, g u v = g v u) (hnn : ∀ u, 0 ≤ g u u)
    (v₁ v₂ v₃ : E) :
    g (v₁ + v₂ + v₃) (v₁ + v₂ + v₃) ≤ 3 * (g v₁ v₁ + g v₂ v₂ + g v₃ v₃) := by
  have h12 : 0 ≤ g (v₁ - v₂) (v₁ - v₂) := hnn _
  have h23 : 0 ≤ g (v₂ - v₃) (v₂ - v₃) := hnn _
  have h31 : 0 ≤ g (v₃ - v₁) (v₃ - v₁) := hnn _
  have hexp : ∀ a b, g (a - b) (a - b) = g a a + g b b - 2 * g a b := fun a b => by
    simp only [map_sub, LinearMap.sub_apply, hsymm b a]; ring
  rw [hexp] at h12 h23 h31
  have hsum : g (v₁ + v₂ + v₃) (v₁ + v₂ + v₃) =
      g v₁ v₁ + g v₂ v₂ + g v₃ v₃ + 2 * g v₁ v₂ + 2 * g v₂ v₃ + 2 * g v₃ v₁ := by
    simp only [map_add, LinearMap.add_apply, hsymm v₂ v₁, hsymm v₃ v₂, hsymm v₁ v₃]; ring
  linarith

/-- Helper: a.e. equality of representatives in a `FloerTargetModel`. -/
private theorem target_rel_ae_eq {x : FloerOperatorDatum} {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (mt : FloerTargetModel x Y) {y : Y} {η₁ η₂ : FloerForms x.raw}
    (h1 : mt.rel y η₁) (h2 : mt.rel y η₂) : AEEqOnPlane η₁ η₂ := by
  have hdiff := mt.isRealization.rel_add y (-y) η₁ (-η₂) h1
    (by simpa using mt.isRealization.rel_smul (-1) y η₂ h2)
  rw [add_neg_cancel] at hdiff
  have h0 : mt.choice.targetNorm (η₁ + -η₂) = 0 := by
    rw [← mt.isRealization.norm_rep 0 (η₁ + -η₂) hdiff, norm_zero]
  have hmem := mt.isRealization.rep_mem 0 (η₁ + -η₂) hdiff
  have hd0 : ∀ d : Fin 2, ∀ᵐ z : PlaneCoord, (η₁ + -η₂) z (planeDir d) = 0 := fun d => by
    have hal : mt.choice.alongNorm (x.raw.k - 1) x.raw.δ (fun z => (η₁ + -η₂) z (planeDir d)) = 0 := by
      have hle : mt.choice.alongNorm (x.raw.k - 1) x.raw.δ (fun z => (η₁ + -η₂) z (planeDir d)) ≤
          mt.choice.targetNorm (η₁ + -η₂) :=
        Finset.single_le_sum (f := fun d' : Fin 2 =>
            mt.choice.alongNorm (x.raw.k - 1) x.raw.δ (fun z => (η₁ + -η₂) z (planeDir d')))
          (fun _ _ => alongNorm_nonneg _ _ _ _) (Finset.mem_univ d)
      exact le_antisymm (hle.trans_eq h0) (alongNorm_nonneg _ _ _ _)
    exact ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.ae_zero_of_alongNorm
      mt.choice (x.raw.k - 1)
      (by filter_upwards [hmem.1] with z hz
          change (η₁ + -η₂) (z + planeDir 0) (planeDir d) = (η₁ + -η₂) z (planeDir d)
          rw [hz])
      (hmem.2.2 d).1 (hmem.2.2 d).2 hal
  filter_upwards [hd0 0, hd0 1] with z h0z h1z
  have heq0 : η₁ z (planeDir 0) = η₂ z (planeDir 0) :=
    sub_eq_zero.mp (by
      simpa only [Pi.add_apply, Pi.neg_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.neg_apply, sub_eq_add_neg] using h0z)
  have heq1 : η₁ z (planeDir 1) = η₂ z (planeDir 1) :=
    sub_eq_zero.mp (by
      simpa only [Pi.add_apply, Pi.neg_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.neg_apply, sub_eq_add_neg] using h1z)
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = v 0 • planeDir 0 + v 1 • planeDir 1 := by
    ext j; fin_cases j <;> simp [planeDir]
  rw [hv]; simp only [map_add, _root_.map_smul, heq0, heq1]

/-- Helper: a.e. equality of representatives in a `FloerSourceModel`. -/
private theorem source_rel_ae_eq {x : FloerOperatorDatum} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ms : FloerSourceModel x W) {w : W} {ξ₁ ξ₂ : FloerAlong x.raw}
    (h1 : ms.rel w ξ₁) (h2 : ms.rel w ξ₂) : AEEqOnPlane ξ₁ ξ₂ := by
  have hdiff := ms.isRealization.rel_add w (-w) ξ₁ (-ξ₂) h1
    (by simpa using ms.isRealization.rel_smul (-1) w ξ₂ h2)
  rw [add_neg_cancel] at hdiff
  have h0 : ms.choice.sourceNorm (ξ₁ + -ξ₂) = 0 := by
    rw [← ms.isRealization.norm_rep 0 (ξ₁ + -ξ₂) hdiff, norm_zero]
  have hmem := ms.isRealization.rep_mem 0 (ξ₁ + -ξ₂) hdiff
  have hd := ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.ae_zero_of_alongNorm
    ms.choice x.raw.k hmem.1 hmem.2.1 hmem.2.2 h0
  filter_upwards [hd] with z hz
  exact sub_eq_zero.mp (by simpa only [Pi.add_apply, Pi.neg_apply, sub_eq_add_neg] using hz)

/-- Helper: construct a linear map from a target/source model to a target/source model from a
representative-level linear rule. -/
private def mkLinearFromRep
    {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {α₁ α₂ : Type} [AddCommGroup α₁] [Module ℝ α₁] [AddCommGroup α₂] [Module ℝ α₂]
    {carr₁ : Set (PlaneCoord → α₁)} {norm₁ : (PlaneCoord → α₁) → ℝ}
    {rel₁ : E₁ → (PlaneCoord → α₁) → Prop}
    {carr₂ : Set (PlaneCoord → α₂)} {norm₂ : (PlaneCoord → α₂) → ℝ}
    {rel₂ : E₂ → (PlaneCoord → α₂) → Prop}
    (hR₁ : IsClassRealization E₁ rel₁ carr₁ norm₁)
    (hR₂ : IsClassRealization E₂ rel₂ carr₂ norm₂)
    (ae₂ : ∀ u f g, rel₂ u f → AEEqOnPlane f g → g ∈ carr₂ → rel₂ u g)
    (opRep : (PlaneCoord → α₁) → (PlaneCoord → α₂))
    (hadd : ∀ f g, opRep (f + g) = opRep f + opRep g)
    (hsmul : ∀ (r : ℝ) f, opRep (r • f) = r • opRep f)
    (hmem : ∀ f ∈ carr₁, opRep f ∈ carr₂)
    (hae : ∀ v f g, rel₁ v f → rel₁ v g → AEEqOnPlane (opRep f) (opRep g)) :
    {L : E₁ →ₗ[ℝ] E₂ // ∀ v f, rel₁ v f → rel₂ (L v) (opRep f)} := by
  have hex : ∀ v : E₁, ∃ u : E₂, ∀ f, rel₁ v f → rel₂ u (opRep f) := by
    intro v
    obtain ⟨f₀, hf₀⟩ := hR₁.exists_rep v
    obtain ⟨u, hu⟩ := hR₂.surj (opRep f₀) (hmem f₀ (hR₁.rep_mem v f₀ hf₀))
    exact ⟨u, fun f hf => ae₂ u (opRep f₀) (opRep f) hu (hae v f₀ f hf₀ hf)
      (hmem f (hR₁.rep_mem v f hf))⟩
  let toFun : E₁ → E₂ := fun v => Classical.choose (hex v)
  have hrel : ∀ v f, rel₁ v f → rel₂ (toFun v) (opRep f) :=
    fun v f hf => Classical.choose_spec (hex v) f hf
  refine ⟨{ toFun := toFun
            map_add' := fun v₁ v₂ => by
              obtain ⟨f₁, hf₁⟩ := hR₁.exists_rep v₁
              obtain ⟨f₂, hf₂⟩ := hR₁.exists_rep v₂
              have hsum := hrel (v₁ + v₂) (f₁ + f₂) (hR₁.rel_add v₁ v₂ f₁ f₂ hf₁ hf₂)
              rw [hadd] at hsum
              exact hR₂.unique _ _ _ hsum (hR₂.rel_add _ _ _ _ (hrel v₁ f₁ hf₁) (hrel v₂ f₂ hf₂))
            map_smul' := fun r v => by
              obtain ⟨f, hf⟩ := hR₁.exists_rep v
              have hsm := hrel (r • v) (r • f) (hR₁.rel_smul r v f hf)
              rw [hsmul] at hsm
              exact hR₂.unique _ _ _ hsm (hR₂.rel_smul r _ _ (hrel v f hf)) }, hrel⟩

private theorem gam1_tsupport_subset (c : ℝ × ℝ × ℝ) {R₀ : ℕ}
    (hg₁₂ : 2 * (R₀ : ℝ) + 16 ≤ (c.1 - c.2.1) / 2) :
    tsupport (gam1 c) ⊆ Set.Ioi (c.2.1 + (R₀ : ℝ) + 1) := by
  set g₁₂ : ℝ := (c.1 - c.2.1) / 2
  have hsub : Function.support (gam1 c) ⊆ Set.Ici (c.2.1 + g₁₂ / 2) := by
    intro t ht; by_contra hnot
    have hlt : t < c.2.1 + g₁₂ / 2 := not_le.mp (by simpa only [Set.mem_Ici] using hnot)
    exact ht (gam1_zero_of_le c (by dsimp only [g₁₂] at hlt; linarith))
  exact (closure_minimal hsub isClosed_Ici).trans fun t ht => by
    have ht' : c.2.1 + g₁₂ / 2 ≤ t := by simpa only [Set.mem_Ici] using ht
    change c.2.1 + (R₀ : ℝ) + 1 < t
    linarith [Nat.cast_nonneg (α := ℝ) R₀]

private theorem gam2_tsupport_subset (c : ℝ × ℝ × ℝ) {R₀ : ℕ}
    (hg₁₂ : 2 * (R₀ : ℝ) + 16 ≤ (c.1 - c.2.1) / 2)
    (hg₂₃ : 2 * (R₀ : ℝ) + 16 ≤ (c.2.1 - c.2.2) / 2) :
    tsupport (gam2 c) ⊆ Set.Ioo (c.2.2 + (R₀ : ℝ) + 1) (c.1 - (R₀ : ℝ) - 1) := by
  set g₁₂ : ℝ := (c.1 - c.2.1) / 2
  set g₂₃ : ℝ := (c.2.1 - c.2.2) / 2
  have hgap₁₂_8 : 8 ≤ c.1 - c.2.1 := by dsimp only [g₁₂] at hg₁₂; linarith [Nat.cast_nonneg (α := ℝ) R₀]
  have hgap₂₃_8 : 8 ≤ c.2.1 - c.2.2 := by dsimp only [g₂₃] at hg₂₃; linarith [Nat.cast_nonneg (α := ℝ) R₀]
  have hsub : Function.support (gam2 c) ⊆ Set.Icc (c.2.2 + g₂₃ / 2) (c.1 - g₁₂ / 2) := by
    intro t ht; by_contra hnot
    by_cases h1 : t < c.2.2 + g₂₃ / 2
    · exact ht (gam2_zero_of_le c hgap₁₂_8 hgap₂₃_8 (by dsimp only [g₂₃] at h1; linarith))
    · have h2 : c.1 - g₁₂ / 2 < t := by
        by_contra h2; exact hnot ⟨le_of_not_lt h1, le_of_not_lt h2⟩
      exact ht (gam2_zero_of_ge c hgap₁₂_8 hgap₂₃_8 (by dsimp only [g₁₂] at h2; linarith))
  exact (closure_minimal hsub isClosed_Icc).trans fun t ht => by
    have ht' : c.2.2 + g₂₃ / 2 ≤ t ∧ t ≤ c.1 - g₁₂ / 2 := by simpa only [Set.mem_Icc] using ht
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) R₀], by linarith [Nat.cast_nonneg (α := ℝ) R₀]⟩

private theorem gam3_tsupport_subset (c : ℝ × ℝ × ℝ) {R₀ : ℕ}
    (hg₂₃ : 2 * (R₀ : ℝ) + 16 ≤ (c.2.1 - c.2.2) / 2) :
    tsupport (gam3 c) ⊆ Set.Iio (c.2.1 - (R₀ : ℝ) - 1) := by
  set g₂₃ : ℝ := (c.2.1 - c.2.2) / 2
  have hsub : Function.support (gam3 c) ⊆ Set.Iic (c.2.1 - g₂₃ / 2) := by
    intro t ht; by_contra hnot
    have hgt : c.2.1 - g₂₃ / 2 < t := not_le.mp (by simpa only [Set.mem_Iic] using hnot)
    exact ht (gam3_zero_of_le c (by dsimp only [g₂₃] at hgt; linarith))
  exact (closure_minimal hsub isClosed_Iic).trans fun t ht => by
    have ht' : t ≤ c.2.1 - g₂₃ / 2 := by simpa only [Set.mem_Iic] using ht
    change t < c.2.1 - (R₀ : ℝ) - 1
    linarith [Nat.cast_nonneg (α := ℝ) R₀]

/-- Piece 1 target cut operator `Y_τ →ₗ[ℝ] P₁.Y`. -/
private def mkTripleCutY₁ (A : TripleAdapted D)
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR) (τ : Interval)
    (hg₁₂ : 2 * (D.R₀ : ℝ) + 16 ≤ ((F.c τ).1 - (F.c τ).2.1) / 2)
    (hg₂₃ : 2 * (D.R₀ : ℝ) + 16 ≤ ((F.c τ).2.1 - (F.c τ).2.2) / 2) :
    letI := F.family.normedYs τ; letI := F.family.spaceYs τ
    {L : F.family.Ys τ →ₗ[ℝ] A.P₁.Y //
      ∀ y η, (F.family.tgt τ).rel y η →
        A.P₁.mt.rel (L y) (fun z => chi1 (F.c τ) (z 1 + (F.c τ).1) • η (z + !₂[0, (F.c τ).1]))} := by
  letI := F.family.normedYs τ
  letI := F.family.spaceYs τ
  set c := F.c τ
  set g₁₂ : ℝ := (c.1 - c.2.1) / 2
  have hgap₁₂ : 2 * ((D.R₀ : ℝ) + 2) ≤ c.1 - c.2.1 := by dsimp only [g₁₂] at hg₁₂; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have hgap₂₃ : 2 * ((D.R₀ : ℝ) + 2) ≤ c.2.1 - c.2.2 := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  let xτ := (F.family.stage τ).includeData.1
  let x₁ := D.m₁.stage.includeData.1
  have hδτ : xτ.raw.δ = δ := F.weight_const τ
  have hk6 : 6 ≤ k := x₁.raw.small.1
  have hk4 : 4 ≤ k - 1 := by omega
  have hAg₁ := triple_agrees_piece1 F τ hgap₁₂ hgap₂₃
  let ψ₁ : ℝ → ℝ := fun t => chi1 c (t + c.1)
  have hψ₁_cd : ContDiff ℝ ∞ ψ₁ := (contDiff_chi1 c).comp (contDiff_id.add contDiff_const)
  let I₁ : Set ℝ := Set.Ioi (-2 * g₁₂ + (D.R₀ : ℝ) + 1)
  have hI₁_supp : tsupport ψ₁ ⊆ I₁ := by
    have hsub : Function.support ψ₁ ⊆ Set.Ici (-g₁₂ - 1 / 2) := by
      intro t ht; by_contra hnot
      have hlt : t < -g₁₂ - 1 / 2 := not_le.mp (by simpa only [Set.mem_Ici] using hnot)
      exact ht (chi1_zero_of_le c (by dsimp only [g₁₂] at hlt; linarith))
    exact (closure_minimal hsub isClosed_Ici).trans fun t ht => by
      have ht' : -g₁₂ - 1 / 2 ≤ t := by simpa only [Set.mem_Ici] using ht
      change -2 * g₁₂ + (D.R₀ : ℝ) + 1 < t; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have hAg₁' : ∀ t ∈ I₁,
      x₁.raw.path.H t = xτ.raw.path.H (t + c.1) ∧
      x₁.raw.path.J t = xτ.raw.path.J (t + c.1) ∧
      ∀ s₀ : FloerTime, x₁.raw.map.u (s₀, t) = xτ.raw.map.u (s₀, t + c.1) := fun t ht => by
    have h := hAg₁ (t + c.1) (by
      change -2 * g₁₂ + (D.R₀ : ℝ) + 1 < t at ht
      dsimp only [g₁₂] at ht; linarith)
    rw [add_sub_cancel_right] at h
    exact ⟨h.1.symm, h.2.1.symm, fun s₀ => (h.2.2 s₀).symm⟩
  refine mkLinearFromRep (F.family.tgt τ).isRealization A.P₁.mt.isRealization A.P₁.mt.ae_rep
    (fun η z => ψ₁ (z 1) • η (z + !₂[0, c.1]))
    (fun f g => by funext z; exact smul_add _ _ _)
    (fun a f => by funext z; exact smul_comm (ψ₁ (z 1)) a (f (z + !₂[0, c.1])))
    (fun η hη => ?_)
    (fun y f g hf hg => by
      have hae := target_rel_ae_eq (F.family.tgt τ) hf hg
      have hsh := (measurePreserving_add_right volume !₂[0, c.1]).quasiMeasurePreserving.ae hae
      filter_upwards [hsh] with z hz; simp only [hz])
  have hper : IsPeriodicAE (fun z => ψ₁ (z 1) • η (z + !₂[0, c.1])) := by
    have hsh := (measurePreserving_add_right volume !₂[0, c.1]).quasiMeasurePreserving.ae hη.1
    filter_upwards [hsh] with z hz
    have h1 : (z + planeDir 0) 1 = z 1 := by simp [planeDir]
    have hcomm : z + planeDir 0 + !₂[0, c.1] = (z + !₂[0, c.1]) + planeDir 0 := by abel
    simp only [h1, hcomm, hz]
  have hanti : AntiLinearForm x₁.raw (fun z => ψ₁ (z 1) • η (z + !₂[0, c.1])) := by
    have hsh := (measurePreserving_add_right volume !₂[0, c.1]).quasiMeasurePreserving.ae hη.2.1
    filter_upwards [hsh] with z hz v
    by_cases hzm : z 1 ∈ I₁
    · have h := hAg₁' (z 1) hzm
      have hlift : x₁.raw.liftMap z = xτ.raw.liftMap (z + !₂[0, c.1]) := by
        change x₁.raw.map.u ((z 0 : FloerTime), z 1) =
          xτ.raw.map.u (((z + !₂[0, c.1]) 0 : FloerTime), (z + !₂[0, c.1]) 1)
        have h0 : (z + !₂[0, c.1]) 0 = z 0 := by change z 0 + 0 = z 0; ring
        have h1 : (z + !₂[0, c.1]) 1 = z 1 + c.1 := rfl
        rw [h0, h1]; exact h.2.2 _
      have h1 : (z + !₂[0, c.1]) 1 = z 1 + c.1 := rfl
      have hJ : x₁.raw.path.J (z 1) = xτ.raw.path.J (z 1 + c.1) := h.2.1
      change ψ₁ (z 1) • η (z + !₂[0, c.1]) (planeRot v) =
        -((x₁.raw.path.J (z 1)).endo (x₁.raw.liftMap z)) (ψ₁ (z 1) • η (z + !₂[0, c.1]) v)
      rw [hz v, h1, ← hJ, ← hlift, smul_neg, _root_.map_smul]; rfl
    · have h0 : ψ₁ (z 1) = 0 := by by_contra hne; exact hzm (hI₁_supp (subset_closure hne))
      change ψ₁ (z 1) • η (z + !₂[0, c.1]) (planeRot v) =
        -((x₁.raw.path.J (z 1)).endo (x₁.raw.liftMap z)) (ψ₁ (z 1) • η (z + !₂[0, c.1]) v)
      rw [h0, zero_smul, zero_smul, map_zero, neg_zero]
  obtain ⟨c₁_tgt, _, hc₁_tgt_true, _, _⟩ := mkEndConstNormChoice D.m₁ D.R₀ D.hSmooth₁
    ((F.family.tgt τ).choice.tube true) D.A_q
  refine ⟨hper, hanti, fun d => ?_⟩
  have hloc_d : x₁.raw.IsLocalSobolev (x₁.raw.k - 1)
      (fun z => ψ₁ (z 1) • η (z + !₂[0, c.1]) (planeDir d)) := by
    have heq : (fun z => ψ₁ (z 1) • η (z + !₂[0, c.1]) (planeDir d)) =
        fun z => ψ₁ (z 1) • η (z - !₂[0, -c.1]) (planeDir d) := by
      funext z
      have hsh : z + !₂[0, c.1] = z - !₂[0, -c.1] := by ext j; fin_cases j <;> simp
      rw [hsh]
    rw [heq]
    exact isLocalSobolev_shiftCutoff (X_a := xτ.raw) (X_b := x₁.raw) rfl rfl (k - 1) (-c.1)
      hψ₁_cd isOpen_Ioi hI₁_supp
      (fun t ht s₀ => by rw [sub_neg_eq_add]; exact (hAg₁' t ht).2.2 s₀)
      (hη.2.2 d).1
  have hper_d : IsPeriodicAE (fun z => ψ₁ (z 1) • η (z + !₂[0, c.1]) (planeDir d)) := by
    filter_upwards [hper] with z hz
    exact congrFun (congrArg DFunLike.coe hz) (planeDir d)
  have hal_c1 : (fun z => ψ₁ (z 1) • η (z + !₂[0, c.1]) (planeDir d)) ∈
      alongSet x₁ c₁_tgt (k - 1) := by
    refine ⟨hper_d, hloc_d, fun b => ?_⟩
    cases b with
    | false =>
      exact isFloerTail_of_zero_far (x := x₁) (m := k - 1) hk4 (Nat.sub_le k 1) c₁_tgt false
        (fun z => ψ₁ (z 1) • η (z + !₂[0, c.1]) (planeDir d)) hper_d hloc_d (g₁₂ + 1) fun y hy => by
          have h0 : ψ₁ ((reflectAt false y) 1) = 0 :=
            chi1_zero_of_le c (by
              have : (reflectAt false y) 1 = -y 1 := by simp [reflectAt, planeDir]; ring
              rw [this]; dsimp only [g₁₂] at hy ⊢; linarith)
          simp only [h0, zero_smul]
    | true =>
      exact isFloerTail_of_shift_far_any (x_a := xτ) (x_b := x₁) rfl rfl hδτ hk4 (Nat.sub_le k 1)
        true HEq.rfl (F.family.tgt τ).choice c₁_tgt (heq_of_eq hc₁_tgt_true.symm) (-c.1)
        ((hη.2.2 d).2 true) hper_d hloc_d 0 fun y hy => by
          have h1 : ψ₁ (y 1) = 1 := chi1_one_of_le c (by dsimp only [g₁₂] at hg₁₂; linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
          have hmem : y 1 ∈ I₁ := by change -2 * g₁₂ + (D.R₀ : ℝ) + 1 < y 1; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
          have hu := (hAg₁' (y 1) hmem).2.2 (y 0 : FloerTime)
          have hsh_eq : y + !₂[0, -(-c.1)] = y + !₂[0, c.1] := by simp
          refine ⟨heq_of_eq ?_, heq_of_eq ?_⟩
          · change x₁.raw.map.u ((y 0 : FloerTime), y 1) =
              xτ.raw.map.u (((y + !₂[0, -(-c.1)]) 0 : FloerTime), (y + !₂[0, -(-c.1)]) 1)
            rw [hsh_eq]
            have h0 : (y + !₂[0, c.1]) 0 = y 0 := by change y 0 + 0 = y 0; ring
            have hy1 : (y + !₂[0, c.1]) 1 = y 1 + c.1 := rfl
            rw [h0, hy1]; exact hu
          · simp only [reflectAt, ↓reduceIte, h1, one_smul, hsh_eq]
  exact ⟨hloc_d, (alongSet_change c₁_tgt A.P₁.mt.choice (k - 1) hk4 (Nat.sub_le k 1) hal_c1).2.2⟩

/-- Piece 2 target cut operator `Y_τ →ₗ[ℝ] P₂.Y`. -/
private def mkTripleCutY₂ (A : TripleAdapted D)
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR) (τ : Interval)
    (hg₁₂ : 2 * (D.R₀ : ℝ) + 16 ≤ ((F.c τ).1 - (F.c τ).2.1) / 2)
    (hg₂₃ : 2 * (D.R₀ : ℝ) + 16 ≤ ((F.c τ).2.1 - (F.c τ).2.2) / 2) :
    letI := F.family.normedYs τ; letI := F.family.spaceYs τ
    {L : F.family.Ys τ →ₗ[ℝ] A.P₂.Y //
      ∀ y η, (F.family.tgt τ).rel y η →
        A.P₂.mt.rel (L y) (fun z => chi2 (F.c τ) (z 1 + (F.c τ).2.1) • η (z + !₂[0, (F.c τ).2.1]))} := by
  letI := F.family.normedYs τ
  letI := F.family.spaceYs τ
  set c := F.c τ
  set g₁₂ : ℝ := (c.1 - c.2.1) / 2
  set g₂₃ : ℝ := (c.2.1 - c.2.2) / 2
  have hgap₁₂ : 2 * ((D.R₀ : ℝ) + 2) ≤ c.1 - c.2.1 := by dsimp only [g₁₂] at hg₁₂; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have hgap₂₃ : 2 * ((D.R₀ : ℝ) + 2) ≤ c.2.1 - c.2.2 := by dsimp only [g₂₃] at hg₂₃; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have hgap₁₃_2 : 2 ≤ c.1 - c.2.2 := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  let xτ := (F.family.stage τ).includeData.1
  let x₂ := D.m₂.stage.includeData.1
  have hk6 : 6 ≤ k := x₂.raw.small.1
  have hk4 : 4 ≤ k - 1 := by omega
  have hAg₂ := triple_agrees_piece2 F τ hgap₁₂ hgap₂₃
  let ψ₂ : ℝ → ℝ := fun t => chi2 c (t + c.2.1)
  have hψ₂_cd : ContDiff ℝ ∞ ψ₂ := (contDiff_chi2 c).comp (contDiff_id.add contDiff_const)
  let I₂ : Set ℝ := Set.Ioo (-2 * g₂₃ + (D.R₀ : ℝ) + 1) (2 * g₁₂ - (D.R₀ : ℝ) - 1)
  have hI₂_supp : tsupport ψ₂ ⊆ I₂ := by
    have hsub : Function.support ψ₂ ⊆ Set.Icc (-g₂₃ - 1 / 2) (g₁₂ + 1 / 2) := by
      intro t ht; by_contra hnot
      by_cases h1 : t < -g₂₃ - 1 / 2
      · exact ht (chi2_zero_of_le c hgap₁₃_2 (by dsimp only [g₂₃] at h1; linarith))
      · have h2 : g₁₂ + 1 / 2 < t := by
          by_contra h2; exact hnot ⟨le_of_not_lt h1, le_of_not_lt h2⟩
        exact ht (chi2_zero_of_ge c hgap₁₃_2 (by dsimp only [g₁₂] at h2; linarith))
    exact (closure_minimal hsub isClosed_Icc).trans fun t ht => by
      have ht' : -g₂₃ - 1 / 2 ≤ t ∧ t ≤ g₁₂ + 1 / 2 := by simpa only [Set.mem_Icc] using ht
      exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) D.R₀], by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]⟩
  have hAg₂' : ∀ t ∈ I₂,
      x₂.raw.path.H t = xτ.raw.path.H (t + c.2.1) ∧
      x₂.raw.path.J t = xτ.raw.path.J (t + c.2.1) ∧
      ∀ s₀ : FloerTime, x₂.raw.map.u (s₀, t) = xτ.raw.map.u (s₀, t + c.2.1) := fun t ht => by
    have h := hAg₂ (t + c.2.1) (by dsimp only [I₂, Set.mem_Ioo, g₂₃] at ht; linarith [ht.1])
      (by dsimp only [I₂, Set.mem_Ioo, g₁₂] at ht; linarith [ht.2])
    rw [add_sub_cancel_right] at h
    exact ⟨h.1.symm, h.2.1.symm, fun s₀ => (h.2.2 s₀).symm⟩
  refine mkLinearFromRep (F.family.tgt τ).isRealization A.P₂.mt.isRealization A.P₂.mt.ae_rep
    (fun η z => ψ₂ (z 1) • η (z + !₂[0, c.2.1]))
    (fun f g => by funext z; exact smul_add _ _ _)
    (fun a f => by funext z; exact smul_comm (ψ₂ (z 1)) a (f (z + !₂[0, c.2.1])))
    (fun η hη => ?_)
    (fun y f g hf hg => by
      have hae := target_rel_ae_eq (F.family.tgt τ) hf hg
      have hsh := (measurePreserving_add_right volume !₂[0, c.2.1]).quasiMeasurePreserving.ae hae
      filter_upwards [hsh] with z hz; simp only [hz])
  have hper : IsPeriodicAE (fun z => ψ₂ (z 1) • η (z + !₂[0, c.2.1])) := by
    have hsh := (measurePreserving_add_right volume !₂[0, c.2.1]).quasiMeasurePreserving.ae hη.1
    filter_upwards [hsh] with z hz
    have h1 : (z + planeDir 0) 1 = z 1 := by simp [planeDir]
    have hcomm : z + planeDir 0 + !₂[0, c.2.1] = (z + !₂[0, c.2.1]) + planeDir 0 := by abel
    simp only [h1, hcomm, hz]
  have hanti : AntiLinearForm x₂.raw (fun z => ψ₂ (z 1) • η (z + !₂[0, c.2.1])) := by
    have hsh := (measurePreserving_add_right volume !₂[0, c.2.1]).quasiMeasurePreserving.ae hη.2.1
    filter_upwards [hsh] with z hz v
    by_cases hzm : z 1 ∈ I₂
    · have h := hAg₂' (z 1) hzm
      have hlift : x₂.raw.liftMap z = xτ.raw.liftMap (z + !₂[0, c.2.1]) := by
        change x₂.raw.map.u ((z 0 : FloerTime), z 1) =
          xτ.raw.map.u (((z + !₂[0, c.2.1]) 0 : FloerTime), (z + !₂[0, c.2.1]) 1)
        have h0 : (z + !₂[0, c.2.1]) 0 = z 0 := by change z 0 + 0 = z 0; ring
        have h1 : (z + !₂[0, c.2.1]) 1 = z 1 + c.2.1 := rfl
        rw [h0, h1]; exact h.2.2 _
      have h1 : (z + !₂[0, c.2.1]) 1 = z 1 + c.2.1 := rfl
      have hJ : x₂.raw.path.J (z 1) = xτ.raw.path.J (z 1 + c.2.1) := h.2.1
      change ψ₂ (z 1) • η (z + !₂[0, c.2.1]) (planeRot v) =
        -((x₂.raw.path.J (z 1)).endo (x₂.raw.liftMap z)) (ψ₂ (z 1) • η (z + !₂[0, c.2.1]) v)
      rw [hz v, h1, ← hJ, ← hlift, smul_neg, _root_.map_smul]; rfl
    · have h0 : ψ₂ (z 1) = 0 := by by_contra hne; exact hzm (hI₂_supp (subset_closure hne))
      change ψ₂ (z 1) • η (z + !₂[0, c.2.1]) (planeRot v) =
        -((x₂.raw.path.J (z 1)).endo (x₂.raw.liftMap z)) (ψ₂ (z 1) • η (z + !₂[0, c.2.1]) v)
      rw [h0, zero_smul, zero_smul, map_zero, neg_zero]
  refine ⟨hper, hanti, fun d => ?_⟩
  have hloc_d : x₂.raw.IsLocalSobolev (x₂.raw.k - 1)
      (fun z => ψ₂ (z 1) • η (z + !₂[0, c.2.1]) (planeDir d)) := by
    have heq : (fun z => ψ₂ (z 1) • η (z + !₂[0, c.2.1]) (planeDir d)) =
        fun z => ψ₂ (z 1) • η (z - !₂[0, -c.2.1]) (planeDir d) := by
      funext z
      have hsh : z + !₂[0, c.2.1] = z - !₂[0, -c.2.1] := by ext j; fin_cases j <;> simp
      rw [hsh]
    rw [heq]
    exact isLocalSobolev_shiftCutoff (X_a := xτ.raw) (X_b := x₂.raw) rfl rfl (k - 1) (-c.2.1)
      hψ₂_cd isOpen_Ioo hI₂_supp
      (fun t ht s₀ => by rw [sub_neg_eq_add]; exact (hAg₂' t ht).2.2 s₀)
      (hη.2.2 d).1
  have hper_d : IsPeriodicAE (fun z => ψ₂ (z 1) • η (z + !₂[0, c.2.1]) (planeDir d)) := by
    filter_upwards [hper] with z hz
    exact congrFun (congrArg DFunLike.coe hz) (planeDir d)
  refine ⟨hloc_d, fun b => isFloerTail_of_zero_far (x := x₂) (m := k - 1) hk4 (Nat.sub_le k 1)
    A.P₂.mt.choice b (fun z => ψ₂ (z 1) • η (z + !₂[0, c.2.1]) (planeDir d))
    hper_d hloc_d (max g₁₂ g₂₃ + 1) fun y hy => ?_⟩
  cases b with
  | true =>
    have h0 : ψ₂ ((reflectAt true y) 1) = 0 :=
      chi2_zero_of_ge c hgap₁₃_2 (by
        have hle : g₁₂ + 1 ≤ y 1 := by linarith [le_max_left g₁₂ g₂₃]
        have : (reflectAt true y) 1 = y 1 := rfl
        rw [this]; dsimp only [g₁₂] at hle; linarith)
    simp only [h0, zero_smul]
  | false =>
    have h0 : ψ₂ ((reflectAt false y) 1) = 0 :=
      chi2_zero_of_le c hgap₁₃_2 (by
        have hle : g₂₃ + 1 ≤ y 1 := by linarith [le_max_right g₁₂ g₂₃]
        have : (reflectAt false y) 1 = -y 1 := by simp [reflectAt, planeDir]; ring
        rw [this]; dsimp only [g₂₃] at hle; linarith)
    simp only [h0, zero_smul]

/-- Piece 3 target cut operator `Y_τ →ₗ[ℝ] P₃.Y`. -/
private def mkTripleCutY₃ (A : TripleAdapted D)
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR) (τ : Interval)
    (hg₁₂ : 2 * (D.R₀ : ℝ) + 16 ≤ ((F.c τ).1 - (F.c τ).2.1) / 2)
    (hg₂₃ : 2 * (D.R₀ : ℝ) + 16 ≤ ((F.c τ).2.1 - (F.c τ).2.2) / 2) :
    letI := F.family.normedYs τ; letI := F.family.spaceYs τ
    {L : F.family.Ys τ →ₗ[ℝ] A.P₃.Y //
      ∀ y η, (F.family.tgt τ).rel y η →
        A.P₃.mt.rel (L y) (fun z => chi3 (F.c τ) (z 1 + (F.c τ).2.2) • η (z + !₂[0, (F.c τ).2.2]))} := by
  letI := F.family.normedYs τ
  letI := F.family.spaceYs τ
  set c := F.c τ
  set g₂₃ : ℝ := (c.2.1 - c.2.2) / 2
  have hgap₁₂ : 2 * ((D.R₀ : ℝ) + 2) ≤ c.1 - c.2.1 := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have hgap₂₃ : 2 * ((D.R₀ : ℝ) + 2) ≤ c.2.1 - c.2.2 := by dsimp only [g₂₃] at hg₂₃; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  let xτ := (F.family.stage τ).includeData.1
  let x₃ := D.m₃.stage.includeData.1
  have hδτ : xτ.raw.δ = δ := F.weight_const τ
  have hk6 : 6 ≤ k := x₃.raw.small.1
  have hk4 : 4 ≤ k - 1 := by omega
  have hAg₃ := triple_agrees_piece3 F τ hgap₁₂ hgap₂₃
  let ψ₃ : ℝ → ℝ := fun t => chi3 c (t + c.2.2)
  have hψ₃_cd : ContDiff ℝ ∞ ψ₃ := (contDiff_chi3 c).comp (contDiff_id.add contDiff_const)
  let I₃ : Set ℝ := Set.Iio (2 * g₂₃ - (D.R₀ : ℝ) - 1)
  have hI₃_supp : tsupport ψ₃ ⊆ I₃ := by
    have hsub : Function.support ψ₃ ⊆ Set.Iic (g₂₃ + 1 / 2) := by
      intro t ht; by_contra hnot
      have hgt : g₂₃ + 1 / 2 < t := not_le.mp (by simpa only [Set.mem_Iic] using hnot)
      exact ht (chi3_zero_of_le c (by dsimp only [g₂₃] at hgt; linarith))
    exact (closure_minimal hsub isClosed_Iic).trans fun t ht => by
      have ht' : t ≤ g₂₃ + 1 / 2 := by simpa only [Set.mem_Iic] using ht
      change t < 2 * g₂₃ - (D.R₀ : ℝ) - 1; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have hAg₃' : ∀ t ∈ I₃,
      x₃.raw.path.H t = xτ.raw.path.H (t + c.2.2) ∧
      x₃.raw.path.J t = xτ.raw.path.J (t + c.2.2) ∧
      ∀ s₀ : FloerTime, x₃.raw.map.u (s₀, t) = xτ.raw.map.u (s₀, t + c.2.2) := fun t ht => by
    have h := hAg₃ (t + c.2.2) (by
      change t < 2 * g₂₃ - (D.R₀ : ℝ) - 1 at ht
      dsimp only [g₂₃] at ht; linarith)
    rw [add_sub_cancel_right] at h
    exact ⟨h.1.symm, h.2.1.symm, fun s₀ => (h.2.2 s₀).symm⟩
  refine mkLinearFromRep (F.family.tgt τ).isRealization A.P₃.mt.isRealization A.P₃.mt.ae_rep
    (fun η z => ψ₃ (z 1) • η (z + !₂[0, c.2.2]))
    (fun f g => by funext z; exact smul_add _ _ _)
    (fun a f => by funext z; exact smul_comm (ψ₃ (z 1)) a (f (z + !₂[0, c.2.2])))
    (fun η hη => ?_)
    (fun y f g hf hg => by
      have hae := target_rel_ae_eq (F.family.tgt τ) hf hg
      have hsh := (measurePreserving_add_right volume !₂[0, c.2.2]).quasiMeasurePreserving.ae hae
      filter_upwards [hsh] with z hz; simp only [hz])
  have hper : IsPeriodicAE (fun z => ψ₃ (z 1) • η (z + !₂[0, c.2.2])) := by
    have hsh := (measurePreserving_add_right volume !₂[0, c.2.2]).quasiMeasurePreserving.ae hη.1
    filter_upwards [hsh] with z hz
    have h1 : (z + planeDir 0) 1 = z 1 := by simp [planeDir]
    have hcomm : z + planeDir 0 + !₂[0, c.2.2] = (z + !₂[0, c.2.2]) + planeDir 0 := by abel
    simp only [h1, hcomm, hz]
  have hanti : AntiLinearForm x₃.raw (fun z => ψ₃ (z 1) • η (z + !₂[0, c.2.2])) := by
    have hsh := (measurePreserving_add_right volume !₂[0, c.2.2]).quasiMeasurePreserving.ae hη.2.1
    filter_upwards [hsh] with z hz v
    by_cases hzm : z 1 ∈ I₃
    · have h := hAg₃' (z 1) hzm
      have hlift : x₃.raw.liftMap z = xτ.raw.liftMap (z + !₂[0, c.2.2]) := by
        change x₃.raw.map.u ((z 0 : FloerTime), z 1) =
          xτ.raw.map.u (((z + !₂[0, c.2.2]) 0 : FloerTime), (z + !₂[0, c.2.2]) 1)
        have h0 : (z + !₂[0, c.2.2]) 0 = z 0 := by change z 0 + 0 = z 0; ring
        have h1 : (z + !₂[0, c.2.2]) 1 = z 1 + c.2.2 := rfl
        rw [h0, h1]; exact h.2.2 _
      have h1 : (z + !₂[0, c.2.2]) 1 = z 1 + c.2.2 := rfl
      have hJ : x₃.raw.path.J (z 1) = xτ.raw.path.J (z 1 + c.2.2) := h.2.1
      change ψ₃ (z 1) • η (z + !₂[0, c.2.2]) (planeRot v) =
        -((x₃.raw.path.J (z 1)).endo (x₃.raw.liftMap z)) (ψ₃ (z 1) • η (z + !₂[0, c.2.2]) v)
      rw [hz v, h1, ← hJ, ← hlift, smul_neg, _root_.map_smul]; rfl
    · have h0 : ψ₃ (z 1) = 0 := by by_contra hne; exact hzm (hI₃_supp (subset_closure hne))
      change ψ₃ (z 1) • η (z + !₂[0, c.2.2]) (planeRot v) =
        -((x₃.raw.path.J (z 1)).endo (x₃.raw.liftMap z)) (ψ₃ (z 1) • η (z + !₂[0, c.2.2]) v)
      rw [h0, zero_smul, zero_smul, map_zero, neg_zero]
  obtain ⟨c₃_tgt, _, _, hc₃_tgt_false, _⟩ := mkEndConstNormChoice D.m₃ D.R₀ D.hSmooth₃
    D.A_r ((F.family.tgt τ).choice.tube false)
  refine ⟨hper, hanti, fun d => ?_⟩
  have hloc_d : x₃.raw.IsLocalSobolev (x₃.raw.k - 1)
      (fun z => ψ₃ (z 1) • η (z + !₂[0, c.2.2]) (planeDir d)) := by
    have heq : (fun z => ψ₃ (z 1) • η (z + !₂[0, c.2.2]) (planeDir d)) =
        fun z => ψ₃ (z 1) • η (z - !₂[0, -c.2.2]) (planeDir d) := by
      funext z
      have hsh : z + !₂[0, c.2.2] = z - !₂[0, -c.2.2] := by ext j; fin_cases j <;> simp
      rw [hsh]
    rw [heq]
    exact isLocalSobolev_shiftCutoff (X_a := xτ.raw) (X_b := x₃.raw) rfl rfl (k - 1) (-c.2.2)
      hψ₃_cd isOpen_Iio hI₃_supp
      (fun t ht s₀ => by rw [sub_neg_eq_add]; exact (hAg₃' t ht).2.2 s₀)
      (hη.2.2 d).1
  have hper_d : IsPeriodicAE (fun z => ψ₃ (z 1) • η (z + !₂[0, c.2.2]) (planeDir d)) := by
    filter_upwards [hper] with z hz
    exact congrFun (congrArg DFunLike.coe hz) (planeDir d)
  have hal_c3 : (fun z => ψ₃ (z 1) • η (z + !₂[0, c.2.2]) (planeDir d)) ∈
      alongSet x₃ c₃_tgt (k - 1) := by
    refine ⟨hper_d, hloc_d, fun b => ?_⟩
    cases b with
    | true =>
      exact isFloerTail_of_zero_far (x := x₃) (m := k - 1) hk4 (Nat.sub_le k 1) c₃_tgt true
        (fun z => ψ₃ (z 1) • η (z + !₂[0, c.2.2]) (planeDir d)) hper_d hloc_d (g₂₃ + 1) fun y hy => by
          have h0 : ψ₃ ((reflectAt true y) 1) = 0 :=
            chi3_zero_of_le c (by
              have : (reflectAt true y) 1 = y 1 := rfl
              rw [this]; dsimp only [g₂₃] at hy ⊢; linarith)
          simp only [h0, zero_smul]
    | false =>
      exact isFloerTail_of_shift_far_any (x_a := xτ) (x_b := x₃) rfl rfl hδτ hk4 (Nat.sub_le k 1)
        false HEq.rfl (F.family.tgt τ).choice c₃_tgt (heq_of_eq hc₃_tgt_false.symm) (-c.2.2)
        ((hη.2.2 d).2 false) hper_d hloc_d 0 fun y hy => by
          have h1 : ψ₃ (-y 1) = 1 := chi3_one_of_le c (by dsimp only [g₂₃] at hg₂₃; linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
          have hmem : -y 1 ∈ I₃ := by change -y 1 < 2 * g₂₃ - (D.R₀ : ℝ) - 1; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
          have hu := (hAg₃' (-y 1) hmem).2.2 (y 0 : FloerTime)
          have href : reflectAt false y = !₂[y 0, -y 1] := by
            ext j; fin_cases j <;> simp [reflectAt, planeDir]; ring
          have href2 : reflectAt false (y + !₂[0, -c.2.2]) = !₂[y 0, -y 1 + c.2.2] := by
            ext j; fin_cases j
            · simp [reflectAt, planeDir]
            · simp [reflectAt, planeDir]; ring
          simp only [Bool.false_eq_true, ↓reduceIte, neg_neg]
          refine ⟨heq_of_eq ?_, heq_of_eq ?_⟩
          · change x₃.raw.map.u ((y 0 : FloerTime), -y 1) =
              xτ.raw.map.u (((y + !₂[0, -c.2.2]) 0 : FloerTime), -(y + !₂[0, -c.2.2]) 1)
            have h0 : (y + !₂[0, -c.2.2]) 0 = y 0 := by change y 0 + 0 = y 0; ring
            have hy1 : -(y + !₂[0, -c.2.2]) 1 = -y 1 + c.2.2 := by
              change -(y 1 + -c.2.2) = -y 1 + c.2.2; ring
            rw [h0, hy1]; exact hu
          · rw [href, href2]
            have hcoord : (!₂[y 0, -y 1] : PlaneCoord) 1 = -y 1 := rfl
            have hadd : (!₂[y 0, -y 1] : PlaneCoord) + !₂[0, c.2.2] = !₂[y 0, -y 1 + c.2.2] := by
              ext j; fin_cases j <;> simp
            rw [hcoord, h1, one_smul, hadd]
  exact ⟨hloc_d, (alongSet_change c₃_tgt A.P₃.mt.choice (k - 1) hk4 (Nat.sub_le k 1) hal_c3).2.2⟩

/-- Piece 1 target glue operator `P₁.Y →ₗ[ℝ] Y_τ`. -/
private def mkTripleGlueY₁ (A : TripleAdapted D)
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR) (τ : Interval)
    (hg₁₂ : 2 * (D.R₀ : ℝ) + 16 ≤ ((F.c τ).1 - (F.c τ).2.1) / 2)
    (hg₂₃ : 2 * (D.R₀ : ℝ) + 16 ≤ ((F.c τ).2.1 - (F.c τ).2.2) / 2) :
    letI := F.family.normedYs τ; letI := F.family.spaceYs τ
    {L : A.P₁.Y →ₗ[ℝ] F.family.Ys τ //
      ∀ u η, A.P₁.mt.rel u η →
        (F.family.tgt τ).rel (L u) (fun z => gam1 (F.c τ) (z 1) • η (z - !₂[0, (F.c τ).1]))} := by
  letI := F.family.normedYs τ
  letI := F.family.spaceYs τ
  set c := F.c τ
  set g₁₂ : ℝ := (c.1 - c.2.1) / 2
  have hgap₁₂ : 2 * ((D.R₀ : ℝ) + 2) ≤ c.1 - c.2.1 := by dsimp only [g₁₂] at hg₁₂; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have hgap₂₃ : 2 * ((D.R₀ : ℝ) + 2) ≤ c.2.1 - c.2.2 := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  let xτ := (F.family.stage τ).includeData.1
  let x₁ := D.m₁.stage.includeData.1
  have hδτ : xτ.raw.δ = δ := F.weight_const τ
  have hk6 : 6 ≤ k := x₁.raw.small.1
  have hk4 : 4 ≤ k - 1 := by omega
  have hAg₁ := triple_agrees_piece1 F τ hgap₁₂ hgap₂₃
  have hgam1_supp := gam1_tsupport_subset c hg₁₂
  refine mkLinearFromRep A.P₁.mt.isRealization (F.family.tgt τ).isRealization (F.family.tgt τ).ae_rep
    (fun η z => gam1 c (z 1) • η (z - !₂[0, c.1]))
    (fun f g => by funext z; exact smul_add _ _ _)
    (fun a f => by funext z; exact smul_comm (gam1 c (z 1)) a (f (z - !₂[0, c.1])))
    (fun η hη => ?_)
    (fun u f g hf hg => by
      have hae := target_rel_ae_eq A.P₁.mt hf hg
      have hsh := (measurePreserving_add_right volume (-!₂[0, c.1])).quasiMeasurePreserving.ae hae
      filter_upwards [hsh] with z hz; simp only [sub_eq_add_neg, hz])
  have hper : IsPeriodicAE (fun z => gam1 c (z 1) • η (z - !₂[0, c.1])) := by
    have hsh := (measurePreserving_add_right volume (-!₂[0, c.1])).quasiMeasurePreserving.ae hη.1
    filter_upwards [hsh] with z hz
    have h1 : (z + planeDir 0) 1 = z 1 := by simp [planeDir]
    have hcomm : z + planeDir 0 - !₂[0, c.1] = (z - !₂[0, c.1]) + planeDir 0 := by abel
    simp only [h1, hcomm]; rw [sub_eq_add_neg, hz]
  have hanti : AntiLinearForm xτ.raw (fun z => gam1 c (z 1) • η (z - !₂[0, c.1])) := by
    have hsh := (measurePreserving_add_right volume (-!₂[0, c.1])).quasiMeasurePreserving.ae hη.2.1
    filter_upwards [hsh] with z hz v
    by_cases hzm : c.2.1 + (D.R₀ : ℝ) + 1 < z 1
    · have h := hAg₁ (z 1) hzm.le
      have hlift : xτ.raw.liftMap z = x₁.raw.liftMap (z + -!₂[0, c.1]) := by
        rw [← sub_eq_add_neg]
        change xτ.raw.map.u ((z 0 : FloerTime), z 1) =
          x₁.raw.map.u (((z - !₂[0, c.1]) 0 : FloerTime), (z - !₂[0, c.1]) 1)
        have h0 : (z - !₂[0, c.1]) 0 = z 0 := by change z 0 - 0 = z 0; ring
        have h1 : (z - !₂[0, c.1]) 1 = z 1 - c.1 := rfl
        rw [h0, h1]; exact h.2.2 _
      have h1 : (z + -!₂[0, c.1]) 1 = z 1 - c.1 := by change z 1 + -c.1 = z 1 - c.1; ring
      have hJ : xτ.raw.path.J (z 1) = x₁.raw.path.J (z 1 - c.1) := h.2.1
      change gam1 c (z 1) • η (z - !₂[0, c.1]) (planeRot v) =
        -((xτ.raw.path.J (z 1)).endo (xτ.raw.liftMap z)) (gam1 c (z 1) • η (z - !₂[0, c.1]) v)
      rw [sub_eq_add_neg, hz v, h1, ← hJ, ← hlift, smul_neg, _root_.map_smul]; try rfl
    · have h0 : gam1 c (z 1) = 0 := by
        by_contra hne; exact hzm (hgam1_supp (subset_closure hne))
      change gam1 c (z 1) • η (z - !₂[0, c.1]) (planeRot v) =
        -((xτ.raw.path.J (z 1)).endo (xτ.raw.liftMap z)) (gam1 c (z 1) • η (z - !₂[0, c.1]) v)
      rw [h0, zero_smul, zero_smul, map_zero, neg_zero]
  obtain ⟨c₁_tgt, _, hc₁_tgt_true, _, _⟩ := mkEndConstNormChoice D.m₁ D.R₀ D.hSmooth₁
    ((F.family.tgt τ).choice.tube true) D.A_q
  refine ⟨hper, hanti, fun d => ?_⟩
  have hloc_d : xτ.raw.IsLocalSobolev (xτ.raw.k - 1)
      (fun z => gam1 c (z 1) • η (z - !₂[0, c.1]) (planeDir d)) :=
    isLocalSobolev_shiftCutoff (X_a := x₁.raw) (X_b := xτ.raw) rfl rfl (k - 1) c.1
      (contDiff_gam1 c) isOpen_Ioi hgam1_supp
      (fun t ht s₀ => (hAg₁ t (le_of_lt ht)).2.2 s₀) (hη.2.2 d).1
  have hper_d : IsPeriodicAE (fun z => gam1 c (z 1) • η (z - !₂[0, c.1]) (planeDir d)) := by
    filter_upwards [hper] with z hz
    exact congrFun (congrArg DFunLike.coe hz) (planeDir d)
  refine ⟨hloc_d, fun b => ?_⟩
  cases b with
  | false =>
    exact isFloerTail_of_zero_far (x := xτ) (m := k - 1) hk4 (Nat.sub_le k 1)
      (F.family.tgt τ).choice false
      (fun z => gam1 c (z 1) • η (z - !₂[0, c.1]) (planeDir d))
      hper_d hloc_d (-(c.2.1 + g₁₂ / 2) + 1) fun y hy => by
        have h0 : gam1 c ((reflectAt false y) 1) = 0 :=
          gam1_zero_of_le c (by
            have : (reflectAt false y) 1 = -y 1 := by simp [reflectAt, planeDir]; ring
            rw [this]; dsimp only [g₁₂] at hy ⊢; linarith)
        simp only [h0, zero_smul]
  | true =>
    have hal_c1 := alongSet_change A.P₁.mt.choice c₁_tgt (k - 1) hk4 (Nat.sub_le k 1)
      ⟨by filter_upwards [hη.1] with z hz; exact congrFun (congrArg DFunLike.coe hz) (planeDir d),
       (hη.2.2 d).1, (hη.2.2 d).2⟩
    exact isFloerTail_of_shift_far_any (x_a := x₁) (x_b := xτ) rfl rfl hδτ.symm hk4 (Nat.sub_le k 1)
      true HEq.rfl c₁_tgt (F.family.tgt τ).choice (heq_of_eq hc₁_tgt_true) c.1
      (hal_c1.2.2 true) hper_d hloc_d (c.2.1 + g₁₂ / 2 + 1) fun y hy => by
        have h1 : gam1 c (y 1) = 1 := gam1_one_of_le c (by dsimp only [g₁₂] at hy ⊢; linarith)
        have hu := (hAg₁ (y 1) (by dsimp only [g₁₂] at hg₁₂ hy; linarith [Nat.cast_nonneg (α := ℝ) D.R₀])).2.2
          (y 0 : FloerTime)
        refine ⟨heq_of_eq ?_, heq_of_eq ?_⟩
        · change xτ.raw.map.u ((y 0 : FloerTime), y 1) =
            x₁.raw.map.u (((y + !₂[0, -c.1]) 0 : FloerTime), (y + !₂[0, -c.1]) 1)
          have h0 : (y + !₂[0, -c.1]) 0 = y 0 := by change y 0 + 0 = y 0; ring
          have hy1 : (y + !₂[0, -c.1]) 1 = y 1 - c.1 := by change y 1 + -c.1 = y 1 - c.1; ring
          rw [h0, hy1]; exact hu
        · simp only [reflectAt, ↓reduceIte, h1, one_smul]
          have hsh : y - !₂[0, c.1] = y + !₂[0, -c.1] := by ext j; fin_cases j <;> simp [sub_eq_add_neg]
          rw [hsh]; rfl

/-- Piece 2 target glue operator `P₂.Y →ₗ[ℝ] Y_τ`. -/
private def mkTripleGlueY₂ (A : TripleAdapted D)
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR) (τ : Interval)
    (hg₁₂ : 2 * (D.R₀ : ℝ) + 16 ≤ ((F.c τ).1 - (F.c τ).2.1) / 2)
    (hg₂₃ : 2 * (D.R₀ : ℝ) + 16 ≤ ((F.c τ).2.1 - (F.c τ).2.2) / 2) :
    letI := F.family.normedYs τ; letI := F.family.spaceYs τ
    {L : A.P₂.Y →ₗ[ℝ] F.family.Ys τ //
      ∀ u η, A.P₂.mt.rel u η →
        (F.family.tgt τ).rel (L u) (fun z => gam2 (F.c τ) (z 1) • η (z - !₂[0, (F.c τ).2.1]))} := by
  letI := F.family.normedYs τ
  letI := F.family.spaceYs τ
  set c := F.c τ
  have hgap₁₂ : 2 * ((D.R₀ : ℝ) + 2) ≤ c.1 - c.2.1 := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have hgap₂₃ : 2 * ((D.R₀ : ℝ) + 2) ≤ c.2.1 - c.2.2 := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have hgap₁₂_8 : 8 ≤ c.1 - c.2.1 := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have hgap₂₃_8 : 8 ≤ c.2.1 - c.2.2 := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  let xτ := (F.family.stage τ).includeData.1
  let x₂ := D.m₂.stage.includeData.1
  have hk6 : 6 ≤ k := x₂.raw.small.1
  have hk4 : 4 ≤ k - 1 := by omega
  have hAg₂ := triple_agrees_piece2 F τ hgap₁₂ hgap₂₃
  have hgam2_supp := gam2_tsupport_subset c hg₁₂ hg₂₃
  refine mkLinearFromRep A.P₂.mt.isRealization (F.family.tgt τ).isRealization (F.family.tgt τ).ae_rep
    (fun η z => gam2 c (z 1) • η (z - !₂[0, c.2.1]))
    (fun f g => by funext z; exact smul_add _ _ _)
    (fun a f => by funext z; exact smul_comm (gam2 c (z 1)) a (f (z - !₂[0, c.2.1])))
    (fun η hη => ?_)
    (fun u f g hf hg => by
      have hae := target_rel_ae_eq A.P₂.mt hf hg
      have hsh := (measurePreserving_add_right volume (-!₂[0, c.2.1])).quasiMeasurePreserving.ae hae
      filter_upwards [hsh] with z hz; simp only [sub_eq_add_neg, hz])
  have hper : IsPeriodicAE (fun z => gam2 c (z 1) • η (z - !₂[0, c.2.1])) := by
    have hsh := (measurePreserving_add_right volume (-!₂[0, c.2.1])).quasiMeasurePreserving.ae hη.1
    filter_upwards [hsh] with z hz
    have h1 : (z + planeDir 0) 1 = z 1 := by simp [planeDir]
    have hcomm : z + planeDir 0 - !₂[0, c.2.1] = (z - !₂[0, c.2.1]) + planeDir 0 := by abel
    simp only [h1, hcomm]; rw [sub_eq_add_neg, hz]
  have hanti : AntiLinearForm xτ.raw (fun z => gam2 c (z 1) • η (z - !₂[0, c.2.1])) := by
    have hsh := (measurePreserving_add_right volume (-!₂[0, c.2.1])).quasiMeasurePreserving.ae hη.2.1
    filter_upwards [hsh] with z hz v
    by_cases hzm : z 1 ∈ Set.Ioo (c.2.2 + (D.R₀ : ℝ) + 1) (c.1 - (D.R₀ : ℝ) - 1)
    · have h := hAg₂ (z 1) hzm.1.le hzm.2.le
      have hlift : xτ.raw.liftMap z = x₂.raw.liftMap (z + -!₂[0, c.2.1]) := by
        rw [← sub_eq_add_neg]
        change xτ.raw.map.u ((z 0 : FloerTime), z 1) =
          x₂.raw.map.u (((z - !₂[0, c.2.1]) 0 : FloerTime), (z - !₂[0, c.2.1]) 1)
        have h0 : (z - !₂[0, c.2.1]) 0 = z 0 := by change z 0 - 0 = z 0; ring
        have h1 : (z - !₂[0, c.2.1]) 1 = z 1 - c.2.1 := rfl
        rw [h0, h1]; exact h.2.2 _
      have h1 : (z + -!₂[0, c.2.1]) 1 = z 1 - c.2.1 := by change z 1 + -c.2.1 = z 1 - c.2.1; ring
      have hJ : xτ.raw.path.J (z 1) = x₂.raw.path.J (z 1 - c.2.1) := h.2.1
      change gam2 c (z 1) • η (z - !₂[0, c.2.1]) (planeRot v) =
        -((xτ.raw.path.J (z 1)).endo (xτ.raw.liftMap z)) (gam2 c (z 1) • η (z - !₂[0, c.2.1]) v)
      rw [sub_eq_add_neg, hz v, h1, ← hJ, ← hlift, smul_neg, _root_.map_smul]; try rfl
    · have h0 : gam2 c (z 1) = 0 := by
        by_contra hne; exact hzm (hgam2_supp (subset_closure hne))
      change gam2 c (z 1) • η (z - !₂[0, c.2.1]) (planeRot v) =
        -((xτ.raw.path.J (z 1)).endo (xτ.raw.liftMap z)) (gam2 c (z 1) • η (z - !₂[0, c.2.1]) v)
      rw [h0, zero_smul, zero_smul, map_zero, neg_zero]
  refine ⟨hper, hanti, fun d => ?_⟩
  have hloc_d : xτ.raw.IsLocalSobolev (xτ.raw.k - 1)
      (fun z => gam2 c (z 1) • η (z - !₂[0, c.2.1]) (planeDir d)) :=
    isLocalSobolev_shiftCutoff (X_a := x₂.raw) (X_b := xτ.raw) rfl rfl (k - 1) c.2.1
      (contDiff_gam2 c) isOpen_Ioo hgam2_supp
      (fun t ht s₀ => (hAg₂ t ht.1.le ht.2.le).2.2 s₀) (hη.2.2 d).1
  have hper_d : IsPeriodicAE (fun z => gam2 c (z 1) • η (z - !₂[0, c.2.1]) (planeDir d)) := by
    filter_upwards [hper] with z hz
    exact congrFun (congrArg DFunLike.coe hz) (planeDir d)
  refine ⟨hloc_d, fun b => isFloerTail_of_zero_far (x := xτ) (m := k - 1) hk4 (Nat.sub_le k 1)
    (F.family.tgt τ).choice b (fun z => gam2 c (z 1) • η (z - !₂[0, c.2.1]) (planeDir d))
    hper_d hloc_d (max |c.1| |c.2.2| + 1) fun y hy => ?_⟩
  cases b with
  | true =>
    have h0 : gam2 c (y 1) = 0 := gam2_zero_of_ge c hgap₁₂_8 hgap₂₃_8 (by
      have := le_abs_self c.1; linarith [le_max_left |c.1| |c.2.2|, hgap₁₂_8])
    simp only [reflectAt, ↓reduceIte, h0, zero_smul]
  | false =>
    have h0 : gam2 c ((reflectAt false y) 1) = 0 := gam2_zero_of_le c hgap₁₂_8 hgap₂₃_8 (by
      have : (reflectAt false y) 1 = -y 1 := by simp [reflectAt, planeDir]; ring
      rw [this]; have := neg_le_abs c.2.2; linarith [le_max_right |c.1| |c.2.2|, hgap₂₃_8])
    simp only [h0, zero_smul]

/-- Piece 3 target glue operator `P₃.Y →ₗ[ℝ] Y_τ`. -/
private def mkTripleGlueY₃ (A : TripleAdapted D)
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR) (τ : Interval)
    (hg₁₂ : 2 * (D.R₀ : ℝ) + 16 ≤ ((F.c τ).1 - (F.c τ).2.1) / 2)
    (hg₂₃ : 2 * (D.R₀ : ℝ) + 16 ≤ ((F.c τ).2.1 - (F.c τ).2.2) / 2) :
    letI := F.family.normedYs τ; letI := F.family.spaceYs τ
    {L : A.P₃.Y →ₗ[ℝ] F.family.Ys τ //
      ∀ u η, A.P₃.mt.rel u η →
        (F.family.tgt τ).rel (L u) (fun z => gam3 (F.c τ) (z 1) • η (z - !₂[0, (F.c τ).2.2]))} := by
  letI := F.family.normedYs τ
  letI := F.family.spaceYs τ
  set c := F.c τ
  set g₂₃ : ℝ := (c.2.1 - c.2.2) / 2
  have hgap₁₂ : 2 * ((D.R₀ : ℝ) + 2) ≤ c.1 - c.2.1 := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have hgap₂₃ : 2 * ((D.R₀ : ℝ) + 2) ≤ c.2.1 - c.2.2 := by dsimp only [g₂₃] at hg₂₃; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  let xτ := (F.family.stage τ).includeData.1
  let x₃ := D.m₃.stage.includeData.1
  have hδτ : xτ.raw.δ = δ := F.weight_const τ
  have hk6 : 6 ≤ k := x₃.raw.small.1
  have hk4 : 4 ≤ k - 1 := by omega
  have hAg₃ := triple_agrees_piece3 F τ hgap₁₂ hgap₂₃
  have hgam3_supp := gam3_tsupport_subset c hg₂₃
  refine mkLinearFromRep A.P₃.mt.isRealization (F.family.tgt τ).isRealization (F.family.tgt τ).ae_rep
    (fun η z => gam3 c (z 1) • η (z - !₂[0, c.2.2]))
    (fun f g => by funext z; exact smul_add _ _ _)
    (fun a f => by funext z; exact smul_comm (gam3 c (z 1)) a (f (z - !₂[0, c.2.2])))
    (fun η hη => ?_)
    (fun u f g hf hg => by
      have hae := target_rel_ae_eq A.P₃.mt hf hg
      have hsh := (measurePreserving_add_right volume (-!₂[0, c.2.2])).quasiMeasurePreserving.ae hae
      filter_upwards [hsh] with z hz; simp only [sub_eq_add_neg, hz])
  have hper : IsPeriodicAE (fun z => gam3 c (z 1) • η (z - !₂[0, c.2.2])) := by
    have hsh := (measurePreserving_add_right volume (-!₂[0, c.2.2])).quasiMeasurePreserving.ae hη.1
    filter_upwards [hsh] with z hz
    have h1 : (z + planeDir 0) 1 = z 1 := by simp [planeDir]
    have hcomm : z + planeDir 0 - !₂[0, c.2.2] = (z - !₂[0, c.2.2]) + planeDir 0 := by abel
    simp only [h1, hcomm]; rw [sub_eq_add_neg, hz]
  have hanti : AntiLinearForm xτ.raw (fun z => gam3 c (z 1) • η (z - !₂[0, c.2.2])) := by
    have hsh := (measurePreserving_add_right volume (-!₂[0, c.2.2])).quasiMeasurePreserving.ae hη.2.1
    filter_upwards [hsh] with z hz v
    by_cases hzm : z 1 < c.2.1 - (D.R₀ : ℝ) - 1
    · have h := hAg₃ (z 1) hzm.le
      have hlift : xτ.raw.liftMap z = x₃.raw.liftMap (z + -!₂[0, c.2.2]) := by
        rw [← sub_eq_add_neg]
        change xτ.raw.map.u ((z 0 : FloerTime), z 1) =
          x₃.raw.map.u (((z - !₂[0, c.2.2]) 0 : FloerTime), (z - !₂[0, c.2.2]) 1)
        have h0 : (z - !₂[0, c.2.2]) 0 = z 0 := by change z 0 - 0 = z 0; ring
        have h1 : (z - !₂[0, c.2.2]) 1 = z 1 - c.2.2 := rfl
        rw [h0, h1]; exact h.2.2 _
      have h1 : (z + -!₂[0, c.2.2]) 1 = z 1 - c.2.2 := by change z 1 + -c.2.2 = z 1 - c.2.2; ring
      have hJ : xτ.raw.path.J (z 1) = x₃.raw.path.J (z 1 - c.2.2) := h.2.1
      change gam3 c (z 1) • η (z - !₂[0, c.2.2]) (planeRot v) =
        -((xτ.raw.path.J (z 1)).endo (xτ.raw.liftMap z)) (gam3 c (z 1) • η (z - !₂[0, c.2.2]) v)
      rw [sub_eq_add_neg, hz v, h1, ← hJ, ← hlift, smul_neg, _root_.map_smul]; try rfl
    · have h0 : gam3 c (z 1) = 0 := by
        by_contra hne; exact hzm (hgam3_supp (subset_closure hne))
      change gam3 c (z 1) • η (z - !₂[0, c.2.2]) (planeRot v) =
        -((xτ.raw.path.J (z 1)).endo (xτ.raw.liftMap z)) (gam3 c (z 1) • η (z - !₂[0, c.2.2]) v)
      rw [h0, zero_smul, zero_smul, map_zero, neg_zero]
  obtain ⟨c₃_tgt, _, _, hc₃_tgt_false, _⟩ := mkEndConstNormChoice D.m₃ D.R₀ D.hSmooth₃
    D.A_r ((F.family.tgt τ).choice.tube false)
  refine ⟨hper, hanti, fun d => ?_⟩
  have hloc_d : xτ.raw.IsLocalSobolev (xτ.raw.k - 1)
      (fun z => gam3 c (z 1) • η (z - !₂[0, c.2.2]) (planeDir d)) :=
    isLocalSobolev_shiftCutoff (X_a := x₃.raw) (X_b := xτ.raw) rfl rfl (k - 1) c.2.2
      (contDiff_gam3 c) isOpen_Iio hgam3_supp
      (fun t ht s₀ => (hAg₃ t (le_of_lt ht)).2.2 s₀) (hη.2.2 d).1
  have hper_d : IsPeriodicAE (fun z => gam3 c (z 1) • η (z - !₂[0, c.2.2]) (planeDir d)) := by
    filter_upwards [hper] with z hz
    exact congrFun (congrArg DFunLike.coe hz) (planeDir d)
  refine ⟨hloc_d, fun b => ?_⟩
  cases b with
  | true =>
    exact isFloerTail_of_zero_far (x := xτ) (m := k - 1) hk4 (Nat.sub_le k 1)
      (F.family.tgt τ).choice true
      (fun z => gam3 c (z 1) • η (z - !₂[0, c.2.2]) (planeDir d))
      hper_d hloc_d (c.2.1 - g₂₃ / 2 + 1) fun y hy => by
        have h0 : gam3 c (y 1) = 0 := gam3_zero_of_le c (by dsimp only [g₂₃] at hy ⊢; linarith)
        simp only [reflectAt, ↓reduceIte, h0, zero_smul]
  | false =>
    have hal_c3 := alongSet_change A.P₃.mt.choice c₃_tgt (k - 1) hk4 (Nat.sub_le k 1)
      ⟨by filter_upwards [hη.1] with z hz; exact congrFun (congrArg DFunLike.coe hz) (planeDir d),
       (hη.2.2 d).1, (hη.2.2 d).2⟩
    exact isFloerTail_of_shift_far_any (x_a := x₃) (x_b := xτ) rfl rfl hδτ.symm hk4 (Nat.sub_le k 1)
      false HEq.rfl c₃_tgt (F.family.tgt τ).choice (heq_of_eq hc₃_tgt_false) c.2.2
      (hal_c3.2.2 false) hper_d hloc_d (-(c.2.1 - g₂₃ / 2 - 1) + 1) fun y hy => by
        have h1 : gam3 c (-y 1) = 1 := gam3_one_of_le c (by dsimp only [g₂₃] at hy ⊢; linarith)
        have hu := (hAg₃ (-y 1) (by dsimp only [g₂₃] at hg₂₃ hy; linarith [Nat.cast_nonneg (α := ℝ) D.R₀])).2.2
          (y 0 : FloerTime)
        have href : reflectAt false y = !₂[y 0, -y 1] := by
          ext j; fin_cases j <;> simp [reflectAt, planeDir]; ring
        have href2 : reflectAt false (y + !₂[0, c.2.2]) = !₂[y 0, -y 1 - c.2.2] := by
          ext j; fin_cases j <;> simp [reflectAt, planeDir]; ring
        simp only [Bool.false_eq_true, ↓reduceIte, neg_neg]
        refine ⟨heq_of_eq ?_, heq_of_eq ?_⟩
        · change xτ.raw.map.u ((y 0 : FloerTime), -y 1) =
            x₃.raw.map.u (((y + !₂[0, c.2.2]) 0 : FloerTime), -(y + !₂[0, c.2.2]) 1)
          have h0 : (y + !₂[0, c.2.2]) 0 = y 0 := by change y 0 + 0 = y 0; ring
          have hy1 : -(y + !₂[0, c.2.2]) 1 = -y 1 - c.2.2 := by
            change -(y 1 + c.2.2) = -y 1 - c.2.2; ring
          rw [h0, hy1]; exact hu
        · rw [href, href2]
          have hcoord : (!₂[y 0, -y 1] : PlaneCoord) 1 = -y 1 := rfl
          have hsub : (!₂[y 0, -y 1] : PlaneCoord) - !₂[0, c.2.2] = !₂[y 0, -y 1 - c.2.2] := by
            ext j; fin_cases j
            · simp
            · change -y 1 - c.2.2 = -y 1 - c.2.2; rfl
          rw [hcoord, h1, one_smul, hsub]; try rfl

/-- Piece 1 source glue operator `P₁.W →ₗ[ℝ] W_τ`. -/
private def mkTripleGlueW₁ (A : TripleAdapted D)
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR) (τ : Interval)
    (hg₁₂ : 2 * (D.R₀ : ℝ) + 16 ≤ ((F.c τ).1 - (F.c τ).2.1) / 2)
    (hg₂₃ : 2 * (D.R₀ : ℝ) + 16 ≤ ((F.c τ).2.1 - (F.c τ).2.2) / 2) :
    letI := F.family.normedWs τ; letI := F.family.spaceWs τ
    {L : A.P₁.W →ₗ[ℝ] F.family.Ws τ //
      ∀ w ξ, A.P₁.ms.rel w ξ →
        (F.family.src τ).rel (L w) (fun z => gam1 (F.c τ) (z 1) • ξ (z - !₂[0, (F.c τ).1]))} := by
  letI := F.family.normedWs τ
  letI := F.family.spaceWs τ
  set c := F.c τ
  set g₁₂ : ℝ := (c.1 - c.2.1) / 2
  have hgap₁₂ : 2 * ((D.R₀ : ℝ) + 2) ≤ c.1 - c.2.1 := by dsimp only [g₁₂] at hg₁₂; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have hgap₂₃ : 2 * ((D.R₀ : ℝ) + 2) ≤ c.2.1 - c.2.2 := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  let xτ := (F.family.stage τ).includeData.1
  let x₁ := D.m₁.stage.includeData.1
  have hδτ : xτ.raw.δ = δ := F.weight_const τ
  have hk6 : 6 ≤ k := x₁.raw.small.1
  have hAg₁ := triple_agrees_piece1 F τ hgap₁₂ hgap₂₃
  have hgam1_supp := gam1_tsupport_subset c hg₁₂
  refine mkLinearFromRep A.P₁.ms.isRealization (F.family.src τ).isRealization (F.family.src τ).ae_rep
    (fun ξ z => gam1 c (z 1) • ξ (z - !₂[0, c.1]))
    (fun f g => by funext z; exact smul_add _ _ _)
    (fun a f => by funext z; exact smul_comm (gam1 c (z 1)) a (f (z - !₂[0, c.1])))
    (fun ξ hξ => ?_)
    (fun w f g hf hg => by
      have hae := source_rel_ae_eq A.P₁.ms hf hg
      have hsh := (measurePreserving_add_right volume (-!₂[0, c.1])).quasiMeasurePreserving.ae hae
      filter_upwards [hsh] with z hz; simp only [sub_eq_add_neg, hz])
  have hper : IsPeriodicAE (fun z => gam1 c (z 1) • ξ (z - !₂[0, c.1])) := by
    have hsh := (measurePreserving_add_right volume (-!₂[0, c.1])).quasiMeasurePreserving.ae hξ.1
    filter_upwards [hsh] with z hz
    have h1 : (z + planeDir 0) 1 = z 1 := by simp [planeDir]
    have hcomm : z + planeDir 0 - !₂[0, c.1] = (z - !₂[0, c.1]) + planeDir 0 := by abel
    simp only [h1, hcomm]; rw [sub_eq_add_neg, hz]
  have hloc : xτ.raw.IsLocalSobolev xτ.raw.k (fun z => gam1 c (z 1) • ξ (z - !₂[0, c.1])) :=
    isLocalSobolev_shiftCutoff (X_a := x₁.raw) (X_b := xτ.raw) rfl rfl k c.1
      (contDiff_gam1 c) isOpen_Ioi hgam1_supp
      (fun t ht s₀ => (hAg₁ t (le_of_lt ht)).2.2 s₀) hξ.2.1
  obtain ⟨c₁_src, _, hc₁_src_true, _, _⟩ := mkEndConstNormChoice D.m₁ D.R₀ D.hSmooth₁
    ((F.family.src τ).choice.tube true) D.A_q
  refine ⟨hper, hloc, fun b => ?_⟩
  cases b with
  | false =>
    exact isFloerTail_of_zero_far (x := xτ) (m := k) (by omega) le_rfl
      (F.family.src τ).choice false (fun z => gam1 c (z 1) • ξ (z - !₂[0, c.1]))
      hper hloc (-(c.2.1 + g₁₂ / 2) + 1) fun y hy => by
        have h0 : gam1 c ((reflectAt false y) 1) = 0 :=
          gam1_zero_of_le c (by
            have : (reflectAt false y) 1 = -y 1 := by simp [reflectAt, planeDir]; ring
            rw [this]; dsimp only [g₁₂] at hy ⊢; linarith)
        simp only [h0, zero_smul]
  | true =>
    have hal_c1 := alongSet_change A.P₁.ms.choice c₁_src k (by omega) le_rfl hξ
    have hk4_τ : 4 ≤ k := by omega
    exact isFloerTail_of_shift_far_any (x_a := x₁) (x_b := xτ) rfl rfl hδτ.symm hk4_τ le_rfl
      true HEq.rfl c₁_src (F.family.src τ).choice (heq_of_eq hc₁_src_true) c.1
      (hal_c1.2.2 true) hper hloc (c.2.1 + g₁₂ / 2 + 1) fun y hy => by
        have h1 : gam1 c (y 1) = 1 := gam1_one_of_le c (by dsimp only [g₁₂] at hy ⊢; linarith)
        have hu := (hAg₁ (y 1) (by dsimp only [g₁₂] at hg₁₂ hy; linarith [Nat.cast_nonneg (α := ℝ) D.R₀])).2.2
          (y 0 : FloerTime)
        refine ⟨heq_of_eq ?_, heq_of_eq ?_⟩
        · change xτ.raw.map.u ((y 0 : FloerTime), y 1) =
            x₁.raw.map.u (((y + !₂[0, -c.1]) 0 : FloerTime), (y + !₂[0, -c.1]) 1)
          have h0 : (y + !₂[0, -c.1]) 0 = y 0 := by change y 0 + 0 = y 0; ring
          have hy1 : (y + !₂[0, -c.1]) 1 = y 1 - c.1 := by change y 1 + -c.1 = y 1 - c.1; ring
          rw [h0, hy1]; exact hu
        · simp only [reflectAt, ↓reduceIte, h1, one_smul]
          have hsh : y - !₂[0, c.1] = y + !₂[0, -c.1] := by ext j; fin_cases j <;> simp [sub_eq_add_neg]
          rw [hsh]

/-- Piece 2 source glue operator `P₂.W →ₗ[ℝ] W_τ`. -/
private def mkTripleGlueW₂ (A : TripleAdapted D)
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR) (τ : Interval)
    (hg₁₂ : 2 * (D.R₀ : ℝ) + 16 ≤ ((F.c τ).1 - (F.c τ).2.1) / 2)
    (hg₂₃ : 2 * (D.R₀ : ℝ) + 16 ≤ ((F.c τ).2.1 - (F.c τ).2.2) / 2) :
    letI := F.family.normedWs τ; letI := F.family.spaceWs τ
    {L : A.P₂.W →ₗ[ℝ] F.family.Ws τ //
      ∀ w ξ, A.P₂.ms.rel w ξ →
        (F.family.src τ).rel (L w) (fun z => gam2 (F.c τ) (z 1) • ξ (z - !₂[0, (F.c τ).2.1]))} := by
  letI := F.family.normedWs τ
  letI := F.family.spaceWs τ
  set c := F.c τ
  have hgap₁₂ : 2 * ((D.R₀ : ℝ) + 2) ≤ c.1 - c.2.1 := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have hgap₂₃ : 2 * ((D.R₀ : ℝ) + 2) ≤ c.2.1 - c.2.2 := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have hgap₁₂_8 : 8 ≤ c.1 - c.2.1 := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have hgap₂₃_8 : 8 ≤ c.2.1 - c.2.2 := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  let xτ := (F.family.stage τ).includeData.1
  let x₂ := D.m₂.stage.includeData.1
  have hk6 : 6 ≤ k := x₂.raw.small.1
  have hAg₂ := triple_agrees_piece2 F τ hgap₁₂ hgap₂₃
  have hgam2_supp := gam2_tsupport_subset c hg₁₂ hg₂₃
  refine mkLinearFromRep A.P₂.ms.isRealization (F.family.src τ).isRealization (F.family.src τ).ae_rep
    (fun ξ z => gam2 c (z 1) • ξ (z - !₂[0, c.2.1]))
    (fun f g => by funext z; exact smul_add _ _ _)
    (fun a f => by funext z; exact smul_comm (gam2 c (z 1)) a (f (z - !₂[0, c.2.1])))
    (fun ξ hξ => ?_)
    (fun w f g hf hg => by
      have hae := source_rel_ae_eq A.P₂.ms hf hg
      have hsh := (measurePreserving_add_right volume (-!₂[0, c.2.1])).quasiMeasurePreserving.ae hae
      filter_upwards [hsh] with z hz; simp only [sub_eq_add_neg, hz])
  have hper : IsPeriodicAE (fun z => gam2 c (z 1) • ξ (z - !₂[0, c.2.1])) := by
    have hsh := (measurePreserving_add_right volume (-!₂[0, c.2.1])).quasiMeasurePreserving.ae hξ.1
    filter_upwards [hsh] with z hz
    have h1 : (z + planeDir 0) 1 = z 1 := by simp [planeDir]
    have hcomm : z + planeDir 0 - !₂[0, c.2.1] = (z - !₂[0, c.2.1]) + planeDir 0 := by abel
    simp only [h1, hcomm]; rw [sub_eq_add_neg, hz]
  have hloc : xτ.raw.IsLocalSobolev xτ.raw.k (fun z => gam2 c (z 1) • ξ (z - !₂[0, c.2.1])) :=
    isLocalSobolev_shiftCutoff (X_a := x₂.raw) (X_b := xτ.raw) rfl rfl k c.2.1
      (contDiff_gam2 c) isOpen_Ioo hgam2_supp
      (fun t ht s₀ => (hAg₂ t ht.1.le ht.2.le).2.2 s₀) hξ.2.1
  refine ⟨hper, hloc, fun b => isFloerTail_of_zero_far (x := xτ) (m := k) (by omega) le_rfl
    (F.family.src τ).choice b (fun z => gam2 c (z 1) • ξ (z - !₂[0, c.2.1]))
    hper hloc (max |c.1| |c.2.2| + 1) fun y hy => ?_⟩
  cases b with
  | true =>
    have h0 : gam2 c (y 1) = 0 := gam2_zero_of_ge c hgap₁₂_8 hgap₂₃_8 (by
      have := le_abs_self c.1; linarith [le_max_left |c.1| |c.2.2|, hgap₁₂_8])
    simp only [reflectAt, ↓reduceIte, h0, zero_smul]
  | false =>
    have h0 : gam2 c ((reflectAt false y) 1) = 0 := gam2_zero_of_le c hgap₁₂_8 hgap₂₃_8 (by
      have : (reflectAt false y) 1 = -y 1 := by simp [reflectAt, planeDir]; ring
      rw [this]; have := neg_le_abs c.2.2; linarith [le_max_right |c.1| |c.2.2|, hgap₂₃_8])
    simp only [h0, zero_smul]

/-- Piece 3 source glue operator `P₃.W →ₗ[ℝ] W_τ`. -/
private def mkTripleGlueW₃ (A : TripleAdapted D)
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR) (τ : Interval)
    (hg₁₂ : 2 * (D.R₀ : ℝ) + 16 ≤ ((F.c τ).1 - (F.c τ).2.1) / 2)
    (hg₂₃ : 2 * (D.R₀ : ℝ) + 16 ≤ ((F.c τ).2.1 - (F.c τ).2.2) / 2) :
    letI := F.family.normedWs τ; letI := F.family.spaceWs τ
    {L : A.P₃.W →ₗ[ℝ] F.family.Ws τ //
      ∀ w ξ, A.P₃.ms.rel w ξ →
        (F.family.src τ).rel (L w) (fun z => gam3 (F.c τ) (z 1) • ξ (z - !₂[0, (F.c τ).2.2]))} := by
  letI := F.family.normedWs τ
  letI := F.family.spaceWs τ
  set c := F.c τ
  set g₂₃ : ℝ := (c.2.1 - c.2.2) / 2
  have hgap₁₂ : 2 * ((D.R₀ : ℝ) + 2) ≤ c.1 - c.2.1 := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have hgap₂₃ : 2 * ((D.R₀ : ℝ) + 2) ≤ c.2.1 - c.2.2 := by dsimp only [g₂₃] at hg₂₃; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  let xτ := (F.family.stage τ).includeData.1
  let x₃ := D.m₃.stage.includeData.1
  have hδτ : xτ.raw.δ = δ := F.weight_const τ
  have hk6 : 6 ≤ k := x₃.raw.small.1
  have hAg₃ := triple_agrees_piece3 F τ hgap₁₂ hgap₂₃
  have hgam3_supp := gam3_tsupport_subset c hg₂₃
  refine mkLinearFromRep A.P₃.ms.isRealization (F.family.src τ).isRealization (F.family.src τ).ae_rep
    (fun ξ z => gam3 c (z 1) • ξ (z - !₂[0, c.2.2]))
    (fun f g => by funext z; exact smul_add _ _ _)
    (fun a f => by funext z; exact smul_comm (gam3 c (z 1)) a (f (z - !₂[0, c.2.2])))
    (fun ξ hξ => ?_)
    (fun w f g hf hg => by
      have hae := source_rel_ae_eq A.P₃.ms hf hg
      have hsh := (measurePreserving_add_right volume (-!₂[0, c.2.2])).quasiMeasurePreserving.ae hae
      filter_upwards [hsh] with z hz; simp only [sub_eq_add_neg, hz])
  have hper : IsPeriodicAE (fun z => gam3 c (z 1) • ξ (z - !₂[0, c.2.2])) := by
    have hsh := (measurePreserving_add_right volume (-!₂[0, c.2.2])).quasiMeasurePreserving.ae hξ.1
    filter_upwards [hsh] with z hz
    have h1 : (z + planeDir 0) 1 = z 1 := by simp [planeDir]
    have hcomm : z + planeDir 0 - !₂[0, c.2.2] = (z - !₂[0, c.2.2]) + planeDir 0 := by abel
    simp only [h1, hcomm]; rw [sub_eq_add_neg, hz]
  have hloc : xτ.raw.IsLocalSobolev xτ.raw.k (fun z => gam3 c (z 1) • ξ (z - !₂[0, c.2.2])) :=
    isLocalSobolev_shiftCutoff (X_a := x₃.raw) (X_b := xτ.raw) rfl rfl k c.2.2
      (contDiff_gam3 c) isOpen_Iio hgam3_supp
      (fun t ht s₀ => (hAg₃ t (le_of_lt ht)).2.2 s₀) hξ.2.1
  obtain ⟨c₃_src, _, _, hc₃_src_false, _⟩ := mkEndConstNormChoice D.m₃ D.R₀ D.hSmooth₃
    D.A_r ((F.family.src τ).choice.tube false)
  refine ⟨hper, hloc, fun b => ?_⟩
  cases b with
  | true =>
    exact isFloerTail_of_zero_far (x := xτ) (m := k) (by omega) le_rfl
      (F.family.src τ).choice true (fun z => gam3 c (z 1) • ξ (z - !₂[0, c.2.2]))
      hper hloc (c.2.1 - g₂₃ / 2 + 1) fun y hy => by
        have h0 : gam3 c (y 1) = 0 := gam3_zero_of_le c (by dsimp only [g₂₃] at hy ⊢; linarith)
        simp only [reflectAt, ↓reduceIte, h0, zero_smul]
  | false =>
    have hal_c3 := alongSet_change A.P₃.ms.choice c₃_src k (by omega) le_rfl hξ
    have hk4_τ : 4 ≤ k := by omega
    exact isFloerTail_of_shift_far_any (x_a := x₃) (x_b := xτ) rfl rfl hδτ.symm hk4_τ le_rfl
      false HEq.rfl c₃_src (F.family.src τ).choice (heq_of_eq hc₃_src_false) c.2.2
      (hal_c3.2.2 false) hper hloc (-(c.2.1 - g₂₃ / 2 - 1) + 1) fun y hy => by
        have h1 : gam3 c (-y 1) = 1 := gam3_one_of_le c (by dsimp only [g₂₃] at hy ⊢; linarith)
        have hu := (hAg₃ (-y 1) (by dsimp only [g₂₃] at hg₂₃ hy; linarith [Nat.cast_nonneg (α := ℝ) D.R₀])).2.2
          (y 0 : FloerTime)
        have href : reflectAt false y = !₂[y 0, -y 1] := by
          ext j; fin_cases j <;> simp [reflectAt, planeDir]; ring
        have href2 : reflectAt false (y + !₂[0, c.2.2]) = !₂[y 0, -y 1 - c.2.2] := by
          ext j; fin_cases j <;> simp [reflectAt, planeDir]; ring
        simp only [Bool.false_eq_true, ↓reduceIte, neg_neg]
        refine ⟨heq_of_eq ?_, heq_of_eq ?_⟩
        · change xτ.raw.map.u ((y 0 : FloerTime), -y 1) =
            x₃.raw.map.u (((y + !₂[0, c.2.2]) 0 : FloerTime), -(y + !₂[0, c.2.2]) 1)
          have h0 : (y + !₂[0, c.2.2]) 0 = y 0 := by change y 0 + 0 = y 0; ring
          have hy1 : -(y + !₂[0, c.2.2]) 1 = -y 1 - c.2.2 := by
            change -(y 1 + c.2.2) = -y 1 - c.2.2; ring
          rw [h0, hy1]; exact hu
        · rw [href, href2]
          have hcoord : (!₂[y 0, -y 1] : PlaneCoord) 1 = -y 1 := rfl
          have hsub : (!₂[y 0, -y 1] : PlaneCoord) - !₂[0, c.2.2] = !₂[y 0, -y 1 - c.2.2] := by
            ext j; fin_cases j
            · simp
            · change -y 1 - c.2.2 = -y 1 - c.2.2; rfl
          rw [hcoord, h1, one_smul, hsub]; try rfl

/-- Bundled continuous projection blocks of `PZ : A.Z →L[ℝ] A.Z`. -/
private structure TriplePZData (A : TripleAdapted D) (c : ℝ × ℝ × ℝ) : Type 1 where
  P11 : A.P₁.Y →L[ℝ] A.P₁.Y
  P12 : A.P₂.Y →L[ℝ] A.P₁.Y
  P21 : A.P₁.Y →L[ℝ] A.P₂.Y
  P22 : A.P₂.Y →L[ℝ] A.P₂.Y
  P23 : A.P₃.Y →L[ℝ] A.P₂.Y
  P32 : A.P₂.Y →L[ℝ] A.P₃.Y
  P33 : A.P₃.Y →L[ℝ] A.P₃.Y
  hP11 : ∀ u η, A.P₁.mt.rel u η → A.P₁.mt.rel (P11 u) (fun z => chi1 c (z 1 + c.1) • η z)
  hP12 : ∀ u η, A.P₂.mt.rel u η → A.P₁.mt.rel (P12 u)
    (fun z => (chi1 c (c.1 - -z 1) * gam2 c (c.1 - -z 1)) • η (z - !₂[0, -(2 * ((c.1 - c.2.1) / 2))]))
  hP21 : ∀ u η, A.P₁.mt.rel u η → A.P₂.mt.rel (P21 u)
    (fun z => (chi2 c (c.2.1 + z 1) * gam1 c (c.2.1 + z 1)) • η (z - !₂[0, 2 * ((c.1 - c.2.1) / 2)]))
  hP22 : ∀ u η, A.P₂.mt.rel u η → A.P₂.mt.rel (P22 u) (fun z => chi2 c (z 1 + c.2.1) • η z)
  hP23 : ∀ u η, A.P₃.mt.rel u η → A.P₂.mt.rel (P23 u)
    (fun z => (chi2 c (c.2.1 - -z 1) * gam3 c (c.2.1 - -z 1)) • η (z - !₂[0, -(2 * ((c.2.1 - c.2.2) / 2))]))
  hP32 : ∀ u η, A.P₂.mt.rel u η → A.P₃.mt.rel (P32 u)
    (fun z => (chi3 c (c.2.2 + z 1) * gam2 c (c.2.2 + z 1)) • η (z - !₂[0, 2 * ((c.2.1 - c.2.2) / 2)]))
  hP33 : ∀ u η, A.P₃.mt.rel u η → A.P₃.mt.rel (P33 u) (fun z => chi3 c (z 1 + c.2.2) • η z)

private def TriplePZData.PZ {A : TripleAdapted D} {c : ℝ × ℝ × ℝ} (P : TriplePZData A c) :
    A.Z →L[ℝ] A.Z :=
  let p1 : A.Z →L[ℝ] A.P₁.Y := ContinuousLinearMap.fst ℝ A.P₁.Y (A.P₂.Y × A.P₃.Y)
  let p2 : A.Z →L[ℝ] A.P₂.Y := (ContinuousLinearMap.fst ℝ A.P₂.Y A.P₃.Y).comp
    (ContinuousLinearMap.snd ℝ A.P₁.Y (A.P₂.Y × A.P₃.Y))
  let p3 : A.Z →L[ℝ] A.P₃.Y := (ContinuousLinearMap.snd ℝ A.P₂.Y A.P₃.Y).comp
    (ContinuousLinearMap.snd ℝ A.P₁.Y (A.P₂.Y × A.P₃.Y))
  (P.P11.comp p1 + P.P12.comp p2).prod
    ((P.P21.comp p1 + P.P22.comp p2 + P.P23.comp p3).prod (P.P32.comp p2 + P.P33.comp p3))

private def mkTriplePZData (A : TripleAdapted D) (c : ℝ × ℝ × ℝ)
    (hg₁₂ : 2 * (D.R₀ : ℝ) + 16 ≤ (c.1 - c.2.1) / 2)
    (hg₂₃ : 2 * (D.R₀ : ℝ) + 16 ≤ (c.2.1 - c.2.2) / 2) :
    TriplePZData A c := by
  set g₁₂ : ℝ := (c.1 - c.2.1) / 2
  set g₂₃ : ℝ := (c.2.1 - c.2.2) / 2
  have hgap₁₂_8 : 8 ≤ c.1 - c.2.1 := by dsimp only [g₁₂] at hg₁₂; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have hgap₂₃_8 : 8 ≤ c.2.1 - c.2.2 := by dsimp only [g₂₃] at hg₂₃; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have hgap₁₃_2 : 2 ≤ c.1 - c.2.2 := by linarith
  have hBsu_ex := exists_stepUp_deriv_bound (k - 1)
  let B_su : ℝ := Classical.choose hBsu_ex
  have hBsu0 : 0 ≤ B_su := (Classical.choose_spec hBsu_ex).1
  have hBsu := (Classical.choose_spec hBsu_ex).2
  let hP11 := diagAxisMulY A.P₁ (fun t => chi1 c (t + c.1))
    ((contDiff_chi1 c).comp (contDiff_id.add contDiff_const))
    (fun t ht => chi1_one_of_le c (by
      have := (abs_le.mp ht).1; dsimp only [g₁₂] at hg₁₂; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]))
    hBsu0 (fun r hr t => by
      have heq : (fun s => chi1 c (s + c.1)) = stepUp (-g₁₂ - 1 / 2) := by
        funext s; unfold chi1 stepUp; congr 1; dsimp only [g₁₂]; ring
      rw [heq]; exact hBsu _ r hr t)
  let hP33 := diagAxisMulY A.P₃ (fun t => chi3 c (t + c.2.2))
    ((contDiff_chi3 c).comp (contDiff_id.add contDiff_const))
    (fun t ht => chi3_one_of_le c (by
      have := (abs_le.mp ht).2; dsimp only [g₂₃] at hg₂₃; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]))
    (by linarith : 0 ≤ B_su + 1) (fun r hr t => by
      have heq : (fun s => chi3 c (s + c.2.2)) = fun s => 1 - stepUp (g₂₃ - 1 / 2) s := by
        funext s; unfold chi3 stepDown stepUp; congr 2; dsimp only [g₂₃]; ring
      rw [heq]
      cases r with
      | zero =>
        rw [iteratedDeriv_zero]
        have hnn : 0 ≤ 1 - stepUp (g₂₃ - 1 / 2) t := stepDown_nonneg _ _
        have hle : 1 - stepUp (g₂₃ - 1 / 2) t ≤ 1 := stepDown_le_one _ _
        rw [abs_of_nonneg hnn]; linarith
      | succ r =>
        rw [iteratedDeriv_succ']
        have hd : deriv (fun s => 1 - stepUp (g₂₃ - 1 / 2) s) = fun s => -deriv (stepUp (g₂₃ - 1 / 2)) s := by
          funext s; exact deriv_stepDown_eq _ s
        rw [hd, iteratedDeriv_neg, abs_neg, ← iteratedDeriv_succ']
        exact (hBsu _ (r + 1) hr t).trans (by linarith))
  have hP22_bd : ∃ B : ℝ, 0 ≤ B ∧ ∀ r ≤ k - 1, ∀ t : ℝ,
      |iteratedDeriv r (fun s => chi2 c (s + c.2.1)) t| ≤ B :=
    exists_compact_deriv_bound (u := -g₂₃ - 1 / 2) (v := g₁₂ + 1 / 2)
      (((contDiff_chi2 c).comp (contDiff_id.add contDiff_const)) :
        ContDiff ℝ ∞ (fun s => chi2 c (s + c.2.1)))
      (fun t ht => by
        rcases ht with hlt | hgt
        · exact chi2_zero_of_le c hgap₁₃_2 (by dsimp only [g₂₃] at hlt; linarith)
        · exact chi2_zero_of_ge c hgap₁₃_2 (by dsimp only [g₁₂] at hgt; linarith))
      (k - 1)
  let B22 : ℝ := Classical.choose hP22_bd
  have hB22_0 : 0 ≤ B22 := (Classical.choose_spec hP22_bd).1
  have hB22 := (Classical.choose_spec hP22_bd).2
  let hP22 := diagAxisMulY A.P₂ (fun t => chi2 c (t + c.2.1))
    ((contDiff_chi2 c).comp (contDiff_id.add contDiff_const))
    (fun t ht => chi2_one_of_mem c
      (by have := (abs_le.mp ht).1; dsimp only [g₂₃] at hg₂₃; linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
      (by have := (abs_le.mp ht).2; dsimp only [g₁₂] at hg₁₂; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]))
    hB22_0 hB22
  let hP12 := crossTailShiftY A.P₂ A.P₁ D.hSmooth₂ D.hSmooth₁ false rfl
    (by show HEq (A.P₂.c.tube true) (A.P₁.c.tube false); rw [A.P₂.tube_true, A.P₁.tube_false])
    (fun s₁ s₂ h1 h2 => (end_HJ_match_12 D s₂ s₁
      (by simpa only [Bool.false_eq_true, ↓reduceIte] using h2)
      (by simpa only [Bool.not_false, ↓reduceIte] using h1)).2.symm)
    g₁₂ (g₁₂ / 2) (g₁₂ + 1 / 2) (by linarith) (by linarith) (by linarith)
    (fun t => chi1 c (c.1 - t) * gam2 c (c.1 - t))
    (((contDiff_chi1 c).comp (contDiff_const.sub contDiff_id)).mul
      ((contDiff_gam2 c).comp (contDiff_const.sub contDiff_id)))
    (fun t ht => by
      dsimp only
      rcases ht with hlt | hgt
      · rw [gam2_zero_of_ge c hgap₁₂_8 hgap₂₃_8 (by dsimp only [g₁₂] at hlt ⊢; linarith), mul_zero]
      · rw [chi1_zero_of_le c (by dsimp only [g₁₂] at hgt ⊢; linarith), zero_mul])
  let hP21 := crossTailShiftY A.P₁ A.P₂ D.hSmooth₁ D.hSmooth₂ true rfl
    (by show HEq (A.P₁.c.tube false) (A.P₂.c.tube true); rw [A.P₁.tube_false, A.P₂.tube_true])
    (fun s₁ s₂ h1 h2 => (end_HJ_match_12 D s₁ s₂
      (by simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] using h1)
      (by simpa only [↓reduceIte] using h2)).2)
    g₁₂ (g₁₂ / 2) (g₁₂ + 1 / 2) (by linarith) (by linarith) (by linarith)
    (fun t => chi2 c (c.2.1 + t) * gam1 c (c.2.1 + t))
    (((contDiff_chi2 c).comp (contDiff_const.add contDiff_id)).mul
      ((contDiff_gam1 c).comp (contDiff_const.add contDiff_id)))
    (fun t ht => by
      dsimp only
      rcases ht with hlt | hgt
      · rw [gam1_zero_of_le c (by dsimp only [g₁₂] at hlt ⊢; linarith), mul_zero]
      · rw [chi2_zero_of_ge c hgap₁₃_2 (by dsimp only [g₁₂] at hgt ⊢; linarith), zero_mul])
  let hP23 := crossTailShiftY A.P₃ A.P₂ D.hSmooth₃ D.hSmooth₂ false rfl
    (by show HEq (A.P₃.c.tube true) (A.P₂.c.tube false); rw [A.P₃.tube_true, A.P₂.tube_false])
    (fun s₁ s₂ h1 h2 => (end_HJ_match_23 D s₂ s₁
      (by simpa only [Bool.false_eq_true, ↓reduceIte] using h2)
      (by simpa only [Bool.not_false, ↓reduceIte] using h1)).2.symm)
    g₂₃ (g₂₃ / 2) (g₂₃ + 1 / 2) (by linarith) (by linarith) (by linarith)
    (fun t => chi2 c (c.2.1 - t) * gam3 c (c.2.1 - t))
    (((contDiff_chi2 c).comp (contDiff_const.sub contDiff_id)).mul
      ((contDiff_gam3 c).comp (contDiff_const.sub contDiff_id)))
    (fun t ht => by
      dsimp only
      rcases ht with hlt | hgt
      · rw [gam3_zero_of_le c (by dsimp only [g₂₃] at hlt ⊢; linarith), mul_zero]
      · rw [chi2_zero_of_le c hgap₁₃_2 (by dsimp only [g₂₃] at hgt ⊢; linarith), zero_mul])
  let hP32 := crossTailShiftY A.P₂ A.P₃ D.hSmooth₂ D.hSmooth₃ true rfl
    (by show HEq (A.P₂.c.tube false) (A.P₃.c.tube true); rw [A.P₂.tube_false, A.P₃.tube_true])
    (fun s₁ s₂ h1 h2 => (end_HJ_match_23 D s₁ s₂
      (by simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] using h1)
      (by simpa only [↓reduceIte] using h2)).2)
    g₂₃ (g₂₃ / 2) (g₂₃ + 1 / 2) (by linarith) (by linarith) (by linarith)
    (fun t => chi3 c (c.2.2 + t) * gam2 c (c.2.2 + t))
    (((contDiff_chi3 c).comp (contDiff_const.add contDiff_id)).mul
      ((contDiff_gam2 c).comp (contDiff_const.add contDiff_id)))
    (fun t ht => by
      dsimp only
      rcases ht with hlt | hgt
      · rw [gam2_zero_of_le c hgap₁₂_8 hgap₂₃_8 (by dsimp only [g₂₃] at hlt ⊢; linarith), mul_zero]
      · rw [chi3_zero_of_le c (by dsimp only [g₂₃] at hgt ⊢; linarith), zero_mul])
  exact
    { P11 := hP11.1, P12 := hP12.1, P21 := hP21.1, P22 := hP22.1,
      P23 := hP23.1, P32 := hP32.1, P33 := hP33.1,
      hP11 := hP11.2,
      hP12 := fun u η hη => by simpa only [Bool.false_eq_true, ↓reduceIte] using hP12.2 u η hη,
      hP21 := fun u η hη => by simpa only [↓reduceIte] using hP21.2 u η hη,
      hP22 := hP22.2,
      hP23 := fun u η hη => by simpa only [Bool.false_eq_true, ↓reduceIte] using hP23.2 u η hη,
      hP32 := fun u η hη => by simpa only [↓reduceIte] using hP32.2 u η hη,
      hP33 := hP33.2 }

/-- Bundled commutator error blocks `E12, E21, E23, E32` and total `EZ : A.Z →L[ℝ] A.Z`. -/
private structure TripleEZData (A : TripleAdapted D) (c : ℝ × ℝ × ℝ) : Type 1 where
  E12 : A.P₂.W →L[ℝ] A.P₁.Y
  E21 : A.P₁.W →L[ℝ] A.P₂.Y
  E23 : A.P₃.W →L[ℝ] A.P₂.Y
  E32 : A.P₂.W →L[ℝ] A.P₃.Y
  EZ : A.Z →L[ℝ] A.Z
  hEZ_def : ∀ u : A.Z, EZ u =
    (E12 (A.P₂.Q u.2.1).2,
     (E21 (A.P₁.Q u.1).2 + E23 (A.P₃.Q u.2.2).2,
      E32 (A.P₂.Q u.2.1).2))
  hE12_rel : ∀ w ξ, A.P₂.ms.rel w ξ → A.P₁.mt.rel (E12 w)
    (commForm D.m₁.stage.includeData.1.raw (fun t => -stepUp (-((c.1 - c.2.1) / 2) / 2 - 1) t)
      (fun y => ξ (y - !₂[0, -(2 * ((c.1 - c.2.1) / 2))])))
  hE21_rel : ∀ w ξ, A.P₁.ms.rel w ξ → A.P₂.mt.rel (E21 w)
    (commForm D.m₂.stage.includeData.1.raw (fun t => gam1 c (t + c.2.1))
      (fun y => ξ (y - !₂[0, 2 * ((c.1 - c.2.1) / 2)])))
  hE23_rel : ∀ w ξ, A.P₃.ms.rel w ξ → A.P₂.mt.rel (E23 w)
    (commForm D.m₂.stage.includeData.1.raw (fun t => gam3 c (t + c.2.1))
      (fun y => ξ (y - !₂[0, -(2 * ((c.2.1 - c.2.2) / 2))])))
  hE32_rel : ∀ w ξ, A.P₂.ms.rel w ξ → A.P₃.mt.rel (E32 w)
    (commForm D.m₃.stage.includeData.1.raw (fun t => stepUp (((c.2.1 - c.2.2) / 2) / 2) t)
      (fun y => ξ (y - !₂[0, 2 * ((c.2.1 - c.2.2) / 2)])))
  hEZ_norm : ‖EZ‖ ≤ A.C_err * Real.exp (-δ * min ((c.1 - c.2.1) / 2) ((c.2.1 - c.2.2) / 2))

private def mkTripleEZData (A : TripleAdapted D) (c : ℝ × ℝ × ℝ)
    (hg₁₂ : 2 * (D.R₀ : ℝ) + 16 ≤ (c.1 - c.2.1) / 2)
    (hg₂₃ : 2 * (D.R₀ : ℝ) + 16 ≤ (c.2.1 - c.2.2) / 2) :
    TripleEZData A c := by
  set g₁₂ : ℝ := (c.1 - c.2.1) / 2
  set g₂₃ : ℝ := (c.2.1 - c.2.2) / 2
  have hE21_ex := A.hComm₂₁ g₁₂ (g₁₂ / 2) (g₁₂ / 2 + 1) A.B_d A.B_d_nn
    (by linarith) (by linarith) (by linarith)
    (fun t => gam1 c (t + c.2.1))
    ((contDiff_gam1 c).comp (contDiff_id.add contDiff_const))
    (fun t ht => by
      have heq : (fun s => gam1 c (s + c.2.1)) = stepUp (g₁₂ / 2) := by
        funext s; unfold gam1 stepUp; congr 1; dsimp only [g₁₂]; ring
      rw [heq]; exact deriv_stepUp_zero_outside ht)
    (fun r hr t => by
      have heq : (fun s => gam1 c (s + c.2.1)) = stepUp (g₁₂ / 2) := by
        funext s; unfold gam1 stepUp; congr 1; dsimp only [g₁₂]; ring
      rw [heq]; exact A.hB_d _ r hr t)
  have hE12_ex := A.hComm₁₂ g₁₂ (g₁₂ / 2) (g₁₂ / 2 + 1) A.B_d A.B_d_nn
    (by linarith) (by linarith) (by linarith)
    (fun t => -stepUp (-g₁₂ / 2 - 1) t)
    ((contDiff_stepUp _).neg)
    (fun t ht => by
      rw [deriv_neg_fun]
      have h0 : deriv (stepUp (-g₁₂ / 2 - 1)) t = 0 := deriv_stepUp_zero_outside (by
        rcases ht with h | h
        · right; linarith
        · left; linarith)
      rw [h0, neg_zero])
    (fun r hr t => by
      have hd : deriv (fun s => -stepUp (-g₁₂ / 2 - 1) s) = fun s => -deriv (stepUp (-g₁₂ / 2 - 1)) s := by
        funext s; exact deriv_neg_fun _ s
      rw [hd, iteratedDeriv_neg, abs_neg]; exact A.hB_d _ r hr t)
  have hE32_ex := A.hComm₃₂ g₂₃ (g₂₃ / 2) (g₂₃ / 2 + 1) A.B_d A.B_d_nn
    (by linarith) (by linarith) (by linarith)
    (fun t => stepUp (g₂₃ / 2) t)
    (contDiff_stepUp _)
    (fun t ht => deriv_stepUp_zero_outside ht)
    (fun r hr t => A.hB_d _ r hr t)
  have hE23_ex := A.hComm₂₃ g₂₃ (g₂₃ / 2) (g₂₃ / 2 + 1) A.B_d A.B_d_nn
    (by linarith) (by linarith) (by linarith)
    (fun t => gam3 c (t + c.2.1))
    ((contDiff_gam3 c).comp (contDiff_id.add contDiff_const))
    (fun t ht => by
      have heq : (fun s => gam3 c (s + c.2.1)) = stepDown (-g₂₃ / 2 - 1) := by
        funext s; unfold gam3 stepDown stepUp; congr 2; dsimp only [g₂₃]; ring
      rw [heq, deriv_stepDown_eq]
      have h0 : deriv (stepUp (-g₂₃ / 2 - 1)) t = 0 := deriv_stepUp_zero_outside (by
        rcases ht with h | h
        · right; linarith
        · left; linarith)
      rw [h0, neg_zero])
    (fun r hr t => by
      have heq : (fun s => gam3 c (s + c.2.1)) = stepDown (-g₂₃ / 2 - 1) := by
        funext s; unfold gam3 stepDown stepUp; congr 2; dsimp only [g₂₃]; ring
      have hd : deriv (fun s => gam3 c (s + c.2.1)) = fun s => -deriv (stepUp (-g₂₃ / 2 - 1)) s := by
        funext s; rw [heq]; exact deriv_stepDown_eq _ s
      rw [hd, iteratedDeriv_neg, abs_neg]; exact A.hB_d _ r hr t)
  let E21_op := Classical.choose hE21_ex
  have hE21_norm := (Classical.choose_spec hE21_ex).1
  have hE21_rel := (Classical.choose_spec hE21_ex).2
  let E12_op := Classical.choose hE12_ex
  have hE12_norm := (Classical.choose_spec hE12_ex).1
  have hE12_rel := (Classical.choose_spec hE12_ex).2
  let E32_op := Classical.choose hE32_ex
  have hE32_norm := (Classical.choose_spec hE32_ex).1
  have hE32_rel := (Classical.choose_spec hE32_ex).2
  let E23_op := Classical.choose hE23_ex
  have hE23_norm := (Classical.choose_spec hE23_ex).1
  have hE23_rel := (Classical.choose_spec hE23_ex).2
  let p1 : A.Z →L[ℝ] A.P₁.Y := ContinuousLinearMap.fst ℝ A.P₁.Y (A.P₂.Y × A.P₃.Y)
  let p2 : A.Z →L[ℝ] A.P₂.Y := (ContinuousLinearMap.fst ℝ A.P₂.Y A.P₃.Y).comp
    (ContinuousLinearMap.snd ℝ A.P₁.Y (A.P₂.Y × A.P₃.Y))
  let p3 : A.Z →L[ℝ] A.P₃.Y := (ContinuousLinearMap.snd ℝ A.P₂.Y A.P₃.Y).comp
    (ContinuousLinearMap.snd ℝ A.P₁.Y (A.P₂.Y × A.P₃.Y))
  let Q1w : A.Z →L[ℝ] A.P₁.W := (ContinuousLinearMap.snd ℝ (Aux D.C₁.n) A.P₁.W).comp (A.P₁.Q.comp p1)
  let Q2w : A.Z →L[ℝ] A.P₂.W := (ContinuousLinearMap.snd ℝ (Aux D.C₂.n) A.P₂.W).comp (A.P₂.Q.comp p2)
  let Q3w : A.Z →L[ℝ] A.P₃.W := (ContinuousLinearMap.snd ℝ (Aux D.C₃.n) A.P₃.W).comp (A.P₃.Q.comp p3)
  let EZ1 : A.Z →L[ℝ] A.P₁.Y := E12_op.comp Q2w
  let EZ2 : A.Z →L[ℝ] A.P₂.Y := E21_op.comp Q1w + E23_op.comp Q3w
  let EZ3 : A.Z →L[ℝ] A.P₃.Y := E32_op.comp Q2w
  let EZ : A.Z →L[ℝ] A.Z := EZ1.prod (EZ2.prod EZ3)
  have hQ1 : ‖Q1w‖ ≤ ‖A.P₁.Q‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u =>
      calc ‖Q1w u‖ ≤ ‖A.P₁.Q u.1‖ := le_max_right _ _
        _ ≤ ‖A.P₁.Q‖ * ‖u.1‖ := A.P₁.Q.le_opNorm _
        _ ≤ ‖A.P₁.Q‖ * ‖u‖ := mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)
  have hQ2 : ‖Q2w‖ ≤ ‖A.P₂.Q‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u =>
      calc ‖Q2w u‖ ≤ ‖A.P₂.Q u.2.1‖ := le_max_right _ _
        _ ≤ ‖A.P₂.Q‖ * ‖u.2.1‖ := A.P₂.Q.le_opNorm _
        _ ≤ ‖A.P₂.Q‖ * ‖u‖ :=
            mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _)
  have hQ3 : ‖Q3w‖ ≤ ‖A.P₃.Q‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u =>
      calc ‖Q3w u‖ ≤ ‖A.P₃.Q u.2.2‖ := le_max_right _ _
        _ ≤ ‖A.P₃.Q‖ * ‖u.2.2‖ := A.P₃.Q.le_opNorm _
        _ ≤ ‖A.P₃.Q‖ * ‖u‖ :=
            mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _)
  have hEZ_norm : ‖EZ‖ ≤ A.C_err * Real.exp (-δ * min g₁₂ g₂₃) := by
    have hδ_nn : 0 ≤ δ := D.m₁.stage.includeData.1.raw.small.2.1.le
    have hexp₁₂ : Real.exp (2 * δ * (g₁₂ / 2 + 1 - g₁₂)) ≤
        Real.exp (2 * δ) * Real.exp (-δ * min g₁₂ g₂₃) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hmin : min g₁₂ g₂₃ ≤ g₁₂ := min_le_left _ _
      nlinarith
    have hexp₂₃ : Real.exp (2 * δ * (g₂₃ / 2 + 1 - g₂₃)) ≤
        Real.exp (2 * δ) * Real.exp (-δ * min g₁₂ g₂₃) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hmin : min g₁₂ g₂₃ ≤ g₂₃ := min_le_right _ _
      nlinarith
    set K_base : ℝ := (k : ℝ) * ((2 : ℝ) ^ (k - 1) * A.B_d) * Real.exp (2 * δ) * Real.exp (-δ * min g₁₂ g₂₃)
    have hKb_nn : 0 ≤ K_base := by have := A.B_d_nn; positivity
    have h12_le : ‖EZ1‖ ≤ A.C₁₂ * ‖A.P₂.Q‖ * K_base := by
      calc ‖EZ1‖ ≤ ‖E12_op‖ * ‖Q2w‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (A.C₁₂ * ((k : ℝ) * ((2 : ℝ) ^ (k - 1) * A.B_d) * Real.exp (2 * δ * (g₁₂ / 2 + 1 - g₁₂)))) * ‖A.P₂.Q‖ :=
            mul_le_mul hE12_norm hQ2 (norm_nonneg _) (by have := A.C₁₂_nn; have := A.B_d_nn; positivity)
        _ ≤ (A.C₁₂ * ((k : ℝ) * ((2 : ℝ) ^ (k - 1) * A.B_d) * (Real.exp (2 * δ) * Real.exp (-δ * min g₁₂ g₂₃)))) * ‖A.P₂.Q‖ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp₁₂ (by have := A.B_d_nn; positivity)) A.C₁₂_nn) (norm_nonneg _)
        _ = A.C₁₂ * ‖A.P₂.Q‖ * K_base := by dsimp only [K_base]; ring
    have h21_le : ‖E21_op.comp Q1w‖ ≤ A.C₂₁ * ‖A.P₁.Q‖ * K_base := by
      calc ‖E21_op.comp Q1w‖ ≤ ‖E21_op‖ * ‖Q1w‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (A.C₂₁ * ((k : ℝ) * ((2 : ℝ) ^ (k - 1) * A.B_d) * Real.exp (2 * δ * (g₁₂ / 2 + 1 - g₁₂)))) * ‖A.P₁.Q‖ :=
            mul_le_mul hE21_norm hQ1 (norm_nonneg _) (by have := A.C₂₁_nn; have := A.B_d_nn; positivity)
        _ ≤ (A.C₂₁ * ((k : ℝ) * ((2 : ℝ) ^ (k - 1) * A.B_d) * (Real.exp (2 * δ) * Real.exp (-δ * min g₁₂ g₂₃)))) * ‖A.P₁.Q‖ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp₁₂ (by have := A.B_d_nn; positivity)) A.C₂₁_nn) (norm_nonneg _)
        _ = A.C₂₁ * ‖A.P₁.Q‖ * K_base := by dsimp only [K_base]; ring
    have h23_le : ‖E23_op.comp Q3w‖ ≤ A.C₂₃ * ‖A.P₃.Q‖ * K_base := by
      calc ‖E23_op.comp Q3w‖ ≤ ‖E23_op‖ * ‖Q3w‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (A.C₂₃ * ((k : ℝ) * ((2 : ℝ) ^ (k - 1) * A.B_d) * Real.exp (2 * δ * (g₂₃ / 2 + 1 - g₂₃)))) * ‖A.P₃.Q‖ :=
            mul_le_mul hE23_norm hQ3 (norm_nonneg _) (by have := A.C₂₃_nn; have := A.B_d_nn; positivity)
        _ ≤ (A.C₂₃ * ((k : ℝ) * ((2 : ℝ) ^ (k - 1) * A.B_d) * (Real.exp (2 * δ) * Real.exp (-δ * min g₁₂ g₂₃)))) * ‖A.P₃.Q‖ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp₂₃ (by have := A.B_d_nn; positivity)) A.C₂₃_nn) (norm_nonneg _)
        _ = A.C₂₃ * ‖A.P₃.Q‖ * K_base := by dsimp only [K_base]; ring
    have h32_le : ‖EZ3‖ ≤ A.C₃₂ * ‖A.P₂.Q‖ * K_base := by
      calc ‖EZ3‖ ≤ ‖E32_op‖ * ‖Q2w‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (A.C₃₂ * ((k : ℝ) * ((2 : ℝ) ^ (k - 1) * A.B_d) * Real.exp (2 * δ * (g₂₃ / 2 + 1 - g₂₃)))) * ‖A.P₂.Q‖ :=
            mul_le_mul hE32_norm hQ2 (norm_nonneg _) (by have := A.C₃₂_nn; have := A.B_d_nn; positivity)
        _ ≤ (A.C₃₂ * ((k : ℝ) * ((2 : ℝ) ^ (k - 1) * A.B_d) * (Real.exp (2 * δ) * Real.exp (-δ * min g₁₂ g₂₃)))) * ‖A.P₂.Q‖ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp₂₃ (by have := A.B_d_nn; positivity)) A.C₃₂_nn) (norm_nonneg _)
        _ = A.C₃₂ * ‖A.P₂.Q‖ * K_base := by dsimp only [K_base]; ring
    have hsum_eq : (A.C₁₂ * ‖A.P₂.Q‖ + A.C₂₁ * ‖A.P₁.Q‖ + A.C₂₃ * ‖A.P₃.Q‖ + A.C₃₂ * ‖A.P₂.Q‖) * K_base =
        A.C_err * Real.exp (-δ * min g₁₂ g₂₃) := by
      unfold TripleAdapted.C_err; dsimp only [K_base]; ring
    have hnn12 : 0 ≤ A.C₁₂ * ‖A.P₂.Q‖ * K_base := mul_nonneg (mul_nonneg A.C₁₂_nn (norm_nonneg _)) hKb_nn
    have hnn21 : 0 ≤ A.C₂₁ * ‖A.P₁.Q‖ * K_base := mul_nonneg (mul_nonneg A.C₂₁_nn (norm_nonneg _)) hKb_nn
    have hnn23 : 0 ≤ A.C₂₃ * ‖A.P₃.Q‖ * K_base := mul_nonneg (mul_nonneg A.C₂₃_nn (norm_nonneg _)) hKb_nn
    have hnn32 : 0 ≤ A.C₃₂ * ‖A.P₂.Q‖ * K_base := mul_nonneg (mul_nonneg A.C₃₂_nn (norm_nonneg _)) hKb_nn
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg A.C_err_nonneg (Real.exp_pos _).le) fun u => ?_
    rw [Prod.norm_def, Prod.norm_def, ← hsum_eq]
    have hb1 : ‖EZ1 u‖ ≤ A.C₁₂ * ‖A.P₂.Q‖ * K_base * ‖u‖ :=
      (EZ1.le_opNorm u).trans (mul_le_mul_of_nonneg_right h12_le (norm_nonneg _))
    have hb2 : ‖EZ2 u‖ ≤ (A.C₂₁ * ‖A.P₁.Q‖ * K_base + A.C₂₃ * ‖A.P₃.Q‖ * K_base) * ‖u‖ := by
      calc ‖EZ2 u‖ = ‖(E21_op.comp Q1w) u + (E23_op.comp Q3w) u‖ := rfl
        _ ≤ ‖(E21_op.comp Q1w) u‖ + ‖(E23_op.comp Q3w) u‖ := norm_add_le _ _
        _ ≤ ‖E21_op.comp Q1w‖ * ‖u‖ + ‖E23_op.comp Q3w‖ * ‖u‖ :=
            add_le_add ((E21_op.comp Q1w).le_opNorm u) ((E23_op.comp Q3w).le_opNorm u)
        _ ≤ (A.C₂₁ * ‖A.P₁.Q‖ * K_base + A.C₂₃ * ‖A.P₃.Q‖ * K_base) * ‖u‖ := by
            rw [add_mul]; exact add_le_add (mul_le_mul_of_nonneg_right h21_le (norm_nonneg _))
              (mul_le_mul_of_nonneg_right h23_le (norm_nonneg _))
    have hb3 : ‖EZ3 u‖ ≤ A.C₃₂ * ‖A.P₂.Q‖ * K_base * ‖u‖ :=
      (EZ3.le_opNorm u).trans (mul_le_mul_of_nonneg_right h32_le (norm_nonneg _))
    refine max_le (hb1.trans ?_) (max_le (hb2.trans ?_) (hb3.trans ?_))
    · nlinarith [norm_nonneg u]
    · nlinarith [norm_nonneg u]
    · nlinarith [norm_nonneg u]
  exact
    { E12 := E12_op, E21 := E21_op, E23 := E23_op, E32 := E32_op, EZ := EZ,
      hEZ_def := fun _ => rfl,
      hE12_rel := hE12_rel, hE21_rel := hE21_rel, hE23_rel := hE23_rel, hE32_rel := hE32_rel,
      hEZ_norm := hEZ_norm }

/-- Pointwise commutator identity for `gam1`. -/
private theorem commForm_gam1_eq
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR) (τ : Interval)
    (hg₁₂ : 2 * (D.R₀ : ℝ) + 16 ≤ ((F.c τ).1 - (F.c τ).2.1) / 2)
    (hg₂₃ : 2 * (D.R₀ : ℝ) + 16 ≤ ((F.c τ).2.1 - (F.c τ).2.2) / 2)
    (ξ₁ : PlaneCoord → T.E) (z : PlaneCoord) :
    gam2 (F.c τ) (z 1) • toForm T (commForm D.m₂.stage.includeData.1.raw (fun t => gam1 (F.c τ) (t + (F.c τ).2.1))
      (fun y => ξ₁ (y - !₂[0, 2 * (((F.c τ).1 - (F.c τ).2.1) / 2)]))) (z - !₂[0, (F.c τ).2.1]) =
    toForm T (commForm (F.family.stage τ).includeData.1.raw (gam1 (F.c τ))
      (fun y => ξ₁ (y - !₂[0, (F.c τ).1]))) z := by
  set c := F.c τ
  set g₁₂ : ℝ := (c.1 - c.2.1) / 2
  set g₂₃ : ℝ := (c.2.1 - c.2.2) / 2
  have hgap₁₂ : 2 * ((D.R₀ : ℝ) + 2) ≤ c.1 - c.2.1 := by dsimp only [g₁₂] at hg₁₂; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have hgap₂₃ : 2 * ((D.R₀ : ℝ) + 2) ≤ c.2.1 - c.2.2 := by dsimp only [g₂₃] at hg₂₃; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have hAg₂ := triple_agrees_piece2 F τ hgap₁₂ hgap₂₃
  set xτ := (F.family.stage τ).includeData.1
  set x₂ := D.m₂.stage.includeData.1
  have hder : deriv (fun t => gam1 c (t + c.2.1)) ((z - !₂[0, c.2.1]) 1) = deriv (gam1 c) (z 1) := by
    have h1 : (z - !₂[0, c.2.1]) 1 = z 1 - c.2.1 := rfl
    rw [h1, deriv_comp_add_const]; congr 1; ring
  refine ContinuousLinearMap.ext fun v => ?_
  by_cases hs : c.2.1 + g₁₂ / 2 ≤ z 1 ∧ z 1 ≤ c.2.1 + g₁₂ / 2 + 1
  · have hg2 : gam2 c (z 1) = 1 := gam2_one_of_mem c
      (by dsimp only [g₁₂, g₂₃] at hs hg₁₂ hg₂₃ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
      (by dsimp only [g₁₂] at hs hg₁₂ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
    have hsh : (z - !₂[0, c.2.1]) - !₂[0, 2 * g₁₂] = z - !₂[0, c.1] := by
      ext j; fin_cases j <;> simp [g₁₂]; ring
    have hag := hAg₂ (z 1)
      (by dsimp only [g₁₂, g₂₃] at hs hg₁₂ hg₂₃ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
      (by dsimp only [g₁₂] at hs hg₁₂ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
    have hlift : x₂.raw.liftMap (z - !₂[0, c.2.1]) = xτ.raw.liftMap z := by
      change x₂.raw.map.u (((z - !₂[0, c.2.1]) 0 : FloerTime), (z - !₂[0, c.2.1]) 1) =
        xτ.raw.map.u ((z 0 : FloerTime), z 1)
      have h0 : (z - !₂[0, c.2.1]) 0 = z 0 := by change z 0 - 0 = z 0; ring
      have h1 : (z - !₂[0, c.2.1]) 1 = z 1 - c.2.1 := rfl
      rw [h0, h1]; exact (hag.2.2 _).symm
    have hJ : x₂.raw.path.J ((z - !₂[0, c.2.1]) 1) = xτ.raw.path.J (z 1) := hag.2.1.symm
    have hEndo : ((xτ.raw.path.J (z 1)).endo (x₂.raw.liftMap (z - !₂[0, c.2.1]))) (ξ₁ (z - !₂[0, c.1])) =
        ((xτ.raw.path.J (z 1)).endo (xτ.raw.liftMap z)) (ξ₁ (z - !₂[0, c.1])) :=
      congrArg (fun m : T.M => ((xτ.raw.path.J (z 1)).endo m) (ξ₁ (z - !₂[0, c.1]))) hlift
    dsimp only [x₂, xτ] at hJ hEndo
    simp only [toForm, hg2, one_smul, commForm, hder, hsh, hJ]
    exact congrArg (fun w : T.E =>
      ((deriv (gam1 c) (z 1) / 2) •
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (ξ₁ (z - !₂[0, c.1])) -
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight w)) v) hEndo
  · have hor : z 1 < c.2.1 + g₁₂ / 2 ∨ c.2.1 + g₁₂ / 2 + 1 < z 1 := by
      by_contra h; push_neg at h; exact hs h
    have hd0 : deriv (gam1 c) (z 1) = 0 := by
      unfold gam1
      exact deriv_stepUp_zero_outside (by
        dsimp only [g₁₂] at hor; rcases hor with h | h <;> [left; right] <;> linarith)
    simp only [toForm, commForm, hder, hd0, zero_div, zero_smul, ContinuousLinearMap.smul_apply,
      smul_zero, ContinuousLinearMap.zero_apply]
    rfl

/-- Pointwise commutator identity for `gam2`. -/
private theorem commForm_gam2_eq
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR) (τ : Interval)
    (hg₁₂ : 2 * (D.R₀ : ℝ) + 16 ≤ ((F.c τ).1 - (F.c τ).2.1) / 2)
    (hg₂₃ : 2 * (D.R₀ : ℝ) + 16 ≤ ((F.c τ).2.1 - (F.c τ).2.2) / 2)
    (ξ₂ : PlaneCoord → T.E) (z : PlaneCoord) :
    gam1 (F.c τ) (z 1) • toForm T (commForm D.m₁.stage.includeData.1.raw
        (fun t => -stepUp (-(((F.c τ).1 - (F.c τ).2.1) / 2) / 2 - 1) t)
        (fun y => ξ₂ (y - !₂[0, -(2 * (((F.c τ).1 - (F.c τ).2.1) / 2))]))) (z - !₂[0, (F.c τ).1]) +
    gam3 (F.c τ) (z 1) • toForm T (commForm D.m₃.stage.includeData.1.raw
        (fun t => stepUp ((((F.c τ).2.1 - (F.c τ).2.2) / 2) / 2) t)
        (fun y => ξ₂ (y - !₂[0, 2 * (((F.c τ).2.1 - (F.c τ).2.2) / 2)]))) (z - !₂[0, (F.c τ).2.2]) =
    toForm T (commForm (F.family.stage τ).includeData.1.raw (gam2 (F.c τ))
      (fun y => ξ₂ (y - !₂[0, (F.c τ).2.1]))) z := by
  set c := F.c τ
  set g₁₂ : ℝ := (c.1 - c.2.1) / 2
  set g₂₃ : ℝ := (c.2.1 - c.2.2) / 2
  have hgap₁₂ : 2 * ((D.R₀ : ℝ) + 2) ≤ c.1 - c.2.1 := by dsimp only [g₁₂] at hg₁₂; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have hgap₂₃ : 2 * ((D.R₀ : ℝ) + 2) ≤ c.2.1 - c.2.2 := by dsimp only [g₂₃] at hg₂₃; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have hAg₁ := triple_agrees_piece1 F τ hgap₁₂ hgap₂₃
  have hAg₃ := triple_agrees_piece3 F τ hgap₁₂ hgap₂₃
  set xτ := (F.family.stage τ).includeData.1
  set x₁ := D.m₁.stage.includeData.1
  set x₃ := D.m₃.stage.includeData.1
  have hder_g2 : deriv (gam2 c) (z 1) =
      deriv (stepUp (c.2.2 + g₂₃ / 2)) (z 1) - deriv (stepUp (c.1 - g₁₂ / 2 - 1)) (z 1) := by
    have heq : gam2 c = fun s => stepUp (c.2.2 + g₂₃ / 2) s - stepUp (c.1 - g₁₂ / 2 - 1) s := by
      funext s; unfold gam2; dsimp only [g₁₂, g₂₃]; congr 2 <;> ring
    rw [heq]
    exact deriv_sub ((contDiff_stepUp _).differentiable (by simp) _)
      ((contDiff_stepUp _).differentiable (by simp) _)
  refine ContinuousLinearMap.ext fun v => ?_
  by_cases hR : c.1 - g₁₂ / 2 - 1 ≤ z 1 ∧ z 1 ≤ c.1 - g₁₂ / 2
  · have hg1 : gam1 c (z 1) = 1 := gam1_one_of_le c (by dsimp only [g₁₂] at hR hg₁₂ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
    have hg3 : gam3 c (z 1) = 0 := gam3_zero_of_le c (by dsimp only [g₁₂, g₂₃] at hR hg₁₂ hg₂₃ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
    have hdL : deriv (stepUp (c.2.2 + g₂₃ / 2)) (z 1) = 0 :=
      deriv_stepUp_zero_outside (Or.inr (by dsimp only [g₁₂, g₂₃] at hR hg₁₂ hg₂₃ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]))
    have hdR : deriv (fun t => -stepUp (-g₁₂ / 2 - 1) t) ((z - !₂[0, c.1]) 1) =
        -deriv (stepUp (c.1 - g₁₂ / 2 - 1)) (z 1) := by
      rw [deriv_neg_fun]; congr 1
      have h1 : (z - !₂[0, c.1]) 1 = z 1 - c.1 := rfl
      rw [h1]
      have hsh : stepUp (c.1 - g₁₂ / 2 - 1) = fun s => stepUp (-g₁₂ / 2 - 1) (s - c.1) := by
        funext s; unfold stepUp; congr 1; ring
      rw [hsh, deriv_comp_sub_const]
    have hsh : (z - !₂[0, c.1]) - !₂[0, -(2 * g₁₂)] = z - !₂[0, c.2.1] := by
      ext j; fin_cases j <;> simp [g₁₂]; ring
    have hag := hAg₁ (z 1) (by dsimp only [g₁₂] at hR hg₁₂ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
    have hlift : x₁.raw.liftMap (z - !₂[0, c.1]) = xτ.raw.liftMap z := by
      change x₁.raw.map.u (((z - !₂[0, c.1]) 0 : FloerTime), (z - !₂[0, c.1]) 1) =
        xτ.raw.map.u ((z 0 : FloerTime), z 1)
      have h0 : (z - !₂[0, c.1]) 0 = z 0 := by change z 0 - 0 = z 0; ring
      have h1 : (z - !₂[0, c.1]) 1 = z 1 - c.1 := rfl
      rw [h0, h1]; exact (hag.2.2 _).symm
    have hJ : x₁.raw.path.J ((z - !₂[0, c.1]) 1) = xτ.raw.path.J (z 1) := hag.2.1.symm
    have hEndo : ((xτ.raw.path.J (z 1)).endo (x₁.raw.liftMap (z - !₂[0, c.1]))) (ξ₂ (z - !₂[0, c.2.1])) =
        ((xτ.raw.path.J (z 1)).endo (xτ.raw.liftMap z)) (ξ₂ (z - !₂[0, c.2.1])) :=
      congrArg (fun m : T.M => ((xτ.raw.path.J (z 1)).endo m) (ξ₂ (z - !₂[0, c.2.1]))) hlift
    dsimp only [x₁, xτ] at hJ hEndo
    simp only [toForm, hg1, one_smul, hg3, zero_smul, add_zero, commForm, hder_g2, hdL, zero_sub,
      hdR, hsh, hJ]
    exact congrArg (fun w : T.E =>
      ((-deriv (stepUp (c.1 - g₁₂ / 2 - 1)) (z 1) / 2) •
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (ξ₂ (z - !₂[0, c.2.1])) -
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight w)) v) hEndo
  · by_cases hL : c.2.2 + g₂₃ / 2 ≤ z 1 ∧ z 1 ≤ c.2.2 + g₂₃ / 2 + 1
    · have hg3 : gam3 c (z 1) = 1 := gam3_one_of_le c (by dsimp only [g₂₃] at hL hg₂₃ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
      have hg1 : gam1 c (z 1) = 0 := gam1_zero_of_le c (by dsimp only [g₁₂, g₂₃] at hL hg₁₂ hg₂₃ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
      have hdR0 : deriv (stepUp (c.1 - g₁₂ / 2 - 1)) (z 1) = 0 :=
        deriv_stepUp_zero_outside (Or.inl (by dsimp only [g₁₂, g₂₃] at hL hg₁₂ hg₂₃ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]))
      have hdL : deriv (stepUp (g₂₃ / 2)) ((z - !₂[0, c.2.2]) 1) =
          deriv (stepUp (c.2.2 + g₂₃ / 2)) (z 1) := by
        have h1 : (z - !₂[0, c.2.2]) 1 = z 1 - c.2.2 := rfl
        rw [h1]
        have hsh : stepUp (c.2.2 + g₂₃ / 2) = fun s => stepUp (g₂₃ / 2) (s - c.2.2) := by
          funext s; unfold stepUp; congr 1; ring
        rw [hsh, deriv_comp_sub_const]
      have hsh : (z - !₂[0, c.2.2]) - !₂[0, 2 * g₂₃] = z - !₂[0, c.2.1] := by
        ext j; fin_cases j <;> simp [g₂₃]; ring
      have hag := hAg₃ (z 1) (by dsimp only [g₂₃] at hL hg₂₃ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
      have hlift : x₃.raw.liftMap (z - !₂[0, c.2.2]) = xτ.raw.liftMap z := by
        change x₃.raw.map.u (((z - !₂[0, c.2.2]) 0 : FloerTime), (z - !₂[0, c.2.2]) 1) =
          xτ.raw.map.u ((z 0 : FloerTime), z 1)
        have h0 : (z - !₂[0, c.2.2]) 0 = z 0 := by change z 0 - 0 = z 0; ring
        have h1 : (z - !₂[0, c.2.2]) 1 = z 1 - c.2.2 := rfl
        rw [h0, h1]; exact (hag.2.2 _).symm
      have hJ : x₃.raw.path.J ((z - !₂[0, c.2.2]) 1) = xτ.raw.path.J (z 1) := hag.2.1.symm
      have hEndo : ((xτ.raw.path.J (z 1)).endo (x₃.raw.liftMap (z - !₂[0, c.2.2]))) (ξ₂ (z - !₂[0, c.2.1])) =
          ((xτ.raw.path.J (z 1)).endo (xτ.raw.liftMap z)) (ξ₂ (z - !₂[0, c.2.1])) :=
        congrArg (fun m : T.M => ((xτ.raw.path.J (z 1)).endo m) (ξ₂ (z - !₂[0, c.2.1]))) hlift
      dsimp only [x₃, xτ] at hJ hEndo
      simp only [toForm, hg1, zero_smul, zero_add, hg3, one_smul, commForm, hder_g2, hdR0, sub_zero,
        hdL, hsh, hJ]
      exact congrArg (fun w : T.E =>
        ((deriv (stepUp (c.2.2 + g₂₃ / 2)) (z 1) / 2) •
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (ξ₂ (z - !₂[0, c.2.1])) -
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight w)) v) hEndo
    · have horR : z 1 < c.1 - g₁₂ / 2 - 1 ∨ c.1 - g₁₂ / 2 < z 1 := by
        by_contra h; push_neg at h; exact hR h
      have horL : z 1 < c.2.2 + g₂₃ / 2 ∨ c.2.2 + g₂₃ / 2 + 1 < z 1 := by
        by_contra h; push_neg at h; exact hL h
      have hdR0 : deriv (stepUp (c.1 - g₁₂ / 2 - 1)) (z 1) = 0 :=
        deriv_stepUp_zero_outside (by rcases horR with h | h <;> [left; right] <;> linarith)
      have hdL0 : deriv (stepUp (c.2.2 + g₂₃ / 2)) (z 1) = 0 :=
        deriv_stepUp_zero_outside horL
      have hd1 : deriv (fun t => -stepUp (-g₁₂ / 2 - 1) t) ((z - !₂[0, c.1]) 1) = 0 := by
        rw [deriv_neg_fun, deriv_stepUp_zero_outside (by
          have h1 : (z - !₂[0, c.1]) 1 = z 1 - c.1 := rfl
          rw [h1]; rcases horR with h | h <;> [left; right] <;> linarith), neg_zero]
      have hd3 : deriv (stepUp (g₂₃ / 2)) ((z - !₂[0, c.2.2]) 1) = 0 :=
        deriv_stepUp_zero_outside (by
          have h1 : (z - !₂[0, c.2.2]) 1 = z 1 - c.2.2 := rfl
          rw [h1]; rcases horL with h | h <;> [left; right] <;> linarith)
      simp only [toForm, commForm, hder_g2, hdR0, hdL0, sub_self, hd1, hd3, zero_div, zero_smul,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_zero, add_zero,
        ContinuousLinearMap.zero_apply]
      rfl

/-- Pointwise commutator identity for `gam3`. -/
private theorem commForm_gam3_eq
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR) (τ : Interval)
    (hg₁₂ : 2 * (D.R₀ : ℝ) + 16 ≤ ((F.c τ).1 - (F.c τ).2.1) / 2)
    (hg₂₃ : 2 * (D.R₀ : ℝ) + 16 ≤ ((F.c τ).2.1 - (F.c τ).2.2) / 2)
    (ξ₃ : PlaneCoord → T.E) (z : PlaneCoord) :
    gam2 (F.c τ) (z 1) • toForm T (commForm D.m₂.stage.includeData.1.raw (fun t => gam3 (F.c τ) (t + (F.c τ).2.1))
      (fun y => ξ₃ (y - !₂[0, -(2 * (((F.c τ).2.1 - (F.c τ).2.2) / 2))]))) (z - !₂[0, (F.c τ).2.1]) =
    toForm T (commForm (F.family.stage τ).includeData.1.raw (gam3 (F.c τ))
      (fun y => ξ₃ (y - !₂[0, (F.c τ).2.2]))) z := by
  set c := F.c τ
  set g₁₂ : ℝ := (c.1 - c.2.1) / 2
  set g₂₃ : ℝ := (c.2.1 - c.2.2) / 2
  have hgap₁₂ : 2 * ((D.R₀ : ℝ) + 2) ≤ c.1 - c.2.1 := by dsimp only [g₁₂] at hg₁₂; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have hgap₂₃ : 2 * ((D.R₀ : ℝ) + 2) ≤ c.2.1 - c.2.2 := by dsimp only [g₂₃] at hg₂₃; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have hAg₂ := triple_agrees_piece2 F τ hgap₁₂ hgap₂₃
  set xτ := (F.family.stage τ).includeData.1
  set x₂ := D.m₂.stage.includeData.1
  have hder : deriv (fun t => gam3 c (t + c.2.1)) ((z - !₂[0, c.2.1]) 1) = deriv (gam3 c) (z 1) := by
    have h1 : (z - !₂[0, c.2.1]) 1 = z 1 - c.2.1 := rfl
    rw [h1, deriv_comp_add_const]; congr 1; ring
  refine ContinuousLinearMap.ext fun v => ?_
  by_cases hs : c.2.1 - g₂₃ / 2 - 1 ≤ z 1 ∧ z 1 ≤ c.2.1 - g₂₃ / 2
  · have hg2 : gam2 c (z 1) = 1 := gam2_one_of_mem c
      (by dsimp only [g₂₃] at hs hg₂₃ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
      (by dsimp only [g₁₂, g₂₃] at hs hg₁₂ hg₂₃ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
    have hsh : (z - !₂[0, c.2.1]) - !₂[0, -(2 * g₂₃)] = z - !₂[0, c.2.2] := by
      ext j; fin_cases j <;> simp [g₂₃]; ring
    have hag := hAg₂ (z 1)
      (by dsimp only [g₂₃] at hs hg₂₃ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
      (by dsimp only [g₁₂, g₂₃] at hs hg₁₂ hg₂₃ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
    have hlift : x₂.raw.liftMap (z - !₂[0, c.2.1]) = xτ.raw.liftMap z := by
      change x₂.raw.map.u (((z - !₂[0, c.2.1]) 0 : FloerTime), (z - !₂[0, c.2.1]) 1) =
        xτ.raw.map.u ((z 0 : FloerTime), z 1)
      have h0 : (z - !₂[0, c.2.1]) 0 = z 0 := by change z 0 - 0 = z 0; ring
      have h1 : (z - !₂[0, c.2.1]) 1 = z 1 - c.2.1 := rfl
      rw [h0, h1]; exact (hag.2.2 _).symm
    have hJ : x₂.raw.path.J ((z - !₂[0, c.2.1]) 1) = xτ.raw.path.J (z 1) := hag.2.1.symm
    have hEndo : ((xτ.raw.path.J (z 1)).endo (x₂.raw.liftMap (z - !₂[0, c.2.1]))) (ξ₃ (z - !₂[0, c.2.2])) =
        ((xτ.raw.path.J (z 1)).endo (xτ.raw.liftMap z)) (ξ₃ (z - !₂[0, c.2.2])) :=
      congrArg (fun m : T.M => ((xτ.raw.path.J (z 1)).endo m) (ξ₃ (z - !₂[0, c.2.2]))) hlift
    dsimp only [x₂, xτ] at hJ hEndo
    simp only [toForm, hg2, one_smul, commForm, hder, hsh, hJ]
    exact congrArg (fun w : T.E =>
      ((deriv (gam3 c) (z 1) / 2) •
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (ξ₃ (z - !₂[0, c.2.2])) -
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight w)) v) hEndo
  · have hor : z 1 < c.2.1 - g₂₃ / 2 - 1 ∨ c.2.1 - g₂₃ / 2 < z 1 := by
      by_contra h; push_neg at h; exact hs h
    have hd0 : deriv (gam3 c) (z 1) = 0 := by
      unfold gam3; rw [deriv_stepDown_eq, deriv_stepUp_zero_outside (by
        dsimp only [g₂₃] at hor; rcases hor with h | h <;> [left; right] <;> linarith), neg_zero]
    simp only [toForm, commForm, hder, hd0, zero_div, zero_smul, ContinuousLinearMap.smul_apply,
      smul_zero, ContinuousLinearMap.zero_apply]
    rfl

/-- Range invariance `PZ (EZ u) = EZ u` (each commutator strip lies in `{χᵢ = 1}`). -/
private theorem triple_PZ_EZ_eq (A : TripleAdapted D) (c : ℝ × ℝ × ℝ)
    (hg₁₂ : 2 * (D.R₀ : ℝ) + 16 ≤ (c.1 - c.2.1) / 2)
    (hg₂₃ : 2 * (D.R₀ : ℝ) + 16 ≤ (c.2.1 - c.2.2) / 2)
    (P : TriplePZData A c) (E : TripleEZData A c) (u : A.Z) :
    P.PZ (E.EZ u) = E.EZ u := by
  set g₁₂ : ℝ := (c.1 - c.2.1) / 2
  set g₂₃ : ℝ := (c.2.1 - c.2.2) / 2
  set mid₁₂ : ℝ := (c.1 + c.2.1) / 2
  set mid₂₃ : ℝ := (c.2.1 + c.2.2) / 2
  have hgap₁₃_2 : 2 ≤ c.1 - c.2.2 := by dsimp only [g₁₂, g₂₃] at hg₁₂ hg₂₃; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  let x₁ := D.m₁.stage.includeData.1
  let x₂ := D.m₂.stage.includeData.1
  let x₃ := D.m₃.stage.includeData.1
  let w₁ : A.P₁.W := (A.P₁.Q u.1).2
  let w₂ : A.P₂.W := (A.P₂.Q u.2.1).2
  let w₃ : A.P₃.W := (A.P₃.Q u.2.2).2
  obtain ⟨ξ₁, hξ₁⟩ := A.P₁.ms.isRealization.exists_rep w₁
  obtain ⟨ξ₂, hξ₂⟩ := A.P₂.ms.isRealization.exists_rep w₂
  obtain ⟨ξ₃, hξ₃⟩ := A.P₃.ms.isRealization.exists_rep w₃
  have hrep1 := E.hE12_rel w₂ ξ₂ hξ₂
  have hrep2 := A.P₂.mt.isRealization.rel_add _ _ _ _ (E.hE21_rel w₁ ξ₁ hξ₁) (E.hE23_rel w₃ ξ₃ hξ₃)
  have hrep3 := E.hE32_rel w₂ ξ₂ hξ₂
  rw [E.hEZ_def u]
  have h1 : (P.PZ (E.E12 w₂, (E.E21 w₁ + E.E23 w₃, E.E32 w₂))).1 = E.E12 w₂ := by
    have hrel_lhs := A.P₁.mt.isRealization.rel_add _ _ _ _ (P.hP11 _ _ hrep1) (P.hP12 _ _ hrep2)
    refine A.P₁.mt.rel_injective hrel_lhs ?_
    have hfun : (fun z => chi1 c (z 1 + c.1) •
        toForm T (commForm x₁.raw (fun t => -stepUp (-g₁₂ / 2 - 1) t) (fun y => ξ₂ (y - !₂[0, -(2 * g₁₂)]))) z) +
      (fun z => (chi1 c (c.1 - -z 1) * gam2 c (c.1 - -z 1)) •
        (toForm T (commForm x₂.raw (fun t => gam1 c (t + c.2.1)) (fun y => ξ₁ (y - !₂[0, 2 * g₁₂]))) (z - !₂[0, -(2 * g₁₂)]) +
         toForm T (commForm x₂.raw (fun t => gam3 c (t + c.2.1)) (fun y => ξ₃ (y - !₂[0, -(2 * g₂₃)]))) (z - !₂[0, -(2 * g₁₂)]))) =
      toForm T (commForm x₁.raw (fun t => -stepUp (-g₁₂ / 2 - 1) t) (fun y => ξ₂ (y - !₂[0, -(2 * g₁₂)]))) := by
      funext z
      have ht1 : chi1 c (z 1 + c.1) •
          toForm T (commForm x₁.raw (fun t => -stepUp (-g₁₂ / 2 - 1) t) (fun y => ξ₂ (y - !₂[0, -(2 * g₁₂)]))) z =
          toForm T (commForm x₁.raw (fun t => -stepUp (-g₁₂ / 2 - 1) t) (fun y => ξ₂ (y - !₂[0, -(2 * g₁₂)]))) z := by
        by_cases hs : -g₁₂ / 2 - 1 ≤ z 1 ∧ z 1 ≤ -g₁₂ / 2
        · rw [chi1_one_of_le c (by dsimp only [g₁₂] at hs hg₁₂ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]), one_smul]
        · have hor : z 1 < -g₁₂ / 2 - 1 ∨ -g₁₂ / 2 < z 1 := by by_contra h; push_neg at h; exact hs h
          have hd0 : deriv (fun t => -stepUp (-g₁₂ / 2 - 1) t) (z 1) = 0 := by
            rw [deriv_neg_fun, deriv_stepUp_zero_outside (by rcases hor with h | h <;> [left; right] <;> linarith), neg_zero]
          refine ContinuousLinearMap.ext fun w => ?_
          simp only [toForm, commForm, hd0, zero_div, zero_smul, ContinuousLinearMap.smul_apply,
            smul_zero, ContinuousLinearMap.zero_apply]
          try exact (ContinuousLinearMap.zero_apply w).symm
      have ht2 : (chi1 c (c.1 - -z 1) * gam2 c (c.1 - -z 1)) •
          (toForm T (commForm x₂.raw (fun t => gam1 c (t + c.2.1)) (fun y => ξ₁ (y - !₂[0, 2 * g₁₂]))) (z - !₂[0, -(2 * g₁₂)]) +
           toForm T (commForm x₂.raw (fun t => gam3 c (t + c.2.1)) (fun y => ξ₃ (y - !₂[0, -(2 * g₂₃)]))) (z - !₂[0, -(2 * g₁₂)])) = 0 := by
        by_cases h : c.1 - -z 1 ≤ mid₁₂ - 1 / 2
        · rw [chi1_zero_of_le c h, zero_mul, zero_smul]
        · have h2 : (z - !₂[0, -(2 * g₁₂)]) 1 = z 1 + 2 * g₁₂ := by change z 1 - -(2 * g₁₂) = z 1 + 2 * g₁₂; ring
          have hd1 : deriv (fun t => gam1 c (t + c.2.1)) ((z - !₂[0, -(2 * g₁₂)]) 1) = 0 := by
            rw [h2, deriv_comp_add_const]; unfold gam1
            exact deriv_stepUp_zero_outside (Or.inr (by dsimp only [mid₁₂, g₁₂] at h hg₁₂ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]))
          have hd3 : deriv (fun t => gam3 c (t + c.2.1)) ((z - !₂[0, -(2 * g₁₂)]) 1) = 0 := by
            rw [h2, deriv_comp_add_const]; unfold gam3; rw [deriv_stepDown_eq,
              deriv_stepUp_zero_outside (Or.inr (by dsimp only [mid₁₂, g₁₂, g₂₃] at h hg₁₂ hg₂₃ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀])), neg_zero]
          refine ContinuousLinearMap.ext fun w => ?_
          simp only [toForm, commForm, hd1, hd3, zero_div, zero_smul, ContinuousLinearMap.add_apply,
            ContinuousLinearMap.smul_apply, smul_zero, add_zero, ContinuousLinearMap.zero_apply]
          try exact (ContinuousLinearMap.zero_apply w).symm
      simp only [Pi.add_apply]
      rw [ht1, ht2, add_zero]
    convert hrep1 using 1
  have h2 : (P.PZ (E.E12 w₂, (E.E21 w₁ + E.E23 w₃, E.E32 w₂))).2.1 = E.E21 w₁ + E.E23 w₃ := by
    have hrel_lhs := A.P₂.mt.isRealization.rel_add _ _ _ _
      (A.P₂.mt.isRealization.rel_add _ _ _ _ (P.hP21 _ _ hrep1) (P.hP22 _ _ hrep2))
      (P.hP23 _ _ hrep3)
    refine A.P₂.mt.rel_injective hrel_lhs ?_
    have hfun :
      ((fun z => (chi2 c (c.2.1 + z 1) * gam1 c (c.2.1 + z 1)) •
          toForm T (commForm x₁.raw (fun t => -stepUp (-g₁₂ / 2 - 1) t) (fun y => ξ₂ (y - !₂[0, -(2 * g₁₂)]))) (z - !₂[0, 2 * g₁₂])) +
       (fun z => chi2 c (z 1 + c.2.1) •
          (toForm T (commForm x₂.raw (fun t => gam1 c (t + c.2.1)) (fun y => ξ₁ (y - !₂[0, 2 * g₁₂]))) z +
           toForm T (commForm x₂.raw (fun t => gam3 c (t + c.2.1)) (fun y => ξ₃ (y - !₂[0, -(2 * g₂₃)]))) z))) +
      (fun z => (chi2 c (c.2.1 - -z 1) * gam3 c (c.2.1 - -z 1)) •
          toForm T (commForm x₃.raw (fun t => stepUp (g₂₃ / 2) t) (fun y => ξ₂ (y - !₂[0, 2 * g₂₃]))) (z - !₂[0, -(2 * g₂₃)])) =
      (fun z => toForm T (commForm x₂.raw (fun t => gam1 c (t + c.2.1)) (fun y => ξ₁ (y - !₂[0, 2 * g₁₂]))) z +
         toForm T (commForm x₂.raw (fun t => gam3 c (t + c.2.1)) (fun y => ξ₃ (y - !₂[0, -(2 * g₂₃)]))) z) := by
      funext z
      have ht1 : (chi2 c (c.2.1 + z 1) * gam1 c (c.2.1 + z 1)) •
          toForm T (commForm x₁.raw (fun t => -stepUp (-g₁₂ / 2 - 1) t) (fun y => ξ₂ (y - !₂[0, -(2 * g₁₂)]))) (z - !₂[0, 2 * g₁₂]) = 0 := by
        by_cases h : mid₁₂ + 1 / 2 ≤ c.2.1 + z 1
        · rw [chi2_zero_of_ge c hgap₁₃_2 h, zero_mul, zero_smul]
        · have h2 : (z - !₂[0, 2 * g₁₂]) 1 = z 1 - 2 * g₁₂ := rfl
          have hd0 : deriv (fun t => -stepUp (-g₁₂ / 2 - 1) t) ((z - !₂[0, 2 * g₁₂]) 1) = 0 := by
            rw [h2, deriv_neg_fun, deriv_stepUp_zero_outside (Or.inl (by dsimp only [mid₁₂, g₁₂] at h hg₁₂ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀])), neg_zero]
          refine ContinuousLinearMap.ext fun w => ?_
          simp only [toForm, commForm, hd0, zero_div, zero_smul, ContinuousLinearMap.smul_apply,
            smul_zero, ContinuousLinearMap.zero_apply]
          try exact (ContinuousLinearMap.zero_apply w).symm
      have ht3 : (chi2 c (c.2.1 - -z 1) * gam3 c (c.2.1 - -z 1)) •
          toForm T (commForm x₃.raw (fun t => stepUp (g₂₃ / 2) t) (fun y => ξ₂ (y - !₂[0, 2 * g₂₃]))) (z - !₂[0, -(2 * g₂₃)]) = 0 := by
        by_cases h : c.2.1 - -z 1 ≤ mid₂₃ - 1 / 2
        · rw [chi2_zero_of_le c hgap₁₃_2 h, zero_mul, zero_smul]
        · have h2 : (z - !₂[0, -(2 * g₂₃)]) 1 = z 1 + 2 * g₂₃ := by change z 1 - -(2 * g₂₃) = z 1 + 2 * g₂₃; ring
          have hd0 : deriv (stepUp (g₂₃ / 2)) ((z - !₂[0, -(2 * g₂₃)]) 1) = 0 := by
            rw [h2]
            exact deriv_stepUp_zero_outside (Or.inr (by dsimp only [mid₂₃, g₂₃] at h hg₂₃ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]))
          refine ContinuousLinearMap.ext fun w => ?_
          simp only [toForm, commForm, hd0, zero_div, zero_smul, ContinuousLinearMap.smul_apply,
            smul_zero, ContinuousLinearMap.zero_apply]
          try exact (ContinuousLinearMap.zero_apply w).symm
      have ht2 : chi2 c (z 1 + c.2.1) •
          (toForm T (commForm x₂.raw (fun t => gam1 c (t + c.2.1)) (fun y => ξ₁ (y - !₂[0, 2 * g₁₂]))) z +
           toForm T (commForm x₂.raw (fun t => gam3 c (t + c.2.1)) (fun y => ξ₃ (y - !₂[0, -(2 * g₂₃)]))) z) =
          toForm T (commForm x₂.raw (fun t => gam1 c (t + c.2.1)) (fun y => ξ₁ (y - !₂[0, 2 * g₁₂]))) z +
          toForm T (commForm x₂.raw (fun t => gam3 c (t + c.2.1)) (fun y => ξ₃ (y - !₂[0, -(2 * g₂₃)]))) z := by
        by_cases hm : mid₂₃ + 1 / 2 ≤ z 1 + c.2.1 ∧ z 1 + c.2.1 ≤ mid₁₂ - 1 / 2
        · rw [chi2_one_of_mem c hm.1 hm.2, one_smul]
        · have hd1 : deriv (fun t => gam1 c (t + c.2.1)) (z 1) = 0 := by
            rw [deriv_comp_add_const]; unfold gam1
            exact deriv_stepUp_zero_outside (by
              by_cases h1 : z 1 + c.2.1 < mid₂₃ + 1 / 2
              · left; dsimp only [mid₂₃, g₁₂, g₂₃] at h1 hg₁₂ hg₂₃ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
              · right; have h2 : mid₁₂ - 1 / 2 < z 1 + c.2.1 := by by_contra h2; exact hm ⟨le_of_not_lt h1, le_of_not_lt h2⟩
                dsimp only [mid₁₂, g₁₂] at h2 hg₁₂ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
          have hd3 : deriv (fun t => gam3 c (t + c.2.1)) (z 1) = 0 := by
            rw [deriv_comp_add_const]; unfold gam3; rw [deriv_stepDown_eq,
              deriv_stepUp_zero_outside (by
                by_cases h1 : z 1 + c.2.1 < mid₂₃ + 1 / 2
                · left; dsimp only [mid₂₃, g₂₃] at h1 hg₂₃ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
                · right; have h2 : mid₁₂ - 1 / 2 < z 1 + c.2.1 := by by_contra h2; exact hm ⟨le_of_not_lt h1, le_of_not_lt h2⟩
                  dsimp only [mid₁₂, g₁₂, g₂₃] at h2 hg₁₂ hg₂₃ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]), neg_zero]
          refine ContinuousLinearMap.ext fun w => ?_
          simp only [toForm, commForm, hd1, hd3, zero_div, zero_smul, ContinuousLinearMap.add_apply,
            ContinuousLinearMap.smul_apply, smul_zero, add_zero, ContinuousLinearMap.zero_apply]
          try exact (ContinuousLinearMap.zero_apply w).symm
      simp only [Pi.add_apply]
      rw [ht1, ht3, ht2, zero_add, add_zero]
    convert hrep2 using 1
  have h3 : (P.PZ (E.E12 w₂, (E.E21 w₁ + E.E23 w₃, E.E32 w₂))).2.2 = E.E32 w₂ := by
    have hrel_lhs := A.P₃.mt.isRealization.rel_add _ _ _ _ (P.hP32 _ _ hrep2) (P.hP33 _ _ hrep3)
    refine A.P₃.mt.rel_injective hrel_lhs ?_
    have hfun : (fun z => (chi3 c (c.2.2 + z 1) * gam2 c (c.2.2 + z 1)) •
        (toForm T (commForm x₂.raw (fun t => gam1 c (t + c.2.1)) (fun y => ξ₁ (y - !₂[0, 2 * g₁₂]))) (z - !₂[0, 2 * g₂₃]) +
         toForm T (commForm x₂.raw (fun t => gam3 c (t + c.2.1)) (fun y => ξ₃ (y - !₂[0, -(2 * g₂₃)]))) (z - !₂[0, 2 * g₂₃]))) +
      (fun z => chi3 c (z 1 + c.2.2) •
        toForm T (commForm x₃.raw (fun t => stepUp (g₂₃ / 2) t) (fun y => ξ₂ (y - !₂[0, 2 * g₂₃]))) z) =
      toForm T (commForm x₃.raw (fun t => stepUp (g₂₃ / 2) t) (fun y => ξ₂ (y - !₂[0, 2 * g₂₃]))) := by
      funext z
      have ht3 : chi3 c (z 1 + c.2.2) •
          toForm T (commForm x₃.raw (fun t => stepUp (g₂₃ / 2) t) (fun y => ξ₂ (y - !₂[0, 2 * g₂₃]))) z =
          toForm T (commForm x₃.raw (fun t => stepUp (g₂₃ / 2) t) (fun y => ξ₂ (y - !₂[0, 2 * g₂₃]))) z := by
        by_cases hs : g₂₃ / 2 ≤ z 1 ∧ z 1 ≤ g₂₃ / 2 + 1
        · rw [chi3_one_of_le c (by dsimp only [g₂₃] at hs hg₂₃ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]), one_smul]
        · have hor : z 1 < g₂₃ / 2 ∨ g₂₃ / 2 + 1 < z 1 := by by_contra h; push_neg at h; exact hs h
          have hd0 : deriv (stepUp (g₂₃ / 2)) (z 1) = 0 := deriv_stepUp_zero_outside hor
          refine ContinuousLinearMap.ext fun w => ?_
          simp only [toForm, commForm, hd0, zero_div, zero_smul, ContinuousLinearMap.smul_apply,
            smul_zero, ContinuousLinearMap.zero_apply]
          try exact (ContinuousLinearMap.zero_apply w).symm
      have ht2 : (chi3 c (c.2.2 + z 1) * gam2 c (c.2.2 + z 1)) •
          (toForm T (commForm x₂.raw (fun t => gam1 c (t + c.2.1)) (fun y => ξ₁ (y - !₂[0, 2 * g₁₂]))) (z - !₂[0, 2 * g₂₃]) +
           toForm T (commForm x₂.raw (fun t => gam3 c (t + c.2.1)) (fun y => ξ₃ (y - !₂[0, -(2 * g₂₃)]))) (z - !₂[0, 2 * g₂₃])) = 0 := by
        by_cases h : mid₂₃ + 1 / 2 ≤ c.2.2 + z 1
        · rw [chi3_zero_of_le c h, zero_mul, zero_smul]
        · have h2 : (z - !₂[0, 2 * g₂₃]) 1 = z 1 - 2 * g₂₃ := rfl
          have hd1 : deriv (fun t => gam1 c (t + c.2.1)) ((z - !₂[0, 2 * g₂₃]) 1) = 0 := by
            rw [h2, deriv_comp_add_const]; unfold gam1
            exact deriv_stepUp_zero_outside (Or.inl (by dsimp only [mid₂₃, g₁₂, g₂₃] at h hg₁₂ hg₂₃ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]))
          have hd3 : deriv (fun t => gam3 c (t + c.2.1)) ((z - !₂[0, 2 * g₂₃]) 1) = 0 := by
            rw [h2, deriv_comp_add_const]; unfold gam3; rw [deriv_stepDown_eq,
              deriv_stepUp_zero_outside (Or.inl (by dsimp only [mid₂₃, g₂₃] at h hg₂₃ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀])), neg_zero]
          refine ContinuousLinearMap.ext fun w => ?_
          simp only [toForm, commForm, hd1, hd3, zero_div, zero_smul, ContinuousLinearMap.add_apply,
            ContinuousLinearMap.smul_apply, smul_zero, add_zero, ContinuousLinearMap.zero_apply]
          try exact (ContinuousLinearMap.zero_apply w).symm
      simp only [Pi.add_apply]
      rw [ht2, ht3, zero_add]
    convert hrep3 using 1
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- Uniform `L²` bound `gluedL2Norm (F.inner τ) (T0 u) ≤ A.C_D * ‖u‖`. -/
private theorem triple_T0_l2_le (A : TripleAdapted D)
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR) (τ : Interval)
    (hg₁₂ : 2 * (D.R₀ : ℝ) + 16 ≤ ((F.c τ).1 - (F.c τ).2.1) / 2)
    (hg₂₃ : 2 * (D.R₀ : ℝ) + 16 ≤ ((F.c τ).2.1 - (F.c τ).2.2) / 2)
    (u : A.Z) (T0u : Aux D.n × F.W)
    (hT0_fst : T0u.1 = tripleAuxJoin D.C₁.n D.C₂.n D.C₃.n
      ((A.P₁.Q u.1).1, ((A.P₂.Q u.2.1).1, (A.P₃.Q u.2.2).1)))
    (hT0_rel : ∀ (ξ₁ ξ₂ ξ₃ : PlaneCoord → T.E),
      A.P₁.ms.rel (A.P₁.Q u.1).2 ξ₁ → A.P₂.ms.rel (A.P₂.Q u.2.1).2 ξ₂ →
      A.P₃.ms.rel (A.P₃.Q u.2.2).2 ξ₃ →
      (F.family.src τ).rel (F.family.Φ τ T0u.2) (fun z =>
        gam1 (F.c τ) (z 1) • ξ₁ (z - !₂[0, (F.c τ).1]) +
        gam2 (F.c τ) (z 1) • ξ₂ (z - !₂[0, (F.c τ).2.1]) +
        gam3 (F.c τ) (z 1) • ξ₃ (z - !₂[0, (F.c τ).2.2]))) :
    gluedL2Norm (F.inner τ) T0u ≤ A.C_D * ‖u‖ := by
  set c := F.c τ
  have hgap₁₂ : 2 * ((D.R₀ : ℝ) + 2) ≤ c.1 - c.2.1 := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have hgap₂₃ : 2 * ((D.R₀ : ℝ) + 2) ≤ c.2.1 - c.2.2 := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have hgap₁₂_8 : 8 ≤ c.1 - c.2.1 := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have hgap₂₃_8 : 8 ≤ c.2.1 - c.2.2 := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  let xτ := (F.family.stage τ).includeData.1
  let x₁ := D.m₁.stage.includeData.1
  let x₂ := D.m₂.stage.includeData.1
  let x₃ := D.m₃.stage.includeData.1
  have hk6 : 6 ≤ k := x₁.raw.small.1
  have hAg₁ := triple_agrees_piece1 F τ hgap₁₂ hgap₂₃
  have hAg₂ := triple_agrees_piece2 F τ hgap₁₂ hgap₂₃
  have hAg₃ := triple_agrees_piece3 F τ hgap₁₂ hgap₂₃
  have hgam1_supp := gam1_tsupport_subset c hg₁₂
  have hgam2_supp := gam2_tsupport_subset c hg₁₂ hg₂₃
  have hgam3_supp := gam3_tsupport_subset c hg₂₃
  let a₁ : Aux D.C₁.n := (A.P₁.Q u.1).1
  let w₁ : A.P₁.W := (A.P₁.Q u.1).2
  let a₂ : Aux D.C₂.n := (A.P₂.Q u.2.1).1
  let w₂ : A.P₂.W := (A.P₂.Q u.2.1).2
  let a₃ : Aux D.C₃.n := (A.P₃.Q u.2.2).1
  let w₃ : A.P₃.W := (A.P₃.Q u.2.2).2
  obtain ⟨ξ₁', hξ₁⟩ := A.P₁.ms.isRealization.exists_rep w₁
  obtain ⟨ξ₂', hξ₂⟩ := A.P₂.ms.isRealization.exists_rep w₂
  obtain ⟨ξ₃', hξ₃⟩ := A.P₃.ms.isRealization.exists_rep w₃
  let ξ₁ : PlaneCoord → T.E := ξ₁'
  let ξ₂ : PlaneCoord → T.E := ξ₂'
  let ξ₃ : PlaneCoord → T.E := ξ₃'
  have hrel_ws := hT0_rel ξ₁ ξ₂ ξ₃ hξ₁ hξ₂ hξ₃
  obtain ⟨hInt, hInnerEq⟩ := F.inner_l2 τ T0u.2 T0u.2 _ _ hrel_ws hrel_ws
  have hshift_int : ∀ (c₀ : ℝ) (f : PlaneCoord → ℝ),
      (∫ z in fundStrip, f (z - !₂[0, c₀])) = ∫ z in fundStrip, f z := by
    intro c₀ f
    have hmp : MeasurePreserving (fun y : PlaneCoord => y + (-!₂[0, c₀])) volume volume :=
      measurePreserving_add_right volume (-!₂[0, c₀])
    have hme : MeasurableEmbedding (fun y : PlaneCoord => y + (-!₂[0, c₀])) :=
      measurableEmbedding_addRight (-!₂[0, c₀])
    have hpre : (fun y : PlaneCoord => y + (-!₂[0, c₀])) ⁻¹' fundStrip = fundStrip := by
      ext y; simp only [Set.mem_preimage, fundStrip, Set.mem_setOf_eq]
      have h0 : (y + -!₂[0, c₀]) 0 = y 0 := by change y 0 + -0 = y 0; ring
      rw [h0]
    have h := hmp.setIntegral_preimage_emb hme f fundStrip
    rw [hpre] at h
    simpa only [sub_eq_add_neg] using h
  have hpt_bound : ∀ z : PlaneCoord,
      xτ.raw.floerMetric (z 1) (floerPoint (F.family.stage τ).map z)
        (gam1 c (z 1) • ξ₁ (z - !₂[0, c.1]) +
         gam2 c (z 1) • ξ₂ (z - !₂[0, c.2.1]) +
         gam3 c (z 1) • ξ₃ (z - !₂[0, c.2.2]))
        (gam1 c (z 1) • ξ₁ (z - !₂[0, c.1]) +
         gam2 c (z 1) • ξ₂ (z - !₂[0, c.2.1]) +
         gam3 c (z 1) • ξ₃ (z - !₂[0, c.2.2])) ≤
      3 * (x₁.raw.floerMetric ((z - !₂[0, c.1]) 1) (floerPoint D.m₁.stage.map (z - !₂[0, c.1]))
             (ξ₁ (z - !₂[0, c.1])) (ξ₁ (z - !₂[0, c.1])) +
           x₂.raw.floerMetric ((z - !₂[0, c.2.1]) 1) (floerPoint D.m₂.stage.map (z - !₂[0, c.2.1]))
             (ξ₂ (z - !₂[0, c.2.1])) (ξ₂ (z - !₂[0, c.2.1])) +
           x₃.raw.floerMetric ((z - !₂[0, c.2.2]) 1) (floerPoint D.m₃.stage.map (z - !₂[0, c.2.2]))
             (ξ₃ (z - !₂[0, c.2.2])) (ξ₃ (z - !₂[0, c.2.2]))) := by
    intro z
    let g_z : T.E →ₗ[ℝ] T.E →ₗ[ℝ] ℝ :=
      LinearMap.mk₂ ℝ (fun u v => xτ.raw.floerMetric (z 1) (floerPoint (F.family.stage τ).map z) u v)
        (fun u₁ u₂ v => by simp [FloerCylinderInput.floerMetric])
        (fun a u v => by simp [FloerCylinderInput.floerMetric])
        (fun u v₁ v₂ => by simp [FloerCylinderInput.floerMetric])
        (fun a u v => by simp [FloerCylinderInput.floerMetric])
    have h3 := three_sum_quad_le g_z
      (fun v₁ v₂ => xτ.raw.floerMetric_symm (z 1) (floerPoint (F.family.stage τ).map z) v₁ v₂)
      (fun v => by
        by_cases hv : v = 0
        · simp [g_z, hv, FloerCylinderInput.floerMetric]
        · exact (xτ.raw.floerMetric_pos _ _ _ hv).le)
      (gam1 c (z 1) • ξ₁ (z - !₂[0, c.1]))
      (gam2 c (z 1) • ξ₂ (z - !₂[0, c.2.1]))
      (gam3 c (z 1) • ξ₃ (z - !₂[0, c.2.2]))
    have h1 : xτ.raw.floerMetric (z 1) (floerPoint (F.family.stage τ).map z)
        (gam1 c (z 1) • ξ₁ (z - !₂[0, c.1])) (gam1 c (z 1) • ξ₁ (z - !₂[0, c.1])) ≤
        x₁.raw.floerMetric ((z - !₂[0, c.1]) 1) (floerPoint D.m₁.stage.map (z - !₂[0, c.1]))
          (ξ₁ (z - !₂[0, c.1])) (ξ₁ (z - !₂[0, c.1])) := by
      by_cases hm : c.2.1 + (D.R₀ : ℝ) + 1 < z 1
      · have hag := hAg₁ (z 1) hm.le
        have hlift : floerPoint (F.family.stage τ).map z = floerPoint D.m₁.stage.map (z - !₂[0, c.1]) := by
          change (F.family.stage τ).map.u ((z 0 : FloerTime), z 1) =
            D.m₁.stage.map.u (((z - !₂[0, c.1]) 0 : FloerTime), (z - !₂[0, c.1]) 1)
          have h0 : (z - !₂[0, c.1]) 0 = z 0 := by change z 0 - 0 = z 0; ring
          have h1 : (z - !₂[0, c.1]) 1 = z 1 - c.1 := rfl
          rw [h0, h1]; exact hag.2.2 _
        have hnn : 0 ≤ x₁.raw.floerMetric ((z - !₂[0, c.1]) 1) (floerPoint D.m₁.stage.map (z - !₂[0, c.1]))
            (ξ₁ (z - !₂[0, c.1])) (ξ₁ (z - !₂[0, c.1])) := by
          by_cases h0 : ξ₁ (z - !₂[0, c.1]) = 0
          · simp [h0, FloerCylinderInput.floerMetric]
          · exact (x₁.raw.floerMetric_pos _ _ _ h0).le
        have hsq : (gam1 c (z 1)) ^ 2 ≤ 1 := by
          have ha := gam1_abs_le_one c (z 1)
          have h0 := abs_nonneg (gam1 c (z 1))
          nlinarith [sq_abs (gam1 c (z 1))]
        have hJ : xτ.raw.path.J (z 1) = x₁.raw.path.J ((z - !₂[0, c.1]) 1) := hag.2.1
        have hM_eq : xτ.raw.floerMetric (z 1) (floerPoint (F.family.stage τ).map z)
              (ξ₁ (z - !₂[0, c.1])) (ξ₁ (z - !₂[0, c.1])) =
            x₁.raw.floerMetric ((z - !₂[0, c.1]) 1) (floerPoint D.m₁.stage.map (z - !₂[0, c.1]))
              (ξ₁ (z - !₂[0, c.1])) (ξ₁ (z - !₂[0, c.1])) := by
          dsimp only [FloerCylinderInput.floerMetric]
          rw [hJ]
          exact congrArg (fun m : T.M =>
            T.σ.omega m (ξ₁ (z - !₂[0, c.1]))
              ((x₁.raw.path.J ((z - !₂[0, c.1]) 1)).endo m (ξ₁ (z - !₂[0, c.1])))) hlift
        calc xτ.raw.floerMetric (z 1) (floerPoint (F.family.stage τ).map z)
              (gam1 c (z 1) • ξ₁ (z - !₂[0, c.1])) (gam1 c (z 1) • ξ₁ (z - !₂[0, c.1]))
            = (gam1 c (z 1)) ^ 2 * xτ.raw.floerMetric (z 1) (floerPoint (F.family.stage τ).map z)
                (ξ₁ (z - !₂[0, c.1])) (ξ₁ (z - !₂[0, c.1])) := by
                simp only [FloerCylinderInput.floerMetric, _root_.map_smul, LinearMap.smul_apply,
                  smul_eq_mul]; ring
          _ = (gam1 c (z 1)) ^ 2 * x₁.raw.floerMetric ((z - !₂[0, c.1]) 1)
                (floerPoint D.m₁.stage.map (z - !₂[0, c.1]))
                (ξ₁ (z - !₂[0, c.1])) (ξ₁ (z - !₂[0, c.1])) := by rw [hM_eq]
          _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hsq hnn
          _ = _ := one_mul _
      · have h0 : gam1 c (z 1) = 0 := by by_contra hne; exact hm (hgam1_supp (subset_closure hne))
        simp only [h0, zero_smul, FloerCylinderInput.floerMetric, map_zero, LinearMap.zero_apply]
        by_cases hξ0 : ξ₁ (z - !₂[0, c.1]) = 0
        · simp [hξ0]
        · exact (x₁.raw.floerMetric_pos _ _ _ hξ0).le
    have h2 : xτ.raw.floerMetric (z 1) (floerPoint (F.family.stage τ).map z)
        (gam2 c (z 1) • ξ₂ (z - !₂[0, c.2.1])) (gam2 c (z 1) • ξ₂ (z - !₂[0, c.2.1])) ≤
        x₂.raw.floerMetric ((z - !₂[0, c.2.1]) 1) (floerPoint D.m₂.stage.map (z - !₂[0, c.2.1]))
          (ξ₂ (z - !₂[0, c.2.1])) (ξ₂ (z - !₂[0, c.2.1])) := by
      by_cases hm : z 1 ∈ Set.Ioo (c.2.2 + (D.R₀ : ℝ) + 1) (c.1 - (D.R₀ : ℝ) - 1)
      · have hag := hAg₂ (z 1) hm.1.le hm.2.le
        have hlift : floerPoint (F.family.stage τ).map z = floerPoint D.m₂.stage.map (z - !₂[0, c.2.1]) := by
          change (F.family.stage τ).map.u ((z 0 : FloerTime), z 1) =
            D.m₂.stage.map.u (((z - !₂[0, c.2.1]) 0 : FloerTime), (z - !₂[0, c.2.1]) 1)
          have h0 : (z - !₂[0, c.2.1]) 0 = z 0 := by change z 0 - 0 = z 0; ring
          have h1 : (z - !₂[0, c.2.1]) 1 = z 1 - c.2.1 := rfl
          rw [h0, h1]; exact hag.2.2 _
        have hnn : 0 ≤ x₂.raw.floerMetric ((z - !₂[0, c.2.1]) 1) (floerPoint D.m₂.stage.map (z - !₂[0, c.2.1]))
            (ξ₂ (z - !₂[0, c.2.1])) (ξ₂ (z - !₂[0, c.2.1])) := by
          by_cases h0 : ξ₂ (z - !₂[0, c.2.1]) = 0
          · simp [h0, FloerCylinderInput.floerMetric]
          · exact (x₂.raw.floerMetric_pos _ _ _ h0).le
        have hsq : (gam2 c (z 1)) ^ 2 ≤ 1 := by
          have ha := gam2_abs_le_one c hgap₁₂_8 hgap₂₃_8 (z 1)
          have h0 := abs_nonneg (gam2 c (z 1))
          nlinarith [sq_abs (gam2 c (z 1))]
        have hJ : xτ.raw.path.J (z 1) = x₂.raw.path.J ((z - !₂[0, c.2.1]) 1) := hag.2.1
        have hM_eq : xτ.raw.floerMetric (z 1) (floerPoint (F.family.stage τ).map z)
              (ξ₂ (z - !₂[0, c.2.1])) (ξ₂ (z - !₂[0, c.2.1])) =
            x₂.raw.floerMetric ((z - !₂[0, c.2.1]) 1) (floerPoint D.m₂.stage.map (z - !₂[0, c.2.1]))
              (ξ₂ (z - !₂[0, c.2.1])) (ξ₂ (z - !₂[0, c.2.1])) := by
          dsimp only [FloerCylinderInput.floerMetric]
          rw [hJ]
          exact congrArg (fun m : T.M =>
            T.σ.omega m (ξ₂ (z - !₂[0, c.2.1]))
              ((x₂.raw.path.J ((z - !₂[0, c.2.1]) 1)).endo m (ξ₂ (z - !₂[0, c.2.1])))) hlift
        calc xτ.raw.floerMetric (z 1) (floerPoint (F.family.stage τ).map z)
              (gam2 c (z 1) • ξ₂ (z - !₂[0, c.2.1])) (gam2 c (z 1) • ξ₂ (z - !₂[0, c.2.1]))
            = (gam2 c (z 1)) ^ 2 * xτ.raw.floerMetric (z 1) (floerPoint (F.family.stage τ).map z)
                (ξ₂ (z - !₂[0, c.2.1])) (ξ₂ (z - !₂[0, c.2.1])) := by
                simp only [FloerCylinderInput.floerMetric, _root_.map_smul, LinearMap.smul_apply,
                  smul_eq_mul]; ring
          _ = (gam2 c (z 1)) ^ 2 * x₂.raw.floerMetric ((z - !₂[0, c.2.1]) 1)
                (floerPoint D.m₂.stage.map (z - !₂[0, c.2.1]))
                (ξ₂ (z - !₂[0, c.2.1])) (ξ₂ (z - !₂[0, c.2.1])) := by rw [hM_eq]
          _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hsq hnn
          _ = _ := one_mul _
      · have h0 : gam2 c (z 1) = 0 := by by_contra hne; exact hm (hgam2_supp (subset_closure hne))
        simp only [h0, zero_smul, FloerCylinderInput.floerMetric, map_zero, LinearMap.zero_apply]
        by_cases hξ0 : ξ₂ (z - !₂[0, c.2.1]) = 0
        · simp [hξ0]
        · exact (x₂.raw.floerMetric_pos _ _ _ hξ0).le
    have h3' : xτ.raw.floerMetric (z 1) (floerPoint (F.family.stage τ).map z)
        (gam3 c (z 1) • ξ₃ (z - !₂[0, c.2.2])) (gam3 c (z 1) • ξ₃ (z - !₂[0, c.2.2])) ≤
        x₃.raw.floerMetric ((z - !₂[0, c.2.2]) 1) (floerPoint D.m₃.stage.map (z - !₂[0, c.2.2]))
          (ξ₃ (z - !₂[0, c.2.2])) (ξ₃ (z - !₂[0, c.2.2])) := by
      by_cases hm : z 1 < c.2.1 - (D.R₀ : ℝ) - 1
      · have hag := hAg₃ (z 1) hm.le
        have hlift : floerPoint (F.family.stage τ).map z = floerPoint D.m₃.stage.map (z - !₂[0, c.2.2]) := by
          change (F.family.stage τ).map.u ((z 0 : FloerTime), z 1) =
            D.m₃.stage.map.u (((z - !₂[0, c.2.2]) 0 : FloerTime), (z - !₂[0, c.2.2]) 1)
          have h0 : (z - !₂[0, c.2.2]) 0 = z 0 := by change z 0 - 0 = z 0; ring
          have h1 : (z - !₂[0, c.2.2]) 1 = z 1 - c.2.2 := rfl
          rw [h0, h1]; exact hag.2.2 _
        have hnn : 0 ≤ x₃.raw.floerMetric ((z - !₂[0, c.2.2]) 1) (floerPoint D.m₃.stage.map (z - !₂[0, c.2.2]))
            (ξ₃ (z - !₂[0, c.2.2])) (ξ₃ (z - !₂[0, c.2.2])) := by
          by_cases h0 : ξ₃ (z - !₂[0, c.2.2]) = 0
          · simp [h0, FloerCylinderInput.floerMetric]
          · exact (x₃.raw.floerMetric_pos _ _ _ h0).le
        have hsq : (gam3 c (z 1)) ^ 2 ≤ 1 := by
          have ha := gam3_abs_le_one c (z 1)
          have h0 := abs_nonneg (gam3 c (z 1))
          nlinarith [sq_abs (gam3 c (z 1))]
        have hJ : xτ.raw.path.J (z 1) = x₃.raw.path.J ((z - !₂[0, c.2.2]) 1) := hag.2.1
        have hM_eq : xτ.raw.floerMetric (z 1) (floerPoint (F.family.stage τ).map z)
              (ξ₃ (z - !₂[0, c.2.2])) (ξ₃ (z - !₂[0, c.2.2])) =
            x₃.raw.floerMetric ((z - !₂[0, c.2.2]) 1) (floerPoint D.m₃.stage.map (z - !₂[0, c.2.2]))
              (ξ₃ (z - !₂[0, c.2.2])) (ξ₃ (z - !₂[0, c.2.2])) := by
          dsimp only [FloerCylinderInput.floerMetric]
          rw [hJ]
          exact congrArg (fun m : T.M =>
            T.σ.omega m (ξ₃ (z - !₂[0, c.2.2]))
              ((x₃.raw.path.J ((z - !₂[0, c.2.2]) 1)).endo m (ξ₃ (z - !₂[0, c.2.2])))) hlift
        calc xτ.raw.floerMetric (z 1) (floerPoint (F.family.stage τ).map z)
              (gam3 c (z 1) • ξ₃ (z - !₂[0, c.2.2])) (gam3 c (z 1) • ξ₃ (z - !₂[0, c.2.2]))
            = (gam3 c (z 1)) ^ 2 * xτ.raw.floerMetric (z 1) (floerPoint (F.family.stage τ).map z)
                (ξ₃ (z - !₂[0, c.2.2])) (ξ₃ (z - !₂[0, c.2.2])) := by
                simp only [FloerCylinderInput.floerMetric, _root_.map_smul, LinearMap.smul_apply,
                  smul_eq_mul]; ring
          _ = (gam3 c (z 1)) ^ 2 * x₃.raw.floerMetric ((z - !₂[0, c.2.2]) 1)
                (floerPoint D.m₃.stage.map (z - !₂[0, c.2.2]))
                (ξ₃ (z - !₂[0, c.2.2])) (ξ₃ (z - !₂[0, c.2.2])) := by rw [hM_eq]
          _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hsq hnn
          _ = _ := one_mul _
      · have h0 : gam3 c (z 1) = 0 := by by_contra hne; exact hm (hgam3_supp (subset_closure hne))
        simp only [h0, zero_smul, FloerCylinderInput.floerMetric, map_zero, LinearMap.zero_apply]
        by_cases hξ0 : ξ₃ (z - !₂[0, c.2.2]) = 0
        · simp [hξ0]
        · exact (x₃.raw.floerMetric_pos _ _ _ hξ0).le
    dsimp only [g_z, LinearMap.mk₂_apply] at h3
    linarith
  have hInt_p : ∀ {p' q' : FloerEnd T} (m : FloerModelledDatum T p' q' k δ)
      {C : FloerCompactStabilization m} {Ap : FloerTube p'} {Aq : FloerTube q'}
      (P : AdaptedPiece m C D.R₀ Ap Aq) (w : P.W) (ξ : PlaneCoord → T.E), P.ms.rel w ξ →
      ∀ c₀ : ℝ, IntegrableOn (fun z => m.stage.includeData.1.raw.floerMetric ((z - !₂[0, c₀]) 1)
        (floerPoint m.stage.map (z - !₂[0, c₀])) (ξ (z - !₂[0, c₀])) (ξ (z - !₂[0, c₀])))
        fundStrip volume := by
    intro p' q' m C Ap Aq P w ξ hξ c₀
    have hrel_m : m.src.rel (P.eW.symm w) ξ := by
      obtain ⟨ξ₀, hξ₀⟩ := m.src.isRealization.exists_rep (P.eW.symm w)
      have h1 : P.ms.rel w ξ₀ := by
        have := P.eW_comp (P.eW.symm w) ξ₀ hξ₀
        rwa [ContinuousLinearEquiv.apply_symm_apply] at this
      have hae := source_rel_ae_eq P.ms h1 hξ
      have hmem_m : ξ ∈ m.src.choice.sourceCarrier :=
        alongSet_change P.ms.choice m.src.choice k (by omega) le_rfl (P.ms.isRealization.rep_mem _ _ hξ)
      exact m.src.ae_rep _ _ _ hξ₀ hae hmem_m
    have hint0 := floerMetric_integrableOn m (P.eW.symm w) (P.eW.symm w) ξ ξ hrel_m hrel_m
    have hmp : MeasurePreserving (fun y : PlaneCoord => y + (-!₂[0, c₀])) volume volume :=
      measurePreserving_add_right volume (-!₂[0, c₀])
    have hme : MeasurableEmbedding (fun y : PlaneCoord => y + (-!₂[0, c₀])) :=
      measurableEmbedding_addRight (-!₂[0, c₀])
    have hpre : (fun y : PlaneCoord => y + (-!₂[0, c₀])) ⁻¹' fundStrip = fundStrip := by
      ext y; simp only [Set.mem_preimage, fundStrip, Set.mem_setOf_eq]
      have h0 : (y + -!₂[0, c₀]) 0 = y 0 := by change y 0 + -0 = y 0; ring
      rw [h0]
    have h := (hmp.integrableOn_comp_preimage hme (s := fundStrip)).mpr hint0
    rw [hpre] at h
    simpa only [Function.comp_def, sub_eq_add_neg] using h
  have hI1 := hInt_p D.m₁ A.P₁ w₁ ξ₁ hξ₁ c.1
  have hI2 := hInt_p D.m₂ A.P₂ w₂ ξ₂ hξ₂ c.2.1
  have hI3 := hInt_p D.m₃ A.P₃ w₃ ξ₃ hξ₃ c.2.2
  have hinner_le : F.inner τ T0u.2 T0u.2 ≤
      3 * (A.P₁.C_L2 * ‖w₁‖ ^ 2 + A.P₂.C_L2 * ‖w₂‖ ^ 2 + A.P₃.C_L2 * ‖w₃‖ ^ 2) := by
    rw [hInnerEq]
    let fτ : PlaneCoord → ℝ := fun z => xτ.raw.floerMetric (z 1)
      (floerPoint (F.family.stage τ).map z)
      (gam1 c (z 1) • ξ₁ (z - !₂[0, c.1]) +
       gam2 c (z 1) • ξ₂ (z - !₂[0, c.2.1]) +
       gam3 c (z 1) • ξ₃ (z - !₂[0, c.2.2]))
      (gam1 c (z 1) • ξ₁ (z - !₂[0, c.1]) +
       gam2 c (z 1) • ξ₂ (z - !₂[0, c.2.1]) +
       gam3 c (z 1) • ξ₃ (z - !₂[0, c.2.2]))
    let f₁ : PlaneCoord → ℝ := fun z => x₁.raw.floerMetric ((z - !₂[0, c.1]) 1)
      (floerPoint D.m₁.stage.map (z - !₂[0, c.1])) (ξ₁ (z - !₂[0, c.1])) (ξ₁ (z - !₂[0, c.1]))
    let f₂ : PlaneCoord → ℝ := fun z => x₂.raw.floerMetric ((z - !₂[0, c.2.1]) 1)
      (floerPoint D.m₂.stage.map (z - !₂[0, c.2.1])) (ξ₂ (z - !₂[0, c.2.1])) (ξ₂ (z - !₂[0, c.2.1]))
    let f₃ : PlaneCoord → ℝ := fun z => x₃.raw.floerMetric ((z - !₂[0, c.2.2]) 1)
      (floerPoint D.m₃.stage.map (z - !₂[0, c.2.2])) (ξ₃ (z - !₂[0, c.2.2])) (ξ₃ (z - !₂[0, c.2.2]))
    have hInt' : IntegrableOn fτ fundStrip volume := hInt
    have hle_int : (∫ z in fundStrip, fτ z) ≤ ∫ z in fundStrip, 3 * ((f₁ + f₂) + f₃) z :=
      setIntegral_mono_on hInt' (((hI1.add hI2).add hI3).const_mul 3)
        measurableSet_fundStrip (fun z _ => hpt_bound z)
    rw [integral_mul_left] at hle_int
    have hsplit1 : (∫ z in fundStrip, ((f₁ + f₂) + f₃) z) =
        (∫ z in fundStrip, (f₁ + f₂) z) + ∫ z in fundStrip, f₃ z :=
      integral_add (hI1.add hI2) hI3
    have hsplit2 : (∫ z in fundStrip, (f₁ + f₂) z) =
        (∫ z in fundStrip, f₁ z) + ∫ z in fundStrip, f₂ z :=
      integral_add hI1 hI2
    rw [hsplit1, hsplit2,
      hshift_int c.1 (fun z => x₁.raw.floerMetric (z 1) (floerPoint D.m₁.stage.map z) (ξ₁ z) (ξ₁ z)),
      hshift_int c.2.1 (fun z => x₂.raw.floerMetric (z 1) (floerPoint D.m₂.stage.map z) (ξ₂ z) (ξ₂ z)),
      hshift_int c.2.2 (fun z => x₃.raw.floerMetric (z 1) (floerPoint D.m₃.stage.map z) (ξ₃ z) (ξ₃ z))] at hle_int
    have hl1 := A.P₁.l2_le w₁ ξ₁ hξ₁
    have hl2 := A.P₂.l2_le w₂ ξ₂ hξ₂
    have hl3 := A.P₃.l2_le w₃ ξ₃ hξ₃
    change (∫ z in fundStrip, fτ z) ≤ _
    linarith
  have haux_le : ∀ {n : ℕ} (a : Aux n), (∑ i : Fin n, (a i) ^ 2) ≤ (n : ℝ) * ‖a‖ ^ 2 := by
    intro n a
    have h1 : ∀ i : Fin n, (a i) ^ 2 ≤ ‖a‖ ^ 2 := fun i => by
      have hi : |a i| ≤ ‖a‖ := by
        have := norm_le_pi_norm a i
        rwa [Real.norm_eq_abs] at this
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hi 2
      rwa [sq_abs] at hsq
    calc (∑ i : Fin n, (a i) ^ 2) ≤ ∑ _i : Fin n, ‖a‖ ^ 2 := Finset.sum_le_sum fun i _ => h1 i
      _ = (n : ℝ) * ‖a‖ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have ha_sum : (∑ i : Fin D.n, (T0u.1 i) ^ 2) =
      (∑ i : Fin D.C₁.n, (a₁ i) ^ 2) + (∑ i : Fin D.C₂.n, (a₂ i) ^ 2) + (∑ i : Fin D.C₃.n, (a₃ i) ^ 2) := by
    rw [hT0_fst]
    change (∑ i : Fin (D.C₁.n + (D.C₂.n + D.C₃.n)),
      (tripleAuxJoin D.C₁.n D.C₂.n D.C₃.n (a₁, (a₂, a₃)) i) ^ 2) = _
    rw [Fin.sum_univ_add]
    simp only [tripleAuxJoin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Fin.addCases_left, Fin.addCases_right]
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]; ring
  have hu1 : ‖u.1‖ ≤ ‖u‖ := le_max_left _ _
  have hu2 : ‖u.2.1‖ ≤ ‖u‖ := (le_max_left _ _).trans (le_max_right _ _)
  have hu3 : ‖u.2.2‖ ≤ ‖u‖ := (le_max_right _ _).trans (le_max_right _ _)
  have hq1_a : ‖a₁‖ ≤ ‖A.P₁.Q‖ * ‖u‖ := (le_max_left _ _).trans ((A.P₁.Q.le_opNorm u.1).trans (mul_le_mul_of_nonneg_left hu1 (norm_nonneg _)))
  have hq1_w : ‖w₁‖ ≤ ‖A.P₁.Q‖ * ‖u‖ := (le_max_right _ _).trans ((A.P₁.Q.le_opNorm u.1).trans (mul_le_mul_of_nonneg_left hu1 (norm_nonneg _)))
  have hq2_a : ‖a₂‖ ≤ ‖A.P₂.Q‖ * ‖u‖ := (le_max_left _ _).trans ((A.P₂.Q.le_opNorm u.2.1).trans (mul_le_mul_of_nonneg_left hu2 (norm_nonneg _)))
  have hq2_w : ‖w₂‖ ≤ ‖A.P₂.Q‖ * ‖u‖ := (le_max_right _ _).trans ((A.P₂.Q.le_opNorm u.2.1).trans (mul_le_mul_of_nonneg_left hu2 (norm_nonneg _)))
  have hq3_a : ‖a₃‖ ≤ ‖A.P₃.Q‖ * ‖u‖ := (le_max_left _ _).trans ((A.P₃.Q.le_opNorm u.2.2).trans (mul_le_mul_of_nonneg_left hu3 (norm_nonneg _)))
  have hq3_w : ‖w₃‖ ≤ ‖A.P₃.Q‖ * ‖u‖ := (le_max_right _ _).trans ((A.P₃.Q.le_opNorm u.2.2).trans (mul_le_mul_of_nonneg_left hu3 (norm_nonneg _)))
  have hsq_le : (∑ i : Fin D.n, (T0u.1 i) ^ 2) + F.inner τ T0u.2 T0u.2 ≤
      (A.C_D * ‖u‖) ^ 2 := by
    have hcd_nn : 0 ≤ ((D.C₁.n : ℝ) + 3 * A.P₁.C_L2) * ‖A.P₁.Q‖ ^ 2 +
        ((D.C₂.n : ℝ) + 3 * A.P₂.C_L2) * ‖A.P₂.Q‖ ^ 2 +
        ((D.C₃.n : ℝ) + 3 * A.P₃.C_L2) * ‖A.P₃.Q‖ ^ 2 := by
      have := A.P₁.C_L2_nonneg; have := A.P₂.C_L2_nonneg; have := A.P₃.C_L2_nonneg; positivity
    rw [mul_pow, TripleAdapted.C_D, Real.sq_sqrt hcd_nn, ha_sum]
    have hs1a := pow_le_pow_left₀ (norm_nonneg _) hq1_a 2
    have hs1w := pow_le_pow_left₀ (norm_nonneg _) hq1_w 2
    have hs2a := pow_le_pow_left₀ (norm_nonneg _) hq2_a 2
    have hs2w := pow_le_pow_left₀ (norm_nonneg _) hq2_w 2
    have hs3a := pow_le_pow_left₀ (norm_nonneg _) hq3_a 2
    have hs3w := pow_le_pow_left₀ (norm_nonneg _) hq3_w 2
    rw [mul_pow] at hs1a hs1w hs2a hs2w hs3a hs3w
    have h1a := (haux_le a₁).trans (mul_le_mul_of_nonneg_left hs1a (Nat.cast_nonneg _))
    have h2a := (haux_le a₂).trans (mul_le_mul_of_nonneg_left hs2a (Nat.cast_nonneg _))
    have h3a := (haux_le a₃).trans (mul_le_mul_of_nonneg_left hs3a (Nat.cast_nonneg _))
    have h1w := mul_le_mul_of_nonneg_left hs1w A.P₁.C_L2_nonneg
    have h2w := mul_le_mul_of_nonneg_left hs2w A.P₂.C_L2_nonneg
    have h3w := mul_le_mul_of_nonneg_left hs3w A.P₃.C_L2_nonneg
    linarith
  unfold gluedL2Norm
  calc Real.sqrt ((∑ i : Fin D.n, (T0u.1 i) ^ 2) + F.inner τ T0u.2 T0u.2)
      ≤ Real.sqrt ((A.C_D * ‖u‖) ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = A.C_D * ‖u‖ := Real.sqrt_sq (mul_nonneg A.C_D_nonneg (norm_nonneg u))

/-- Left-inverse identity `GlueY (CutY y) = y`. -/
private theorem triple_glue_cut (A : TripleAdapted D)
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR) (τ : Interval)
    (hg₁₂ : 2 * (D.R₀ : ℝ) + 16 ≤ ((F.c τ).1 - (F.c τ).2.1) / 2)
    (hg₂₃ : 2 * (D.R₀ : ℝ) + 16 ≤ ((F.c τ).2.1 - (F.c τ).2.2) / 2)
    (CutY : F.family.Ys τ →ₗ[ℝ] A.Z) (GlueY : A.Z →ₗ[ℝ] F.family.Ys τ)
    (hCutY_rep : ∀ y η, (F.family.tgt τ).rel y η →
      A.P₁.mt.rel (CutY y).1 (fun z => chi1 (F.c τ) (z 1 + (F.c τ).1) • η (z + !₂[0, (F.c τ).1])) ∧
      A.P₂.mt.rel (CutY y).2.1 (fun z => chi2 (F.c τ) (z 1 + (F.c τ).2.1) • η (z + !₂[0, (F.c τ).2.1])) ∧
      A.P₃.mt.rel (CutY y).2.2 (fun z => chi3 (F.c τ) (z 1 + (F.c τ).2.2) • η (z + !₂[0, (F.c τ).2.2])))
    (hGlueY_rep : ∀ (u : A.Z) (η₁ η₂ η₃ : PlaneCoord → PlaneCoord →L[ℝ] T.E),
      A.P₁.mt.rel u.1 η₁ → A.P₂.mt.rel u.2.1 η₂ → A.P₃.mt.rel u.2.2 η₃ →
      (F.family.tgt τ).rel (GlueY u) (fun z : PlaneCoord =>
        gam1 (F.c τ) (z 1) • η₁ (z - !₂[0, (F.c τ).1]) +
        gam2 (F.c τ) (z 1) • η₂ (z - !₂[0, (F.c τ).2.1]) +
        gam3 (F.c τ) (z 1) • η₃ (z - !₂[0, (F.c τ).2.2])))
    (y : F.family.Ys τ) :
    GlueY (CutY y) = y := by
  set c := F.c τ
  set g₁₂ : ℝ := (c.1 - c.2.1) / 2
  set g₂₃ : ℝ := (c.2.1 - c.2.2) / 2
  set mid₁₂ : ℝ := (c.1 + c.2.1) / 2
  set mid₂₃ : ℝ := (c.2.1 + c.2.2) / 2
  have hgap₁₃_2 : 2 ≤ c.1 - c.2.2 := by
    dsimp only [g₁₂, g₂₃] at hg₁₂ hg₂₃; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  obtain ⟨η', hη⟩ := (F.family.tgt τ).isRealization.exists_rep y
  let η : PlaneCoord → PlaneCoord →L[ℝ] T.E := η'
  obtain ⟨h1, h2, h3⟩ := hCutY_rep y η hη
  have hg := hGlueY_rep (CutY y) _ _ _ h1 h2 h3
  have heq : (fun z : PlaneCoord =>
      gam1 c (z 1) • (chi1 c ((z - !₂[0, c.1]) 1 + c.1) • η (z - !₂[0, c.1] + !₂[0, c.1])) +
      gam2 c (z 1) • (chi2 c ((z - !₂[0, c.2.1]) 1 + c.2.1) • η (z - !₂[0, c.2.1] + !₂[0, c.2.1])) +
      gam3 c (z 1) • (chi3 c ((z - !₂[0, c.2.2]) 1 + c.2.2) • η (z - !₂[0, c.2.2] + !₂[0, c.2.2]))) = η := by
    funext z
    have hs1 : (z - !₂[0, c.1]) 1 + c.1 = z 1 := by change (z 1 - c.1) + c.1 = z 1; ring
    have hs2 : (z - !₂[0, c.2.1]) 1 + c.2.1 = z 1 := by change (z 1 - c.2.1) + c.2.1 = z 1; ring
    have hs3 : (z - !₂[0, c.2.2]) 1 + c.2.2 = z 1 := by change (z 1 - c.2.2) + c.2.2 = z 1; ring
    have hz1 : z - !₂[0, c.1] + !₂[0, c.1] = z := sub_add_cancel z !₂[0, c.1]
    have hz2 : z - !₂[0, c.2.1] + !₂[0, c.2.1] = z := sub_add_cancel z !₂[0, c.2.1]
    have hz3 : z - !₂[0, c.2.2] + !₂[0, c.2.2] = z := sub_add_cancel z !₂[0, c.2.2]
    rw [hs1, hs2, hs3, hz1, hz2, hz3]
    have hgc1 : gam1 c (z 1) * chi1 c (z 1) = chi1 c (z 1) := by
      by_cases h : z 1 ≤ mid₁₂ - 1 / 2
      · rw [chi1_zero_of_le c h, mul_zero]
      · rw [gam1_one_of_le c (by dsimp only [mid₁₂, g₁₂] at h hg₁₂ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]), one_mul]
    have hgc2 : gam2 c (z 1) * chi2 c (z 1) = chi2 c (z 1) := by
      by_cases h1 : z 1 ≤ mid₂₃ - 1 / 2
      · rw [chi2_zero_of_le c hgap₁₃_2 h1, mul_zero]
      · by_cases h2 : mid₁₂ + 1 / 2 ≤ z 1
        · rw [chi2_zero_of_ge c hgap₁₃_2 h2, mul_zero]
        · rw [gam2_one_of_mem c (by dsimp only [mid₂₃, g₂₃] at h1 hg₂₃ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
            (by dsimp only [mid₁₂, g₁₂] at h2 hg₁₂ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]), one_mul]
    have hgc3 : gam3 c (z 1) * chi3 c (z 1) = chi3 c (z 1) := by
      by_cases h : mid₂₃ + 1 / 2 ≤ z 1
      · rw [chi3_zero_of_le c h, mul_zero]
      · rw [gam3_one_of_le c (by dsimp only [mid₂₃, g₂₃] at h hg₂₃ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]), one_mul]
    rw [smul_smul, smul_smul, smul_smul, hgc1, hgc2, hgc3, ← add_smul, ← add_smul,
      chi_sum_one c (z 1), one_smul]
  rw [heq] at hg
  exact (F.family.tgt τ).rel_injective hg hη

/-- Projection identity `Pdata.PZ u = CutY (GlueY u)`. -/
private theorem triple_PZ_eq (A : TripleAdapted D)
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR) (τ : Interval)
    (hg₁₂ : 2 * (D.R₀ : ℝ) + 16 ≤ ((F.c τ).1 - (F.c τ).2.1) / 2)
    (hg₂₃ : 2 * (D.R₀ : ℝ) + 16 ≤ ((F.c τ).2.1 - (F.c τ).2.2) / 2)
    (CutY : F.family.Ys τ →ₗ[ℝ] A.Z) (GlueY : A.Z →ₗ[ℝ] F.family.Ys τ)
    (hCutY_rep : ∀ y η, (F.family.tgt τ).rel y η →
      A.P₁.mt.rel (CutY y).1 (fun z => chi1 (F.c τ) (z 1 + (F.c τ).1) • η (z + !₂[0, (F.c τ).1])) ∧
      A.P₂.mt.rel (CutY y).2.1 (fun z => chi2 (F.c τ) (z 1 + (F.c τ).2.1) • η (z + !₂[0, (F.c τ).2.1])) ∧
      A.P₃.mt.rel (CutY y).2.2 (fun z => chi3 (F.c τ) (z 1 + (F.c τ).2.2) • η (z + !₂[0, (F.c τ).2.2])))
    (hGlueY_rep : ∀ (u : A.Z) (η₁ η₂ η₃ : PlaneCoord → PlaneCoord →L[ℝ] T.E),
      A.P₁.mt.rel u.1 η₁ → A.P₂.mt.rel u.2.1 η₂ → A.P₃.mt.rel u.2.2 η₃ →
      (F.family.tgt τ).rel (GlueY u) (fun z : PlaneCoord =>
        gam1 (F.c τ) (z 1) • η₁ (z - !₂[0, (F.c τ).1]) +
        gam2 (F.c τ) (z 1) • η₂ (z - !₂[0, (F.c τ).2.1]) +
        gam3 (F.c τ) (z 1) • η₃ (z - !₂[0, (F.c τ).2.2])))
    (Pdata : TriplePZData A (F.c τ)) (u : A.Z) :
    Pdata.PZ u = CutY (GlueY u) := by
  let c := F.c τ
  let g₁₂ : ℝ := (c.1 - c.2.1) / 2
  let g₂₃ : ℝ := (c.2.1 - c.2.2) / 2
  let mid₁₂ : ℝ := (c.1 + c.2.1) / 2
  let mid₂₃ : ℝ := (c.2.1 + c.2.2) / 2
  have hgap₁₃_2 : 2 ≤ c.1 - c.2.2 := by
    dsimp only [c] at hg₁₂ hg₂₃ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  obtain ⟨η₁', hη₁⟩ := A.P₁.mt.isRealization.exists_rep u.1
  obtain ⟨η₂', hη₂⟩ := A.P₂.mt.isRealization.exists_rep u.2.1
  obtain ⟨η₃', hη₃⟩ := A.P₃.mt.isRealization.exists_rep u.2.2
  let η₁ : PlaneCoord → PlaneCoord →L[ℝ] T.E := η₁'
  let η₂ : PlaneCoord → PlaneCoord →L[ℝ] T.E := η₂'
  let η₃ : PlaneCoord → PlaneCoord →L[ℝ] T.E := η₃'
  have hgu := hGlueY_rep u η₁ η₂ η₃ hη₁ hη₂ hη₃
  obtain ⟨hc1, hc2, hc3⟩ := hCutY_rep (GlueY u) _ hgu
  have heq1 : (Pdata.PZ u).1 = (CutY (GlueY u)).1 := by
    have hrep := A.P₁.mt.isRealization.rel_add _ _ _ _ (Pdata.hP11 u.1 η₁ hη₁) (Pdata.hP12 u.2.1 η₂ hη₂)
    refine A.P₁.mt.rel_injective hrep ?_
    have hfun : (fun z : PlaneCoord => chi1 c (z 1 + c.1) •
        (gam1 c ((z + !₂[0, c.1]) 1) • (η₁ (z + !₂[0, c.1] - !₂[0, c.1]) : PlaneCoord →L[ℝ] T.E) +
         gam2 c ((z + !₂[0, c.1]) 1) • (η₂ (z + !₂[0, c.1] - !₂[0, c.2.1]) : PlaneCoord →L[ℝ] T.E) +
         gam3 c ((z + !₂[0, c.1]) 1) • (η₃ (z + !₂[0, c.1] - !₂[0, c.2.2]) : PlaneCoord →L[ℝ] T.E))) =
        (fun z => chi1 c (z 1 + c.1) • η₁ z) +
        (fun z => (chi1 c (c.1 - -z 1) * gam2 c (c.1 - -z 1)) • η₂ (z - !₂[0, -(2 * g₁₂)])) := by
      funext z
      simp only [Pi.add_apply]
      have h1 : (z + !₂[0, c.1]) 1 = z 1 + c.1 := rfl
      have hs11 : z + !₂[0, c.1] - !₂[0, c.1] = z := add_sub_cancel_right z !₂[0, c.1]
      have hs12 : z + !₂[0, c.1] - !₂[0, c.2.1] = z - !₂[0, -(2 * g₁₂)] := by
        ext j; fin_cases j <;> simp [g₁₂]; ring
      rw [h1, hs11, hs12, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
      have hcg1 : chi1 c (z 1 + c.1) * gam1 c (z 1 + c.1) = chi1 c (z 1 + c.1) := by
        by_cases h : z 1 + c.1 ≤ mid₁₂ - 1 / 2
        · rw [chi1_zero_of_le c h, zero_mul]
        · rw [gam1_one_of_le c (by dsimp only [mid₁₂, c] at h hg₁₂ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]), mul_one]
      have hcg3 : chi1 c (z 1 + c.1) * gam3 c (z 1 + c.1) = 0 := by
        by_cases h : z 1 + c.1 ≤ mid₁₂ - 1 / 2
        · rw [chi1_zero_of_le c h, zero_mul]
        · rw [gam3_zero_of_le c (by dsimp only [mid₁₂, c] at h hg₁₂ hg₂₃ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]), mul_zero]
      have harg : c.1 - -z 1 = z 1 + c.1 := by ring
      rw [hcg1, hcg3, zero_smul, add_zero, harg]
    rw [hfun] at hc1; exact hc1
  have heq2 : (Pdata.PZ u).2.1 = (CutY (GlueY u)).2.1 := by
    have hrep := A.P₂.mt.isRealization.rel_add _ _ _ _
      (A.P₂.mt.isRealization.rel_add _ _ _ _ (Pdata.hP21 u.1 η₁ hη₁) (Pdata.hP22 u.2.1 η₂ hη₂))
      (Pdata.hP23 u.2.2 η₃ hη₃)
    refine A.P₂.mt.rel_injective hrep ?_
    have hfun : (fun z : PlaneCoord => chi2 c (z 1 + c.2.1) •
        (gam1 c ((z + !₂[0, c.2.1]) 1) • (η₁ (z + !₂[0, c.2.1] - !₂[0, c.1]) : PlaneCoord →L[ℝ] T.E) +
         gam2 c ((z + !₂[0, c.2.1]) 1) • (η₂ (z + !₂[0, c.2.1] - !₂[0, c.2.1]) : PlaneCoord →L[ℝ] T.E) +
         gam3 c ((z + !₂[0, c.2.1]) 1) • (η₃ (z + !₂[0, c.2.1] - !₂[0, c.2.2]) : PlaneCoord →L[ℝ] T.E))) =
        ((fun z => (chi2 c (c.2.1 + z 1) * gam1 c (c.2.1 + z 1)) • η₁ (z - !₂[0, 2 * g₁₂])) +
         (fun z => chi2 c (z 1 + c.2.1) • η₂ z)) +
        (fun z => (chi2 c (c.2.1 - -z 1) * gam3 c (c.2.1 - -z 1)) • η₃ (z - !₂[0, -(2 * g₂₃)])) := by
      funext z
      simp only [Pi.add_apply]
      have h1 : (z + !₂[0, c.2.1]) 1 = z 1 + c.2.1 := rfl
      have hs22 : z + !₂[0, c.2.1] - !₂[0, c.2.1] = z := add_sub_cancel_right z !₂[0, c.2.1]
      have hs21 : z + !₂[0, c.2.1] - !₂[0, c.1] = z - !₂[0, 2 * g₁₂] := by
        ext j; fin_cases j <;> simp [g₁₂]; ring
      have hs23 : z + !₂[0, c.2.1] - !₂[0, c.2.2] = z - !₂[0, -(2 * g₂₃)] := by
        ext j; fin_cases j <;> simp [g₂₃]; ring
      rw [h1, hs22, hs21, hs23, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
      have hcg2 : chi2 c (z 1 + c.2.1) * gam2 c (z 1 + c.2.1) = chi2 c (z 1 + c.2.1) := by
        by_cases h1 : z 1 + c.2.1 ≤ mid₂₃ - 1 / 2
        · rw [chi2_zero_of_le c hgap₁₃_2 h1, zero_mul]
        · by_cases h2 : mid₁₂ + 1 / 2 ≤ z 1 + c.2.1
          · rw [chi2_zero_of_ge c hgap₁₃_2 h2, zero_mul]
          · rw [gam2_one_of_mem c (by dsimp only [mid₂₃, c] at h1 hg₂₃ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
              (by dsimp only [mid₁₂, c] at h2 hg₁₂ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]), mul_one]
      have ha1 : c.2.1 + z 1 = z 1 + c.2.1 := by ring
      have ha2 : c.2.1 - -z 1 = z 1 + c.2.1 := by ring
      rw [hcg2, ha1, ha2]
    rw [hfun] at hc2; exact hc2
  have heq3 : (Pdata.PZ u).2.2 = (CutY (GlueY u)).2.2 := by
    have hrep := A.P₃.mt.isRealization.rel_add _ _ _ _ (Pdata.hP32 u.2.1 η₂ hη₂) (Pdata.hP33 u.2.2 η₃ hη₃)
    refine A.P₃.mt.rel_injective hrep ?_
    have hfun : (fun z : PlaneCoord => chi3 c (z 1 + c.2.2) •
        (gam1 c ((z + !₂[0, c.2.2]) 1) • (η₁ (z + !₂[0, c.2.2] - !₂[0, c.1]) : PlaneCoord →L[ℝ] T.E) +
         gam2 c ((z + !₂[0, c.2.2]) 1) • (η₂ (z + !₂[0, c.2.2] - !₂[0, c.2.1]) : PlaneCoord →L[ℝ] T.E) +
         gam3 c ((z + !₂[0, c.2.2]) 1) • (η₃ (z + !₂[0, c.2.2] - !₂[0, c.2.2]) : PlaneCoord →L[ℝ] T.E))) =
        (fun z => (chi3 c (c.2.2 + z 1) * gam2 c (c.2.2 + z 1)) • η₂ (z - !₂[0, 2 * g₂₃])) +
        (fun z => chi3 c (z 1 + c.2.2) • η₃ z) := by
      funext z
      simp only [Pi.add_apply]
      have h1 : (z + !₂[0, c.2.2]) 1 = z 1 + c.2.2 := rfl
      have hs33 : z + !₂[0, c.2.2] - !₂[0, c.2.2] = z := add_sub_cancel_right z !₂[0, c.2.2]
      have hs32 : z + !₂[0, c.2.2] - !₂[0, c.2.1] = z - !₂[0, 2 * g₂₃] := by
        ext j; fin_cases j <;> simp [g₂₃]; ring
      rw [h1, hs33, hs32, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
      have hcg1 : chi3 c (z 1 + c.2.2) * gam1 c (z 1 + c.2.2) = 0 := by
        by_cases h : mid₂₃ + 1 / 2 ≤ z 1 + c.2.2
        · rw [chi3_zero_of_le c h, zero_mul]
        · rw [gam1_zero_of_le c (by dsimp only [mid₂₃, c] at h hg₁₂ hg₂₃ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]), mul_zero]
      have hcg3 : chi3 c (z 1 + c.2.2) * gam3 c (z 1 + c.2.2) = chi3 c (z 1 + c.2.2) := by
        by_cases h : mid₂₃ + 1 / 2 ≤ z 1 + c.2.2
        · rw [chi3_zero_of_le c h, zero_mul]
        · rw [gam3_one_of_le c (by dsimp only [mid₂₃, c] at h hg₂₃ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]), mul_one]
      have ha : c.2.2 + z 1 = z 1 + c.2.2 := by ring
      rw [hcg1, zero_smul, zero_add, hcg3, ha]
    rw [hfun] at hc3; exact hc3
  exact Prod.ext heq1 (Prod.ext heq2 heq3)

/-- Commutator target-model relations for the three glued source pieces. -/
private theorem triple_comm_rels (A : TripleAdapted D)
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR) (τ : Interval)
    (hg₁₂ : 2 * (D.R₀ : ℝ) + 16 ≤ ((F.c τ).1 - (F.c τ).2.1) / 2)
    (hg₂₃ : 2 * (D.R₀ : ℝ) + 16 ≤ ((F.c τ).2.1 - (F.c τ).2.2) / 2)
    (hGlueY₁ : {L : A.P₁.Y →ₗ[ℝ] F.family.Ys τ //
      ∀ u η, A.P₁.mt.rel u η →
        (F.family.tgt τ).rel (L u) (fun z => gam1 (F.c τ) (z 1) • η (z - !₂[0, (F.c τ).1]))})
    (hGlueY₂ : {L : A.P₂.Y →ₗ[ℝ] F.family.Ys τ //
      ∀ u η, A.P₂.mt.rel u η →
        (F.family.tgt τ).rel (L u) (fun z => gam2 (F.c τ) (z 1) • η (z - !₂[0, (F.c τ).2.1]))})
    (hGlueY₃ : {L : A.P₃.Y →ₗ[ℝ] F.family.Ys τ //
      ∀ u η, A.P₃.mt.rel u η →
        (F.family.tgt τ).rel (L u) (fun z => gam3 (F.c τ) (z 1) • η (z - !₂[0, (F.c τ).2.2]))})
    (hGlueW₁ : {L : A.P₁.W →ₗ[ℝ] F.family.Ws τ //
      ∀ w ξ, A.P₁.ms.rel w ξ →
        (F.family.src τ).rel (L w) (fun z => gam1 (F.c τ) (z 1) • ξ (z - !₂[0, (F.c τ).1]))})
    (hGlueW₂ : {L : A.P₂.W →ₗ[ℝ] F.family.Ws τ //
      ∀ w ξ, A.P₂.ms.rel w ξ →
        (F.family.src τ).rel (L w) (fun z => gam2 (F.c τ) (z 1) • ξ (z - !₂[0, (F.c τ).2.1]))})
    (hGlueW₃ : {L : A.P₃.W →ₗ[ℝ] F.family.Ws τ //
      ∀ w ξ, A.P₃.ms.rel w ξ →
        (F.family.src τ).rel (L w) (fun z => gam3 (F.c τ) (z 1) • ξ (z - !₂[0, (F.c τ).2.2]))})
    (Edata : TripleEZData A (F.c τ))
    (w₁ : A.P₁.W) (w₂ : A.P₂.W) (w₃ : A.P₃.W)
    (ξ₁ ξ₂ ξ₃ : PlaneCoord → T.E)
    (hξ₁ : A.P₁.ms.rel w₁ ξ₁) (hξ₂ : A.P₂.ms.rel w₂ ξ₂) (hξ₃ : A.P₃.ms.rel w₃ ξ₃)
    (η₁_op η₂_op η₃_op : PlaneCoord → PlaneCoord →L[ℝ] T.E)
    (hη₁_op : A.P₁.mt.rel (A.P₁.op w₁) η₁_op)
    (hη₂_op : A.P₂.mt.rel (A.P₂.op w₂) η₂_op)
    (hη₃_op : A.P₃.mt.rel (A.P₃.op w₃) η₃_op) :
    (F.family.tgt τ).rel (F.family.op τ (hGlueW₁.1 w₁))
      (fun z => gam1 (F.c τ) (z 1) • η₁_op (z - !₂[0, (F.c τ).1]) +
        toForm T (commForm (F.family.stage τ).includeData.1.raw (gam1 (F.c τ)) (fun y => ξ₁ (y - !₂[0, (F.c τ).1]))) z) ∧
    (F.family.tgt τ).rel (F.family.op τ (hGlueW₂.1 w₂))
      (fun z => gam2 (F.c τ) (z 1) • η₂_op (z - !₂[0, (F.c τ).2.1]) +
        toForm T (commForm (F.family.stage τ).includeData.1.raw (gam2 (F.c τ)) (fun y => ξ₂ (y - !₂[0, (F.c τ).2.1]))) z) ∧
    (F.family.tgt τ).rel (F.family.op τ (hGlueW₃.1 w₃))
      (fun z => gam3 (F.c τ) (z 1) • η₃_op (z - !₂[0, (F.c τ).2.2]) +
        toForm T (commForm (F.family.stage τ).includeData.1.raw (gam3 (F.c τ)) (fun y => ξ₃ (y - !₂[0, (F.c τ).2.2]))) z) := by
  let c := F.c τ
  have hgap₁₂ : 2 * ((D.R₀ : ℝ) + 2) ≤ c.1 - c.2.1 := by
    dsimp only [c] at hg₁₂ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have hgap₂₃ : 2 * ((D.R₀ : ℝ) + 2) ≤ c.2.1 - c.2.2 := by
    dsimp only [c] at hg₂₃ ⊢; linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  let xτ := (F.family.stage τ).includeData.1
  let x₁ := D.m₁.stage.includeData.1
  let x₂ := D.m₂.stage.includeData.1
  let x₃ := D.m₃.stage.includeData.1
  have hAg₁ := triple_agrees_piece1 F τ hgap₁₂ hgap₂₃
  have hAg₂ := triple_agrees_piece2 F τ hgap₁₂ hgap₂₃
  have hAg₃ := triple_agrees_piece3 F τ hgap₁₂ hgap₂₃
  have hgam1_supp := gam1_tsupport_subset c hg₁₂
  have hgam2_supp := gam2_tsupport_subset c hg₁₂ hg₂₃
  have hgam3_supp := gam3_tsupport_subset c hg₂₃
  obtain ⟨C₁_conn⟩ := A.P₁.models.1
  obtain ⟨C₂_conn⟩ := A.P₂.models.1
  obtain ⟨C₃_conn⟩ := A.P₃.models.1
  obtain ⟨Cτ_conn⟩ := (F.family.models τ).1
  refine ⟨?_, ?_, ?_⟩
  · have hweq := floerWeakEquation_shiftCutoff (x_a := x₁) (x_b := xτ) rfl C₁_conn Cτ_conn
      c.1 (contDiff_gam1 c) isOpen_Ioi hgam1_supp
      (fun t ht => by
        have h := hAg₁ t (le_of_lt ht)
        exact ⟨heq_of_eq h.1, heq_of_eq h.2.1, fun s₀ => heq_of_eq (h.2.2 s₀)⟩)
      (A.P₁.ms.isRealization.rep_mem _ _ hξ₁).2.1 le_rfl
      (A.P₁.models.weak C₁_conn hξ₁ hη₁_op)
    have hgl := hGlueY₂.2 (Edata.E21 w₁) _ (Edata.hE21_rel w₁ ξ₁ hξ₁)
    have hgl' : (F.family.tgt τ).rel (hGlueY₂.1 (Edata.E21 w₁))
        (fun z => toForm T (commForm xτ.raw (gam1 c) (fun y => ξ₁ (y - !₂[0, c.1]))) z) := by
      convert hgl using 1
      exact (funext fun z => commForm_gam1_eq F τ hg₁₂ hg₂₃ ξ₁ z).symm
    have htot_mem := (F.family.tgt τ).isRealization.rep_mem _ _
      ((F.family.tgt τ).isRealization.rel_add _ _ _ _ (hGlueY₁.2 (A.P₁.op w₁) η₁_op hη₁_op) hgl')
    exact ((F.family.models τ).2 Cτ_conn (hGlueW₁.1 w₁) _ (hGlueW₁.2 w₁ ξ₁ hξ₁) _ htot_mem).mpr hweq
  · have hweq := floerWeakEquation_shiftCutoff (x_a := x₂) (x_b := xτ) rfl C₂_conn Cτ_conn
      c.2.1 (contDiff_gam2 c) isOpen_Ioo hgam2_supp
      (fun t ht => by
        have h := hAg₂ t ht.1.le ht.2.le
        exact ⟨heq_of_eq h.1, heq_of_eq h.2.1, fun s₀ => heq_of_eq (h.2.2 s₀)⟩)
      (A.P₂.ms.isRealization.rep_mem _ _ hξ₂).2.1 le_rfl
      (A.P₂.models.weak C₂_conn hξ₂ hη₂_op)
    have hgl_sum := (F.family.tgt τ).isRealization.rel_add _ _ _ _
      (hGlueY₁.2 (Edata.E12 w₂) _ (Edata.hE12_rel w₂ ξ₂ hξ₂))
      (hGlueY₃.2 (Edata.E32 w₂) _ (Edata.hE32_rel w₂ ξ₂ hξ₂))
    have hgl' : (F.family.tgt τ).rel (hGlueY₁.1 (Edata.E12 w₂) + hGlueY₃.1 (Edata.E32 w₂))
        (fun z => toForm T (commForm xτ.raw (gam2 c) (fun y => ξ₂ (y - !₂[0, c.2.1]))) z) := by
      convert hgl_sum using 1
      exact (funext fun z => commForm_gam2_eq F τ hg₁₂ hg₂₃ ξ₂ z).symm
    have htot_mem := (F.family.tgt τ).isRealization.rep_mem _ _
      ((F.family.tgt τ).isRealization.rel_add _ _ _ _ (hGlueY₂.2 (A.P₂.op w₂) η₂_op hη₂_op) hgl')
    exact ((F.family.models τ).2 Cτ_conn (hGlueW₂.1 w₂) _ (hGlueW₂.2 w₂ ξ₂ hξ₂) _ htot_mem).mpr hweq
  · have hweq := floerWeakEquation_shiftCutoff (x_a := x₃) (x_b := xτ) rfl C₃_conn Cτ_conn
      c.2.2 (contDiff_gam3 c) isOpen_Iio hgam3_supp
      (fun t ht => by
        have h := hAg₃ t (le_of_lt ht)
        exact ⟨heq_of_eq h.1, heq_of_eq h.2.1, fun s₀ => heq_of_eq (h.2.2 s₀)⟩)
      (A.P₃.ms.isRealization.rep_mem _ _ hξ₃).2.1 le_rfl
      (A.P₃.models.weak C₃_conn hξ₃ hη₃_op)
    have hgl := hGlueY₂.2 (Edata.E23 w₃) _ (Edata.hE23_rel w₃ ξ₃ hξ₃)
    have hgl' : (F.family.tgt τ).rel (hGlueY₂.1 (Edata.E23 w₃))
        (fun z => toForm T (commForm xτ.raw (gam3 c) (fun y => ξ₃ (y - !₂[0, c.2.2]))) z) := by
      convert hgl using 1
      exact (funext fun z => commForm_gam3_eq F τ hg₁₂ hg₂₃ ξ₃ z).symm
    have htot_mem := (F.family.tgt τ).isRealization.rep_mem _ _
      ((F.family.tgt τ).isRealization.rel_add _ _ _ _ (hGlueY₃.2 (A.P₃.op w₃) η₃_op hη₃_op) hgl')
    exact ((F.family.models τ).2 Cτ_conn (hGlueW₃.1 w₃) _ (hGlueW₃.2 w₃ ξ₃ hξ₃) _ htot_mem).mpr hweq

/-- Approximate right-inverse identity `CutY (Ψ τ ((D_τ ⊕ M_τ)(T0 u))) = PZ u + EZ u`. -/
private theorem triple_cut_apply_T0 (A : TripleAdapted D)
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR) (τ : Interval)
    (hg₁₂ : 2 * (D.R₀ : ℝ) + 16 ≤ ((F.c τ).1 - (F.c τ).2.1) / 2)
    (hg₂₃ : 2 * (D.R₀ : ℝ) + 16 ≤ ((F.c τ).2.1 - (F.c τ).2.2) / 2)
    (CutY : F.family.Ys τ →ₗ[ℝ] A.Z) (GlueY : A.Z →ₗ[ℝ] F.family.Ys τ)
    (hGlueY₁ : {L : A.P₁.Y →ₗ[ℝ] F.family.Ys τ //
      ∀ u η, A.P₁.mt.rel u η →
        (F.family.tgt τ).rel (L u) (fun z => gam1 (F.c τ) (z 1) • η (z - !₂[0, (F.c τ).1]))})
    (hGlueY₂ : {L : A.P₂.Y →ₗ[ℝ] F.family.Ys τ //
      ∀ u η, A.P₂.mt.rel u η →
        (F.family.tgt τ).rel (L u) (fun z => gam2 (F.c τ) (z 1) • η (z - !₂[0, (F.c τ).2.1]))})
    (hGlueY₃ : {L : A.P₃.Y →ₗ[ℝ] F.family.Ys τ //
      ∀ u η, A.P₃.mt.rel u η →
        (F.family.tgt τ).rel (L u) (fun z => gam3 (F.c τ) (z 1) • η (z - !₂[0, (F.c τ).2.2]))})
    (hGlueY_rep : ∀ (u : A.Z) (η₁ η₂ η₃ : PlaneCoord → PlaneCoord →L[ℝ] T.E),
      A.P₁.mt.rel u.1 η₁ → A.P₂.mt.rel u.2.1 η₂ → A.P₃.mt.rel u.2.2 η₃ →
      (F.family.tgt τ).rel (GlueY u) (fun z : PlaneCoord =>
        gam1 (F.c τ) (z 1) • η₁ (z - !₂[0, (F.c τ).1]) +
        gam2 (F.c τ) (z 1) • η₂ (z - !₂[0, (F.c τ).2.1]) +
        gam3 (F.c τ) (z 1) • η₃ (z - !₂[0, (F.c τ).2.2])))
    (hGlueW₁ : {L : A.P₁.W →ₗ[ℝ] F.family.Ws τ //
      ∀ w ξ, A.P₁.ms.rel w ξ →
        (F.family.src τ).rel (L w) (fun z => gam1 (F.c τ) (z 1) • ξ (z - !₂[0, (F.c τ).1]))})
    (hGlueW₂ : {L : A.P₂.W →ₗ[ℝ] F.family.Ws τ //
      ∀ w ξ, A.P₂.ms.rel w ξ →
        (F.family.src τ).rel (L w) (fun z => gam2 (F.c τ) (z 1) • ξ (z - !₂[0, (F.c τ).2.1]))})
    (hGlueW₃ : {L : A.P₃.W →ₗ[ℝ] F.family.Ws τ //
      ∀ w ξ, A.P₃.ms.rel w ξ →
        (F.family.src τ).rel (L w) (fun z => gam3 (F.c τ) (z 1) • ξ (z - !₂[0, (F.c τ).2.2]))})
    (PZ : A.Z →L[ℝ] A.Z) (hPZ_eq : ∀ u : A.Z, PZ u = CutY (GlueY u))
    (Edata : TripleEZData A (F.c τ)) (hEZ_range : ∀ u : A.Z, PZ (Edata.EZ u) = Edata.EZ u)
    (u : A.Z) (T0u : Aux D.n × F.W)
    (hT0_fst : T0u.1 = tripleAuxJoin D.C₁.n D.C₂.n D.C₃.n
      ((A.P₁.Q u.1).1, ((A.P₂.Q u.2.1).1, (A.P₃.Q u.2.2).1)))
    (hT0_snd : F.family.Φ τ T0u.2 =
      hGlueW₁.1 (A.P₁.Q u.1).2 + hGlueW₂.1 (A.P₂.Q u.2.1).2 + hGlueW₃.1 (A.P₃.Q u.2.2).2) :
    CutY (F.family.Ψ τ (stabilizedValue (F.path τ).val (F.M τ).toLinearMap T0u)) =
      PZ u + Edata.EZ u := by
  let c := F.c τ
  let xτ := (F.family.stage τ).includeData.1
  let a₁ : Aux D.C₁.n := (A.P₁.Q u.1).1
  let w₁ : A.P₁.W := (A.P₁.Q u.1).2
  let a₂ : Aux D.C₂.n := (A.P₂.Q u.2.1).1
  let w₂ : A.P₂.W := (A.P₂.Q u.2.1).2
  let a₃ : Aux D.C₃.n := (A.P₃.Q u.2.2).1
  let w₃ : A.P₃.W := (A.P₃.Q u.2.2).2
  obtain ⟨ξ₁', hξ₁⟩ := A.P₁.ms.isRealization.exists_rep w₁
  obtain ⟨ξ₂', hξ₂⟩ := A.P₂.ms.isRealization.exists_rep w₂
  obtain ⟨ξ₃', hξ₃⟩ := A.P₃.ms.isRealization.exists_rep w₃
  let ξ₁ : PlaneCoord → T.E := ξ₁'
  let ξ₂ : PlaneCoord → T.E := ξ₂'
  let ξ₃ : PlaneCoord → T.E := ξ₃'
  obtain ⟨η₁_op', hη₁_op⟩ := A.P₁.mt.isRealization.exists_rep (A.P₁.op w₁)
  obtain ⟨η₂_op', hη₂_op⟩ := A.P₂.mt.isRealization.exists_rep (A.P₂.op w₂)
  obtain ⟨η₃_op', hη₃_op⟩ := A.P₃.mt.isRealization.exists_rep (A.P₃.op w₃)
  let η₁_op : PlaneCoord → PlaneCoord →L[ℝ] T.E := η₁_op'
  let η₂_op : PlaneCoord → PlaneCoord →L[ℝ] T.E := η₂_op'
  let η₃_op : PlaneCoord → PlaneCoord →L[ℝ] T.E := η₃_op'
  obtain ⟨η₁_L', hη₁_L, hη₁_L_supp⟩ := D.hSupp₁ a₁
  obtain ⟨η₂_L', hη₂_L, hη₂_L_supp⟩ := D.hSupp₂ a₂
  obtain ⟨η₃_L', hη₃_L, hη₃_L_supp⟩ := D.hSupp₃ a₃
  let η₁_L : PlaneCoord → PlaneCoord →L[ℝ] T.E := η₁_L'
  let η₂_L : PlaneCoord → PlaneCoord →L[ℝ] T.E := η₂_L'
  let η₃_L : PlaneCoord → PlaneCoord →L[ℝ] T.E := η₃_L'
  have hη₁_L' : A.P₁.mt.rel (A.P₁.L a₁) η₁_L := by rw [A.P₁.L_eq]; exact A.P₁.eY_comp _ _ hη₁_L
  have hη₂_L' : A.P₂.mt.rel (A.P₂.L a₂) η₂_L := by rw [A.P₂.L_eq]; exact A.P₂.eY_comp _ _ hη₂_L
  have hη₃_L' : A.P₃.mt.rel (A.P₃.L a₃) η₃_L := by rw [A.P₃.L_eq]; exact A.P₃.eY_comp _ _ hη₃_L
  have hu₁_eq : A.P₁.op w₁ + A.P₁.L a₁ = u.1 := by
    have h := A.P₁.Q_split u.1; change A.P₁.L a₁ + A.P₁.op w₁ = u.1 at h; rw [add_comm] at h; exact h
  have hu₂_eq : A.P₂.op w₂ + A.P₂.L a₂ = u.2.1 := by
    have h := A.P₂.Q_split u.2.1; change A.P₂.L a₂ + A.P₂.op w₂ = u.2.1 at h; rw [add_comm] at h; exact h
  have hu₃_eq : A.P₃.op w₃ + A.P₃.L a₃ = u.2.2 := by
    have h := A.P₃.Q_split u.2.2; change A.P₃.L a₃ + A.P₃.op w₃ = u.2.2 at h; rw [add_comm] at h; exact h
  obtain ⟨hComm1_rel, hComm2_rel, hComm3_rel⟩ :=
    triple_comm_rels A F τ hg₁₂ hg₂₃ hGlueY₁ hGlueY₂ hGlueY₃ hGlueW₁ hGlueW₂ hGlueW₃ Edata
      w₁ w₂ w₃ ξ₁ ξ₂ ξ₃ hξ₁ hξ₂ hξ₃ η₁_op η₂_op η₃_op hη₁_op hη₂_op hη₃_op
  have hval_eq : F.family.Ψ τ (stabilizedValue (F.path τ).val (F.M τ).toLinearMap T0u) =
      F.family.op τ (F.family.Φ τ T0u.2) + F.family.Ψ τ (F.M τ T0u.1) := by
    change F.family.Ψ τ (F.M τ T0u.1 + (F.path τ).val T0u.2) = _
    rw [map_add, F.family.path_eq τ]
    simp only [conjugated, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, add_comm]
    rfl
  have hM_eq : F.family.Ψ τ (F.M τ T0u.1) = GlueY (A.P₁.L a₁, A.P₂.L a₂, A.P₃.L a₃) := by
    rw [hT0_fst]
    obtain ⟨ηM, hηM_rel, hηM_ae⟩ := F.M_rep τ a₁ a₂ a₃ η₁_L η₂_L η₃_L hη₁_L hη₂_L hη₃_L
    have hglL := hGlueY_rep (A.P₁.L a₁, A.P₂.L a₂, A.P₃.L a₃) η₁_L η₂_L η₃_L hη₁_L' hη₂_L' hη₃_L'
    have hae_L : AEEqOnPlane ηM (fun z : PlaneCoord =>
        (gam1 c (z 1) • (η₁_L (z - !₂[0, c.1]) : PlaneCoord →L[ℝ] T.E)) +
        (gam2 c (z 1) • (η₂_L (z - !₂[0, c.2.1]) : PlaneCoord →L[ℝ] T.E)) +
        (gam3 c (z 1) • (η₃_L (z - !₂[0, c.2.2]) : PlaneCoord →L[ℝ] T.E))) := by
      filter_upwards [hηM_ae] with z hz
      rw [hz]
      have he1 : (η₁_L (z - !₂[0, c.1]) : PlaneCoord →L[ℝ] T.E) =
          gam1 c (z 1) • (η₁_L (z - !₂[0, c.1]) : PlaneCoord →L[ℝ] T.E) := by
        by_cases h : (D.R₀ : ℝ) ≤ |z 1 - c.1|
        · dsimp only [η₁_L]; rw [hη₁_L_supp (z - !₂[0, c.1]) h, smul_zero]
        · have hlt := abs_lt.mp (lt_of_not_ge h)
          rw [gam1_one_of_le c (by dsimp only [c] at hg₁₂ ⊢; linarith [hlt.1, Nat.cast_nonneg (α := ℝ) D.R₀]), one_smul]
      have he2 : (η₂_L (z - !₂[0, c.2.1]) : PlaneCoord →L[ℝ] T.E) =
          gam2 c (z 1) • (η₂_L (z - !₂[0, c.2.1]) : PlaneCoord →L[ℝ] T.E) := by
        by_cases h : (D.R₀ : ℝ) ≤ |z 1 - c.2.1|
        · dsimp only [η₂_L]; rw [hη₂_L_supp (z - !₂[0, c.2.1]) h, smul_zero]
        · have hlt := abs_lt.mp (lt_of_not_ge h)
          rw [gam2_one_of_mem c (by dsimp only [c] at hg₂₃ ⊢; linarith [hlt.1, Nat.cast_nonneg (α := ℝ) D.R₀])
            (by dsimp only [c] at hg₁₂ ⊢; linarith [hlt.2, Nat.cast_nonneg (α := ℝ) D.R₀]), one_smul]
      have he3 : (η₃_L (z - !₂[0, c.2.2]) : PlaneCoord →L[ℝ] T.E) =
          gam3 c (z 1) • (η₃_L (z - !₂[0, c.2.2]) : PlaneCoord →L[ℝ] T.E) := by
        by_cases h : (D.R₀ : ℝ) ≤ |z 1 - c.2.2|
        · dsimp only [η₃_L]; rw [hη₃_L_supp (z - !₂[0, c.2.2]) h, smul_zero]
        · have hlt := abs_lt.mp (lt_of_not_ge h)
          rw [gam3_one_of_le c (by dsimp only [c] at hg₂₃ ⊢; linarith [hlt.2, Nat.cast_nonneg (α := ℝ) D.R₀]), one_smul]
      rw [← he1, ← he2, ← he3]
    exact (F.family.tgt τ).rel_injective
      ((F.family.tgt τ).ae_rep _ _ _ hηM_rel hae_L ((F.family.tgt τ).isRealization.rep_mem _ _ hglL))
      hglL
  have hOp_eq : F.family.op τ (F.family.Φ τ T0u.2) =
      GlueY (A.P₁.op w₁, A.P₂.op w₂, A.P₃.op w₃) + GlueY (Edata.EZ u) := by
    rw [hT0_snd, map_add, map_add]
    have hrel_lhs := (F.family.tgt τ).isRealization.rel_add _ _ _ _
      ((F.family.tgt τ).isRealization.rel_add _ _ _ _ hComm1_rel hComm2_rel) hComm3_rel
    have hrel_gl_op := hGlueY_rep (A.P₁.op w₁, A.P₂.op w₂, A.P₃.op w₃) η₁_op η₂_op η₃_op
      hη₁_op hη₂_op hη₃_op
    let e12_f : PlaneCoord → PlaneCoord →L[ℝ] T.E :=
      toForm T (commForm D.m₁.stage.includeData.1.raw (fun t => -stepUp (-((c.1 - c.2.1) / 2) / 2 - 1) t)
        (fun y => ξ₂ (y - !₂[0, -(2 * ((c.1 - c.2.1) / 2))])))
    let e21_f : PlaneCoord → PlaneCoord →L[ℝ] T.E :=
      toForm T (commForm D.m₂.stage.includeData.1.raw (fun t => gam1 c (t + c.2.1))
        (fun y => ξ₁ (y - !₂[0, 2 * ((c.1 - c.2.1) / 2)])))
    let e23_f : PlaneCoord → PlaneCoord →L[ℝ] T.E :=
      toForm T (commForm D.m₂.stage.includeData.1.raw (fun t => gam3 c (t + c.2.1))
        (fun y => ξ₃ (y - !₂[0, -(2 * ((c.2.1 - c.2.2) / 2))])))
    let e32_f : PlaneCoord → PlaneCoord →L[ℝ] T.E :=
      toForm T (commForm D.m₃.stage.includeData.1.raw (fun t => stepUp (((c.2.1 - c.2.2) / 2) / 2) t)
        (fun y => ξ₂ (y - !₂[0, 2 * ((c.2.1 - c.2.2) / 2)])))
    have hrel_ez2 : A.P₂.mt.rel (Edata.E21 w₁ + Edata.E23 w₃) (fun z => e21_f z + e23_f z) :=
      A.P₂.mt.isRealization.rel_add _ _ _ _ (Edata.hE21_rel w₁ ξ₁ hξ₁) (Edata.hE23_rel w₃ ξ₃ hξ₃)
    have hrel_gl_ez : (F.family.tgt τ).rel (GlueY (Edata.EZ u)) (fun z : PlaneCoord =>
        gam1 c (z 1) • e12_f (z - !₂[0, c.1]) +
        gam2 c (z 1) • (e21_f (z - !₂[0, c.2.1]) + e23_f (z - !₂[0, c.2.1])) +
        gam3 c (z 1) • e32_f (z - !₂[0, c.2.2])) := by
      rw [Edata.hEZ_def u]
      exact hGlueY_rep (Edata.E12 w₂, (Edata.E21 w₁ + Edata.E23 w₃, Edata.E32 w₂))
        e12_f (fun z => e21_f z + e23_f z) e32_f
        (Edata.hE12_rel w₂ ξ₂ hξ₂) hrel_ez2 (Edata.hE32_rel w₂ ξ₂ hξ₂)
    have hrel_rhs := (F.family.tgt τ).isRealization.rel_add _ _ _ _ hrel_gl_op hrel_gl_ez
    have hfun_eq : (fun z : PlaneCoord =>
        (gam1 c (z 1) • η₁_op (z - !₂[0, c.1]) +
          toForm T (commForm xτ.raw (gam1 c) (fun y => ξ₁ (y - !₂[0, c.1]))) z) +
        (gam2 c (z 1) • η₂_op (z - !₂[0, c.2.1]) +
          toForm T (commForm xτ.raw (gam2 c) (fun y => ξ₂ (y - !₂[0, c.2.1]))) z) +
        (gam3 c (z 1) • η₃_op (z - !₂[0, c.2.2]) +
          toForm T (commForm xτ.raw (gam3 c) (fun y => ξ₃ (y - !₂[0, c.2.2]))) z)) =
        (fun z : PlaneCoord =>
          (gam1 c (z 1) • η₁_op (z - !₂[0, c.1]) +
           gam2 c (z 1) • η₂_op (z - !₂[0, c.2.1]) +
           gam3 c (z 1) • η₃_op (z - !₂[0, c.2.2])) +
          (gam1 c (z 1) • e12_f (z - !₂[0, c.1]) +
           gam2 c (z 1) • (e21_f (z - !₂[0, c.2.1]) + e23_f (z - !₂[0, c.2.1])) +
           gam3 c (z 1) • e32_f (z - !₂[0, c.2.2]))) := by
      funext z
      have h1_c : gam2 c (z 1) • e21_f (z - !₂[0, c.2.1]) =
          toForm T (commForm xτ.raw (gam1 c) (fun y => ξ₁ (y - !₂[0, c.1]))) z :=
        commForm_gam1_eq F τ hg₁₂ hg₂₃ ξ₁ z
      have h2_c : gam1 c (z 1) • e12_f (z - !₂[0, c.1]) + gam3 c (z 1) • e32_f (z - !₂[0, c.2.2]) =
          toForm T (commForm xτ.raw (gam2 c) (fun y => ξ₂ (y - !₂[0, c.2.1]))) z :=
        commForm_gam2_eq F τ hg₁₂ hg₂₃ ξ₂ z
      have h3_c : gam2 c (z 1) • e23_f (z - !₂[0, c.2.1]) =
          toForm T (commForm xτ.raw (gam3 c) (fun y => ξ₃ (y - !₂[0, c.2.2]))) z :=
        commForm_gam3_eq F τ hg₁₂ hg₂₃ ξ₃ z
      rw [smul_add, h1_c, h3_c, ← h2_c]
      abel
    exact (F.family.tgt τ).rel_injective
      (Eq.mp (congrArg ((F.family.tgt τ).rel _) hfun_eq) hrel_lhs) hrel_rhs
  have hsum_u : GlueY (A.P₁.op w₁, A.P₂.op w₂, A.P₃.op w₃) +
      GlueY (A.P₁.L a₁, A.P₂.L a₂, A.P₃.L a₃) = GlueY u := by
    rw [← map_add]
    congr 1
    exact Prod.ext hu₁_eq (Prod.ext hu₂_eq hu₃_eq)
  rw [hval_eq, hOp_eq, hM_eq, add_right_comm, hsum_u, map_add, ← hPZ_eq u, ← hPZ_eq (Edata.EZ u),
    hEZ_range u]

/-- Construct `TripleLinearOps A F τ` whenever both neck half-gaps satisfy `2 * R₀ + 16 ≤ g`. -/
def mkTripleLinearOps (A : TripleAdapted D)
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR) (τ : Interval)
    (hg₁₂ : 2 * (D.R₀ : ℝ) + 16 ≤ ((F.c τ).1 - (F.c τ).2.1) / 2)
    (hg₂₃ : 2 * (D.R₀ : ℝ) + 16 ≤ ((F.c τ).2.1 - (F.c τ).2.2) / 2) :
    TripleLinearOps A F τ := by
  let hCutY₁ := mkTripleCutY₁ A F τ hg₁₂ hg₂₃
  let hCutY₂ := mkTripleCutY₂ A F τ hg₁₂ hg₂₃
  let hCutY₃ := mkTripleCutY₃ A F τ hg₁₂ hg₂₃
  let CutY : F.family.Ys τ →ₗ[ℝ] A.Z := hCutY₁.1.prod (hCutY₂.1.prod hCutY₃.1)
  have hCutY_rep : ∀ y η, (F.family.tgt τ).rel y η →
      A.P₁.mt.rel (CutY y).1 (fun z => chi1 (F.c τ) (z 1 + (F.c τ).1) • η (z + !₂[0, (F.c τ).1])) ∧
      A.P₂.mt.rel (CutY y).2.1 (fun z => chi2 (F.c τ) (z 1 + (F.c τ).2.1) • η (z + !₂[0, (F.c τ).2.1])) ∧
      A.P₃.mt.rel (CutY y).2.2 (fun z => chi3 (F.c τ) (z 1 + (F.c τ).2.2) • η (z + !₂[0, (F.c τ).2.2])) :=
    fun y η hη => ⟨hCutY₁.2 y η hη, hCutY₂.2 y η hη, hCutY₃.2 y η hη⟩
  let hGlueY₁ := mkTripleGlueY₁ A F τ hg₁₂ hg₂₃
  let hGlueY₂ := mkTripleGlueY₂ A F τ hg₁₂ hg₂₃
  let hGlueY₃ := mkTripleGlueY₃ A F τ hg₁₂ hg₂₃
  let GlueY : A.Z →ₗ[ℝ] F.family.Ys τ :=
    (hGlueY₁.1.comp (LinearMap.fst ℝ A.P₁.Y (A.P₂.Y × A.P₃.Y))) +
    (hGlueY₂.1.comp ((LinearMap.fst ℝ A.P₂.Y A.P₃.Y).comp (LinearMap.snd ℝ A.P₁.Y (A.P₂.Y × A.P₃.Y)))) +
    (hGlueY₃.1.comp ((LinearMap.snd ℝ A.P₂.Y A.P₃.Y).comp (LinearMap.snd ℝ A.P₁.Y (A.P₂.Y × A.P₃.Y))))
  have hGlueY_rep : ∀ (u : A.Z)
      (η₁ η₂ η₃ : PlaneCoord → PlaneCoord →L[ℝ] T.E),
      A.P₁.mt.rel u.1 η₁ → A.P₂.mt.rel u.2.1 η₂ → A.P₃.mt.rel u.2.2 η₃ →
      (F.family.tgt τ).rel (GlueY u) (fun z : PlaneCoord =>
        gam1 (F.c τ) (z 1) • η₁ (z - !₂[0, (F.c τ).1]) +
        gam2 (F.c τ) (z 1) • η₂ (z - !₂[0, (F.c τ).2.1]) +
        gam3 (F.c τ) (z 1) • η₃ (z - !₂[0, (F.c τ).2.2])) := fun u η₁ η₂ η₃ h1 h2 h3 =>
    (F.family.tgt τ).isRealization.rel_add _ _ _ _
      ((F.family.tgt τ).isRealization.rel_add _ _ _ _ (hGlueY₁.2 u.1 η₁ h1) (hGlueY₂.2 u.2.1 η₂ h2))
      (hGlueY₃.2 u.2.2 η₃ h3)
  have hglue_cut : ∀ y : F.family.Ys τ, GlueY (CutY y) = y :=
    fun y => triple_glue_cut A F τ hg₁₂ hg₂₃ CutY GlueY hCutY_rep hGlueY_rep y
  let Pdata := mkTriplePZData A (F.c τ) hg₁₂ hg₂₃
  let PZ : A.Z →L[ℝ] A.Z := Pdata.PZ
  have hPZ_eq : ∀ u : A.Z, PZ u = CutY (GlueY u) :=
    fun u => triple_PZ_eq A F τ hg₁₂ hg₂₃ CutY GlueY hCutY_rep hGlueY_rep Pdata u
  let hGlueW₁ := mkTripleGlueW₁ A F τ hg₁₂ hg₂₃
  let hGlueW₂ := mkTripleGlueW₂ A F τ hg₁₂ hg₂₃
  let hGlueW₃ := mkTripleGlueW₃ A F τ hg₁₂ hg₂₃
  let p1 : A.Z →L[ℝ] A.P₁.Y := ContinuousLinearMap.fst ℝ A.P₁.Y (A.P₂.Y × A.P₃.Y)
  let p2 : A.Z →L[ℝ] A.P₂.Y := (ContinuousLinearMap.fst ℝ A.P₂.Y A.P₃.Y).comp
    (ContinuousLinearMap.snd ℝ A.P₁.Y (A.P₂.Y × A.P₃.Y))
  let p3 : A.Z →L[ℝ] A.P₃.Y := (ContinuousLinearMap.snd ℝ A.P₂.Y A.P₃.Y).comp
    (ContinuousLinearMap.snd ℝ A.P₁.Y (A.P₂.Y × A.P₃.Y))
  let Q1a : A.Z →ₗ[ℝ] Aux D.C₁.n := (LinearMap.fst ℝ (Aux D.C₁.n) A.P₁.W).comp (A.P₁.Q.toLinearMap.comp p1.toLinearMap)
  let Q2a : A.Z →ₗ[ℝ] Aux D.C₂.n := (LinearMap.fst ℝ (Aux D.C₂.n) A.P₂.W).comp (A.P₂.Q.toLinearMap.comp p2.toLinearMap)
  let Q3a : A.Z →ₗ[ℝ] Aux D.C₃.n := (LinearMap.fst ℝ (Aux D.C₃.n) A.P₃.W).comp (A.P₃.Q.toLinearMap.comp p3.toLinearMap)
  let Q1w : A.Z →L[ℝ] A.P₁.W := (ContinuousLinearMap.snd ℝ (Aux D.C₁.n) A.P₁.W).comp (A.P₁.Q.comp p1)
  let Q2w : A.Z →L[ℝ] A.P₂.W := (ContinuousLinearMap.snd ℝ (Aux D.C₂.n) A.P₂.W).comp (A.P₂.Q.comp p2)
  let Q3w : A.Z →L[ℝ] A.P₃.W := (ContinuousLinearMap.snd ℝ (Aux D.C₃.n) A.P₃.W).comp (A.P₃.Q.comp p3)
  let T0_aux : A.Z →ₗ[ℝ] Aux D.n :=
    (tripleAuxJoin D.C₁.n D.C₂.n D.C₃.n).toLinearMap.comp (Q1a.prod (Q2a.prod Q3a))
  let T0_ws : A.Z →ₗ[ℝ] F.family.Ws τ :=
    hGlueW₁.1.comp Q1w.toLinearMap + hGlueW₂.1.comp Q2w.toLinearMap + hGlueW₃.1.comp Q3w.toLinearMap
  let T0 : A.Z →ₗ[ℝ] Aux D.n × F.W :=
    T0_aux.prod ((F.family.Φ τ).symm.toLinearMap.comp T0_ws)
  let Edata := mkTripleEZData A (F.c τ) hg₁₂ hg₂₃
  let EZ : A.Z →L[ℝ] A.Z := Edata.EZ
  have hEZ_range : ∀ u : A.Z, PZ (EZ u) = EZ u :=
    fun u => triple_PZ_EZ_eq A (F.c τ) hg₁₂ hg₂₃ Pdata Edata u
  have hT0_snd : ∀ u : A.Z, F.family.Φ τ (T0 u).2 =
      hGlueW₁.1 (A.P₁.Q u.1).2 + hGlueW₂.1 (A.P₂.Q u.2.1).2 + hGlueW₃.1 (A.P₃.Q u.2.2).2 := fun u => by
    change F.family.Φ τ ((F.family.Φ τ).symm (T0_ws u)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]; rfl
  have hcut_T0 : ∀ u : A.Z,
      CutY (F.family.Ψ τ (stabilizedValue (F.path τ).val (F.M τ).toLinearMap (T0 u))) =
        PZ u + EZ u := fun u =>
    triple_cut_apply_T0 A F τ hg₁₂ hg₂₃ CutY GlueY hGlueY₁ hGlueY₂ hGlueY₃ hGlueY_rep
      hGlueW₁ hGlueW₂ hGlueW₃ PZ hPZ_eq Edata hEZ_range u (T0 u) rfl (hT0_snd u)
  have hT0_l2 : ∀ u : A.Z, gluedL2Norm (F.inner τ) (T0 u) ≤ A.C_D * ‖u‖ := fun u =>
    triple_T0_l2_le A F τ hg₁₂ hg₂₃ u (T0 u) rfl fun ξ₁ ξ₂ ξ₃ hξ₁ hξ₂ hξ₃ => by
      rw [hT0_snd u]
      exact (F.family.src τ).isRealization.rel_add _ _ _ _
        ((F.family.src τ).isRealization.rel_add _ _ _ _ (hGlueW₁.2 _ ξ₁ hξ₁) (hGlueW₂.2 _ ξ₂ hξ₂))
        (hGlueW₃.2 _ ξ₃ hξ₃)
  exact
    { CutY := CutY, GlueY := GlueY, glue_cut := hglue_cut,
      PZ := PZ, PZ_eq := hPZ_eq, T0 := T0, EZ := EZ, EZ_range := hEZ_range,
      cut_apply_T0 := hcut_T0, EZ_norm_le := Edata.hEZ_norm, T0_l2_le := hT0_l2,
      CutY_rep := hCutY_rep }

end TripleOperators

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear

end
