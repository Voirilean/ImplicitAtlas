import ImplicitAtlas.Specs.Full.EL.SobolevBundle

/-! Pardon, Appendix B.5, pp. 144–146. Local systems in real frames on one
branch of the normalization. Lebesgue measure and the real coordinate pairing
are used on both sides, so the transpose differentiates the coefficients too. -/

noncomputable section
namespace ImplicitAtlas.Full.EL
open MeasureTheory

/-- Real first-order system D = Σ Aᵈ ∂ᵈ + B. The two local frames have the
same real rank. Smoothness and ellipticity are imposed on the chart only. -/
structure ChartFirstOrder (ι : Type*) where
  A : PlaneCoord → Fin 2 → Matrix ι ι ℝ
  B : PlaneCoord → Matrix ι ι ℝ

variable {ι : Type*} [Fintype ι]

namespace ChartFirstOrder

def symbol (D : ChartFirstOrder ι) (x ξ : PlaneCoord) : Matrix ι ι ℝ :=
  ∑ d : Fin 2, ξ d • D.A x d

def SmoothEllipticOn (D : ChartFirstOrder ι) (U : Set PlaneCoord) : Prop :=
  (∀ d i j, IsChartClassicallySmooth U (fun x => D.A x d i j)) ∧
  (∀ i j, IsChartClassicallySmooth U (fun x => D.B x i j)) ∧
  ∀ x ∈ U, ∀ ξ : PlaneCoord, ξ ≠ 0 → Function.Bijective (D.symbol x ξ).mulVec

/-- Substitute first derivatives in the local expression, also usable with
weak derivatives represented by measurable functions. -/
def onJet (D : ChartFirstOrder ι) (x : PlaneCoord) (v : ι → ℝ)
    (dv : Fin 2 → ι → ℝ) : ι → ℝ :=
  (∑ d : Fin 2, (D.A x d).mulVec (dv d)) + (D.B x).mulVec v

def applySmooth (D : ChartFirstOrder ι) (u : PlaneCoord → ι → ℝ) (x : PlaneCoord) : ι → ℝ :=
  D.onJet x (u x) (fun d => fderiv ℝ u x (planeDir d))

/-- In a holomorphic coordinate, evaluate the (0,1) projection on ∂₀.
It is (∇₀ + J ∇₁)/2. Z records additional local order-zero terms from
(B.5.3), and Z = 0 gives the model from (B.5.8). -/
def fromConnection {Surf A : Type*} [DecidableEq ι] {S : ChartSystem Surf A}
    {T : BundleCocycle S ι} (Γ : BundleConnection S T) (a : A)
    (J Z : PlaneCoord → Matrix ι ι ℝ) : ChartFirstOrder ι where
  A x d := (1/2 : ℝ) • (if d = 0 then 1 else J x)
  B x := (1/2 : ℝ) • (Γ.gamma a x 0 + J x * Γ.gamma a x 1) + Z x

/-- Formal adjoint Bᵀ v − Σ ∂ᵈ((Aᵈ)ᵀ v), not just the principal part. -/
def formalAdjoint (D : ChartFirstOrder ι) (v : PlaneCoord → ι → ℝ)
    (x : PlaneCoord) (a : ι) : ℝ :=
  (∑ b, D.B x b a * v x b) -
    ∑ d : Fin 2, fderiv ℝ (fun y => ∑ b, D.A y d b a * v y b) x (planeDir d)

/-- Test only the b-th equation. -/
def adjointTest (D : ChartFirstOrder ι) (b : ι) (φ : PlaneCoord → ℝ) :
    PlaneCoord → ι → ℝ := by
  classical
  exact D.formalAdjoint (fun y i => if i = b then φ y else 0)

end ChartFirstOrder

/-- Move the finite-dimensional terms of (B.5.3) to the right before taking
the local adjoint. The coefficients are evaluated on the global input, e.g.
components of −proj ξ(xᵢ) or proj_E ξ. No pointwise derivative of them occurs. -/
def effectiveChartRhs {β : Type*} [Fintype β] (η : PlaneCoord → ι → ℝ)
    (h : β → PlaneCoord → ι → ℝ) (c : β → ℝ) (x : PlaneCoord) (a : ι) : ℝ :=
  η x a - ∑ j, c j * h j x a

/-- (B.5.9) with adv = D* (φ e_b) and η the b-th effective component. -/
def nodeDefectPairing (U : Set PlaneCoord) (u adv : PlaneCoord → ι → ℝ)
    (η φ : PlaneCoord → ℝ) : ℝ :=
  (∫ x in U, ∑ a, u x a * adv x a) - ∫ x in U, η x * φ x

namespace ChartFirstOrder

variable (D : ChartFirstOrder ι) (U : Set PlaneCoord) (u η : PlaneCoord → ι → ℝ)

def defect (b : ι) (φ : PlaneCoord → ℝ) : ℝ :=
  nodeDefectPairing U u (D.adjointTest b φ) (fun x => η x b) φ

/-- D u = η in distributions on U. -/
def WeakEquation : Prop :=
  LocallyIntegrableOn u U volume ∧ LocallyIntegrableOn η U volume ∧
    ∀ b φ, IsChartTestFunction U φ → D.defect U u η b φ = 0

/-- Support is contained in the finite set N, on the normalization. -/
def DefectSupportedAt (N : Set PlaneCoord) : Prop :=
  N.Finite ∧ N ⊆ U ∧
    ∀ b φ, IsChartTestFunction (U \ N) φ → D.defect U u η b φ = 0

/-- Removing the points changes test supports but not the integration measure. -/
theorem support_of_punctured {N : Set PlaneCoord} (hN : N.Finite) (hsub : N ⊆ U)
    (h : D.WeakEquation (U \ N) u η) : D.DefectSupportedAt U u η N := by
  have heq : volume.restrict (U \ N) = volume.restrict U := by
    apply Measure.restrict_congr_set
    have hn : ∀ᵐ x ∂volume, x ∉ N := by
      simpa only [ae_iff, not_not, Set.setOf_mem_eq] using hN.measure_zero volume
    filter_upwards [hn] with x hx
    exact propext (show x ∈ U \ N ↔ x ∈ U from ⟨fun t => t.1, fun t => ⟨t,hx⟩⟩)
  refine ⟨hN, hsub, fun b φ hφ => ?_⟩
  have e := h.2.2 b φ hφ
  unfold defect nodeDefectPairing at e ⊢
  rwa [heq] at e

end ChartFirstOrder

/-- The endpoint test norm in (B.5.9), including order zero. -/
def chartTestW11 (U : Set PlaneCoord) (φ : PlaneCoord → ℝ) : ℝ :=
  (∫ x in U, |φ x|) + ∑ d : Fin 2, ∫ x in U, |fderiv ℝ φ x (planeDir d)|

/-- The constants may depend on the relatively compact test neighborhood.
One can take V to contain the entire finite support. -/
def ChartFirstOrder.DefectBound (D : ChartFirstOrder ι) (U : Set PlaneCoord)
    (u η : PlaneCoord → ι → ℝ) : Prop :=
  ∀ V : Set PlaneCoord, IsOpen V → IsChartRelCompact V U →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b φ, IsChartTestFunction V φ →
      |D.defect U u η b φ| ≤ C * chartTestW11 U φ

def ChartLocallyBounded (U : Set PlaneCoord) (u : PlaneCoord → ι → ℝ) : Prop :=
  ∀ K : Set PlaneCoord, IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ x ∈ K, ‖u x‖ ≤ C

theorem chartLocallyBounded_of_continuous {U : Set PlaneCoord}
    {u : PlaneCoord → ι → ℝ} (hu : ContinuousOn u U) : ChartLocallyBounded U u :=
  fun _ hK hs => hK.exists_bound_of_continuousOn (hu.mono hs)

/-! The following propositions quantify the analytic conclusions still to prove.
The order range in the nodal application is the standing one of B.4. -/

/-- Interior gain for an L²-local weak solution, including the continuous
representative case needed at the puncture. -/
def ChartInteriorRegularity : Prop :=
  ∀ {ι : Type} [Fintype ι] (D : ChartFirstOrder ι) (U : Set PlaneCoord),
    IsOpen U → D.SmoothEllipticOn U → ∀ k : ℕ, 1 ≤ k →
    ∀ u η : PlaneCoord → ι → ℝ, D.WeakEquation U u η →
      (IsChartSobolevLocVec U 0 2 u ∨ ContinuousOn u U) →
      IsChartSobolevLocVec U (k-1) 2 η → IsChartSobolevLocVec U k 2 u

/-- V ⋐ W ⋐ U. The constant is fixed before the solution and the right-hand
side. All three real norms are guarded by Sobolev membership. -/
def ChartInteriorEstimate : Prop :=
  ∀ {ι : Type} [Fintype ι] (D : ChartFirstOrder ι) (U : Set PlaneCoord),
    IsOpen U → D.SmoothEllipticOn U → ∀ k : ℕ, 1 ≤ k →
    ∀ V W : Set PlaneCoord, IsOpen V → IsOpen W →
      IsChartRelCompact V W → IsChartRelCompact W U →
      ∃ C : ℝ, 0 < C ∧ ∀ u η : PlaneCoord → ι → ℝ,
        D.WeakEquation W u η → IsChartSobolevVec W 0 2 u →
        IsChartSobolevVec W (k-1) 2 η →
        IsChartSobolevVec V k 2 u ∧
        chartSobolevNormVec V k 2 u ≤ C *
          (chartSobolevNormVec W 0 2 u + chartSobolevNormVec W (k-1) 2 η)

/-- First-order bound in the paragraph following (B.5.9). -/
def ChartDefectEstimate : Prop :=
  ∀ {ι : Type} [Fintype ι] (D : ChartFirstOrder ι) (U : Set PlaneCoord),
    IsOpen U → D.SmoothEllipticOn U →
    ∀ u η : PlaneCoord → ι → ℝ, ContinuousOn u U → ContinuousOn η U →
      ChartLocallyBounded U u → ChartLocallyBounded U η → D.DefectBound U u η

/-- No nonzero point-supported defect in dimension two obeys the W^{1,1}
test bound. The functional here is the actual adjoint pairing. -/
def ChartDefectVanishing : Prop :=
  ∀ {ι : Type} [Fintype ι] (D : ChartFirstOrder ι) (U : Set PlaneCoord),
    IsOpen U → D.SmoothEllipticOn U →
    ∀ (u η : PlaneCoord → ι → ℝ) (N : Set PlaneCoord),
      ContinuousOn u U → ContinuousOn η U →
      D.DefectSupportedAt U u η N → D.DefectBound U u η →
      ∀ b φ, IsChartTestFunction U φ → D.defect U u η b φ = 0

/-- On a normalized branch, u denotes the continuous extension and η the
effective right-hand side. Only the punctured equation is given. -/
def ChartNodeRemovability : Prop :=
  ∀ {ι : Type} [Fintype ι] (D : ChartFirstOrder ι) (U N : Set PlaneCoord),
    IsOpen U → D.SmoothEllipticOn U → N.Finite → N ⊆ U →
    ∀ k : ℕ, IsStandingOrder k →
    ∀ u η : PlaneCoord → ι → ℝ, ContinuousOn u U → ContinuousOn η U →
      IsChartSobolevLocVec U (k-1) 2 η → D.WeakEquation (U \ N) u η →
      D.WeakEquation U u η ∧ IsChartSobolevLocVec U k 2 u

/-- Local analytic obligations of (B.5.7)–(B.5.9), for use in both the
compact normalization and the comparison with weighted spaces. -/
def LocalEllipticAnalysis : Prop :=
  ChartInteriorRegularity ∧ ChartInteriorEstimate ∧ ChartDefectEstimate ∧
  ChartDefectVanishing ∧ ChartNodeRemovability

end ImplicitAtlas.Full.EL
end
