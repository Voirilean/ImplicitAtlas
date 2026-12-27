import ImplicitAtlas.Specs.Full.EL.FloerLinearizationContinuitySplit

/-!
# Pieces of the continuity of the pulled-back norms (C.13)

The norms of the weighted section spaces are sums of patch norms and weighted tail norms.  The
continuity of the transported norms splits into multiplier estimates for coefficients
`Φ(t, f)` with `f` of Sobolev class, a composition bound uniform in the coefficient function (for
the almost complex structure of the path, which varies with the parameter), and the two halves for
the source and the target.
-/

noncomputable section
open Filter Topology MeasureTheory ImplicitAtlas.Full.AN
open scoped ContDiff ENNReal
namespace ImplicitAtlas.Full.EL

/-- On a relatively compact piece, multiplication by `Φ(t, f) - Φ(t, f₁)` is small from
`W^{k,2}(U)` to `W^{k,2}(V)` when `f` is close to `f₁`, uniformly for bounded `f₁`. -/
def FloerLocalMultiplierContinuity : Prop :=
  ∀ (n a l k : ℕ), 4 ≤ k → ∀ (U V : Set PlaneCoord), IsOpen U → IsOpen V →
  IsChartRelCompact V U →
  ∀ (W K : Set (ℝ × (Fin n → ℝ))), IsOpen W → IsCompact K → K ⊆ W →
  ∀ Φ : ℝ × (Fin n → ℝ) → (Fin a → ℝ) →L[ℝ] (Fin l → ℝ), ContDiffOn ℝ ∞ Φ W →
  ∀ R : ℝ≥0∞, R ≠ ⊤ → ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
    ∀ (f f₁ : PlaneCoord → Fin n → ℝ) (g : PlaneCoord → Fin a → ℝ),
      ContinuousOn f U → ContinuousOn f₁ U →
      (∀ y ∈ U, (y 0, f y) ∈ K) → (∀ y ∈ U, (y 0, f₁ y) ∈ K) →
      (∑ i, chartSobolevENorm U k 2 (fun y => f₁ y i)) ≤ R →
      (∑ i, chartSobolevENorm U k 2 (fun y => f y i - f₁ y i)) ≤ ENNReal.ofReal η →
      (∀ i, IsChartSobolev U k 2 (fun y => g y i)) →
      (∀ j, IsChartSobolev V k 2 (fun y => (Φ (y 0, f y) - Φ (y 0, f₁ y)) (g y) j)) ∧
      (∑ j, chartSobolevENorm V k 2 (fun y => (Φ (y 0, f y) - Φ (y 0, f₁ y)) (g y) j)) ≤
        ENNReal.ofReal ε * ∑ i, chartSobolevENorm U k 2 (fun y => g y i)

/-- The same on a weighted end: the multiplier difference is small for the weighted tail norms,
uniformly over coefficients of bounded tail norm which are close in the tail norm. -/
def FloerTailMultiplierContinuity : Prop :=
  ∀ (n a l m : ℕ), 4 ≤ m → ∀ (δ N R : ℝ), 0 ≤ δ → 0 ≤ N → N ≤ R →
  ∀ (W K : Set (ℝ × (Fin n → ℝ))), IsOpen W → IsCompact K → K ⊆ W →
  ∀ Φ : ℝ × (Fin n → ℝ) → (Fin a → ℝ) →L[ℝ] (Fin l → ℝ), ContDiffOn ℝ ∞ Φ W →
  ∀ (M ε : ℝ), 0 < ε → ∃ η : ℝ, 0 < η ∧
    ∀ h h₁ : PlaneCoord → Fin n → ℝ, IsFloerTail m δ N h → IsFloerTail m δ N h₁ →
      floerTailNorm m δ N h₁ ≤ M → floerTailNorm m δ N (fun y => h y - h₁ y) ≤ η →
      ContinuousOn h (endStrip R) → ContinuousOn h₁ (endStrip R) →
      (∀ y ∈ endStrip R, -1 ≤ y 0 → y 0 ≤ 2 → (y 0, h y) ∈ K) →
      (∀ y ∈ endStrip R, -1 ≤ y 0 → y 0 ≤ 2 → (y 0, h₁ y) ∈ K) →
      Function.Periodic (fun y => Φ (y 0, h y)) (planeDir 0) →
      Function.Periodic (fun y => Φ (y 0, h₁ y)) (planeDir 0) →
      ∀ (g : PlaneCoord → Fin a → ℝ) (q : PlaneCoord → Fin l → ℝ), IsFloerTail m δ N g →
        (∀ y ∈ endStrip R, q y = (Φ (y 0, h y) - Φ (y 0, h₁ y)) (g y)) →
        IsFloerTail m δ (R + 1) q ∧
        floerTailNorm m δ (R + 1) q ≤ ε * floerTailNorm m δ N g

/-- Composition with a smooth function is bounded in `W^{k,2}` by a constant times the bound of
the derivatives of the function up to order `k` on the range; the constant does not depend on the
function. -/
def FloerUniformCompositionBound : Prop :=
  ∀ (n k : ℕ), 4 ≤ k → ∀ (U V : Set PlaneCoord), IsOpen U → IsOpen V → IsChartRelCompact V U →
  ∀ (K : Set (ℝ × (Fin n → ℝ))), IsCompact K → ∀ R : ℝ≥0∞, R ≠ ⊤ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (W : Set (ℝ × (Fin n → ℝ))), IsOpen W → K ⊆ W →
    ∀ Φ : ℝ × (Fin n → ℝ) → ℝ, ContDiffOn ℝ ∞ Φ W → ∀ M : ℝ, 0 ≤ M →
      (∀ r ≤ k, ∀ z ∈ K, ‖iteratedFDeriv ℝ r Φ z‖ ≤ M) →
      ∀ f : PlaneCoord → Fin n → ℝ, ContinuousOn f U → (∀ y ∈ U, (y 0, f y) ∈ K) →
        (∑ i, chartSobolevENorm U k 2 (fun y => f y i)) ≤ R →
        IsChartSobolev V k 2 (fun y => Φ (y 0, f y)) ∧
        chartSobolevENorm V k 2 (fun y => Φ (y 0, f y)) ≤ ENNReal.ofReal (C * M)

/-- The source half of `FloerGeometricTrivializationNormsContinuous`. -/
def FloerGeometricSrcNormsContinuous : Prop :=
  ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ) (x₀ : FloerParameterFiber T p q k δ)
    (U : Set (FloerParameterFiber T p q k δ)),
    letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
    IsOpen U → x₀ ∈ U →
    ∀ (g : FloerGeometricTrivialization x₀ U) (x₁ : U) (ε : ℝ), 0 < ε → ∀ᶠ x in 𝓝 x₁,
      ∀ w : g.W, |‖g.toTrivialization.srcIso x w‖ - ‖g.toTrivialization.srcIso x₁ w‖| ≤ ε * ‖w‖

/-- The target half of `FloerGeometricTrivializationNormsContinuous`. -/
def FloerGeometricTgtNormsContinuous : Prop :=
  ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ) (x₀ : FloerParameterFiber T p q k δ)
    (U : Set (FloerParameterFiber T p q k δ)),
    letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
    IsOpen U → x₀ ∈ U →
    ∀ (g : FloerGeometricTrivialization x₀ U) (x₁ : U) (ε : ℝ), 0 < ε → ∀ᶠ x in 𝓝 x₁,
      ∀ w : g.Y, |‖g.toTrivialization.tgtIso x w‖ - ‖g.toTrivialization.tgtIso x₁ w‖| ≤ ε * ‖w‖

end ImplicitAtlas.Full.EL
end
