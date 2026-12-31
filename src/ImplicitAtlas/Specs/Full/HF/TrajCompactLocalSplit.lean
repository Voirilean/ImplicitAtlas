import ImplicitAtlas.Specs.Full.HF.TrajCompactSplit

/-!
# Flat 5-child split contract for `XT3_HF_TRAJ_COMPACT_LOCAL` (`TrajCompactLocalStep`)

Pardon, arXiv:1309.2370v6, Appendices B.9, C.9, B.11, C.11; McDuff–Salamon (2nd ed.), Ch. 4 & §8.1.

We decompose `TrajCompactLocalStep` into five mutually independent (`dependsOn = []`) flat `PROOF`
obligations via the Gromov graph trick (`RescaledGraphTarget σ`):

1. `TrajCompactLocalGraphStep` (`XT3_HF_TRAJ_COMPACT_LOCAL_GRAPH`):
   Constructs a closed symplectic target `(M_big, J_big)` (modeled on `X × T² × (T²)^n`) lifting
   every rescaled Floer map `(ℓ, t₀, r, u)` to a `J_big`-holomorphic map with two-sided pointwise
   energy density bounds up to `+ r^2` and smooth limit descent.
2. `TrajCompactLocalMeanValueStep` (`XT3_HF_TRAJ_COMPACT_LOCAL_MEAN_VALUE`):
   Deduces the uniform perturbed mean-value inequality (`MeanValueProp σ`) from
   `RescaledGraphTarget σ` and `GW.LocalFacts.meanValue`.
3. `TrajCompactLocalCompactStep` (`XT3_HF_TRAJ_COMPACT_LOCAL_COMPACT`):
   Deduces local `C⁰_loc` and local energy compactness (`CompactnessProp σ`) from
   `RescaledGraphTarget σ` and `GW.LocalFacts.compactness`.
4. `TrajCompactLocalBubbleNeckStep` (`XT3_HF_TRAJ_COMPACT_LOCAL_BUBBLE_NECK`):
   Deduces the long small-energy bubble-neck oscillation bound (`BubbleNeckProp σ`) at small
   physical scale `r * ρ₂ ≤ r₀` from `RescaledGraphTarget σ` and `GW.LocalFacts.neck`.
5. `TrajCompactLocalBreakingNeckStep` (`XT3_HF_TRAJ_COMPACT_LOCAL_BREAKING_NECK`):
   Proves the breaking-cylinder small-energy uncapped-orbit closeness and half-line uniform
   asymptotics (`BreakingNeckProp σ`) from `ContinuationAll`, `RevisedNeckAnalysis`,
   `MeanValueProp σ`, and `CompactnessProp σ`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Filter MeasureTheory

namespace ImplicitAtlas.Full.HF.TrajCompactLocalSplit

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit

section Props

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}

/-- Uniform perturbed mean-value inequality (matching `FloerLocalFacts.meanValue`). -/
noncomputable def MeanValueProp (σ : AN.FloerHamiltonianSimplex M.symp n) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ (ℓ : ℝ → AN.FloerSimplex n) (t₀ r : ℝ), IsRescaledMorsePath r ℓ →
    ∀ (u : ℂ → X) (z : ℂ) (ρ : ℝ), 0 < ρ → ρ ≤ 1 →
      IsRescaledFloerOn σ ℓ t₀ r u (Metric.ball z ρ) →
      rescaledFloerEnergy σ ℓ t₀ r u (Metric.ball z ρ) ≤ ENNReal.ofReal δ →
      rescaledFloerDensity σ ℓ t₀ r u z ≤
        C * ((rescaledFloerEnergy σ ℓ t₀ r u (Metric.ball z ρ)).toReal / ρ ^ 2 + r ^ 2)

/-- Local uniform (`C⁰_loc`) and local energy compactness (matching `FloerLocalFacts.compactness`). -/
noncomputable def CompactnessProp (σ : AN.FloerHamiltonianSimplex M.symp n) : Prop :=
  ∀ (U : Set ℂ), IsOpen U →
    ∀ (ℓ : ℕ → ℝ → AN.FloerSimplex n) (ℓ₀ : ℝ → AN.FloerSimplex n)
      (t : ℕ → ℝ) (t₀ : ℝ) (r : ℕ → ℝ) (r₀ : ℝ)
      (u : ℕ → ℂ → X) (B : ℝ),
      (∀ m, IsRescaledMorsePath (r m) (ℓ m)) →
      IsRescaledMorsePath r₀ ℓ₀ →
      Tendsto r atTop (𝓝 r₀) →
      Tendsto t atTop (𝓝 t₀) →
      (∀ K : Set ℝ, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
        ∀ s ∈ K, ∀ j : Fin n, |(ℓ m s).val j - (ℓ₀ s).val j| < ε) →
      (∀ m, IsRescaledFloerOn σ (ℓ m) (t m) (r m) (u m) U) →
      (∀ m, ∀ z ∈ U, rescaledFloerDensity σ (ℓ m) (t m) (r m) (u m) z ≤ B) →
      ∃ (φ : ℕ → ℕ) (v : ℂ → X), StrictMono φ ∧ IsRescaledFloerOn σ ℓ₀ t₀ r₀ v U ∧
        (∀ K : Set ℂ, IsCompact K → K ⊆ U → ∀ N : Set (X × X), IsOpen N → Set.diagonal X ⊆ N →
          ∀ᶠ m in atTop, ∀ z ∈ K, (u (φ m) z, v z) ∈ N) ∧
        (∀ K : Set ℂ, IsCompact K → K ⊆ U →
          Tendsto (fun m => rescaledFloerEnergy σ (ℓ (φ m)) (t (φ m)) (r (φ m)) (u (φ m)) K)
            atTop (𝓝 (rescaledFloerEnergy σ ℓ₀ t₀ r₀ v K)))

/-- Long small-energy bubble-neck oscillation bound (matching `FloerLocalFacts.bubbleNeck`). -/
noncomputable def BubbleNeckProp (σ : AN.FloerHamiltonianSimplex M.symp n) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ N : Set (X × X), IsOpen N → Set.diagonal X ⊆ N →
    ∃ T r₀ : ℝ, 0 < T ∧ 0 < r₀ ∧
      ∀ (ℓ : ℝ → AN.FloerSimplex n) (t₀ r : ℝ), IsRescaledMorsePath r ℓ → r ≤ r₀ →
      ∀ (u : ℂ → X) (ρ₁ ρ₂ : ℝ), 0 < ρ₁ → r * ρ₂ ≤ r₀ →
        IsRescaledFloerOn σ ℓ t₀ r u {z | ρ₁ < ‖z‖ ∧ ‖z‖ < ρ₂} →
        rescaledFloerEnergy σ ℓ t₀ r u {z | ρ₁ < ‖z‖ ∧ ‖z‖ < ρ₂} ≤ ENNReal.ofReal δ →
        ∀ z w : ℂ, Real.exp T * ρ₁ < ‖z‖ → ‖z‖ < Real.exp (-T) * ρ₂ →
          Real.exp T * ρ₁ < ‖w‖ → ‖w‖ < Real.exp (-T) * ρ₂ → (u z, u w) ∈ N

/-- Breaking-cylinder small-energy uncapped-orbit closeness and half-line uniform asymptotics
(matching `FloerLocalFacts.breakingNeck`). -/
noncomputable def BreakingNeckProp (σ : AN.FloerHamiltonianSimplex M.symp n) : Prop :=
  ∀ v : Fin (n + 1),
    ∃ (δ : ℝ) (W : Set (AN.FloerSimplex n)),
      0 < δ ∧ IsOpen W ∧ AN.FloerSimplex.vertex v ∈ W ∧
      (∀ N : Set (X × X), IsOpen N → Set.diagonal X ⊆ N →
        ∃ T : ℝ, 0 < T ∧
          ∀ (a b : ℝ) (ℓ : ℝ → AN.FloerSimplex n) (u : AN.Cylinder → X),
            (∀ s ∈ Set.Ioo a b, ℓ s ∈ W) →
            IsRescaledMorsePath 1 ℓ →
            IsRescaledFloerOn σ ℓ 0 1 (fun w => u ((w.im : AN.AngleCircle), w.re))
              {w : ℂ | a < w.re ∧ w.re < b} →
            (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo a b,
              ENNReal.ofReal (AN.floerEnergyDensity σ ℓ
                (fun r => u ((r.1 : AN.AngleCircle), r.2)) q.1 q.2)) ≤ ENNReal.ofReal δ →
            a + T < b - T →
            ∃ γ : UncappedOrbit σ v, ∀ s ∈ Set.Ioo (a + T) (b - T), ∀ t : AN.AngleCircle,
              (u (t, s), γ.angleLoop t) ∈ N) ∧
      (∀ (a : ℝ) (ℓ : ℝ → AN.FloerSimplex n) (u : AN.Cylinder → X),
        IsRescaledMorsePath 1 ℓ →
        Tendsto ℓ atTop (𝓝 (AN.FloerSimplex.vertex v)) →
        IsRescaledFloerOn σ ℓ 0 1 (fun w => u ((w.im : AN.AngleCircle), w.re))
          {w : ℂ | a < w.re} →
        (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioi a,
          ENNReal.ofReal (AN.floerEnergyDensity σ ℓ
            (fun r => u ((r.1 : AN.AngleCircle), r.2)) q.1 q.2)) < ⊤ →
        ∃ γ : UncappedOrbit σ v, AN.TendstoLoopUniformly u γ.angleLoop atTop) ∧
      (∀ (b : ℝ) (ℓ : ℝ → AN.FloerSimplex n) (u : AN.Cylinder → X),
        IsRescaledMorsePath 1 ℓ →
        Tendsto ℓ atBot (𝓝 (AN.FloerSimplex.vertex v)) →
        IsRescaledFloerOn σ ℓ 0 1 (fun w => u ((w.im : AN.AngleCircle), w.re))
          {w : ℂ | w.re < b} →
        (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Iio b,
          ENNReal.ofReal (AN.floerEnergyDensity σ ℓ
            (fun r => u ((r.1 : AN.AngleCircle), r.2)) q.1 q.2)) < ⊤ →
        ∃ γ : UncappedOrbit σ v, AN.TendstoLoopUniformly u γ.angleLoop atBot)

/-- Gromov graph-trick closed symplectic target `(M_big, J_big)` for rescaled Floer equations
over `σ`: lifts every rescaled Floer map `(ℓ, t₀, r, u)` to a `J_big`-holomorphic map with
two-sided pointwise energy density comparison up to `+ r ^ 2` and smooth limit descent. -/
structure RescaledGraphTarget (σ : AN.FloerHamiltonianSimplex M.symp n) : Type 1 where
  E_big : Type
  X_big : Type
  instNormedAddCommGroup : NormedAddCommGroup E_big
  instNormedSpace : letI := instNormedAddCommGroup; NormedSpace ℝ E_big
  instFiniteDimensional : letI := instNormedAddCommGroup; letI := instNormedSpace
    FiniteDimensional ℝ E_big
  instTopologicalSpace : TopologicalSpace X_big
  instChartedSpace : letI := instTopologicalSpace; ChartedSpace E_big X_big
  M_big : letI := instNormedAddCommGroup; letI := instNormedSpace
    letI := instTopologicalSpace; letI := instChartedSpace
    GW.ClosedSymplectic E_big X_big
  J_big : letI := instNormedAddCommGroup; letI := instNormedSpace
    letI := instTopologicalSpace; letI := instChartedSpace
    GW.TameJ M_big
  projX : X_big → X
  projX_continuous : letI := instTopologicalSpace; Continuous projX
  lift : (ℝ → AN.FloerSimplex n) → ℝ → ℝ → (ℂ → X) → (ℂ → X_big)
  projX_lift : ∀ ℓ t₀ r u w, projX (lift ℓ t₀ r u w) = u w
  lift_holomorphic : letI := instNormedAddCommGroup; letI := instNormedSpace
    letI := instTopologicalSpace; letI := instChartedSpace
    ∀ ℓ t₀ r u U, IsOpen U → IsRescaledMorsePath r ℓ → IsRescaledFloerOn σ ℓ t₀ r u U →
      GW.HolomorphicOn J_big (lift ℓ t₀ r u) U
  C_upper : ℝ
  C_upper_pos : 0 < C_upper
  density_upper : letI := instNormedAddCommGroup; letI := instNormedSpace
    letI := instTopologicalSpace; letI := instChartedSpace
    ∀ ℓ t₀ r u U, IsOpen U → IsRescaledMorsePath r ℓ → IsRescaledFloerOn σ ℓ t₀ r u U →
      ∀ w ∈ U, GW.energyDensity J_big (lift ℓ t₀ r u) w ≤
        C_upper * (rescaledFloerDensity σ ℓ t₀ r u w + r ^ 2)
  C_lower : ℝ
  C_lower_pos : 0 < C_lower
  density_lower : letI := instNormedAddCommGroup; letI := instNormedSpace
    letI := instTopologicalSpace; letI := instChartedSpace
    ∀ ℓ t₀ r u U, IsOpen U → IsRescaledMorsePath r ℓ → IsRescaledFloerOn σ ℓ t₀ r u U →
      ∀ w ∈ U, rescaledFloerDensity σ ℓ t₀ r u w ≤
        C_lower * (GW.energyDensity J_big (lift ℓ t₀ r u) w + r ^ 2)
  limit_isRescaledFloer : letI := instNormedAddCommGroup; letI := instNormedSpace
    letI := instTopologicalSpace; letI := instChartedSpace
    ∀ (U : Set ℂ), IsOpen U →
      ∀ (ℓ : ℕ → ℝ → AN.FloerSimplex n) (ℓ₀ : ℝ → AN.FloerSimplex n)
        (t : ℕ → ℝ) (t₀ : ℝ) (r : ℕ → ℝ) (r₀ : ℝ)
        (u : ℕ → ℂ → X) (V : ℂ → X_big),
        (∀ m, IsRescaledMorsePath (r m) (ℓ m)) →
        IsRescaledMorsePath r₀ ℓ₀ →
        Tendsto r atTop (𝓝 r₀) →
        Tendsto t atTop (𝓝 t₀) →
        (∀ K : Set ℝ, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
          ∀ s ∈ K, ∀ j : Fin n, |(ℓ m s).val j - (ℓ₀ s).val j| < ε) →
        (∀ m, IsRescaledFloerOn σ (ℓ m) (t m) (r m) (u m) U) →
        GW.HolomorphicOn J_big V U →
        (∀ K : Set ℂ, IsCompact K → K ⊆ U →
          ∀ N : Set (X_big × X_big), IsOpen N → Set.diagonal X_big ⊆ N →
            ∀ᶠ m in atTop, ∀ z ∈ K, (lift (ℓ m) (t m) (r m) (u m) z, V z) ∈ N) →
        IsRescaledFloerOn σ ℓ₀ t₀ r₀ (fun z => projX (V z)) U ∧
        (∀ K : Set ℂ, IsCompact K → K ⊆ U →
          Tendsto (fun m => rescaledFloerEnergy σ (ℓ m) (t m) (r m) (u m) K)
            atTop (𝓝 (rescaledFloerEnergy σ ℓ₀ t₀ r₀ (fun z => projX (V z)) K)))

end Props

/-! ### The five flat child obligations (`dependsOn = []`) -/

/-- Child 1 (`XT3_HF_TRAJ_COMPACT_LOCAL_GRAPH`): Gromov graph-trick closed symplectic target. -/
noncomputable def TrajCompactLocalGraphStep : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
    (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n),
    Nonempty (RescaledGraphTarget σ)

/-- Child 2 (`XT3_HF_TRAJ_COMPACT_LOCAL_MEAN_VALUE`): perturbed mean-value inequality. -/
noncomputable def TrajCompactLocalMeanValueStep : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
    (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n),
    RescaledGraphTarget σ → MeanValueProp σ

/-- Child 3 (`XT3_HF_TRAJ_COMPACT_LOCAL_COMPACT`): local `C⁰_loc` and energy compactness. -/
noncomputable def TrajCompactLocalCompactStep : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
    (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n),
    RescaledGraphTarget σ → CompactnessProp σ

/-- Child 4 (`XT3_HF_TRAJ_COMPACT_LOCAL_BUBBLE_NECK`): bubble-neck oscillation bound. -/
noncomputable def TrajCompactLocalBubbleNeckStep : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
    (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n),
    RescaledGraphTarget σ → BubbleNeckProp σ

/-- Child 5 (`XT3_HF_TRAJ_COMPACT_LOCAL_BREAKING_NECK`): breaking-cylinder orbit closeness and
half-line uniform asymptotics. -/
noncomputable def TrajCompactLocalBreakingNeckStep : Prop :=
  ContinuationAll →
  RevisedNeckAnalysis →
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
    (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n),
    MeanValueProp σ → CompactnessProp σ → BreakingNeckProp σ

end ImplicitAtlas.Full.HF.TrajCompactLocalSplit
end
