import ImplicitAtlas.Specs.Full.GW.GromovAnalysis

/-!
# Interfaces of the local analysis of holomorphic maps from plane domains

McDuff–Salamon, *J-holomorphic curves and symplectic topology* (2nd ed.), Chapter 4.
`GromovInteriorFacts` and `GromovAnnulusDecay` are the estimates shared between the
parts of the proof of `LocalFacts`; the other three propositions are its remaining fields.
-/

noncomputable section
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace ImplicitAtlas.Full.GW

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X}

/-- The interior estimates shared by the local analysis. -/
structure GromovInteriorFacts (J : TameJ M) : Prop where
  /-- Lemma 4.3.1: mean value inequality for small energy. -/
  meanValue : ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (u : ℂ → X) (z : ℂ) (r : ℝ), 0 < r →
    HolomorphicOn J u (Metric.ball z r) →
    localEnergy J u (Metric.ball z r) ≤ ENNReal.ofReal δ →
    energyDensity J u z ≤ C * (localEnergy J u (Metric.ball z r)).toReal / r ^ 2
  /-- A bound on the energy density bounds the oscillation, measured after a
  fixed continuous injection of the compact target into a Euclidean space. -/
  embedding : ∃ (N : ℕ) (e : X → EuclideanSpace ℝ (Fin N)) (L : ℝ), Continuous e ∧
    Function.Injective e ∧ 0 < L ∧ ∀ (u : ℂ → X) (z : ℂ) (r B : ℝ),
      HolomorphicOn J u (Metric.ball z r) →
      (∀ w ∈ Metric.ball z r, energyDensity J u w ≤ B) →
      ∀ w ∈ Metric.ball z r, ‖e (u w) - e (u z)‖ ≤ L * Real.sqrt B * ‖w - z‖
  /-- The elliptic part of Theorem 4.1.1: a locally uniform limit of holomorphic
  maps is holomorphic and the energies on compact sets converge. -/
  limit : ∀ U : Set ℂ, IsOpen U → ∀ (u : ℕ → ℂ → X) (v : ℂ → X),
    (∀ k, HolomorphicOn J (u k) U) →
    (∀ K : Set ℂ, IsCompact K → K ⊆ U → ∀ N : Set (X × X), IsOpen N → Set.diagonal X ⊆ N →
      ∀ᶠ k in Filter.atTop, ∀ z ∈ K, (u k z, v z) ∈ N) →
    HolomorphicOn J v U ∧ ∀ K : Set ℂ, IsCompact K → K ⊆ U →
      Filter.Tendsto (fun k => localEnergy J (u k) K) Filter.atTop (𝓝 (localEnergy J v K))

/-- Lemma 4.7.3: energy of small-energy holomorphic annuli decays towards the middle. -/
def GromovAnnulusDecay (J : TameJ M) : Prop :=
  ∃ δ C μ : ℝ, 0 < δ ∧ 0 < C ∧ 0 < μ ∧ ∀ (u : ℂ → X) (r R T : ℝ), 0 < r → 0 ≤ T →
    HolomorphicOn J u {z | r < ‖z‖ ∧ ‖z‖ < R} →
    localEnergy J u {z | r < ‖z‖ ∧ ‖z‖ < R} ≤ ENNReal.ofReal δ →
    localEnergy J u {z | Real.exp T * r < ‖z‖ ∧ ‖z‖ < Real.exp (-T) * R} ≤
      ENNReal.ofReal (C * Real.exp (-(μ * T))) * localEnergy J u {z | r < ‖z‖ ∧ ‖z‖ < R}

/-- Theorem 4.1.2: removal of singularities (the field `LocalFacts.removable`). -/
def GromovRemovable (J : TameJ M) : Prop :=
  ∀ u : ℂ → X, HolomorphicOn J u (Metric.ball 0 1 \ {0}) →
    localEnergy J u (Metric.ball 0 1 \ {0}) < ⊤ →
    ∃ v : ℂ → X, HolomorphicOn J v (Metric.ball 0 1) ∧ Set.EqOn v u (Metric.ball 0 1 \ {0})

/-- Lemma 4.7.3: long cylinders of small energy have small image (the field
`LocalFacts.neck`). -/
def GromovNeck (J : TameJ M) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ N : Set (X × X), IsOpen N → Set.diagonal X ⊆ N →
    ∃ T : ℝ, 0 < T ∧ ∀ (u : ℂ → X) (r R : ℝ), 0 < r →
      HolomorphicOn J u {z | r < ‖z‖ ∧ ‖z‖ < R} →
      localEnergy J u {z | r < ‖z‖ ∧ ‖z‖ < R} ≤ ENNReal.ofReal δ →
      ∀ z w : ℂ, Real.exp T * r < ‖z‖ → ‖z‖ < Real.exp (-T) * R →
        Real.exp T * r < ‖w‖ → ‖w‖ < Real.exp (-T) * R → (u z, u w) ∈ N

/-- Theorem 4.1.1: compactness under a uniform derivative bound (the field
`LocalFacts.compactness`). -/
def GromovBoundedCompactness (J : TameJ M) : Prop :=
  ∀ U : Set ℂ, IsOpen U → ∀ (u : ℕ → ℂ → X) (B : ℝ),
    (∀ k, HolomorphicOn J (u k) U) → (∀ k, ∀ z ∈ U, energyDensity J (u k) z ≤ B) →
    ∃ (φ : ℕ → ℕ) (v : ℂ → X), StrictMono φ ∧ HolomorphicOn J v U ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ U → ∀ N : Set (X × X), IsOpen N → Set.diagonal X ⊆ N →
        ∀ᶠ k in Filter.atTop, ∀ z ∈ K, (u (φ k) z, v z) ∈ N) ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ U →
        Filter.Tendsto (fun k => localEnergy J (u (φ k)) K) Filter.atTop (𝓝 (localEnergy J v K)))

end ImplicitAtlas.Full.GW
end
