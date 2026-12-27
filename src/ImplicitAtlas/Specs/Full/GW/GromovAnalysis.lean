import ImplicitAtlas.Specs.Full.GW.StableMaps

/-!
# Analytic facts behind Gromov compactness

McDuff–Salamon, *J-holomorphic curves and symplectic topology* (2nd ed.),
Lemma 2.2.1 (energy identity), Proposition 4.1.4 (energy gap), Theorem 4.1.2
(removable singularities), Lemma 4.3.1 (mean value inequality), Theorem 4.1.1
(compactness with bounded derivative) and Lemma 4.7.3 (long cylinders).
The metric on the target is `g_J(v, v) = ω(v, J v)`, positive by tameness.
-/

noncomputable section
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace ImplicitAtlas.Full.GW

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X}

/-- `ω(∂ₓu, J ∂ₓu)` for a map defined on the complex plane. -/
def energyDensity (J : TameJ M) (u : ℂ → X) (w : ℂ) : ℝ :=
  M.symp.omega (u w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w (1 : ℂ))
    (J.ac.endo (u w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w (1 : ℂ)))

/-- Energy of `u` over a set of the plane. -/
def localEnergy (J : TameJ M) (u : ℂ → X) (V : Set ℂ) : ℝ≥0∞ :=
  ∫⁻ w in V, ENNReal.ofReal (energyDensity J u w)

/-- `u` is `J`-holomorphic on the open set `U`: smooth with `∂_y u = J ∂ₓ u`. -/
def HolomorphicOn (J : TameJ M) (u : ℂ → X) (U : Set ℂ) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u U ∧ ∀ w ∈ U,
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w Complex.I =
      J.ac.endo (u w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w (1 : ℂ))

/-- Energy of a map on the part `A` of a closed (possibly disconnected) surface:
the supremum over finite families of disjoint chart pieces inside `A`. -/
def surfaceEnergy (J : TameJ M) (S : AN.NormalizingSurface) (f : S.carrier → X)
    (A : Set S.carrier) : ℝ≥0∞ :=
  ⨆ (t : Finset S.carrier) (V : S.carrier → Set ℂ)
    (_ : ∀ z ∈ t, MeasurableSet (V z) ∧ V z ⊆ (chartAt ℂ z).target ∧
      (chartAt ℂ z).symm '' V z ⊆ A)
    (_ : (t : Set S.carrier).PairwiseDisjoint fun z => (chartAt ℂ z).symm '' V z),
    ∑ z ∈ t, localEnergy J (f ∘ (chartAt ℂ z).symm) (V z)

/-- The two global facts about energy used by compactness. -/
structure EnergyFacts (J : TameJ M) : Prop where
  /-- In a fixed homology class the energy is uniformly bounded (it equals
  the symplectic area of the class). -/
  bound : ∀ (β : H₂ X) (g n : ℕ), ∃ C : ℝ≥0, ∀ a : StableMap J β g n,
    surfaceEnergy J a.domain.curve.surface (a.u ∘ a.domain.curve.ν) Set.univ ≤ C
  /-- Energy gap: a component on which a holomorphic map is not constant carries
  at least a fixed amount of energy. -/
  gap : ∃ δ : ℝ, 0 < δ ∧ ∀ (S : AN.NormalizingSurface) (f : S.carrier → X),
    IsHolomorphicOnNormalization J S (id : S.carrier → S.carrier) f →
    ∀ A : Set S.carrier, IsClopen A → IsConnected A → (∃ x ∈ A, ∃ y ∈ A, f x ≠ f y) →
      ENNReal.ofReal δ ≤ surfaceEnergy J S f A

/-- The local analytic facts about holomorphic maps from plane domains. -/
structure LocalFacts (J : TameJ M) : Prop where
  /-- Mean value inequality for small energy. -/
  meanValue : ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (u : ℂ → X) (z : ℂ) (r : ℝ), 0 < r →
    HolomorphicOn J u (Metric.ball z r) →
    localEnergy J u (Metric.ball z r) ≤ ENNReal.ofReal δ →
    energyDensity J u z ≤ C * (localEnergy J u (Metric.ball z r)).toReal / r ^ 2
  /-- Removal of singularities. -/
  removable : ∀ u : ℂ → X, HolomorphicOn J u (Metric.ball 0 1 \ {0}) →
    localEnergy J u (Metric.ball 0 1 \ {0}) < ⊤ →
    ∃ v : ℂ → X, HolomorphicOn J v (Metric.ball 0 1) ∧ Set.EqOn v u (Metric.ball 0 1 \ {0})
  /-- Long cylinders of small energy have small image away from their ends.
  `N` is an arbitrary open neighbourhood of the diagonal. -/
  neck : ∃ δ : ℝ, 0 < δ ∧ ∀ N : Set (X × X), IsOpen N → Set.diagonal X ⊆ N →
    ∃ T : ℝ, 0 < T ∧ ∀ (u : ℂ → X) (r R : ℝ), 0 < r →
      HolomorphicOn J u {z | r < ‖z‖ ∧ ‖z‖ < R} →
      localEnergy J u {z | r < ‖z‖ ∧ ‖z‖ < R} ≤ ENNReal.ofReal δ →
      ∀ z w : ℂ, Real.exp T * r < ‖z‖ → ‖z‖ < Real.exp (-T) * R →
        Real.exp T * r < ‖w‖ → ‖w‖ < Real.exp (-T) * R → (u z, u w) ∈ N
  /-- Compactness under a uniform derivative bound, with convergence of energy. -/
  compactness : ∀ U : Set ℂ, IsOpen U → ∀ (u : ℕ → ℂ → X) (B : ℝ),
    (∀ k, HolomorphicOn J (u k) U) → (∀ k, ∀ z ∈ U, energyDensity J (u k) z ≤ B) →
    ∃ (φ : ℕ → ℕ) (v : ℂ → X), StrictMono φ ∧ HolomorphicOn J v U ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ U → ∀ N : Set (X × X), IsOpen N → Set.diagonal X ⊆ N →
        ∀ᶠ k in Filter.atTop, ∀ z ∈ K, (u (φ k) z, v z) ∈ N) ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ U →
        Filter.Tendsto (fun k => localEnergy J (u (φ k)) K) Filter.atTop (𝓝 (localEnergy J v K)))

end ImplicitAtlas.Full.GW
end
