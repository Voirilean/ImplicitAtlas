import ImplicitAtlas.Specs.Full.HF.TrajCompactSplit

namespace ImplicitAtlas.Full.HF.TrajCompactEnergySplit

open scoped Manifold ENNReal NNReal ContDiff
open Filter Set
open ImplicitAtlas.Full
open ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit
open ImplicitAtlas.Full.HF.TrajCompactSplit

/-- Uniform total energy bound for all Floer trajectories between `γm` and `γp`
(Pardon Def. 10.2.3(iv), §C.1). -/
def TrajCompactEnergyBoundStep : Prop :=
  ContinuationAll → CappedGeometryAll → RevisedNeckAnalysis →
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
    (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n)
    (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n)),
    ∃ Emax : ℝ≥0, ∀ (k : ℕ) (a : FloerTrajectory σ γm γp k),
      floerTotalEnergy σ a.toData ≤ Emax

/-- Uniform energy quantum gap for non-constant holomorphic sphere bubbles in `(X, tameJAt σ p)`
(Pardon §C.11). -/
def TrajCompactEnergyBubbleGapStep : Prop :=
  ContinuationAll → CappedGeometryAll → RevisedNeckAnalysis →
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
    (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n)
    (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n)),
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (p : AN.FloerSimplex n) (u : AN.RiemannSphere → X),
        GW.IsHolomorphicOnNormalization (tameJAt σ p) AN.riemannSphereSurface id u →
        (∃ x y : AN.RiemannSphere, u x ≠ u y) →
        ENNReal.ofReal δ ≤ GW.surfaceEnergy (tameJAt σ p) AN.riemannSphereSurface u Set.univ

/-- Uniform energy quantum gap for non-trivial finite-energy autonomous Floer cylinders
at any vertex of `σ` (Pardon §C.11). -/
def TrajCompactEnergyCylGapStep : Prop :=
  ContinuationAll → CappedGeometryAll → RevisedNeckAnalysis →
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
    (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n)
    (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n)),
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (v : Fin (n + 1)) (γ₀ γ₁ : UncappedOrbit σ v) (u : AN.Cylinder → X),
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun z : ℂ => u (AN.Cylinder.ofC z)) ({0}ᶜ) →
        (∀ t s : ℝ,
          let x := u ((t : AN.AngleCircle), s)
          let vs := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' : ℝ => u ((t : AN.AngleCircle), s')) s (1 : ℝ)
          let vt := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' : ℝ => u ((t' : AN.AngleCircle), s)) t (1 : ℝ)
          (σ.almostComplex (AN.FloerSimplex.vertex v)).endo x vs +
            (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
              (fun y => σ.hamiltonian (AN.FloerSimplex.vertex v) y
                ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) x = vt) →
        AN.TendstoLoopUniformly u γ₀.angleLoop atBot →
        AN.TendstoLoopUniformly u γ₁.angleLoop atTop →
        AN.floerEnergy σ (fun _ => AN.FloerSimplex.vertex v)
          (fun q => u ((q.1 : AN.AngleCircle), q.2)) < ⊤ →
        (∃ t s₁ s₂, u (t, s₁) ≠ u (t, s₂)) →
        ENNReal.ofReal δ ≤ AN.floerEnergy σ (fun _ => AN.FloerSimplex.vertex v)
          (fun q => u ((q.1 : AN.AngleCircle), q.2))

end ImplicitAtlas.Full.HF.TrajCompactEnergySplit
