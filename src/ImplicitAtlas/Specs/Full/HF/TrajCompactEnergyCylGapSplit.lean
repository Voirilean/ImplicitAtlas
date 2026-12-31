import ImplicitAtlas.Specs.Full.HF.TrajCompactEnergySplit

/-!
# Flat 2-child split specification for `XT3_HF_TRAJ_COMPACT_ENERGY_CYL_GAP`

Decomposes `TrajCompactEnergyCylGapStep` (Pardon §C.11, uniform energy quantum gap for
non-trivial finite-energy autonomous Floer cylinders at any vertex of `σ`) into two mutually
independent (`dependsOn = []`) flat `PROOF` obligations:

1. `TrajCompactEnergyCylGapRigidStep` (`XT3_HF_TRAJ_COMPACT_ENERGY_CYL_GAP_RIGID`):
   Local tubular rigidity of autonomous Floer cylinders at a vertex `v` via `RevisedNeckAnalysis`
   (Pardon §C.11, Prop. C.11.1): there exists an open neighborhood `N` of `Set.diagonal X` such
   that every finite-energy smooth autonomous Floer cylinder at `vertex v` asymptotic to `γ₀` at
   `-∞` and staying `N`-close to `γ₀.angleLoop` for all `(t, s) : AN.Cylinder` equals `γ₀.angleLoop`.
2. `TrajCompactEnergyCylGapCloseStep` (`XT3_HF_TRAJ_COMPACT_ENERGY_CYL_GAP_CLOSE`):
   Small-energy uniform closeness to the `-∞` asymptotic orbit (Pardon §§B.9, C.9, C.11): for
   every vertex `v` and every open neighborhood `N` of `Set.diagonal X`, there exists `δ > 0`
   such that every smooth finite-energy autonomous Floer cylinder at `vertex v` asymptotic to
   `γ₀, γ₁ : UncappedOrbit σ v` with `floerEnergy < ENNReal.ofReal δ` stays `N`-close to
   `γ₀.angleLoop` for all `(t, s) : AN.Cylinder`.
-/

noncomputable section

namespace ImplicitAtlas.Full.HF.TrajCompactEnergyCylGapSplit

open scoped Manifold ENNReal NNReal ContDiff
open Filter Set
open ImplicitAtlas.Full
open ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit
open ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactEnergySplit

/-- Smooth autonomous Floer cylinder at vertex `v` of `σ`. -/
def IsAutonomousVertexFloerCylinder
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
    {n : ℕ} (σ : AN.FloerHamiltonianSimplex M.symp n) (v : Fin (n + 1))
    (u : AN.Cylinder → X) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun z : ℂ => u (AN.Cylinder.ofC z)) ({0}ᶜ) ∧
  ∀ t s : ℝ,
    let x := u ((t : AN.AngleCircle), s)
    let vs := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s' : ℝ => u ((t : AN.AngleCircle), s')) s (1 : ℝ)
    let vt := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t' : ℝ => u ((t' : AN.AngleCircle), s)) t (1 : ℝ)
    (σ.almostComplex (AN.FloerSimplex.vertex v)).endo x vs +
      (1 / (2 * Real.pi)) • AN.hamiltonianField M.symp
        (fun y => σ.hamiltonian (AN.FloerSimplex.vertex v) y
          ((t / (2 * Real.pi) : ℝ) : AN.FloerTime)) x = vt

/-- Child 1 (`XT3_HF_TRAJ_COMPACT_ENERGY_CYL_GAP_RIGID`):
Local tubular rigidity of autonomous Floer cylinders near uncapped orbits at vertex `v`
via `RevisedNeckAnalysis` (Pardon §C.11). -/
def TrajCompactEnergyCylGapRigidStep : Prop :=
  ContinuationAll → CappedGeometryAll → RevisedNeckAnalysis →
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
    (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n) (v : Fin (n + 1)),
    ∃ N : Set (X × X), IsOpen N ∧ Set.diagonal X ⊆ N ∧
      ∀ (γ₀ : UncappedOrbit σ v) (u : AN.Cylinder → X),
        IsAutonomousVertexFloerCylinder σ v u →
        AN.TendstoLoopUniformly u γ₀.angleLoop atBot →
        AN.floerEnergy σ (fun _ => AN.FloerSimplex.vertex v)
          (fun q => u ((q.1 : AN.AngleCircle), q.2)) < ⊤ →
        (∀ (t : AN.AngleCircle) (s : ℝ), (u (t, s), γ₀.angleLoop t) ∈ N) →
        ∀ (t : AN.AngleCircle) (s : ℝ), u (t, s) = γ₀.angleLoop t

/-- Child 2 (`XT3_HF_TRAJ_COMPACT_ENERGY_CYL_GAP_CLOSE`):
Small-energy uniform closeness to the `-∞` asymptotic orbit for finite-energy autonomous
Floer cylinders at vertex `v` (Pardon §§B.9, C.9, C.11). -/
def TrajCompactEnergyCylGapCloseStep : Prop :=
  ContinuationAll → CappedGeometryAll → RevisedNeckAnalysis →
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
    (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n) (v : Fin (n + 1))
    (N : Set (X × X)), IsOpen N → Set.diagonal X ⊆ N →
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (γ₀ γ₁ : UncappedOrbit σ v) (u : AN.Cylinder → X),
        IsAutonomousVertexFloerCylinder σ v u →
        AN.TendstoLoopUniformly u γ₀.angleLoop atBot →
        AN.TendstoLoopUniformly u γ₁.angleLoop atTop →
        AN.floerEnergy σ (fun _ => AN.FloerSimplex.vertex v)
          (fun q => u ((q.1 : AN.AngleCircle), q.2)) < ENNReal.ofReal δ →
        ∀ (t : AN.AngleCircle) (s : ℝ), (u (t, s), γ₀.angleLoop t) ∈ N

end ImplicitAtlas.Full.HF.TrajCompactEnergyCylGapSplit
end
