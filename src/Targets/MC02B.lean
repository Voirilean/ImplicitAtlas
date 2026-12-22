import Mathlib
import ImplicitAtlas.Specs.Full.MC.BrokenLineTopology

open Filter Topology
namespace ImplicitAtlas.Full.MC

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
    [ChartedSpace E X] {Mc : GW.ClosedSymplectic E X} (J : CompatibleJ Mc) (f : X → ℝ) (n : ℕ)
    (Λ : Type) (p q : X × Λ) : TopologicalSpace (MorseSpace J f n Λ p q) := by infer_instance

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
    [ChartedSpace E X] {Mc : GW.ClosedSymplectic E X} (J : CompatibleJ Mc) (f : X → ℝ) (n : ℕ)
    (Λ : Type) (p q : X × Λ) (σ : StableTrajectories J f n Λ p q) :
    MorseSpace.pieces (M := Mc) (Quotient.mk _ σ) = σ.1.k := rfl

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
    [ChartedSpace E X] {Mc : GW.ClosedSymplectic E X} (J : CompatibleJ Mc) (f : X → ℝ) (n : ℕ)
    (Λ : Type) (σ τ : MorseTrajectory J f n Λ) (h : TrajectoryIso σ τ) :
    MorseTrajectory.image σ = MorseTrajectory.image τ := MorseTrajectory.image_iso Mc h

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
    [ChartedSpace E X] {Mc : GW.ClosedSymplectic E X} (J : CompatibleJ Mc) (f : X → ℝ) (n : ℕ)
    (Λ : Type) (σ : MorseTrajectory J f n Λ) :
    (MorseTrajectory.concat (M := Mc) σ.k σ.positive σ.line.vertex ⟨σ.line.first, σ.line.last, σ.line.ordered⟩ σ.crit σ.critLocus σ.piece (fun i => ⟨rfl, rfl, rfl, rfl⟩) σ.labelFrom (fun _ => rfl)).u = σ.u ∧
    (MorseTrajectory.concat (M := Mc) σ.k σ.positive σ.line.vertex ⟨σ.line.first, σ.line.last, σ.line.ordered⟩ σ.crit σ.critLocus σ.piece (fun i => ⟨rfl, rfl, rfl, rfl⟩) σ.labelFrom (fun _ => rfl)).line.line = σ.line.line :=
  ⟨(MorseTrajectory.concat_piece σ).2.2.1, (MorseTrajectory.concat_piece σ).2.2.2⟩

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
    [ChartedSpace E X] {Mc : GW.ClosedSymplectic E X} (J : CompatibleJ Mc) (f : X → ℝ) (n : ℕ)
    (Λ : Type) (p q : X × Λ) (k : ℕ) : Prop := StratumProductStatement J f n Λ p q k

example (Y : Type) [MetricSpace Y] : Prop := VietorisHausdorffStatement Y
