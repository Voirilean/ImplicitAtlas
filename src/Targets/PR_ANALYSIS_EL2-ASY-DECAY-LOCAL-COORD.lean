import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.LocalCoordinates
noncomputable section
open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Manifold RealInnerProductSpace

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay

theorem verify_decay_local_coord {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [TopologicalSpace F] (I : ModelWithCorners ℝ E F) (hI : Set.range I = Set.univ)
    {M : Type} [TopologicalSpace M] [ChartedSpace F M] [T2Space M] [SecondCountableTopology M]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M} {H : ℝ → M → ℝ}
    {γ : ℝ → M} (G : OrbitFrame σ J H γ V)
    (e : ℝ → V → M) (ρ : ℝ) (he : G.IsExpChart e ρ) :
    ∃ (δ : ℝ) (K : ℝ × V → V →L[ℝ] V) (R : ℝ × V → V),
    0 < δ ∧ δ ≤ ρ ∧
    (ContDiffOn ℝ ∞ K {p : ℝ × V | ‖p.2‖ < δ} ∧
    ContDiffOn ℝ ∞ R {p : ℝ × V | ‖p.2‖ < δ} ∧
    (∀ t z, ‖z‖ < δ → K (t+1,z) = K (t,z)) ∧
    (∀ t z, ‖z‖ < δ → R (t+1,z) = R (t,z)) ∧
    (∀ t z, ‖z‖ < δ → ∀ v, K (t,z) (K (t,z) v) = -v) ∧
    (∀ t, R (t,0) = 0)) ∧
    ∀ (r : CylinderRegion) (ξ : PlaneCoord → V),
      SmallFloerCylinder σ J H e r δ ξ →
      ∀ x ∈ interior (cylinderDomain r),
      fderiv ℝ ξ x (planeDir 1) +
        K (x 0, ξ x) (fderiv ℝ ξ x (planeDir 0)) + R (x 0, ξ x) = 0 :=
  cylinderCoordinates I hI G e ρ he

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
