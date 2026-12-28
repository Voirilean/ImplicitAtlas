import ImplicitAtlas.Specs.Full.SA.CylinderTopComparison
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry
open CategoryTheory TopologicalSpace Opposite Bundle Topology
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.GA.Impl.ReliefStalk ImplicitAtlas.Full.HA.Impl.LocalExcision
open scoped Manifold ContDiff Topology TensorProduct
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
open ImplicitAtlas.Specs.Full.SA.CylinderTopComparison
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry
variable (R : Type) [CommRing R]
variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} [DecidableEq ι]
  (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  (φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  [CompactSpace ↥(famZeros S)]
  (hv : (famPre S φ).Valid
    ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r))

theorem verify_geometry (boundary : BoundaryValues) (compare : CompareFrames) (l : HA.RelativeShuffleLeibniz R)
    (O : GA.OrientationSystem ↥(famZeros S) R) (θ : CylFibreComparison R S O)
    (e : GA.OrientationIdentification (boundaryAtlas S φ hv) R O)
    (hStalk : IsCylStalkComparison R S O θ) (hInt : IsCylInteriorFrame R S φ hv l O θ e)
    (hCompat : GA.CompatibleIdentification (boundaryAtlas S φ hv) R O e)
    (t₀ : Set.Icc (0:ℝ) 1) (ht₀ : t₀.val = 0 ∨ t₀.val = 1) (s₀ : VFC.Sec n r E)
    (hcol : ∀ (b : B) (x : ℝ), 0 ≤ x → x ≤ 1/4 → S (b, endTau t₀ x) = s₀ b) :
    IsCylEndFrame R S φ hv l t₀ ((if t₀.val = 0 then 1 else -1) * (-1)^(n+r)) O θ e :=
  endFrame R S φ hv boundary compare l O θ e hStalk hInt hCompat t₀ ht₀ s₀ hcol
end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry
