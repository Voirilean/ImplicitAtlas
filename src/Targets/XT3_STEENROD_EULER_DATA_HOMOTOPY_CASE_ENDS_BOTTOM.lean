import ImplicitAtlas.Specs.Full.SA.CylinderOrientation
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Bottom.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

theorem verify_XT3_STEENROD_EULER_DATA_HOMOTOPY_CASE_ENDS_BOTTOM :∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] [T2Space B]
    [TopologicalSpace.MetrizableSpace B] (n r : ℕ) [ChartedSpace (VFC.Rn n) B]
    [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (s s' : VFC.Sec n r E)
    (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))),
    IsCylCollar S s s' →
  ∀ (ι : Type) [DecidableEq ι]
    (φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
    [CompactSpace ↥(famZeros S)]
    (hv : (famPre S φ).Valid ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r)),
    ∀ (l : HA.RelativeShuffleLeibniz R) (O : GA.OrientationSystem ↥(famZeros S) R)
    (θ : CylFibreComparison R S O)
    (e : GA.OrientationIdentification (boundaryAtlas S φ hv) R O),
    IsCylStalkComparison R S O θ → IsCylInteriorFrame R S φ hv l O θ e →
    GA.CompatibleIdentification (boundaryAtlas S φ hv) R O e →
    IsCylEndFrame R S φ hv l cylBot ((-1 : ℤˣ) ^ (n + r)) O θ e :=
  @ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Bottom.canonicalBottom
