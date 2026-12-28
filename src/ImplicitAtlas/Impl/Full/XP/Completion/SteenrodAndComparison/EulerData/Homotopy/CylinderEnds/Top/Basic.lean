import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Boundary
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Compare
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
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top
theorem canonicalTop : ∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] [T2Space B]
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
    IsCylEndFrame R S φ hv l cylEndOne (-((-1 : ℤˣ) ^ (n + r))) O θ e := by
  intro R _ B _ _ _ n r _ _ E _ _ _ _ _ _ _ s s' S hS ι _ φ _ hv l O θ e hStalk hInt hCompat
  have ht : (cylEndOne.val : ℝ) = 1 := rfl
  have hn : (cylEndOne.val : ℝ) ≠ 0 := by rw [ht]; exact one_ne_zero
  have hcol : ∀ (b : B) (u : ℝ), 0 ≤ u → u ≤ 1/4 → S (b, endTau cylEndOne u) = s' b := by
    intro b u hu0 hu1
    apply hS.2
    rw [endTau_val (Or.inr ht) hu0 (by linarith), endEps, if_neg hn, ht]
    linarith
  have h := Geometry.endFrame R S φ hv Boundary.boundaryValues Compare.compareFrames
    l O θ e hStalk hInt hCompat cylEndOne (Or.inr ht) s' hcol
  rwa [if_neg hn, neg_one_mul] at h
end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top
