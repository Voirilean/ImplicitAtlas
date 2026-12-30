import VirtualFundamentalClass.Impl.Orientation.ZeroSign.ChartChange.KernelTransport.Main
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Orientation_ZeroSign_ChartChange_CoherentFrames_Main
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Orientation_ZeroSign_ChartChange_VerticalChange_Main
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Orientation_ZeroSign_ChartChange_ParametrizationChange_Main

open VFC
open CategoryTheory TopCat Bundle AlgebraicTopology
open scoped Manifold ContDiff Topology
noncomputable section
namespace XT3PertGen

theorem zero_chart_chart_change :
    ∀ {B : Type} [TopologicalSpace B] [T2Space B] 
    {n r : ℕ} [ChartedSpace (Rn n) B] [IsManifold 𝓘(ℝ, Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (Rn r) E] [VectorBundle ℝ (Rn r) E]
    [ContMDiffVectorBundle ∞ (Rn r) E 𝓘(ℝ, Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)), orientedPair oB oE →
    ∀ (s : Sec n r E) (x : ↥(zeros s)),
    ∃ N : Set B, IsOpen N ∧ x.val ∈ N ∧
      ∀ (d : ℕ) (w : ↥(zeros s)), w.val ∈ N →
        ∀ (ψ : PartialHomeomorph (Rn d) ↥(zeros s)) (b : ℚ), zeroChart oB oE s w ψ b →
          kernelSign (m := n) (fderiv ℝ (localEq s x.val) (chartAt (Rn n) x.val w.val))
            (fderiv ℝ (fun y => chartAt (Rn n) x.val (ψ y).val) 0)
            (oB x.val) (fibreOrientation oE x.val) b := by
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ oB oE ho s x
  obtain ⟨N, hN, hx, frames⟩ := orientedPair_chart_transports oB oE ho x.val
  refine ⟨N, hN, hx, ?_⟩
  intro d w hw ψ b hψ
  obtain ⟨hc, he, J, K, hJ, hK, hB, hE⟩ := frames w.val hw
  obtain ⟨h0, hcenter, hsmooth, hsign⟩ := hψ
  have hL := localEq_change_at_zero s x.val w.val w.property hc he J K hJ hK
  have hA := zeroChart_base_derivative_change s x.val w.val hc J hJ d ψ h0
    (congrArg Subtype.val hcenter) hsmooth
  exact kernelSign_transport_equivs (vertical s w.val) _
    (fderiv ℝ (fun y => chartAt (Rn n) w.val (ψ y).val) 0) _
    J K (oB w.val) (oB x.val) (fibreOrientation oE w.val) (fibreOrientation oE x.val)
    b hL hA hB hE hsign

end XT3PertGen
end
