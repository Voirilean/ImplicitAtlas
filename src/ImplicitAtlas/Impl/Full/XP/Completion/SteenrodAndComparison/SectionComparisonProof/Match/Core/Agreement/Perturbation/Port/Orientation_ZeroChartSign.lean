import VirtualFundamentalClass.Impl.Orientation.ZeroSign.KernelCompare.Main
import VirtualFundamentalClass.Impl.Orientation.ZeroSign.KernelConstant.Main
import VirtualFundamentalClass.Impl.Orientation.ZeroSign.ChartTransition.Main
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Orientation_ZeroSign_ImmersionNear_Main
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Orientation_ZeroSign_ChartChange_Main

open VFC
open CategoryTheory TopCat Bundle AlgebraicTopology Filter
open scoped Manifold ContDiff Topology
noncomputable section
namespace XT3PertGen

set_option maxHeartbeats 800000 in
theorem zero_chart_sign_near :
    ∀ {B : Type} [TopologicalSpace B] [T2Space B] 
    {n r : ℕ} [ChartedSpace (Rn n) B] [IsManifold 𝓘(ℝ, Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (Rn r) E] [VectorBundle ℝ (Rn r) E]
    [ContMDiffVectorBundle ∞ (Rn r) E 𝓘(ℝ, Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)), orientedPair oB oE →
    ∀ s : Sec n r E, ∀ d : ℕ, d + r = n →
    regular s → ∀ (x : ↥(zeros s)) (φ : PartialHomeomorph (Rn d) ↥(zeros s))
      (a : ℚ), zeroChart oB oE s x φ a →
    ∃ U : Set ↥(zeros s), IsOpen U ∧ x ∈ U ∧ U ⊆ φ.target ∧
      ∀ y ∈ U, ∀ (ψ : PartialHomeomorph (Rn d) ↥(zeros s)) (b : ℚ),
        zeroChart oB oE s y ψ b →
        ∃ L : Rn d →L[ℝ] Rn d, HasFDerivAt (fun v => φ.symm (ψ v)) L 0 ∧
          LinearMap.det L.toLinearMap ≠ 0 ∧ b = (if 0 < LinearMap.det L.toLinearMap then a else -a) :=
  by
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ oB oE hor s d hd hreg x φ a hφ
  obtain ⟨V, hVo, hV0, hVs, hframe, hA, hL⟩ :=
    zero_chart_immersion_near oB oE s d hd hreg x φ a hφ
  obtain ⟨N, hNo, hNx, htransport⟩ := zero_chart_chart_change oB oE hor s x
  let c := chartAt (Rn n) x.val
  let A := fderiv ℝ (fun u => c (φ u).val)
  let L := fun u => fderiv ℝ (localEq s x.val) (c (φ u).val)
  have hinit : kernelSign (m := n) (L 0) (A 0) (oB x.val) (fibreOrientation oE x.val) a := by
    unfold L
    rw [hφ.2.1]
    exact htransport d x hNx φ a hφ
  have hs := kernel_sign_locally_constant A L 0 (oB x.val) (fibreOrientation oE x.val)
    a hA hL ((hVo.eventually_mem hV0).mono fun p hp => (hframe p hp).2) hinit
  have hxt : x ∈ φ.target := hφ.2.1 ▸ φ.map_source hφ.1
  have hc : ContinuousAt φ.symm x := φ.symm.continuousAt hxt
  have hx0 : φ.symm x = 0 := by rw [← hφ.2.1, φ.left_inv hφ.1]
  have hnear := (hVo.eventually_mem hV0).and hs
  rw [← hx0] at hnear
  have hgood := (φ.open_target.eventually_mem hxt).and
    ((continuous_subtype_val.continuousAt.eventually (hNo.eventually_mem hNx)).and
      (hc.eventually hnear))
  obtain ⟨U, hU, hUo, hx⟩ := mem_nhds_iff.mp hgood
  refine ⟨U, hUo, hx, fun _ hy => (hU hy).1, ?_⟩
  intro y hy ψ b hψ
  obtain ⟨hyt, hyN, hp, ha⟩ := hU hy
  have hpy := φ.right_inv hyt
  obtain ⟨M, hM, hcomp⟩ := zero_chart_transition_hasFDerivAt x.val φ ψ (φ.symm y)
    (hVs hp) hψ.1 (hψ.2.1.trans hpy.symm) (hframe _ hp).1 hφ.2.2.1 hψ.2.2.1 (hframe _ hp).2.1
  have hb := htransport d y hyN ψ b hψ
  refine ⟨M, hM, kernel_sign_compare (L (φ.symm y)) (A (φ.symm y)) _ M
    (oB x.val) (fibreOrientation oE x.val) a b hcomp ha ?_⟩
  unfold L
  rw [hpy]
  exact hb

end XT3PertGen
end
