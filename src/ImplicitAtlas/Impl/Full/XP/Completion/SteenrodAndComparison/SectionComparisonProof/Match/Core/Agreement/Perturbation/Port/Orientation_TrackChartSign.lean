import VirtualFundamentalClass.Specs.VirtualFundamentalClass
import VirtualFundamentalClass.Impl.Orientation.ZeroSign.KernelCompare.Main
import VirtualFundamentalClass.Impl.Orientation.TrackSign.KernelConstGen
import VirtualFundamentalClass.Impl.Orientation.TrackSign.Transition
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Orientation_TrackSign_ImmersionNear
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Orientation_TrackSign_ChartChange

open VFC
/-!
# Sign comparison of nearby interior track charts (card `P07CA`, first part)

McDuff–Wehrheim, Prop. 8.1.13 (ii), with the time-first product orientation of §8.1; the
argument is the track analogue of `zero_chart_sign_near`.  Given a smooth interior chart `φ` at `x`
with kernel sign `a`, for `y` near `x` in the track and any interior chart `ψ` at `y` with sign `b`,
the transition `φ.symm ∘ ψ` is differentiable at `0` with invertible derivative `L`, and
`b = sign (det L) * a`.  Only the surjectivity of the family derivative, available from
`Collared`, is used: no slice of the family is assumed transverse.

Steps: `track_chart_immersion_near` (P07CAG) gives a neighbourhood `V` of `0` where `φ` is an
immersion with image the kernel of the family derivative; `track_chart_chart_change` (P07CAH) gives
`N`, the neighbourhood on which the kernel sign at `y` is transported to the fixed chart `c_x` and
trivialization at `x`; `kernel_sign_locally_constant_gen` (P07CAA) propagates the sign along `φ`;
`track_chart_transition_hasFDerivAt` (P07CAD) provides `L`; `kernel_sign_compare` (P06A1)
compares the signs.
-/

open CategoryTheory TopCat Bundle AlgebraicTopology Filter
open scoped Manifold ContDiff Topology
noncomputable section
namespace XT3PertGen

set_option maxHeartbeats 1600000 in
theorem track_chart_sign_near :
    ∀ {B : Type} [TopologicalSpace B] [T2Space B] 
    {n r : ℕ} [ChartedSpace (Rn n) B] [IsManifold 𝓘(ℝ, Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (Rn r) E] [VectorBundle ℝ (Rn r) E]
    [ContMDiffVectorBundle ∞ (Rn r) E 𝓘(ℝ, Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)), orientedPair oB oE →
    ∀ s : Sec n r E, ∀ d : ℕ, d + r = n →
  ∀ (W : Windows (zeros s)) (p q : Sec n r E)
    (hp : localized s p W.val) (hq : localized s q W.val)
    (c₀ : HQ d ↥(zeros (s+p))) (c₁ : HQ d ↥(zeros (s+q))),
    fundamental oB oE (s+p) c₀ → fundamental oB oE (s+q) c₁ →
      ∀ P, Collared s p q W.val P → 
    ∀ (x : ↥(track s P)), x.val.1 ∈ Set.Ioo (0 : ℝ) 1 →
    ∀ (φ : PartialHomeomorph (Rn (d+1)) ↥(track s P)) (a : ℚ),
      trackChart oB oE s P x φ a →
      ∃ U : Set ↥(track s P), IsOpen U ∧ x ∈ U ∧ U ⊆ φ.target ∧
        ∀ y ∈ U, y.val.1 ∈ Set.Ioo (0 : ℝ) 1 →
        ∀ (ψ : PartialHomeomorph (Rn (d+1)) ↥(track s P)) (b : ℚ),
          trackChart oB oE s P y ψ b →
          ∃ L : Rn (d+1) →L[ℝ] Rn (d+1), HasFDerivAt (fun v => φ.symm (ψ v)) L 0 ∧
            LinearMap.det L.toLinearMap ≠ 0 ∧
            b = (if 0 < LinearMap.det L.toLinearMap then a else -a) := by
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ oB oE hor s d hd W p q hp hq c₀ c₁ h₀ h₁ P hP x _hx
    φ a hφ
  obtain ⟨h0, hcenter, hsmooth, o, hto, hker⟩ := hφ
  have hφ : trackChart oB oE s P x φ a := ⟨h0, hcenter, hsmooth, o, hto, hker⟩
  have hsur : Function.Surjective (familyD s P x.val.1 x.val.2) :=
    hP.2.2.2 x.val.1 x.property.1 x.val.2 x.property.2
  obtain ⟨V, hVo, hV0, hVs, hframe, hA, hL⟩ :=
    track_chart_immersion_near s P d hd hP.2.1 x hsur φ h0 hcenter hsmooth hker.1
  obtain ⟨N, hNo, hNx, htransport⟩ :=
    track_chart_chart_change oB oE hor s P hP.2.1 x.val.2 o hto
  let c := chartAt (Rn n) x.val.2
  let A := fderiv ℝ (fun y => ((φ y).val.1, c (φ y).val.2))
  let L := fun u => fderiv ℝ (fun u : ℝ × Rn n => (trivializationAt (Rn r) E x.val.2 (TotalSpace.mk' (Rn r) ((chartAt (Rn n) x.val.2).symm u.2) ((s + P u.1) ((chartAt (Rn n) x.val.2).symm u.2)))).2)
    ((φ u).val.1, c (φ u).val.2)
  have hinit : kernelSign (m := n+1) (L 0) (A 0) o (fibreOrientation oE x.val.2) a := by
    unfold L
    rw [hcenter]
    exact htransport d x hNx φ a hφ
  have hs := kernel_sign_locally_constant_gen A L 0 o (fibreOrientation oE x.val.2)
    a hA hL ((hVo.eventually_mem hV0).mono fun p hp => (hframe p hp).2) hinit
  have hxt : x ∈ φ.target := hcenter ▸ φ.map_source h0
  have hc : ContinuousAt φ.symm x := φ.symm.continuousAt hxt
  have hx0 : φ.symm x = 0 := by rw [← hcenter, φ.left_inv h0]
  have hnear := (hVo.eventually_mem hV0).and hs
  rw [← hx0] at hnear
  have hcont : ContinuousAt (fun y : ↥(track s P) => y.val.2) x :=
    (continuous_snd.comp continuous_subtype_val).continuousAt
  have hgood := (φ.open_target.eventually_mem hxt).and
    ((hcont.eventually (hNo.eventually_mem hNx)).and (hc.eventually hnear))
  obtain ⟨U, hU, hUo, hx⟩ := mem_nhds_iff.mp hgood
  refine ⟨U, hUo, hx, fun _ hy => (hU hy).1, ?_⟩
  intro y hy _hy01 ψ b hψ
  obtain ⟨hyt, hyN, hp, ha⟩ := hU hy
  have hpy := φ.right_inv hyt
  obtain ⟨M, hM, hcomp⟩ := track_chart_transition_hasFDerivAt x.val.2 φ ψ (φ.symm y)
    (hVs hp) hψ.1 (hψ.2.1.trans hpy.symm) (hframe _ hp).1 hsmooth hψ.2.2.1 (hframe _ hp).2.1
  have hb := htransport d y hyN ψ b hψ
  refine ⟨M, hM, kernel_sign_compare (L (φ.symm y)) (A (φ.symm y)) _ M o
    (fibreOrientation oE x.val.2) a b hcomp ha ?_⟩
  unfold L
  rw [hpy]
  exact hb

end XT3PertGen
end
