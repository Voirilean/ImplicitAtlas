import VirtualFundamentalClass.Specs.VirtualFundamentalClass
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Orientation_ZeroSign_ChartChange_CoherentFrames_Main
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Orientation_TrackSign_VerticalChange
import VirtualFundamentalClass.Impl.Orientation.TrackSign.BaseChange
import VirtualFundamentalClass.Impl.Orientation.TrackSign.TimeFirstTransport
import VirtualFundamentalClass.Impl.Orientation.TrackSign.KernelTransportGen

open VFC
/-!
# Chart change for the kernel sign at nearby track points (card `P07CAH`)

McDuff–Wehrheim, Prop. 8.1.13 (ii) and Lemma 8.1.7: the kernel-first sign of the family
derivative at a nearby point `w` of the track `{(t,y) : y ∈ zeros (s + P t)}` is transported to the
fixed base chart `chartAt x` and the trivialization at `x`.  This is the track analogue of
`zero_chart_chart_change` (card `P06A5`).

Given coherent orientations `oB`, `oE` (`orientedPair`) and a time-first orientation `o` at `x`,
`orientedPair_chart_transports` gives a neighbourhood `N` of `x` and, for `w ∈ N`, linear
isomorphisms `J` (base) and `K` (fibre) preserving the orientations.  With `Φ = id × J`:

* `track_vertical_change`: `D F_x (t, c_x w) ∘ Φ = K ∘ familyD`;
* `track_base_derivative_change`: `D(c_x ∘ ψ)(0) = Φ ∘ D(c_w ∘ ψ)(0)`;
* `time_first_transport`: `Φ_* o_w = o`;

and `kernelSign_transport_equivs_gen` (with `T = T' = ℝ × Rn n`) moves the sign.
-/

open CategoryTheory TopCat Bundle AlgebraicTopology
open scoped Manifold ContDiff
noncomputable section
namespace XT3PertGen

theorem track_chart_chart_change :
    ∀ {B : Type} [TopologicalSpace B] [T2Space B] 
    {n r : ℕ} [ChartedSpace (Rn n) B] [IsManifold 𝓘(ℝ, Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (Rn r) E] [VectorBundle ℝ (Rn r) E]
    [ContMDiffVectorBundle ∞ (Rn r) E 𝓘(ℝ, Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)), orientedPair oB oE →
    ∀ (s : Sec n r E) (P : ℝ → Sec n r E),
    ContMDiff ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Rn n)) ((𝓘(ℝ, Rn n)).prod 𝓘(ℝ, Rn r)) ∞
      (fun z : ℝ × B => TotalSpace.mk' (Rn r) z.2 (P z.1 z.2)) →
    ∀ (x : B) (o : Orientation ℝ (ℝ × Rn n) (Fin (n+1))), timeFirst oB x o →
    ∃ N : Set B, IsOpen N ∧ x ∈ N ∧
      ∀ (d : ℕ) (w : ↥(track s P)), w.val.2 ∈ N →
        ∀ (ψ : PartialHomeomorph (Rn (d+1)) ↥(track s P)) (b : ℚ),
          trackChart oB oE s P w ψ b →
          kernelSign (m := n+1) (fderiv ℝ (fun u : ℝ × Rn n => (trivializationAt (Rn r) E x (TotalSpace.mk' (Rn r) ((chartAt (Rn n) x).symm u.2) ((s + P u.1) ((chartAt (Rn n) x).symm u.2)))).2)
              (w.val.1, chartAt (Rn n) x w.val.2))
            (fderiv ℝ (fun y => ((ψ y).val.1, chartAt (Rn n) x (ψ y).val.2)) 0)
            o (fibreOrientation oE x) b := by
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ oB oE ho s P hP x o hx
  obtain ⟨N, hN, hxN, frames⟩ := orientedPair_chart_transports oB oE ho x
  refine ⟨N, hN, hxN, ?_⟩
  intro d w hw ψ b hψ
  obtain ⟨hc, he, J, K, hJ, hK, hB, hE⟩ := frames w.val.2 hw
  obtain ⟨h0, hcenter, hsmooth, ow, how, hsign⟩ := hψ
  have hL := track_vertical_change s P hP x w.val.2 w.val.1 w.property.2 hc he J K hJ hK
  have hA := track_base_derivative_change (Z := track s P) x w.val.2 hc J hJ (d+1) ψ h0
    (congrArg (fun p : ↥(track s P) => p.val.2) hcenter) hsmooth
  have ho' := time_first_transport oB x w.val.2 J hB ow o how hx
  exact kernelSign_transport_equivs_gen (T := ℝ × Rn n) (T' := ℝ × Rn n) _ _ _ _
    ((ContinuousLinearEquiv.refl ℝ ℝ).prod J) K ow o (fibreOrientation oE w.val.2)
    (fibreOrientation oE x) b (fun u => hL u.1 u.2) hA ho' hE hsign

end XT3PertGen
end
