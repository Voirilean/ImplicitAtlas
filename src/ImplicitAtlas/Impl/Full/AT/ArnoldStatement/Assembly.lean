import ImplicitAtlas.Impl.Full.AT.ArnoldStatement.Global
import ImplicitAtlas.Impl.Full.HF.ArnoldFlow.Periodic

noncomputable section
open scoped Classical Manifold ContDiff Topology
namespace ImplicitAtlas.Full.AT
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

section Extension
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
  {K : HF.Hamiltonian M}

/-- A different one-period representative of the same Hamiltonian
does not change the actual global extension. HF01 gives uniqueness
of the interval evolution, and the negative-time extension uses
the same time-one map, never extrapolated arbitrary values. -/
theorem globalExtension_rebase (h : HF.FlowStatement M)
    (F G : HF.Flow K) (flow : ℝ → X → X) (hg : HF.HF08GlobalExtension G flow) :
    HF.HF08GlobalExtension F flow := by
  have he := (h K).2.1 F G
  apply HF.globalExtension_of_ode F flow
  · intro t ht
    exact (hg.1 t ht).trans (he t ht).symm
  · exact hg.2.1
  · exact hg.2.2.1
  · intro x t
    have h1 : HF.timeOne F = HF.timeOne G := he 1 (by simp)
    rw [h1]
    exact hg.2.2.2.1 x t
end Extension

/-- The precise logical bridge from the entire §10 conclusion and
the genuine chartwise-to-global geometric conversion. No Arnold
bound is part of the geometric conversion premise. The public
closed arnoldTheorem itself has neither premise. -/
theorem arnold_of_floer_and_bridge (hHF : HF.HamiltonianFloer)
    (hb : ArnoldInputBridge) : arnoldTheorem := by
  intro E _ _ _ X _ _ _ _ _ form H hform hH
  obtain ⟨M,K,_,_,hbridge⟩ := hb E X form H hform hH
  have hfull := hHF E X M
  obtain ⟨hcap,_,_,_,_,hglobal,_,_,_,hall⟩ := hfull
  have hflow : HF.FlowStatement M := hcap.2.1
  obtain ⟨⟨F⟩,_,_⟩ := hflow K
  obtain ⟨flow,hf,huniq⟩ := hglobal K F
  refine ⟨⟨flow,(hbridge flow).mpr ⟨F,hf⟩,?_⟩,?_⟩
  · intro g hg
    obtain ⟨G,hG⟩ := (hbridge g).mp hg
    exact huniq g (globalExtension_rebase hflow F G g hG)
  · intro g hg hregular
    obtain ⟨G,hG⟩ := (hbridge g).mp hg
    have hr : HF.Regular G := (HF.hf08_globalRegular_iff G hG).mp hregular
    exact (hall K G hr).2.2 g hG hregular

end ImplicitAtlas.Full.AT
end
