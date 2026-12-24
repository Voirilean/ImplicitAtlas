import Mathlib
import ImplicitAtlas.Impl.Full.DM.HolomorphicFlowOrbit.ConnectedPuncture.PuncturedBall

/-! Every point of a space charted on `ℂ` has arbitrarily small open neighbourhoods which stay
connected after removing the point. -/

namespace ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.ConnectedPuncture.LocalDisc

open Set Metric

theorem exists_punctured_disc {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] (p : M)
    (W : Set M) (hW : IsOpen W) (hpW : p ∈ W) :
    ∃ D : Set M, IsOpen D ∧ p ∈ D ∧ D ⊆ W ∧ IsConnected (D \ {p}) := by
  let e := chartAt ℂ p
  have hp : p ∈ e.source := mem_chart_source ℂ p
  have ho : IsOpen (e.target ∩ e.symm ⁻¹' W) := e.isOpen_inter_preimage_symm hW
  have hmem : e p ∈ e.target ∩ e.symm ⁻¹' W :=
    ⟨e.map_source hp, by rw [mem_preimage, e.left_inv hp]; exact hpW⟩
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 ho (e p) hmem
  have hT : ball (e p) r ⊆ e.target := fun z hz => (hsub hz).1
  refine ⟨e.symm '' ball (e p) r, ?_, ⟨e p, mem_ball_self hr, e.left_inv hp⟩, ?_, ?_⟩
  · exact e.symm.isOpen_image_of_subset_source isOpen_ball hT
  · rintro _ ⟨z, hz, rfl⟩
    exact (hsub hz).2
  · have himg : e.symm '' ball (e p) r \ {p} = e.symm '' (ball (e p) r \ {e p}) := by
      ext x
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hne⟩
        refine ⟨z, ⟨hz, fun h => hne ?_⟩, rfl⟩
        rw [mem_singleton_iff] at h ⊢
        rw [h, e.left_inv hp]
      · rintro ⟨z, ⟨hz, hne⟩, rfl⟩
        refine ⟨⟨z, hz, rfl⟩, fun h => hne ?_⟩
        rw [mem_singleton_iff] at h ⊢
        rw [← e.right_inv (hT hz), h]
    rw [himg]
    exact (PuncturedBall.punctured_ball_isConnected (e p) hr).image _
      (e.continuousOn_symm.mono fun z hz => hT hz.1)

end ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.ConnectedPuncture.LocalDisc
