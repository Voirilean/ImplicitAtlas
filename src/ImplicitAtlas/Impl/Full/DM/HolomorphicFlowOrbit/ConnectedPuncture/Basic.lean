import ImplicitAtlas.Impl.Full.DM.HolomorphicFlowOrbit.ConnectedPuncture.LocalDisc
import ImplicitAtlas.Impl.Full.DM.HolomorphicFlowOrbit.ConnectedPuncture.PunctureTopology

/-!
# A compact connected Riemann surface stays connected after removing finitely many points

Induction on the finite set, using the punctured-disc neighbourhoods of `LocalDisc` and the
topological puncture criterion of `PunctureTopology`.
-/

open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit

theorem isConnected_compl_finite (K : Type) [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [ConnectedSpace K] [Nonempty K] [ChartedSpace ℂ K] [IsManifold 𝓘(ℂ, ℂ) ω K]
    (F : Set K) (hF : F.Finite) : IsConnected (Fᶜ) := by
  classical
  have key : ∀ G : Finset K, IsConnected ((G : Set K)ᶜ) := by
    intro G
    induction G using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, Set.compl_empty]
      exact isConnected_univ
    | @insert p G hpG ih =>
      have hopen : IsOpen ((G : Set K)ᶜ) := (G.finite_toSet.isClosed).isOpen_compl
      have hp : p ∈ (G : Set K)ᶜ := by simpa using hpG
      obtain ⟨D, hD, hpD, hDW, hDp⟩ :=
        ConnectedPuncture.LocalDisc.exists_punctured_disc p _ hopen hp
      have h := ConnectedPuncture.PunctureTopology.isConnected_diff_singleton ih hopen hp hD hpD
        (Set.diff_subset.trans hDW) hDp
      have e : ((insert p G : Finset K) : Set K)ᶜ = (G : Set K)ᶜ \ {p} := by
        ext x
        simp [and_comm]
      rw [e]
      exact h
  have h := key hF.toFinset
  rwa [hF.coe_toFinset] at h

end ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit
