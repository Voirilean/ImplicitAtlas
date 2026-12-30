import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Metrics

/-! Construction of the metric comparison for a prescribed cover by versal
families. Both charts in every overlap come from this one cover. -/
noncomputable section
open Set TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.TerminalAnalysis
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
variable {g n : ℕ} {D : CurveMetrics}

theorem atlas_of_cover (P : StableClasses g n → CurvePatch g n)
    (hp : ∀ x, VersalPatch (P x) ∧ x ∈ range (P x).base)
    (hk : @CompactSpace _ (WT.dmTopology g n)) (ht : @T2Space _ (WT.dmTopology g n))
    (hd : (D.curves g n).toUniformSpace.toTopologicalSpace = WT.dmTopology g n)
    (hd' : (D.points g n).toUniformSpace.toTopologicalSpace = pointedTopology g n) :
    atlasComparison D P := by
  letI := D.curves g n
  letI := D.points g n
  have hc : ∀ x : StableClasses g n, ∃ Q : CurvePatch g n, VersalPatch Q ∧ x ∈ range Q.base :=
    fun x => ⟨P x, hp x⟩
  have hb (x) : patchTopology D (P x) := by
    have h := (hp x).1
    unfold patchTopology
    rw [hd, hd']
    exact ⟨continuous_dmTopology_base g n (P x) h.1, versalBase_isOpenMap g n (P x) h,
      total_cont _ h.1, total_open _ h, base_orbits _, total_orbits _⟩
  unfold atlasComparison
  rw [hd, hd']
  refine ⟨hk, ht, pointed_compact hk hc, pointed_t2 ht hc, proj_cont g n,
    fun x => ⟨(hp x).2, hb x⟩, fun x y => (hp x).1.2 (P y) (hp y).1.1,
    fun B => ⟨?_, coarseFibre_orbits _ B⟩⟩
  letI := WT.dmTopology g n
  letI := pointedTopology g n
  haveI := pointed_compact hk hc
  rw [pointed_eq]
  exact (isClosed_singleton.preimage (proj_cont g n)).isCompact

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
