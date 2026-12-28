import Mathlib.Topology.UnitInterval

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.PathConnected.Basic

/-- A transitive relation containing an open neighbourhood square at every point
relates the endpoints of the unit interval. -/
theorem proved :
    ∀ (rel : unitInterval → unitInterval → Prop),
      (∀ s t u, rel s t → rel t u → rel s u) →
      (∀ a, ∃ U : Set unitInterval, IsOpen U ∧ a ∈ U ∧
        ∀ s ∈ U, ∀ t ∈ U, rel s t) →
      rel 0 1 := by
  intro rel htrans hlocal
  let reachable : Set unitInterval := {t | rel 0 t}
  have hopen : IsOpen reachable := by
    rw [isOpen_iff_mem_nhds]
    intro a ha
    obtain ⟨U, hU, haU, hrel⟩ := hlocal a
    exact Filter.mem_of_superset (hU.mem_nhds haU) fun b hb =>
      htrans 0 a b ha (hrel a haU b hb)
  have hopen_compl : IsOpen reachableᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro a ha
    obtain ⟨U, hU, haU, hrel⟩ := hlocal a
    exact Filter.mem_of_superset (hU.mem_nhds haU) fun b hb hreach =>
      ha (htrans 0 b a hreach (hrel b hb a haU))
  have hzero : (0 : unitInterval) ∈ reachable := by
    obtain ⟨U, _, h0U, hrel⟩ := hlocal 0
    exact hrel 0 h0U 0 h0U
  have hclopen : IsClopen reachable := ⟨⟨hopen_compl⟩, hopen⟩
  have hne : reachable.Nonempty := ⟨0, hzero⟩
  have hall : reachable = Set.univ := by
    exact?
  change (1 : unitInterval) ∈ reachable
  rw [hall]
  exact Set.mem_univ _

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.PathConnected.Basic
