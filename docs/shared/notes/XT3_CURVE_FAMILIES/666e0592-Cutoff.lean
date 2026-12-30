import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Window

/-! A locally constant cutoff near a chosen point, supported strictly inside a fibre chart. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.AN.RiemannSphere
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Blowup

variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]

theorem cutoff {D : Set X} (ho : IsOpen D) {x : X} (hx : x ∈ D) :
    ∃ c : X → ℂ, Continuous c ∧ (∀ y ∉ D, ∀ᶠ z in 𝓝 y, c z = 0) ∧
      (∀ᶠ z in 𝓝 x, c z = 1) := by
  obtain ⟨K,hK,hxK,hKD⟩ := exists_compact_subset ho hx
  obtain ⟨L,hL,hxL,hLK⟩ := exists_compact_subset isOpen_interior hxK
  obtain ⟨f,h1,h0,_⟩ := exists_continuous_one_zero_of_isCompact hL isOpen_interior.isClosed_compl
    (disjoint_compl_right.mono_left hLK)
  refine ⟨fun z => (f z : ℂ),Complex.continuous_ofReal.comp f.continuous,?_,?_⟩
  · intro y hy
    have hn : y ∉ K := fun h => hy (hKD h)
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hn] with z hz
    rw [show f z = 0 from h0 (fun h => hz (interior_subset h)),Complex.ofReal_zero]
  filter_upwards [isOpen_interior.mem_nhds hxL] with z hz
  rw [show f z = 1 from h1 (interior_subset hz),Complex.ofReal_one]

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Blowup
