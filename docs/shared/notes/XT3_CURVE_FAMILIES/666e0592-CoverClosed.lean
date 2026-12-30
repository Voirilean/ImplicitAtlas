import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverCapDense

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ,ℂ) ω M] {J : Type} [Finite J]

def openCap (e : ℕ) (r : ℝ) : Opens ℂ := ⟨cap e r,cap_open⟩

def collar (e : ℕ) (a r : ℝ) := rootDomain e (ringDomain a r)

theorem collar_mem {e : ℕ} {a r : ℝ} (he : 0 < e) (ha : 0 ≤ a) {z : ℂ} :
    z ∈ collar e a r ↔ a < ‖z ^ e‖ ∧ ‖z ^ e‖ < r := by
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  intro h0
  have hpos := ha.trans_lt h.1
  rw [h0,zero_pow he.ne',norm_zero] at hpos
  exact lt_irrefl _ hpos

theorem collar_open (e : ℕ) (a r : ℝ) : IsOpen (collar e a r) :=
  rootDomain_open (ringDomain_open a r)

omit [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M] in
theorem graph_closed (W : Opens M) {e : ℕ} {a r : ℝ}
    (he : 0 < e) (ha : 0 ≤ a) (u : ℂ → M)
    (hc : ∀ z, a ≤ ‖z ^ e‖ → ‖z ^ e‖ < r → ContinuousAt u z)
    (hn : ∀ z, ‖z ^ e‖ = a → u z ∉ W) :
    IsClosed {p : W × openCap e r | p.2.val ∈ collar e a r ∧ u p.2.val = p.1.val} := by
  refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_)
  intro p hp
  have hZ : Continuous (fun p : W × openCap e r => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hW : Continuous (fun p : W × openCap e r => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  by_cases h : a ≤ ‖p.2.val ^ e‖
  · have hr : ‖p.2.val ^ e‖ < r := mem_ball_zero_iff.mp p.2.property
    have hne : u p.2.val ≠ p.1.val := by
      intro heq
      rcases h.eq_or_lt with he'|hl
      · exact hn _ he'.symm (heq.symm ▸ p.1.property)
      exact hp ⟨(collar_mem he ha).mpr ⟨hl,hr⟩,heq⟩
    have hc' : ContinuousAt (fun q : W × openCap e r => u q.2.val) p :=
      (hc _ h hr).comp (f := fun q : W × openCap e r => q.2.val) hZ.continuousAt
    have hx : ∀ᶠ q : W × openCap e r in 𝓝 p, u q.2.val ≠ q.1.val :=
      (hc'.prod hW.continuousAt) ((isClosed_eq continuous_fst continuous_snd).isOpen_compl.mem_nhds hne)
    exact mem_of_superset hx fun _ h h' => h h'.2
  have hx := (isOpen_lt (hZ.pow e).norm (continuous_const (y := a))).mem_nhds
    (show ‖p.2.val ^ e‖ < a from lt_of_not_ge h)
  exact mem_of_superset hx fun _ h h' => (not_lt_of_ge (le_of_lt h)) h'.1.2.1

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
