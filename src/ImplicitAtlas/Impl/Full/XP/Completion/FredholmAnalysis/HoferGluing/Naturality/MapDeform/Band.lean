import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Common
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.SmoothMap.Basic

/-!
# Uniform diagonal neighborhoods for varying base maps

The reference maps on the two components are chosen end-constant. They
can use the same charts as the varying maps. This lets the neck use the
same trivialization as the constant orbit, even on the intermediate collars.
-/

noncomputable section
set_option maxHeartbeats 1000000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform

open Set Filter Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open scoped Manifold ContDiff Topology

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}

/-- An open neighborhood of the diagonal. -/
structure Band (T : FloerTarget) where
  dom : Set (T.M × T.M)
  isOpen : IsOpen dom
  diag : ∀ m, (m,m) ∈ dom

def Band.meet (B C : Band T) : Band T :=
  ⟨B.dom ∩ C.dom, B.isOpen.inter C.isOpen, fun m => ⟨B.diag m, C.diag m⟩⟩

theorem Band.shrink (B : Band T) :
    ∃ C : Band T, ∀ x y z, (x, y) ∈ C.dom → (y, z) ∈ C.dom → (x, z) ∈ B.dom := by
  have hu : ∀ x : T.M, ∃ U : Set T.M, IsOpen U ∧ x ∈ U ∧ U ×ˢ U ⊆ B.dom := by
    intro x
    obtain ⟨U, V, hU, hV, hxu, hxv, h⟩ := isOpen_prod_iff.mp B.isOpen x x (B.diag x)
    exact ⟨U ∩ V, hU.inter hV, ⟨hxu,hxv⟩, fun w hw => h ⟨hw.1.1,hw.2.2⟩⟩
  choose U hU hx hsub using hu
  have hc : ∀ x, ∃ V : Set T.M, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U x := by
    intro x
    obtain ⟨V,hV,ho,h⟩ := exists_mem_nhds_isClosed_subset ((hU x).mem_nhds (hx x))
    exact ⟨interior V,isOpen_interior,mem_interior_iff_mem_nhds.mpr hV,
      (closure_minimal interior_subset ho).trans h⟩
  choose V hV hv hcl using hc
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover V
    (fun x _ => (hV x).mem_nhds (hv x))
  let F := ⋃ x ∈ t, closure (V x) ×ˢ (U x)ᶜ
  have hf : IsClosed F := t.finite_toSet.isClosed_biUnion
    (fun x _ => isClosed_closure.prod (hU x).isClosed_compl)
  have hd : ∀ x, (x,x) ∈ Fᶜ := by
    intro x h
    obtain ⟨y, -, hy⟩ := mem_iUnion₂.mp h
    exact hy.2 (hcl y hy.1)
  refine ⟨⟨Fᶜ ∩ Prod.swap ⁻¹' Fᶜ, hf.isOpen_compl.inter
    (hf.isOpen_compl.preimage continuous_swap), fun x => ⟨hd x,hd x⟩⟩, ?_⟩
  intro x y z hxy hyz
  obtain ⟨w, hw, hy⟩ := mem_iUnion₂.mp (ht (mem_univ y))
  have aux : ∀ a : T.M, (y,a) ∈ Fᶜ → a ∈ U w := by
    intro a ha
    by_contra h
    exact ha (mem_iUnion₂.mpr ⟨w,hw,subset_closure hy,h⟩)
  exact hsub w ⟨aux x hxy.2, aux z hyz.1⟩

theorem exists_chart_band (T : FloerTarget) :
    ∃ B : Band T, ∀ x : T.M, ∃ b : T.M, ∀ᶠ y in 𝓝 x,
      ∀ z, (y,z) ∈ B.dom → z ∈ (extChartAt T.I b).source := by
  let U := fun x : T.M => (extChartAt T.I x).source
  have hU : ∀ x, IsOpen (U x) := fun x => isOpen_extChartAt_source _
  have hx : ∀ x, x ∈ U x := fun x => mem_extChartAt_source _
  have hc : ∀ x, ∃ V : Set T.M, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U x := by
    intro x
    obtain ⟨V,hV,ho,h⟩ := exists_mem_nhds_isClosed_subset ((hU x).mem_nhds (hx x))
    exact ⟨interior V,isOpen_interior,mem_interior_iff_mem_nhds.mpr hV,
      (closure_minimal interior_subset ho).trans h⟩
  choose V hV hv hcl using hc
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover V
    (fun x _ => (hV x).mem_nhds (hv x))
  let G := ⋃ x ∈ t, closure (V x) ×ˢ (U x)ᶜ
  have hg : IsClosed G := t.finite_toSet.isClosed_biUnion
    (fun x _ => isClosed_closure.prod (isOpen_extChartAt_source _).isClosed_compl)
  have hd : ∀ x, (x,x) ∈ Gᶜ := by
    intro x h
    obtain ⟨y, -, hy⟩ := mem_iUnion₂.mp h
    exact hy.2 (hcl y hy.1)
  refine ⟨⟨Gᶜ,hg.isOpen_compl,hd⟩, fun x => ?_⟩
  obtain ⟨w, hw, hx⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  refine ⟨w, ?_⟩
  filter_upwards [(hV w).mem_nhds hx] with y hy z hz
  by_contra h
  exact hz (mem_iUnion₂.mpr ⟨w,hw,subset_closure hy,h⟩)

theorem exists_unit_band (a : FloerStage T p q k δ R) (P : FloerRealTransport T) :
    ∃ B : Band T, ∀ x y, (x,y) ∈ B.dom →
      (x,y) ∈ P.diagNbhd ∧ IsUnit (P.map x y) ∧
      ∀ s, IsUnit (P.complexMap (a.path.J s) (a.path.J s) x y) := by
  letI := T.σ.finite
  letI := Open.tau T p q k δ
  let C : Set (T.M × T.M) := {w | ∀ s ∈ Icc (-(R : ℝ)) R,
    w ∈ P.diagNbhd ∧ IsUnit (P.map w.1 w.2) ∧
      IsUnit (P.complexMap (a.path.J s) (a.path.J s) w.1 w.2)}
  have hdiag : ∀ m, (m,m) ∈ interior C := by
    intro m
    rw [mem_interior_iff_mem_nhds]
    refine isCompact_Icc.eventually_forall_of_forall_eventually ?_
    intro s _
    obtain ⟨I,U,V,hI,hU,hV,hs,hu,hv,h⟩ :=
      Open.local_ok a a P s m m (P.diag_mem _) (by rw [P.map_diag]; exact isUnit_one)
        (Open.isUnit_diag P (a.path.compatible _) (a.path.compatible _) _)
    have h₀ := h.self_of_nhds
    filter_upwards [((hU.prod hV).prod hI).mem_nhds
      (show ((m,m),s) ∈ (U ×ˢ V) ×ˢ I from ⟨⟨hu,hv⟩,hs⟩)] with z hz
    exact h₀ z.2 hz.2 z.1.1 hz.1.1 z.1.2 hz.1.2
  refine ⟨⟨interior C,isOpen_interior,hdiag⟩, fun x y h => ?_⟩
  have hh : (x,y) ∈ C := interior_subset h
  have hR : -(R : ℝ) ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) R]
  have h₁ := hh R ⟨hR,le_rfl⟩
  refine ⟨h₁.1,h₁.2.1,fun s => ?_⟩
  by_cases hr : (R : ℝ) ≤ s
  · rw [(a.right s hr).2, ← (a.right R le_rfl).2]
    exact h₁.2.2
  by_cases hl : s ≤ -(R : ℝ)
  · rw [(a.left s hl).2, ← (a.left _ le_rfl).2]
    exact (hh _ ⟨le_rfl,hR⟩).2.2
  exact (hh _ ⟨(not_le.mp hl).le,(not_le.mp hr).le⟩).2.2

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
