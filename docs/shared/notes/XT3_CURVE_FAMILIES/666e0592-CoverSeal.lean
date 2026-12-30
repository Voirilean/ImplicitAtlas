import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverChart
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverCompact
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverAmbient

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ,ℂ) ω M] {J : Type} [Finite J]

/-- Replace all inner ends by discs, keeping the existing holomorphic
structure away from the surgery and recording the overlap equivalence. -/
theorem seal_surface (W : Opens M) [Nonempty W]
    (K : Set M) (hk : IsCompact K) (hkW : K ⊆ (W : Set M))
    (e : J → ℕ) (a r R : J → ℝ)
    (he : ∀ j, 0 < e j) (ha : ∀ j, 0 ≤ a j)
    (har : ∀ j, a j ≤ r j) (hr : ∀ j, r j < R j)
    (u : J → ℂ → M)
    (hu : ∀ j z, z ∈ collar (e j) (a j) (R j) → u j z ∈ W)
    (hh : ∀ j z, z ∈ collar (e j) (a j) (R j) →
      ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (u j) z)
    (hi : ∀ j, InjOn (u j) (collar (e j) (a j) (R j)))
    (hd : Pairwise (fun j k => Disjoint (u j '' collar (e j) (a j) (R j))
      (u k '' collar (e k) (a k) (R k))))
    (hc : ∀ j z, a j ≤ ‖z ^ e j‖ → ‖z ^ e j‖ < R j → ContinuousAt (u j) z)
    (hn : ∀ j z, ‖z ^ e j‖ = a j → u j z ∉ W)
    (hv : ∀ w ∈ W, w ∉ K → ∃ j z, z ∈ collar (e j) (a j) (R j) ∧
      ‖z ^ e j‖ ≤ r j ∧ u j z = w) :
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : T2Space T) (_ : CompactSpace T)
      (_ : ChartedSpace ℂ T) (_ : IsManifold 𝓘(ℂ,ℂ) ω T)
      (f : PartialHomeomorph M T) (h : J → PartialHomeomorph ℂ T),
      f.source = (W : Set M) ∧ (∀ j, (h j).source = cap (e j) (R j)) ∧
      ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f f.source ∧
      ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f.symm f.target ∧
      (∀ j, ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (h j) (h j).source ∧
        ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (h j).symm (h j).target) ∧
      (∀ x ∈ W, ∀ j z, z ∈ cap (e j) (R j) → (f x = h j z ↔
        z ∈ collar (e j) (a j) (R j) ∧ u j z = x)) ∧
      Pairwise (fun j k => Disjoint (h j).target (h k).target) ∧
      f.target ∪ (⋃ j, (h j).target) = univ := by
  classical
  let V := fun j => openCap (e j) (R j)
  haveI : ∀ j, Nonempty (V j) := by
    intro j
    exact ⟨⟨(0 : ℂ),cap_zero (he j) (((ha j).trans (har j)).trans_lt (hr j))⟩⟩
  choose v hvs hvu using fun j => sheet_chart (collar_open _ _ _) (hi j) (hh j)
  have hh' : ∀ j z, z ∈ (v j).source → ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (v j) z := by
    intro j
    rw [hvs,hvu]
    exact hh j
  have ht : ∀ j, (v j).target = u j '' collar (e j) (a j) (R j) := by
    intro j
    rw [← (v j).image_source_eq_target,hvs,hvu]
  have hd' : Pairwise (fun j k => Disjoint (v j).target (v k).target) := by
    simpa only [ht] using hd
  have hc' : ∀ j, IsClosed {p : W × (V j) | p.2.val ∈ (v j).source ∧ v j p.2.val = p.1.val} := by
    intro j
    simp only [hvs,hvu]
    exact graph_closed W (he j) (ha j) _ (hc j) (hn j)
  obtain ⟨T,i1,i2,i3,i4,f,h,hfs,hhs,hf,hf',hhol,hfh,hdisj,hcov⟩ :=
    join_surface W V v (fun j z hz => (hh' j z hz).contMDiffWithinAt)
      (fun j y hy => (sheet_inverse _ hy (hh' j _ ((v j).map_target hy))).contMDiffWithinAt)
      hd' hc'
  simp only [hvs,hvu] at hfh
  refine ⟨T,i1,i2,?_,i3,i4,f,h,hfs,hhs,hf,hf',hhol,hfh,hdisj,hcov⟩
  refine joined_compact _ K hk hkW e a r R he ha har hr u hu hv f h hfs hhs ?_ hcov
  intro j z hz
  have hm : z ∈ V j := mem_ball_zero_iff.mpr hz.2.2
  exact (hfh _ (hu j z hz) j z hm).mpr ⟨hz,rfl⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
