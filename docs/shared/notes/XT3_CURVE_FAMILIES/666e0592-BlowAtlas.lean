import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.ExteriorHol

/-! The complex atlas on the total space of the modification. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.AN.RiemannSphere
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Blowup

variable {E X H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold 𝓘(ℂ,H) ω X] {A : Window X}

variable {D M : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [TopologicalSpace M]
  [ChartedSpace D M] {x : M}

namespace AnalyticFrame
variable (B : AnalyticFrame A E H)

def Space (_ : AnalyticFrame A E H) := A.T

instance : TopologicalSpace B.Space := inferInstanceAs (TopologicalSpace A.T)

instance [T2Space X] : T2Space B.Space := inferInstanceAs (T2Space A.T)

def charts : Set (PartialHomeomorph B.Space H) := {e |
  (∃ c ∈ atlas H X, e = A.exterior.trans c) ∨
  ∃ j, e = (B.exceptional j).transHomeomorph B.change.toHomeomorph}

omit [IsManifold 𝓘(ℂ,H) ω X] in
theorem cover_space (p : B.Space) : ∃ e ∈ B.charts, p ∈ e.source := by
  rcases B.cover p with h|⟨j,h⟩
  · exact ⟨A.exterior.trans (chartAt H (A.down p)),
      Or.inl ⟨_,chart_mem_atlas _ _,rfl⟩,h,mem_chart_source H (A.down p)⟩
  exact ⟨(B.exceptional j).transHomeomorph B.change.toHomeomorph,Or.inr ⟨j,rfl⟩,h⟩

instance : ChartedSpace H B.Space where
  atlas := B.charts
  chartAt p := (B.cover_space p).choose
  mem_chart_source p := (B.cover_space p).choose_spec.2
  chart_mem_atlas p := (B.cover_space p).choose_spec.1

theorem into_chart {u : M → A.T} (hu : good (D := D) A H u x)
    {e : PartialHomeomorph B.Space H} (he : e ∈ B.charts) (hx : u x ∈ e.source) :
    ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,H) ω (e ∘ u) x := by
  rcases he with ⟨c,hc,rfl⟩|⟨j,rfl⟩
  · have h1 : ContMDiffAt 𝓘(ℂ,H) 𝓘(ℂ,H) ω c (A.down (u x)) :=
      (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)).contMDiffAt
        (c.open_source.mem_nhds hx.2)
    exact h1.comp (f := A.down ∘ u) x hu.1
  · exact B.change.contDiff.contMDiff.contMDiffAt.comp (f := B.read j ∘ u) x (B.read_hol hu j hx)

omit [IsManifold 𝓘(ℂ,H) ω X] in
theorem make_good (j : Bool) {f : M → Plane E}
    (hf : ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,Plane E) ω f x) (hx : f x ∈ B.region j) :
    good (D := D) A H (B.make j ∘ f) x := by
  have h := hf.continuousAt ((B.region_open j).mem_nhds hx)
  constructor
  · have hu := B.unchart.contMDiffAt (B.φ.open_target.mem_nhds (show decode j (f x) ∈ B.φ.target from hx.1))
    refine (hu.comp x ((decode_hol j).contMDiff.contMDiffAt.comp x hf)).congr_of_eventuallyEq ?_
    filter_upwards [h] with y hy
    exact B.made_down j hy
  intro _
  have hs : ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ω (fun y => (f y).2.2) x :=
    contDiff_snd.contMDiff.contMDiffAt.comp x (contDiff_snd.contMDiff.contMDiffAt.comp x hf)
  refine ((sphere_inv j _).comp x hs).congr_of_eventuallyEq ?_
  filter_upwards [h] with y hy
  exact B.made_line j hy

theorem from_chart {e : PartialHomeomorph B.Space H} (he : e ∈ B.charts)
    {z : H} (hz : z ∈ e.target) : good (D := H) A H e.symm z := by
  rcases he with ⟨c,hc,rfl⟩|⟨j,rfl⟩
  · have h1 : ContMDiffAt 𝓘(ℂ,H) 𝓘(ℂ,H) ω c.symm z :=
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)).contMDiffAt
        (c.open_target.mem_nhds hz.1)
    have ht : A.down ∘ (A.exterior.trans c).symm = c.symm := funext fun y => A.down_lift _
    apply B.outside
    · rw [ht]
      exact h1
    · exact ((A.exterior.trans c).map_target hz).1
  exact B.make_good j B.change.symm.contDiff.contMDiff.contMDiffAt hz

end AnalyticFrame
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Blowup
