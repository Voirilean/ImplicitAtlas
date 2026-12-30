import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BlowManifold

/-! Holomorphic coordinates and projection along the two charts of the exceptional divisor. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.AN.RiemannSphere
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Blowup

variable {E X H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold 𝓘(ℂ,H) ω X] {A : Window X}

namespace AnalyticFrame
variable (B : AnalyticFrame A E H)

theorem hol_lift {x : X} (hx : x ∉ A.centre) :
    ContMDiffAt 𝓘(ℂ,H) 𝓘(ℂ,H) ω (fun y : X => (show B.Space from A.lift y)) x := by
  apply B.hol
  apply B.outside
  · have h : A.down ∘ A.lift = id := funext A.down_lift
    rw [h]
    exact contMDiffAt_id
  · rwa [A.down_lift]

theorem hol_line {p : B.Space} (hp : A.down p ∈ A.inner) :
    ContMDiffAt 𝓘(ℂ,H) 𝓘(ℂ,ℂ) ω (fun q : B.Space => A.line q) p := by
  let e := chartAt H p
  have he : e ∈ B.charts := chart_mem_atlas H p
  have hs : p ∈ e.source := mem_chart_source H p
  have hu := (B.from_chart he (e.map_source hs)).2 (by rw [e.left_inv hs];exact hp)
  have hc : ContMDiffAt 𝓘(ℂ,H) 𝓘(ℂ,H) ω e p :=
    (contMDiffOn_chart (I := 𝓘(ℂ,H)) (x := p)).contMDiffAt (e.open_source.mem_nhds hs)
  refine (hu.comp p hc).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hs] with y hy
  exact congrArg A.line (e.left_inv hy).symm

theorem hol_read (j : Bool) {p : B.Space} (hp : p ∈ Frame.near A j) :
    ContMDiffAt 𝓘(ℂ,H) 𝓘(ℂ,Plane E) ω (fun q : B.Space => B.read j q) p :=
  B.read_hol (D := H) (M := B.Space) (u := id) (x := p)
    ⟨B.hol_down p,fun h => B.hol_line h⟩ j hp

theorem hol_make (j : Bool) {u : Plane E} (hu : u ∈ B.region j) :
    ContMDiffAt 𝓘(ℂ,Plane E) 𝓘(ℂ,H) ω (fun v => (show B.Space from B.make j v)) u :=
  B.hol (B.make_good j (f := id) (x := u) contMDiffAt_id hu)

end AnalyticFrame
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Blowup
