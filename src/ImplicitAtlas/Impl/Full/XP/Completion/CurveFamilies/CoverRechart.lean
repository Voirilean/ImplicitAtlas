import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverCentral

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

namespace Rechart

variable {T : Type} [TopologicalSpace T] [A : ChartedSpace ℂ T]

def compatible (e : PartialHomeomorph T ℂ) : Prop :=
  ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω e e.source ∧ ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω e.symm e.target

theorem prescribe [IsManifold 𝓘(ℂ,ℂ) ω T] {J : Type}
    (p : J → T) (hp : Function.Injective p) (e : J → PartialHomeomorph T ℂ)
    (he : ∀ j, compatible (e j)) (hs : ∀ j, p j ∈ (e j).source) :
    ∃ B : ChartedSpace ℂ T, (∀ j, B.chartAt (p j) = e j) ∧ B.atlas ⊆ range B.chartAt ∧
      ∀ x, @compatible T _ A (B.chartAt x) := by
  classical
  let c : T → PartialHomeomorph T ℂ := fun x =>
    if h : x ∈ range p then e h.choose else chartAt ℂ x
  have hh : ∀ x, x ∈ (c x).source ∧ compatible (c x) := by
    intro x
    unfold c
    split_ifs with h
    · have hh : ∀ j, p j = x → x ∈ (e j).source := fun j hj => hj ▸ hs j
      exact ⟨hh _ h.choose_spec,he h.choose⟩
    exact ⟨mem_chart_source ℂ x,contMDiffOn_chart,contMDiffOn_chart_symm⟩
  let B : ChartedSpace ℂ T :=
    { atlas := range c
      chartAt := c
      mem_chart_source := fun x => (hh x).1
      chart_mem_atlas := fun x => mem_range_self x }
  refine ⟨B,?_,Subset.rfl,fun x => (hh x).2⟩
  intro j
  change c (p j) = _
  have h := mem_range_self (f := p) j
  rw [show c (p j) = e h.choose from dif_pos h,hp h.choose_spec]

def same (B : ChartedSpace ℂ T) : Prop := ∀ x, @compatible T _ A (B.chartAt x)

def transport (A B : ChartedSpace ℂ T) : Prop :=
  letI := A
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] (e : PartialHomeomorph X T),
    ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω e e.source →
    ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω e.symm e.target →
    letI := B
    ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω e e.source ∧
      ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω e.symm e.target

theorem promote (B : ChartedSpace ℂ T) (hB : @same T _ A B)
    (hat : B.atlas ⊆ range B.chartAt) :
    (letI := B; IsManifold 𝓘(ℂ,ℂ) ω T) ∧ transport A B := by
  letI : ChartedSpace ℂ T := A
  have tr (x y : T) (z : ℂ) (hz : z ∈ (B.chartAt x).target)
      (hy : (B.chartAt x).symm z ∈ (B.chartAt y).source) :
      ContDiffAt ℂ ω (fun w => B.chartAt y ((B.chartAt x).symm w)) z :=
    contMDiffAt_iff_contDiffAt.mp (((hB y).1.contMDiffAt
      ((B.chartAt y).open_source.mem_nhds hy)).comp z
      ((hB x).2.contMDiffAt ((B.chartAt x).open_target.mem_nhds hz)))
  have hM : (letI := B; IsManifold 𝓘(ℂ,ℂ) ω T) := by
    letI := B
    apply manifold_of_transition
    intro e he e' he'
    obtain ⟨x,rfl⟩ := hat he
    obtain ⟨y,rfl⟩ := hat he'
    exact tr x y
  refine ⟨hM,?_⟩
  intro X _ _ e he hi
  constructor
  · intro x hx
    let y := e x
    have h := ((hB y).1.contMDiffAt ((B.chartAt y).open_source.mem_nhds (B.mem_chart_source y))).comp x
      (he.contMDiffAt (e.open_source.mem_nhds hx))
    letI := B
    letI : IsManifold 𝓘(ℂ,ℂ) ω T := hM
    have hl := (contMDiffOn_chart_symm (I := 𝓘(ℂ,ℂ)) (n := ω) (x := y)).contMDiffAt
      ((B.chartAt y).open_target.mem_nhds ((B.chartAt y).map_source (B.mem_chart_source y)))
    apply ContMDiffAt.contMDiffWithinAt
    refine (hl.comp x h).congr_of_eventuallyEq ?_
    filter_upwards [e.continuousAt hx ((B.chartAt y).open_source.mem_nhds (B.mem_chart_source y))]
      with w hw
    exact ((B.chartAt y).left_inv hw).symm
  intro y hy
  have hy' := B.mem_chart_source y
  have hm : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (e.symm ∘ (B.chartAt y).symm) (B.chartAt y y) := by
    have hc := (hB y).2.contMDiffAt ((B.chartAt y).open_target.mem_nhds ((B.chartAt y).map_source hy'))
    have h' := (B.chartAt y).left_inv hy'
    exact (hi.contMDiffAt (e.open_target.mem_nhds (show (B.chartAt y).symm (B.chartAt y y) ∈ e.target
      by rw [h'];exact hy))).comp _ hc
  letI := B
  letI : IsManifold 𝓘(ℂ,ℂ) ω T := hM
  have hl := (contMDiffOn_chart (I := 𝓘(ℂ,ℂ)) (n := ω) (x := y)).contMDiffAt
    ((B.chartAt y).open_source.mem_nhds hy')
  apply ContMDiffAt.contMDiffWithinAt
  refine (hm.comp y hl).congr_of_eventuallyEq ?_
  filter_upwards [(B.chartAt y).open_source.mem_nhds hy'] with w hw
  exact congrArg e.symm ((B.chartAt y).left_inv hw).symm

end Rechart

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
