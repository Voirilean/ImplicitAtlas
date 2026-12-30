import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverDisc

noncomputable section
open scoped Topology unitInterval
open Set Filter TopologicalSpace
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Transport
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
  {F : Type*} [TopologicalSpace F] [DiscreteTopology F]

variable {Y : Type*} [TopologicalSpace Y]

theorem lift_equal (hp : IsCoveringMap p) {u v : Y → E} {f : Y → X}
    {U : Set Y} (hc : IsPreconnected U) (hu : ContinuousOn u U) (hv : ContinuousOn v U)
    (heu : ∀ y ∈ U, p (u y) = f y) (hev : ∀ y ∈ U, p (v y) = f y)
    {a b : Y} (ha : a ∈ U) (hb : b ∈ U) (he : u a = v a) : u b = v b := by
  haveI : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hc
  have h := hp.eq_of_comp_eq (continuousOn_iff_continuous_restrict.mp hu)
    (continuousOn_iff_continuous_restrict.mp hv)
    (funext fun z => (heu _ z.property).trans (hev _ z.property).symm) ⟨a,ha⟩ he
  exact congrFun h ⟨b,hb⟩

def samples (K U : Set Y) (s : Finset Y) : Prop :=
  ∀ y ∈ K, ∃ a ∈ s, ∃ V ⊆ U, IsPreconnected V ∧ a ∈ V ∧ y ∈ V

theorem finite_samples [ChartedSpace ℂ Y] {K U : Set Y} (hc : IsCompact K) (ho : IsOpen U)
    (hs : K ⊆ U) : ∃ s : Finset Y, samples K U s := by
  classical
  have h : ∀ a ∈ K, ∃ V ∈ 𝓝 a, V ⊆ U ∧ IsPreconnected V := by
    intro a ha
    obtain ⟨V,hV,_,h1,h2,_⟩ := radial_chart U (ho.mem_nhds (hs ha))
    exact ⟨V,hV,h1,h2⟩
  choose! V hV hsub hconn using h
  obtain ⟨s,hs,hcov⟩ := hc.elim_nhds_subcover V hV
  refine ⟨s,fun y hy => ?_⟩
  obtain ⟨a,ha,hm⟩ := mem_iUnion₂.mp (hcov hy)
  exact ⟨a,ha,V a,hsub a (hs a ha),hconn a (hs a ha),mem_of_mem_nhds (hV a (hs a ha)),hm⟩

theorem sampled_lifts {E' X' : Type*} [TopologicalSpace E'] [TopologicalSpace X'] {p' : E' → X'}
    {K U : Set Y} {s : Finset Y} (hs : samples K U s)
    (hp : IsCoveringMap p) (hp' : IsCoveringMap p')
    {u v : Y → E} {f : Y → X} {u' v' : Y → E'} {f' : Y → X'}
    (hu : ContinuousOn u U) (hv : ContinuousOn v U)
    (heu : ∀ y ∈ U, p (u y) = f y) (hev : ∀ y ∈ U, p (v y) = f y)
    (hu' : ContinuousOn u' U) (hv' : ContinuousOn v' U)
    (heu' : ∀ y ∈ U, p' (u' y) = f' y) (hev' : ∀ y ∈ U, p' (v' y) = f' y)
    (he : ∀ a ∈ s, u a = v a ↔ u' a = v' a) :
    ∀ y ∈ K, u y = v y ↔ u' y = v' y := by
  intro y hy
  obtain ⟨a,ha,V,hV,hc,h1,h2⟩ := hs y hy
  have h {b c : Y} := lift_equal (a := b) (b := c) hp hc (hu.mono hV) (hv.mono hV)
    (fun z hz => heu z (hV hz)) (fun z hz => hev z (hV hz))
  have h' {b c : Y} := lift_equal (a := b) (b := c) hp' hc (hu'.mono hV) (hv'.mono hV)
    (fun z hz => heu' z (hV hz)) (fun z hz => hev' z (hV hz))
  exact ⟨fun h0 => h' h1 h2 ((he a ha).mp (h h2 h1 h0)),
    fun h0 => h h1 h2 ((he a ha).mpr (h' h2 h1 h0))⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
