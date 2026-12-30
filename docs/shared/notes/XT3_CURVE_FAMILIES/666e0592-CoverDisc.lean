import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverTransport

noncomputable section
open scoped Topology unitInterval
open Set Filter TopologicalSpace
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Transport
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
  {F : Type*} [TopologicalSpace F] [DiscreteTopology F]

open Metric

variable {Y : Type*} [TopologicalSpace Y]

def radial (V : Set Y) : Prop :=
  ∃ (a : V) (H : V × I → V), Continuous H ∧ (∀ z, H (z,0) = a) ∧ (∀ z, H (z,1) = z)

theorem radial_chart [ChartedSpace ℂ Y] {a : Y} (U : Set Y) (ha : U ∈ 𝓝 a) :
    ∃ V ∈ 𝓝 a, IsOpen V ∧ V ⊆ U ∧ IsPreconnected V ∧ radial V := by
  let e := chartAt ℂ a
  have he : a ∈ e.source := mem_chart_source ℂ a
  have ht : e a ∈ e.target := e.map_source he
  have hu : e.symm ⁻¹' U ∈ 𝓝 (e a) :=
    (e.continuousAt_symm ht).preimage_mem_nhds (by rw [e.left_inv he];exact ha)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem (e.open_target.mem_nhds ht) hu)
  let V := e.source ∩ e ⁻¹' ball (e a) r
  have ho : IsOpen V := e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball
  have hv : a ∈ V := ⟨he,mem_ball_self hr⟩
  have hvs : ∀ z ∈ V, e z ∈ ball (e a) r := fun _ hz => hz.2
  have hmem : ∀ w ∈ ball (e a) r, e.symm w ∈ V := by
    intro w hw
    exact ⟨e.map_target (hs hw).1,show e (e.symm w) ∈ ball (e a) r by
      rw [e.right_inv (hs hw).1];exact hw⟩
  have heq : e.symm '' ball (e a) r = V := by
    refine Set.Subset.antisymm (image_subset_iff.mpr hmem) ?_
    exact fun z hz => ⟨e z,hz.2,e.left_inv hz.1⟩
  have hc := convex_ball (e a) r
  refine ⟨V,ho.mem_nhds hv,ho,?_,?_,?_⟩
  · intro z hz
    have h : e.symm (e z) ∈ U := (hs (hvs z hz)).2
    rwa [e.left_inv hz.1] at h
  · rw [← heq]
    exact hc.isPreconnected.image _ (e.continuousOn_symm.mono fun _ h => (hs h).1)
  let u (b : V × I) := (1 - b.2.val) • e a + b.2.val • e b.1.val
  have hm : ∀ b, u b ∈ ball (e a) r := fun b =>
    hc (mem_ball_self hr) (hvs _ b.1.property) (sub_nonneg.mpr b.2.property.2)
      b.2.property.1 (sub_add_cancel _ _)
  have hu' : Continuous u := by
    have ht' : Continuous (fun b : V × I => b.2.val) :=
      continuous_subtype_val.comp continuous_snd
    have he' : Continuous (fun b : V × I => e b.1.val) :=
      e.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_fst)
        (fun b => b.1.property.1)
    exact ((continuous_const.sub ht').smul continuous_const).add (ht'.smul he')
  refine ⟨⟨a,hv⟩,fun b => ⟨e.symm (u b),hmem _ (hm b)⟩,
    (e.continuousOn_symm.comp_continuous hu' fun b => (hs (hm b)).1).subtype_mk _,?_,?_⟩
  · intro z
    apply Subtype.ext
    change e.symm (u (z,0)) = a
    simp [u,e.left_inv he]
  intro z
  apply Subtype.ext
  change e.symm (u (z,1)) = z.val
  simp [u,e.left_inv z.property.1]

theorem radial_lifts (T : X → Trivialization F p) (hT : ∀ x, x ∈ (T x).baseSet)
    {V : Set Y} (hr : radial V) {f : Y → X} (hc : ContinuousOn f V) :
    ∃ s : F → Y → E, (∀ i, ContinuousOn (s i) V) ∧
      (∀ i z, z ∈ V → p (s i z) = f z) ∧
      (∀ z ∈ V, Function.Injective (fun i => s i z)) ∧
      (∀ z ∈ V, ∀ y, p y = f z → ∃ i, s i z = y) := by
  classical
  obtain ⟨a,H,hH,h0,h1⟩ := hr
  have hfc : Continuous (fun z : V => f z.val) := continuousOn_iff_continuous_restrict.mp hc
  let g : V → X := fun z => f z.val
  obtain ⟨s,hs,hp,hi,he⟩ := lift_all T hT (g ∘ H) (hfc.comp hH) (g a) g
    (fun z => congrArg g (h0 z)) (fun z => congrArg g (h1 z))
  let r : Y → V := fun z => if hz : z ∈ V then ⟨z,hz⟩ else a
  have h : ∀ z : V, r z = z := fun z => by simp [r,z.property]
  refine ⟨fun i => s i ∘ r,?_,?_,?_,?_⟩
  · intro i
    apply continuousOn_iff_continuous_restrict.mpr
    exact (hs i).congr fun z => congrArg (s i) (h z).symm
  · intro i z hz
    exact (hp i (r z)).trans (congrArg g (h ⟨z,hz⟩))
  · exact fun z _ => hi (r z)
  intro z hz y hy
  exact he (r z) y (hy.trans (congrArg g (h ⟨z,hz⟩)).symm)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
