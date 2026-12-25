import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse.Core.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse.Limit.Basic

/-!
# The limit of fibre isomorphisms stays off the nodes

Take diagonal limits of the isomorphisms and of their inverses on the smooth part of the central
fibre, then use stability to see that no smooth point goes to a node.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly

/-- After a subsequence the isomorphisms converge at every smooth point of the central fibre to a
smooth point of the central fibre. -/
theorem smooth_points_limit : ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B)
    (a c : ℕ → F.B), Tendsto a atTop (𝓝 b) → Tendsto c atTop (𝓝 b) →
    ∀ e : ∀ k, MarkedCurve.Iso (F.obj (a k)).val (F.obj (c k)).val,
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ z₀ : F.T, F.F.proj z₀ = b → z₀ ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
        ∃ y₀ : F.T, F.F.proj y₀ = b ∧
          y₀ ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) ∧
          ∀ x : ∀ k, (F.obj (a (φ k))).val.curve.C,
            Tendsto (fun k => (F.realise (a (φ k)) (x k)).val) atTop (𝓝 z₀) →
            Tendsto (fun k => (F.realise (c (φ k)) ((e (φ k)).hom (x k))).val) atTop (𝓝 y₀) := by
  intro g n hg F b a c ha hc e
  classical
  obtain ⟨φ, hφ, hL⟩ := Limit.exists_limit g n hg F b a c ha hc e
  have haφ : Tendsto (fun k => a (φ k)) atTop (𝓝 b) := ha.comp hφ.tendsto_atTop
  have hcφ : Tendsto (fun k => c (φ k)) atTop (𝓝 b) := hc.comp hφ.tendsto_atTop
  obtain ⟨ψ, hψ, hL'⟩ := Limit.exists_limit g n hg F b (fun k => c (φ k)) (fun k => a (φ k))
    hcφ haφ (fun k => (e (φ k)).symm)
  have ha' : Tendsto (fun k => a (φ (ψ k))) atTop (𝓝 b) := haφ.comp hψ.tendsto_atTop
  have hc' : Tendsto (fun k => c (φ (ψ k))) atTop (𝓝 b) := hcφ.comp hψ.tendsto_atTop
  -- the forward limit passes to the finer subsequence
  have hfull : ∀ p : F.T, F.F.proj p = b →
      p ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
      ∃ y₀ : F.T, F.F.proj y₀ = b ∧ ∀ x : ∀ k, (F.obj (a (φ (ψ k)))).val.curve.C,
        Tendsto (fun k => (F.realise (a (φ (ψ k))) (x k)).val) atTop (𝓝 p) →
        Tendsto (fun k => (F.realise (c (φ (ψ k))) ((e (φ (ψ k))).hom (x k))).val)
          atTop (𝓝 y₀) := by
    intro p hp hs
    obtain ⟨y₀, hy₀, hc₀⟩ := hL p hp hs
    refine ⟨y₀, hy₀, fun x hx => ?_⟩
    have hJ : Tendsto (fun z : ℕ × F.T => Rm F (fun k => a (φ k)) (fun k => c (φ k))
        (fun k => e (φ k)) z.1 z.2) (Lf F (fun k => a (φ k)) p) (𝓝 y₀) := by
      refine tendsto_of_full F b (fun k => a (φ k)) haφ _ hp fun y hy hyp => ?_
      set x' : ∀ k, (F.obj (a (φ k))).val.curve.C :=
        fun k => (F.realise (a (φ k))).symm ⟨y k, hy k⟩ with hx'
      have hxy : ∀ k, (F.realise (a (φ k)) (x' k)).val = y k := fun k => by
        simp only [hx', Homeomorph.apply_symm_apply]
      have h1 := hc₀ x' (hyp.congr fun k => (hxy k).symm)
      refine h1.congr fun k => ?_
      rw [← hxy k]
      exact (Rm_realise F (fun k => a (φ k)) (fun k => c (φ k)) (fun k => e (φ k)) k (x' k)).symm
    have ht : Tendsto (fun k => (ψ k, (F.realise (a (φ (ψ k))) (x k)).val)) atTop
        (Lf F (fun k => a (φ k)) p) :=
      tendsto_Lf F ψ _ hψ.tendsto_atTop hx
        (Eventually.of_forall fun k => (F.realise (a (φ (ψ k))) (x k)).property)
    exact (hJ.comp ht).congr fun k =>
      Rm_realise F (fun k => a (φ k)) (fun k => c (φ k)) (fun k => e (φ k)) (ψ k) (x k)
  let f : F.T → F.T := fun p =>
    if h : F.F.proj p = b ∧ p ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)
    then Classical.choose (hfull p h.1 h.2) else p
  let f' : F.T → F.T := fun p =>
    if h : F.F.proj p = b ∧ p ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)
    then Classical.choose (hL' p h.1 h.2) else p
  have hf : ∀ p : F.T, F.F.proj p = b →
      p ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
      F.F.proj (f p) = b ∧ ∀ x : ∀ k, (F.obj (a (φ (ψ k)))).val.curve.C,
        Tendsto (fun k => (F.realise (a (φ (ψ k))) (x k)).val) atTop (𝓝 p) →
        Tendsto (fun k => (F.realise (c (φ (ψ k))) ((e (φ (ψ k))).hom (x k))).val)
          atTop (𝓝 (f p)) := by
    intro p hp hs
    have h : f p = Classical.choose (hfull p hp hs) := dif_pos ⟨hp, hs⟩
    rw [h]
    exact Classical.choose_spec (hfull p hp hs)
  have hf' : ∀ p : F.T, F.F.proj p = b →
      p ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
      F.F.proj (f' p) = b ∧ ∀ y : ∀ k, (F.obj (c (φ (ψ k)))).val.curve.C,
        Tendsto (fun k => (F.realise (c (φ (ψ k))) (y k)).val) atTop (𝓝 p) →
        Tendsto (fun k => (F.realise (a (φ (ψ k))) ((e (φ (ψ k))).hom.symm (y k))).val)
          atTop (𝓝 (f' p)) := by
    intro p hp hs
    have h : f' p = Classical.choose (hL' p hp hs) := dif_pos ⟨hp, hs⟩
    rw [h]
    exact Classical.choose_spec (hL' p hp hs)
  refine ⟨fun k => φ (ψ k), hφ.comp hψ, fun z₀ hz₀ hs => ?_⟩
  exact ⟨f z₀, (hf z₀ hz₀ hs).1,
    Core.limit_smooth g n hg F b (fun k => a (φ (ψ k))) (fun k => c (φ (ψ k))) ha' hc'
      (fun k => e (φ (ψ k))) f hf f' hf' z₀ hz₀ hs,
    (hf z₀ hz₀ hs).2⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse
