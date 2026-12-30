import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Exceptional

/-! Analytic coordinates of a blowup, with the old model retained. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.AN.RiemannSphere
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Blowup

variable {E X H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold 𝓘(ℂ,H) ω X] {A : Window X}

structure AnalyticFrame (A : Window X) (E H : Type)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup H] [NormedSpace ℂ H]
    [ChartedSpace H X] extends Frame A E where
  change : Plane E ≃L[ℂ] H
  chart : ContMDiffOn 𝓘(ℂ,H) 𝓘(ℂ,Plane E) ω φ φ.source
  unchart : ContMDiffOn 𝓘(ℂ,Plane E) 𝓘(ℂ,H) ω φ.symm φ.target

theorem sphere_hol (j : Bool) {s : RiemannSphere} (h : s ∈ (sphere j).source) :
    ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (sphere j) s :=
  (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (sphere_atlas j))).contMDiffAt
    ((sphere j).open_source.mem_nhds h)

theorem sphere_inv (j : Bool) : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (sphere j).symm := fun z =>
  (contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (sphere_atlas j))).contMDiffAt
    ((sphere j).open_target.mem_nhds (sphere_target j z))

theorem decode_hol (j : Bool) : ContDiff ℂ ω (decode (E := E) j) := by
  have hf : ContDiff ℂ ω (fun p : Plane E => p.1) := contDiff_fst
  have hx : ContDiff ℂ ω (fun p : Plane E => p.2.1) := contDiff_snd.fst
  have hy : ContDiff ℂ ω (fun p : Plane E => p.2.2) := contDiff_snd.snd
  cases j
  · exact hf.prod ((hy.mul hx).prod hx)
  · exact hf.prod (hx.prod (hy.mul hx))

variable {D M : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [TopologicalSpace M]
  [ChartedSpace D M] {x : M}

theorem pair_at {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : M → E} {g : M → F}
    (hf : ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,E) ω f x) (hg : ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,F) ω g x) :
    ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,E × F) ω (fun y => (f y,g y)) x := by
  rw [contMDiffAt_iff] at hf hg ⊢
  exact ⟨hf.1.prod_mk_nhds hg.1,hf.2.prod hg.2⟩

theorem divide_at {f g : M → ℂ} (hf : ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ω f x)
    (hg : ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ω g x) (h : g x ≠ 0) :
    ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ω (fun y => f y / g y) x := by
  have hc : ContDiffAt ℂ ω (fun p : ℂ × ℂ => p.1 / p.2) (f x,g x) :=
    contDiff_fst.contDiffAt.div contDiff_snd.contDiffAt h
  exact (contMDiffAt_iff_contDiffAt.mpr hc).comp x (pair_at hf hg)

def good (A : Window X) (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H]
    [ChartedSpace H X] (u : M → A.T) (x : M) : Prop :=
  ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,H) ω (A.down ∘ u) x ∧
    (A.down (u x) ∈ A.inner → ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ω (A.line ∘ u) x)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Blowup
