import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.SmoothSection

/-! Solve the simultaneous node equations over an arbitrary family. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinNonlinear.Solver
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Smoothing
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)

theorem near_hol {m : ℕ} (φ : (Fin m → ℂ) → F.B)
    (hφ : ContMDiffAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, BaseModel g n) ω φ 0) :
    ∀ᶠ t in 𝓝 0, ContMDiffAt 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, BaseModel g n) ω φ t := by
  let p := φ 0
  let E := extChartAt 𝓘(ℂ, BaseModel g n) p
  have hh : ContDiffAt ℂ ω (E ∘ φ) 0 :=
    contMDiffAt_iff_contDiffAt.mp (contMDiffAt_iff_target.mp hφ).2
  have ho : ∀ᶠ t in 𝓝 0, φ t ∈ (chartAt (BaseModel g n) p).source :=
    hφ.continuousAt ((chartAt (BaseModel g n) p).open_source.mem_nhds (mem_chart_source _ p))
  filter_upwards [hh.eventually (by simp),eventually_eventually_nhds.mpr ho] with t ht ht'
  have hm := mem_of_mem_nhds ht'
  have ha : E (φ t) ∈ E.target := E.map_source (by simpa [E,extChartAt_source] using hm)
  have htarget : IsOpen E.target := by
    simpa [E,extChartAt_target] using
      (chartAt (BaseModel g n) p).open_target
  have hi : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω E.symm (E (φ t)) :=
    (contMDiffOn_extChartAt_symm (n := ω) p).contMDiffAt (htarget.mem_nhds ha)
  apply (hi.comp t ht.contMDiffAt).congr_of_eventuallyEq
  filter_upwards [ht'] with s hs
  exact (E.left_inv (by simpa [E,extChartAt_source] using hs)).symm

theorem match_base (hg : stableRange g n) (hks : KSInjective F b)
    (Q : CurveFamilyData g n) (c : Q.B) {U : Set Q.B} (hU : IsOpen U) (hc : c ∈ U)
    (τ : Fin D.δ → Q.B → ℂ)
    (hτ : ∀ j, ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) ω (τ j) U)
    (h0 : ∀ j, τ j c = 0) :
    ∃ (f : Q.B → F.B) (V : Set Q.B), IsOpen V ∧ c ∈ V ∧ V ⊆ U ∧
      ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω f V ∧ f c = b ∧
      MapsTo f V D.Vn ∧ ∀ j, ∀ t ∈ V, D.τ j (f t) = τ j t := by
  obtain ⟨φ,hφ,hφ',hmatch⟩ := slice D hg hks
  let T : Q.B → (Fin D.δ → ℂ) := fun t j => τ j t
  have ht : T c = 0 := funext h0
  have hT : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, Fin D.δ → ℂ) ω T c := by
    rw [contMDiffAt_pi_space]
    exact fun i => (hτ i).contMDiffAt (hU.mem_nhds hc)
  let f := φ ∘ T
  have hfc : f c = b := by simp [f,ht,hφ]
  have hf : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω f c :=
    (show ContMDiffAt 𝓘(ℂ, Fin D.δ → ℂ) 𝓘(ℂ, BaseModel g n) ω φ (T c) by rwa [ht]).comp c hT
  have hlim := hT.continuousAt.tendsto
  rw [ht] at hlim
  have hv : D.Vn ∈ 𝓝 (f c) := by rw [hfc]; exact D.hVn.mem_nhds D.hbVn
  have he : ∀ᶠ t in 𝓝 c, ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω f t := by
    filter_upwards [hU.mem_nhds hc,hlim.eventually (near_hol (F := F) φ hφ')] with t hu hh
    have hT' : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, Fin D.δ → ℂ) ω T t :=
      contMDiffAt_pi_space.mpr (fun i => (hτ i).contMDiffAt (hU.mem_nhds hu))
    exact hh.comp t hT'
  obtain ⟨V,hV,ho,hc'⟩ := mem_nhds_iff.mp
    ((he.and (hlim.eventually hmatch)).and
      ((eventually_mem_set.mpr (hU.mem_nhds hc)).and (eventually_mem_set.mpr (hf.continuousAt hv))))
  exact ⟨f,V,ho,hc',fun _ h => (hV h).2.1,fun _ h => (hV h).1.1.contMDiffWithinAt,
    hfc,fun _ h => (hV h).2.2,fun j _ h => (hV h).1.2.1 j⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Smoothing
