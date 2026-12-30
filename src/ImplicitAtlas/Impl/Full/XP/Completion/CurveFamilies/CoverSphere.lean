import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverPole
import ImplicitAtlas.Impl.Full.DM.RiemannDegreeOne.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Full.DM.Impl.Deformation.SchifferPoints
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M]

open ImplicitAtlas.Full.DM.Impl.RiemannDegreeOne
open ImplicitAtlas.Full.AN.RiemannSphere
open RiemannRoch
variable {p : M} {f : M → ℂ} {d : ℕ}

open Classical in
def toSphere (f : M → ℂ) (p x : M) : RiemannSphere :=
  if x = p then OnePoint.infty else OnePoint.some (f x)

omit [T2Space M] [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M] [TopologicalSpace M] [ChartedSpace ℂ M] in
theorem at_pole (f : M → ℂ) (p : M) : toSphere f p p = OnePoint.infty := by
  simp [toSphere]

omit [T2Space M] [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M] [TopologicalSpace M] [ChartedSpace ℂ M] in
theorem away {x : M} (h : x ≠ p) : toSphere f p x = OnePoint.some (f x) := by
  simp [toSphere,h]

omit [T2Space M] [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M] in
theorem pull_analytic (p : M) {k : ℂ → ℂ} (hk : AnalyticAt ℂ k (chartAt ℂ p p)) :
    ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (fun y => k (chartAt ℂ p y)) p := by
  refine contMDiffAt_of_rep ?_ ?_
  · exact ContinuousAt.comp (g := k) (f := chartAt ℂ p) hk.continuousAt
      ((chartAt ℂ p).continuousAt (mem_chart_source ℂ p))
  refine hk.congr ?_
  filter_upwards [(chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p)] with z hz
  simp [localRep,(chartAt ℂ p).right_inv hz]

omit [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M] in
theorem Pole.holomorphic (hf : Pole f p d) :
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (toSphere f p) := by
  intro x
  by_cases hx : x = p
  · subst x
    obtain ⟨u,hu,hu0,he⟩ := hf.2.1
    let c := chartAt ℂ p p
    let k : ℂ → ℂ := fun z => (z-c)^d / u z
    have hk : AnalyticAt ℂ k c :=
      ((analyticAt_id.sub analyticAt_const).pow d).div hu hu0
    have hc : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω RiemannSphere.chartInf.symm (k c) := by
      have ht := contMDiffOn_chart_symm (I := 𝓘(ℂ,ℂ)) (n := ω) (H := ℂ)
        (x := (OnePoint.infty : RiemannSphere))
      rw [chartAt_infty] at ht
      exact ht.contMDiffAt (by rw [chartInf_target];exact univ_mem)
    apply (hc.comp p (pull_analytic p hk)).congr_of_eventuallyEq
    have h0 := hf.1.ne'
    have hpt : toSphere f p p = RiemannSphere.chartInf.symm (k c) := by
      rw [at_pole,chartInf_symm_apply,inv_coe,if_pos (show k c = 0 by simp [k,zero_pow h0])]
    have hnear : ∀ᶠ y in 𝓝[≠] p, toSphere f p y =
        RiemannSphere.chartInf.symm (k (chartAt ℂ p y)) := by
      apply of_chart_punct
      filter_upwards [he,nhdsWithin_le_nhds (hu.continuousAt.eventually_ne hu0),
        eventually_symm_ne p,target_punct p] with z hz hzt hn ht
      have hkn : k z ≠ 0 := div_ne_zero (pow_ne_zero d hn.2) hzt
      rw [(chartAt ℂ p).right_inv ht,chartInf_symm_apply,inv_coe,if_neg hkn,away hn.1,hz,
        zpow_neg,zpow_natCast]
      unfold k c
      rw [inv_div,div_eq_mul_inv,mul_comm]
    filter_upwards [eventually_nhdsWithin_iff.mp hnear] with y hy
    by_cases h : y = p
    · subst y
      exact hpt
    exact hy h
  have hφ := pull_analytic x (hf.2.2 x hx)
  have hfy : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f x := by
    refine hφ.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with y hy
    rw [(chartAt ℂ x).left_inv hy]
  have hc : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω RiemannSphere.chart0.symm (f x) := by
    have ht := contMDiffOn_chart_symm (I := 𝓘(ℂ,ℂ)) (n := ω) (H := ℂ)
      (x := (OnePoint.some 0 : RiemannSphere))
    rw [chartAt_coe] at ht
    exact ht.contMDiffAt univ_mem
  refine (hc.comp x hfy).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
  exact away hy

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
