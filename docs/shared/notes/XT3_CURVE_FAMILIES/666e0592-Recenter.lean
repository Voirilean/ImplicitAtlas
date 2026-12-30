import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Normalized
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.SmoothSection
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Uniform

/-! Using the original parameter space of a source family. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinLinear.SolveAux CousinNonlinear.Solver Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shrink
open Buffer Interpolation Higher
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)

variable (Q : CurveFamilyData g n) (c : Q.B)

def param (t : Q.B) := extChartAt 𝓘(ℂ, BaseModel g n) c t - extChartAt 𝓘(ℂ, BaseModel g n) c c

theorem param_zero : param Q c c = 0 := sub_self _

theorem param_near :
    ∀ᶠ t in 𝓝 c, ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω (param Q c) t ∧
      coord Q c (param Q c t) = t := by
  let K := extChartAt 𝓘(ℂ, BaseModel g n) c
  have ho : IsOpen K.source := by simpa [K,extChartAt_source] using (chartAt (BaseModel g n) c).open_source
  have hc : c ∈ K.source := by simp [K,extChartAt_source]
  filter_upwards [ho.mem_nhds hc] with t ht
  have hh : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω K K.source := by
    rw [show K.source = (chartAt (BaseModel g n) c).source by simp [K,extChartAt_source]]
    exact contMDiffOn_extChartAt
  refine ⟨(hh.contMDiffAt (ho.mem_nhds ht)).sub contMDiffAt_const,?_⟩
  rw [coord,param,sub_add_cancel]
  exact K.left_inv ht

theorem param_tendsto : Tendsto (param Q c) (𝓝 c) (𝓝 0) := by
  simpa only [param_zero] using (param_near Q c).self_of_nhds.1.continuousAt.tendsto

theorem along_param {E : Type*} [TopologicalSpace E] (z : E) :
    Tendsto (fun p : E × Q.B => (p.1,param Q c p.2)) (𝓝 (z,c)) (𝓝 (z,0)) :=
  continuousAt_fst.tendsto.prod_mk_nhds ((param_tendsto Q c).comp continuousAt_snd.tendsto)

def baseMap (a : BaseModel g n → BaseModel g n) (t : Q.B) :=
  Smoothing.base D (a (param Q c t))

theorem base_centre {a : BaseModel g n → BaseModel g n} (h0 : a 0 = 0) : baseMap D Q c a c = b := by
  rw [baseMap,param_zero,h0,Smoothing.base_zero]

theorem base_near {a : BaseModel g n → BaseModel g n} (ha : AnalyticAt ℂ a 0) (h0 : a 0 = 0) :
    ∀ᶠ t in 𝓝 c, ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω (baseMap D Q c a) t ∧
      baseMap D Q c a t ∈ D.V ∩ D.Vn := by
  have hc : Tendsto (fun t => a (param Q c t)) (𝓝 c) (𝓝 0) := by
    simpa only [h0] using ha.continuousAt.tendsto.comp (param_tendsto Q c)
  have ht : Tendsto (baseMap D Q c a) (𝓝 c) (𝓝 b) := by
    simpa only [Smoothing.base_zero] using (Smoothing.base_hol D).continuousAt.tendsto.comp hc
  have hs : D.s0 ∈ (chartAt (BaseModel g n) b).target :=
    (chartAt (BaseModel g n) b).map_source (mem_chart_source _ b)
  have hd : Tendsto (fun t => D.s0 + a (param Q c t)) (𝓝 c) (𝓝 D.s0) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := D.s0)).add hc
  have ho := (chartAt (BaseModel g n) b).open_target
  filter_upwards [param_near Q c,(param_tendsto Q c).eventually ha.eventually_analyticAt,
    hd (ho.mem_nhds hs),ht ((D.hV.inter D.hVn).mem_nhds ⟨D.hbV,D.hbVn⟩)] with t hp hv hx hm
  have hbase : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω
      (fun t => D.s0 + a (param Q c t)) t :=
    contMDiffAt_const.add ((contMDiffAt_iff_contDiffAt.mpr hv.contDiffAt).comp t hp.1)
  have hz : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω
      (chartAt (BaseModel g n) b).symm (D.s0 + a (param Q c t)) :=
    (contMDiffOn_chartAt_symm (F := F) (b := b)).contMDiffAt (ho.mem_nhds hx)
  exact ⟨hz.comp (f := fun t => D.s0 + a (param Q c t)) t hbase,hm⟩

def smoothMap (U : ℂ × BaseModel g n → ℂ) (z : ℂ) (t : Q.B) := U (z,param Q c t)

theorem smooth_near {R : ℝ} (hr : 3/4 < R) {U : ℂ × BaseModel g n → ℂ}
    (hu : ∀ z ∈ ball (0 : ℂ) R, AnalyticAt ℂ U (z,0) ∧ U (z,0) = z) :
    ∀ᶠ t in 𝓝 c, ∀ z ∈ ball (0 : ℂ) (3/4),
      ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, ℂ) ω
        (fun p : ℂ × Q.B => smoothMap Q c U p.1 p.2) (z,t) ∧
      smoothMap Q c U z t ∈ ball (0 : ℂ) 1 := by
  suffices h : ∀ᶠ t in 𝓝 c, ∀ z ∈ closedBall (0 : ℂ) (3/4),
      ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, ℂ) ω
        (fun p : ℂ × Q.B => smoothMap Q c U p.1 p.2) (z,t) ∧
      smoothMap Q c U z t ∈ ball (0 : ℂ) 1 from
    h.mono fun _ h _ hz => h _ (ball_subset_closedBall hz)
  apply uniform (isCompact_closedBall _ _)
  intro z hz
  obtain ⟨ha,he⟩ := hu z (closedBall_subset_ball hr hz)
  have hm : U (z,0) ∈ ball (0 : ℂ) 1 := by rw [he];exact closedBall_subset_ball (by norm_num) hz
  filter_upwards [(along_param Q c z).eventually ha.eventually_analyticAt,
    (along_param Q c z) (ha.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hm)),
    (show ContinuousAt Prod.snd (z,c) from continuousAt_snd).eventually (param_near Q c)] with p hp hq ht
  exact ⟨hp.contDiffAt.contMDiffAt.comp p
    (contMDiffAt_fst.prod_mk_space (ht.1.comp p contMDiffAt_snd)),hq⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shrink
