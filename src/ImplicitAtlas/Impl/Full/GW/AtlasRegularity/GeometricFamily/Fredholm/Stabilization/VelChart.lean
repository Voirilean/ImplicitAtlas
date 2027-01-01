import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.VelNode
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.TangentChart
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Points.CoreFieldReg
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist.FieldReg

/-!
# Regularity of `velDir` on the regular locus of ordinary cover charts

Establishes chart formulas for `g.tube.exp` (`expChart_deriv_formula`) and `g.tube.pt`
(`contDiffAt_pt_triple`), and proves `velDir_contDiffOn_reg`: `H.source (velDir ξ ξ' e) i' j`
is `C¹` on `H.core i' \ nodeSet H i' e`.
-/

noncomputable section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Points
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
open Set Filter Topology Metric

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization

section VelChart

variable {I : Context} {g : G I} {w : W g} {p : g.D.P}
  {a : StableThickened I.J I.β (FinFam I.data I.B)}

local instance : FiniteDimensional ℝ I.V := I.J.ac.finite

private def t2Real : T2Space ℝ :=
  ⟨fun x y hxy => by
    refine ⟨Metric.ball x (|x - y| / 2), Metric.ball y (|x - y| / 2),
      Metric.isOpen_ball, Metric.isOpen_ball, ?_, ?_, ?_⟩
    · simp [Metric.mem_ball, abs_pos.mpr (sub_ne_zero.mpr hxy)]
    · simp [Metric.mem_ball, abs_pos.mpr (sub_ne_zero.mpr hxy)]
    · rw [Set.disjoint_left]
      intro z hzx hzy
      rw [Metric.mem_ball, Real.dist_eq] at hzx hzy
      have h1 : |x - y| ≤ |z - x| + |z - y| := by
        calc |x - y| = |(z - y) - (z - x)| := by ring_nf
          _ ≤ |z - y| + |z - x| := abs_sub _ _
          _ = |z - x| + |z - y| := add_comm _ _
      linarith⟩

/-- `(g.nodeFrame j).symm` as a continuous linear map `I.R →L[ℝ] I.V`. -/
def nodeFrameSymmCLM (g : G I) (j : Fin g.D.N) : I.R →L[ℝ] I.V := by
  letI : T2Space I.R := @Pi.t2Space _ (fun _ => ℝ) _ (fun _ => t2Real)
  exact LinearMap.toContinuousLinearMap (g.nodeFrame j).symm.toLinearMap

/-- Local chart expression for `g.tube.exp` between charts around `x₀` and `y_center`. -/
def expChart (g : G I) (x₀ y_center : I.X) (pv : I.V × I.V) : I.V :=
  letI := I.J.ac.manifold
  chartAt I.V y_center
    (g.tube.exp ((chartAt I.V x₀).symm pv.1)
      (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V x₀).symm pv.1 pv.2))

/-- Local chart expression for `mfderiv c₀ (g.tube.exp q v) (mfderiv (g.tube.exp q) v w)` via
the smooth partial derivative of `expChart g x₀ y_center`. -/
lemma expChart_deriv_formula (hg : g.Good) (x₀ y_center q : I.X) (v w : I.V)
    (hq_src : q ∈ (chartAt I.V x₀).source)
    (htv_src : (⟨q, v⟩ : I.TX) ∈ g.tube.source)
    (hexp_src : g.tube.exp q v ∈ (chartAt I.V y_center).source) :
    letI := I.J.ac.manifold
    ContDiffAt ℝ ∞ (expChart g x₀ y_center)
      (chartAt I.V x₀ q, mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V x₀) q v) ∧
    mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V y_center) (g.tube.exp q v)
      (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (g.tube.exp q) v w) =
    fderiv ℝ (expChart g x₀ y_center)
      (chartAt I.V x₀ q, mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V x₀) q v)
      (0, mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V x₀) q w) := by
  letI := I.J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, I.V) ∞ I.X := I.J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, I.V) 1 I.X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  let c₀ := chartAt I.V y_center
  let c₁ := chartAt I.V x₀
  let Lc₁ : I.V →L[ℝ] I.V := mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ q
  set p₀ : I.V × I.V := (c₁ q, Lc₁ v)
  let t₀ : I.TX := ⟨x₀, (0 : I.V)⟩
  have hp₀_tgt : p₀ ∈ (extChartAt 𝓘(ℝ, I.V).tangent t₀).target :=
    (extChartAt_tangent_symm_val_and_mem x₀ (c₁.map_source hq_src) _).1
  have hsymm_eq : ∀ pv : I.V × I.V, pv.1 ∈ c₁.target →
      (extChartAt 𝓘(ℝ, I.V).tangent t₀).symm pv =
        ⟨c₁.symm pv.1, mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁.symm pv.1 pv.2⟩ := fun pv hpv =>
    extChartAt_tangent_symm_val x₀ hpv pv.2
  have hE_sm : ContDiffAt ℝ ∞ (expChart g x₀ y_center) p₀ := by
    have hsymm_cd : ContMDiffAt 𝓘(ℝ, I.V × I.V) 𝓘(ℝ, I.V).tangent ∞
        (extChartAt 𝓘(ℝ, I.V).tangent t₀).symm p₀ :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, I.V).tangent) (x := t₀)).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓘(ℝ, I.V).tangent) t₀).mem_nhds hp₀_tgt)
    have hsymm_p₀ : (extChartAt 𝓘(ℝ, I.V).tangent t₀).symm p₀ = ⟨q, v⟩ := by
      rw [hsymm_eq p₀ (c₁.map_source hq_src)]
      exact Bundle.TotalSpace.ext (c₁.left_inv hq_src)
        (heq_of_eq (mfderiv_chart_symm_comp_chart x₀ hq_src v))
    have hexp_cd : ContMDiffAt 𝓘(ℝ, I.V).tangent 𝓘(ℝ, I.V) ∞
        (fun t : I.TX => g.tube.exp t.1 t.2) ((extChartAt 𝓘(ℝ, I.V).tangent t₀).symm p₀) := by
      rw [hsymm_p₀]
      exact hg.2.2.2.1.2.2.1.contMDiffAt (hg.2.2.2.1.1.mem_nhds htv_src)
    have hc₀_cd : ContMDiffAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) ∞ c₀
        (g.tube.exp ((extChartAt 𝓘(ℝ, I.V).tangent t₀).symm p₀).1
          ((extChartAt 𝓘(ℝ, I.V).tangent t₀).symm p₀).2) := by
      rw [hsymm_p₀]
      exact (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, I.V)) (H := I.V) (x := y_center)).contMDiffAt
        (c₀.open_source.mem_nhds hexp_src)
    have hcomp := (hc₀_cd.comp p₀ (hexp_cd.comp p₀ hsymm_cd)).contDiffAt
    refine hcomp.congr_of_eventuallyEq ?_
    have hopen : IsOpen {pv : I.V × I.V | pv.1 ∈ c₁.target} :=
      c₁.open_target.preimage continuous_fst
    filter_upwards [hopen.mem_nhds (c₁.map_source hq_src)] with pv hpv
    simp only [Function.comp_apply, expChart]
    rw [hsymm_eq pv hpv]
  refine ⟨hE_sm, ?_⟩
  set w_c : I.V := Lc₁ w
  have hd_lhs : HasDerivAt (fun t : ℝ => c₀ (g.tube.exp q (v + t • w)))
      (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (g.tube.exp q v)
        (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (g.tube.exp q) v w)) 0 := by
    have hline : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) v).add ((hasDerivAt_id (0 : ℝ)).smul_const w)
    have hexp_at : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (g.tube.exp q) v := by
      have hsec : ContMDiffAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V).tangent ∞ (fun u : I.V => (⟨q, u⟩ : I.TX)) v := by
        have h1 : ContMDiffAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V × I.V) ∞
            (fun u : I.V => ((c₁ q : I.V), Lc₁ u)) v :=
          (contDiffAt_const.prod Lc₁.contDiff.contDiffAt).contMDiffAt
        have h2 : ContMDiffAt 𝓘(ℝ, I.V × I.V) 𝓘(ℝ, I.V).tangent ∞
            (extChartAt 𝓘(ℝ, I.V).tangent t₀).symm ((c₁ q : I.V), Lc₁ v) :=
          (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, I.V).tangent) (x := t₀)).contMDiffAt
            ((isOpen_extChartAt_target (I := 𝓘(ℝ, I.V).tangent) t₀).mem_nhds hp₀_tgt)
        refine (h2.comp v h1).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
        simp only [Function.comp_apply]
        rw [hsymm_eq (c₁ q, Lc₁ u) (c₁.map_source hq_src)]
        exact Bundle.TotalSpace.ext (c₁.left_inv hq_src).symm
          (heq_of_eq (mfderiv_chart_symm_comp_chart x₀ hq_src u).symm)
      exact ((hg.2.2.2.1.2.2.1.contMDiffAt (hg.2.2.2.1.1.mem_nhds htv_src)).comp v hsec).mdifferentiableAt
        (by simp)
    have hc₀_at : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (g.tube.exp q v) :=
      ((contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, I.V)) (H := I.V) (x := y_center)).contMDiffAt
        (c₀.open_source.mem_nhds hexp_src)).mdifferentiableAt (by simp)
    have hcomp_mf : HasMFDerivAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (c₀ ∘ g.tube.exp q) v
        ((mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (g.tube.exp q v)).comp
          (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (g.tube.exp q) v)) :=
      hc₀_at.hasMFDerivAt.comp v hexp_at.hasMFDerivAt
    have hfd : HasFDerivAt (c₀ ∘ g.tube.exp q)
        ((mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (g.tube.exp q v)).comp
          (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (g.tube.exp q) v)) (v + (0 : ℝ) • w) := by
      simpa using hasFDerivWithinAt_univ.mp (by simpa [modelWithCornersSelf_coe] using hcomp_mf.2)
    simpa [Function.comp_apply] using hfd.comp_hasDerivAt (0 : ℝ) hline
  have hd_rhs : HasDerivAt (fun t : ℝ => expChart g x₀ y_center (c₁ q, p₀.2 + t • w_c))
      (fderiv ℝ (expChart g x₀ y_center) p₀ (0, w_c)) 0 := by
    have hline : HasDerivAt (fun t : ℝ => (c₁ q, p₀.2 + t • w_c)) (0, w_c) 0 := by
      have h1 : HasDerivAt (fun _ : ℝ => c₁ q) (0 : I.V) 0 := hasDerivAt_const 0 (c₁ q)
      have h2 : HasDerivAt (fun t : ℝ => p₀.2 + t • w_c) w_c 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) p₀.2).add ((hasDerivAt_id (0 : ℝ)).smul_const w_c)
      exact h1.prod h2
    have hEd : HasFDerivAt (expChart g x₀ y_center) (fderiv ℝ (expChart g x₀ y_center) p₀)
        (c₁ q, p₀.2 + (0 : ℝ) • w_c) := by
      simpa [p₀] using (hE_sm.differentiableAt (by simp)).hasFDerivAt
    simpa [Function.comp_apply] using hEd.comp_hasDerivAt (0 : ℝ) hline
  have hfun_eq : (fun t : ℝ => c₀ (g.tube.exp q (v + t • w))) =
      (fun t : ℝ => expChart g x₀ y_center (c₁ q, p₀.2 + t • w_c)) := by
    funext t
    simp only [expChart, c₀, c₁, Lc₁, p₀, w_c, map_add, map_smul,
      (chartAt I.V x₀).left_inv hq_src]
    erw [mfderiv_chart_symm_comp_chart x₀ hq_src v, mfderiv_chart_symm_comp_chart x₀ hq_src w]
  rw [hfun_eq] at hd_lhs
  exact hd_lhs.unique hd_rhs

/-- Smoothness of parallel transport `g.tube.pt` as a function of `((x_src, v_src), x_dst)` in
local charts around `x_src` and `x_dst`. -/
lemma contDiffAt_pt_triple (hg : g.Good) (x_src x_dst q_src q_dst : I.X) (v_c : I.V)
    (hq_src : q_src ∈ (chartAt I.V x_src).source)
    (hq_dst : q_dst ∈ (chartAt I.V x_dst).source)
    (htgt : (q_src, q_dst) ∈ g.tube.target) :
    letI := I.J.ac.manifold
    ContDiffAt ℝ ∞ (fun t : (I.V × I.V) × I.V =>
        mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V x_dst) ((chartAt I.V x_dst).symm t.2)
          (g.tube.pt ((chartAt I.V x_src).symm t.1.1) ((chartAt I.V x_dst).symm t.2)
            (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V x_src).symm t.1.1 t.1.2)))
      ((chartAt I.V x_src q_src, v_c), chartAt I.V x_dst q_dst) := by
  letI := I.J.ac.manifold
  let c_src := chartAt I.V x_src
  let c_dst := chartAt I.V x_dst
  set t₀ : (I.V × I.V) × I.V := ((c_src q_src, v_c), c_dst q_dst)
  let s_in : (I.V × I.V) × I.V → I.TX := fun t =>
    (extChartAt 𝓘(ℝ, I.V).tangent (⟨x_src, 0⟩ : I.TX)).symm t.1
  have hmem_t : t₀.1 ∈ (extChartAt 𝓘(ℝ, I.V).tangent (⟨x_src, 0⟩ : I.TX)).target :=
    (extChartAt_tangent_symm_val_and_mem x_src (c_src.map_source hq_src) v_c).1
  have hs_in_md : ContMDiffAt 𝓘(ℝ, (I.V × I.V) × I.V) 𝓘(ℝ, I.V).tangent ∞ s_in t₀ :=
    ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, I.V).tangent)
        (x := (⟨x_src, 0⟩ : I.TX))).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓘(ℝ, I.V).tangent) _).mem_nhds hmem_t)).comp t₀
      contDiffAt_fst.contMDiffAt
  have hu_dst_md : ContMDiffAt 𝓘(ℝ, (I.V × I.V) × I.V) 𝓘(ℝ, I.V) ∞ (fun t => c_dst.symm t.2) t₀ :=
    ((contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, I.V)) (H := I.V) (x := x_dst)).contMDiffAt
      (c_dst.open_target.mem_nhds (c_dst.map_source hq_dst))).comp t₀ contDiffAt_snd.contMDiffAt
  have hpt_open : IsOpen {p : I.TX × I.X | (p.1.1, p.2) ∈ g.tube.target} :=
    hg.2.2.2.1.2.1.preimage
      ((FiberBundle.continuous_proj I.V (TangentSpace 𝓘(ℝ, I.V)) |>.comp continuous_fst).prod_mk
        continuous_snd)
  have hs_in_0 : s_in t₀ = ⟨q_src, mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c_src.symm (c_src q_src) v_c⟩ := by
    dsimp only [s_in, t₀]
    rw [extChartAt_tangent_symm_val x_src (c_src.map_source hq_src) v_c, c_src.left_inv hq_src]
  let s_out : (I.V × I.V) × I.V → I.TX := fun t => ⟨c_dst.symm t.2, g.tube.pt (s_in t).1 (c_dst.symm t.2) (s_in t).2⟩
  have hs_out_md : ContMDiffAt 𝓘(ℝ, (I.V × I.V) × I.V) 𝓘(ℝ, I.V).tangent ∞ s_out t₀ := by
    have h0_mem : (s_in t₀, c_dst.symm t₀.2) ∈ {p : I.TX × I.X | (p.1.1, p.2) ∈ g.tube.target} := by
      change ((s_in t₀).1, c_dst.symm t₀.2) ∈ g.tube.target
      rw [hs_in_0, c_dst.left_inv hq_dst]; exact htgt
    exact (hg.2.2.2.1.2.2.2.2.1.contMDiffAt (hpt_open.mem_nhds h0_mem)).comp t₀
      (hs_in_md.prod_mk hu_dst_md)
  have hs_out_src : s_out t₀ ∈ (chartAt (ModelProd I.V I.V) (⟨x_dst, 0⟩ : I.TX)).source := by
    rw [← extChartAt_source (I := 𝓘(ℝ, I.V).tangent)]
    rw [extChartAt_source]
    simp only [FiberBundle.chartedSpace_chartAt, PartialHomeomorph.trans_source,
      PartialHomeomorph.prod_source, PartialHomeomorph.refl_source, mem_inter_iff,
      mem_preimage, mem_prod, mem_univ, and_true]
    have hdst_eq : (s_out t₀).1 = q_dst := c_dst.left_inv hq_dst
    have htriv_mem : s_out t₀ ∈ (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x_dst).source := by
      rw [(trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x_dst).source_eq]
      change (s_out t₀).1 ∈ c_dst.source
      rw [hdst_eq]; exact hq_dst
    refine ⟨htriv_mem, ?_⟩
    change (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x_dst (s_out t₀)).1 ∈ c_dst.source
    rw [(trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x_dst).coe_fst htriv_mem, hdst_eq]
    exact hq_dst
  have hread_cd : ContDiffAt ℝ ∞
      (fun t => (extChartAt 𝓘(ℝ, I.V).tangent (⟨x_dst, 0⟩ : I.TX) (s_out t)).2) t₀ := by
    have h1 := ((contMDiffOn_extChartAt (I := 𝓘(ℝ, I.V).tangent)
        (x := (⟨x_dst, 0⟩ : I.TX))).contMDiffAt
        ((chartAt (ModelProd I.V I.V) (⟨x_dst, 0⟩ : I.TX)).open_source.mem_nhds hs_out_src)).comp t₀ hs_out_md
    exact contDiffAt_snd.comp t₀ h1.contDiffAt
  refine hread_cd.congr_of_eventuallyEq ?_
  have hopen1 : IsOpen {t : (I.V × I.V) × I.V | t.1.1 ∈ c_src.target} :=
    c_src.open_target.preimage (continuous_fst.comp continuous_fst)
  have hopen2 : IsOpen {t : (I.V × I.V) × I.V | t.2 ∈ c_dst.target} :=
    c_dst.open_target.preimage continuous_snd
  filter_upwards [hopen1.mem_nhds (c_src.map_source hq_src),
    hopen2.mem_nhds (c_dst.map_source hq_dst)] with t ht1 ht2
  have hs_eq : s_in t = ⟨c_src.symm t.1.1, mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c_src.symm t.1.1 t.1.2⟩ :=
    extChartAt_tangent_symm_val x_src ht1 t.1.2
  have hval := extChartAt_tangent_val x_dst (c_dst.map_target ht2) (g.tube.pt (s_in t).1 (c_dst.symm t.2) (s_in t).2)
  dsimp only [s_out]
  rw [hs_eq] at hval ⊢
  exact (congrArg Prod.snd hval).symm

/-- On the regular locus of an ordinary cover chart, the base curve `c₁ ∘ g.u p ∘ q_of` and the
chart-expressed tangent fields `mfderiv c₁ (w.fld p ξ)` and `mfderiv c₁ (w.fld p ξ')` are `C¹`. -/
lemma velChart_triple_contDiffAt (hg : g.Good) (hp : p ∈ g.D.Ω) (hw_sp : w.SpacesAt p)
    (ξ ξ' : (w.f p).X)
    (e : MarkedCurve.Iso a.val.domain
      (dropAux (n := I.n) (r := g.D.S.stab.ℓ) (g.D.S.P.obj (g.D.base p)).val))
    (H : Cover a.val) (i' : Fin H.count)
    {x₀ : PlaneCoord} (hx₀_core : x₀ ∈ H.core i') (hx₀_nnode : x₀ ∉ nodeSet (g := g) (p := p) H i' e) :
    letI := I.J.ac.manifold
    let z_of : PlaneCoord → g.D.Riem p := fun x => normIso (g := g) (p := p) e ((H.coord i').symm x)
    let q_of : PlaneCoord → g.D.C p := fun x => (g.D.norm p).ν (z_of x)
    let c₁ := chartAt I.V (g.u p (q_of x₀))
    ContDiffAt ℝ 1 (fun x => c₁ (g.u p (q_of x))) x₀ ∧
    ContDiffAt ℝ 1 (fun x => mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p (q_of x)) (w.fld p ξ (q_of x))) x₀ ∧
    ContDiffAt ℝ 1 (fun x => mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p (q_of x)) (w.fld p ξ' (q_of x))) x₀ := by
  letI := I.J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, I.V) ∞ I.X := I.J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, I.V) 1 I.X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ (g.D.Riem p) := (g.D.norm p).surface.smooth
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.val.domain.curve.N := a.val.domain.curve.surface.smooth
  have hreg₀ : ((g.D.norm p).ν (normIso (g := g) (p := p) e ((H.coord i').symm x₀))).val ∈ g.D.reg := by
    by_contra h; exact hx₀_nnode ⟨hx₀_core, h⟩
  let z_of : PlaneCoord → g.D.Riem p := fun x => normIso (g := g) (p := p) e ((H.coord i').symm x)
  let q_of : PlaneCoord → g.D.C p := fun x => (g.D.norm p).ν (z_of x)
  have hz_sm : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ z_of x₀ :=
    (contMDiff_normIso_real (g := g) (p := p) e _).comp x₀
      ((H.inv i').contMDiffAt ((H.coord i').open_target.mem_nhds ((H.compact i').2 (subset_closure hx₀_core))))
  let c₁ := chartAt I.V (g.u p (q_of x₀))
  have hgk6 : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  rcases regular_local_cover hg hp hreg₀ with ⟨i, ψ, hψ_d1, hψ_sm, hψ_eq⟩ | ⟨j, b, ψ, hb, hψ_val, hψ_sm, hψ_eq⟩
  ·
      let y_of : PlaneCoord → PlaneCoord := fun x => ψ (z_of x)
      have hy_sm : ContDiffAt ℝ ∞ y_of x₀ := (hψ_sm.comp x₀ hz_sm).contDiffAt
      have hq_ev : ∀ᶠ x in 𝓝 x₀, y_of x ∈ disk 1 ∧ q_of x = g.c.pos p i (y_of x) := by
        filter_upwards [hz_sm.continuousAt.eventually hψ_eq] with x ⟨hd1, hzeq⟩
        exact ⟨hd1, congrArg (g.D.norm p).ν hzeq.symm⟩
      have hbase_cd : ∀ ξ_a : (w.f p).X, ContDiffAt ℝ 1 (fun y => g.coreField p (w.fld p ξ_a) i y) (y_of x₀) := fun ξ_a => by
        obtain ⟨_, _, _, hc_sq, _, _⟩ := hw_sp.2.2.1 ξ_a
        exact ((compactSq_contDiffOn_three hgk6 (hc_sq i)).of_le (by norm_num)).contDiffAt
          (isOpen_ball.mem_nhds hψ_d1)
      have hframe_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V).tangent ∞
          (fun t : PlaneCoord × I.R => (⟨g.u 0 (g.c.pos 0 i t.1), (g.frame i t.1).symm t.2⟩ : I.TX))
          (disk 2 ×ˢ univ) := hg.2.2.2.2.1.2.1 i
      let t₀ : I.TX := ⟨g.u p (q_of x₀), (0 : I.V)⟩
      have hfield_cd : ∀ ξ_a : (w.f p).X,
          ContDiffAt ℝ 1 (fun x => (extChartAt 𝓘(ℝ, I.V).tangent t₀)
            (⟨g.u p (q_of x), w.fld p ξ_a (q_of x)⟩ : I.TX)) x₀ := fun ξ_a => by
        have hcomp_in : ContDiffAt ℝ 1 (fun x => (y_of x, g.coreField p (w.fld p ξ_a) i (y_of x))) x₀ :=
          (hy_sm.of_le (by simp)).prod ((hbase_cd ξ_a).comp x₀ (hy_sm.of_le (by simp)))
        have hy₀_d2 : y_of x₀ ∈ disk 2 := by simp only [disk, mem_ball_zero_iff] at hψ_d1 ⊢; linarith
        set pair₀ : PlaneCoord × I.R := (y_of x₀, g.coreField p (w.fld p ξ_a) i (y_of x₀))
        have hfr_at : ContMDiffAt 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V).tangent ∞
            (fun t : PlaneCoord × I.R => (⟨g.u 0 (g.c.pos 0 i t.1), (g.frame i t.1).symm t.2⟩ : I.TX))
            pair₀ :=
          hframe_sm.contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨hy₀_d2, trivial⟩)
        set tx₀ : I.TX := ⟨g.u 0 (g.c.pos 0 i (y_of x₀)),
            (g.frame i (y_of x₀)).symm (g.coreField p (w.fld p ξ_a) i (y_of x₀))⟩
        have hmem_t₀ : tx₀ ∈ (chartAt (ModelProd I.V I.V) t₀).source := by
          have h1 : tx₀.1 = g.u p (q_of x₀) := by
            change g.u 0 (g.c.pos 0 i (y_of x₀)) = g.u p (q_of x₀)
            rw [hq_ev.self_of_nhds.2, (hg.2.2.2.2.1.2.2 p hp).2.1 i (y_of x₀) hy₀_d2]
          simp only [FiberBundle.chartedSpace_chartAt, PartialHomeomorph.trans_source,
            PartialHomeomorph.prod_source, PartialHomeomorph.refl_source, mem_inter_iff,
            mem_preimage, mem_prod, mem_univ, and_true, t₀]
          have htriv_mem : tx₀ ∈ (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) (g.u p (q_of x₀))).source := by
            rw [(trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) (g.u p (q_of x₀))).source_eq]
            change tx₀.1 ∈ c₁.source
            rw [h1]; exact mem_chart_source I.V _
          refine ⟨htriv_mem, ?_⟩
          change (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) (g.u p (q_of x₀)) tx₀).1 ∈ c₁.source
          rw [(trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) (g.u p (q_of x₀))).coe_fst htriv_mem, h1]
          exact mem_chart_source I.V _
        have hchart_at : ContMDiffAt 𝓘(ℝ, I.V).tangent 𝓘(ℝ, I.V × I.V) ∞
            (extChartAt 𝓘(ℝ, I.V).tangent t₀) tx₀ :=
          (contMDiffOn_extChartAt (I := 𝓘(ℝ, I.V).tangent) (x := t₀)).contMDiffAt
            ((chartAt (ModelProd I.V I.V) t₀).open_source.mem_nhds hmem_t₀)
        have hcd := ((hchart_at.comp pair₀ hfr_at).contDiffAt.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp x₀ hcomp_in
        refine hcd.congr_of_eventuallyEq ?_
        filter_upwards [hq_ev] with x ⟨hxd1, hxq⟩
        have hxd2 : y_of x ∈ disk 2 := by simp only [disk, mem_ball_zero_iff] at hxd1 ⊢; linarith
        simp only [Function.comp_apply, G.coreField, LinearEquiv.symm_apply_apply]
        rw [hxq, (hg.2.2.2.2.1.2.2 p hp).2.1 i (y_of x) hxd2]
      have hu_src : ∀ᶠ x in 𝓝 x₀, g.u p (q_of x) ∈ c₁.source :=
        (((hg.2.2.2.2.1.2.2 p hp).1.continuous.continuousAt.comp hz_sm.continuousAt)).preimage_mem_nhds
          (c₁.open_source.mem_nhds (mem_chart_source I.V _))
      have h1_cd : ContDiffAt ℝ 1 (fun x => c₁ (g.u p (q_of x))) x₀ :=
        (contDiffAt_fst.comp x₀ (hfield_cd ξ)).congr_of_eventuallyEq <| by
          filter_upwards [hu_src] with x hx
          exact (congrArg Prod.fst (extChartAt_tangent_val (g.u p (q_of x₀)) hx (w.fld p ξ (q_of x)))).symm
      have h2_cd : ContDiffAt ℝ 1 (fun x => mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p (q_of x)) (w.fld p ξ (q_of x))) x₀ :=
        (contDiffAt_snd.comp x₀ (hfield_cd ξ)).congr_of_eventuallyEq <| by
          filter_upwards [hu_src] with x hx
          exact (congrArg Prod.snd (extChartAt_tangent_val (g.u p (q_of x₀)) hx (w.fld p ξ (q_of x)))).symm
      have h3_cd : ContDiffAt ℝ 1 (fun x => mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p (q_of x)) (w.fld p ξ' (q_of x))) x₀ :=
        (contDiffAt_snd.comp x₀ (hfield_cd ξ')).congr_of_eventuallyEq <| by
          filter_upwards [hu_src] with x hx
          exact (congrArg Prod.snd (extChartAt_tangent_val (g.u p (q_of x₀)) hx (w.fld p ξ' (q_of x)))).symm
      exact ⟨h1_cd, h2_cd, h3_cd⟩
  ·
      let y_of : PlaneCoord → PlaneCoord := fun x => ψ (z_of x)
      have hy_sm : ContDiffAt ℝ ∞ y_of x₀ := (hψ_sm.comp x₀ hz_sm).contDiffAt
      have hu_sm : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) ∞ (fun x => g.u p (q_of x)) x₀ :=
        ((hg.2.2.2.2.1.2.2 p hp).1 _).comp x₀ hz_sm
      have h1_cd : ContDiffAt ℝ 1 (fun x => c₁ (g.u p (q_of x))) x₀ :=
        (((contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, I.V)) (H := I.V) (x := g.u p (q_of x₀))).contMDiffAt
          (c₁.open_source.mem_nhds (mem_chart_source I.V _))).comp x₀ hu_sm).contDiffAt.of_le (by simp)
      have hq_ev : ∀ᶠ x in 𝓝 x₀, y_of x ∈ wide (p.1 j) ∧ q_of x = g.c.endPt p j b (y_of x) := by
        filter_upwards [hz_sm.continuousAt.eventually hψ_eq] with x ⟨hw, hzeq⟩
        exact ⟨hw, congrArg (g.D.norm p).ν hzeq.symm⟩
      have htgt_node : (g.node j, g.u p (q_of x₀)) ∈ g.tube.target := by
        have h1 := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b (y_of x₀) hψ_val
        have h2 := (hg.2.2.2.1.2.2.2.2.2.2.1 _ h1.2.1).1
        rwa [← h1.1, ← hq_ev.self_of_nhds.2] at h2
      let L_node : I.V →L[ℝ] I.V := mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V (g.node j)) (g.node j)
      let L_nf : I.R →L[ℝ] I.V := L_node.comp (nodeFrameSymmCLM g j)
      have hfield_cd : ∀ ξ_a : (w.f p).X,
          ContDiffAt ℝ 1 (fun x => mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p (q_of x)) (w.fld p ξ_a (q_of x))) x₀ := fun ξ_a => by
        have hnf_cd : ContDiffAt ℝ 1 (g.neckField p (w.fld p ξ_a) j b) (y_of x₀) :=
          (neckField_contDiffAt_valid hg hp (hw_sp.2.2.1 ξ_a) j b hb hψ_val).of_le
            (by exact_mod_cast (show 1 ≤ g.D.k - 2 by omega))
        have hv_cd : ContDiffAt ℝ 1 (fun x => L_nf (g.neckField p (w.fld p ξ_a) j b (y_of x))) x₀ :=
          L_nf.contDiff.contDiffAt.comp x₀ (hnf_cd.comp x₀ (hy_sm.of_le (by simp)))
        have hpt_at := contDiffAt_pt_triple hg (g.node j) (g.u p (q_of x₀)) (g.node j) (g.u p (q_of x₀))
          (L_nf (g.neckField p (w.fld p ξ_a) j b (y_of x₀)))
          (mem_chart_source I.V _) (mem_chart_source I.V _) htgt_node
        have hcomp := (hpt_at.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp x₀
          ((contDiffAt_const.prod hv_cd).prod h1_cd)
        have hu_src : ∀ᶠ x in 𝓝 x₀, g.u p (q_of x) ∈ c₁.source :=
          hu_sm.continuousAt.preimage_mem_nhds (c₁.open_source.mem_nhds (mem_chart_source I.V _))
        have hval_ev : ∀ᶠ x in 𝓝 x₀, (g.u p (q_of x), g.node j) ∈ g.tube.target :=
          (hu_sm.continuousAt.prod continuousAt_const).preimage_mem_nhds
            (hg.2.2.2.1.2.1.mem_nhds (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt_node).1)
        refine hcomp.congr_of_eventuallyEq ?_
        filter_upwards [hq_ev, hu_src, hval_ev] with x ⟨_, hxq⟩ hux_src hux_tgt
        have hux_inv : (chartAt I.V (g.u p (q_of x₀))).symm
            (chartAt I.V (g.u p (q_of x₀)) (g.u p (q_of x))) = g.u p (q_of x) :=
          (chartAt I.V (g.u p (q_of x₀))).left_inv hux_src
        have hnode_inv : (chartAt I.V (g.node j)).symm
            (chartAt I.V (g.node j) (g.node j)) = g.node j :=
          (chartAt I.V (g.node j)).left_inv (mem_chart_source I.V _)
        dsimp only [Function.comp_apply, L_nf, L_node, nodeFrameSymmCLM, c₁]
        rw [hux_inv, hnode_inv]
        simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
          LinearEquiv.coe_coe]
        congr 1
        rw [hxq]
        dsimp only [G.neckField, G.anchored]
        rw [LinearEquiv.symm_apply_apply]
        erw [mfderiv_chart_symm_comp_chart (g.node j) (mem_chart_source I.V _)]
        have hinv := ((hg.2.2.2.1.2.2.2.2.2.2.2 (g.u p (q_of x)) (g.node j) hux_tgt).2.2.2
          (w.fld p ξ_a (q_of x))).1
        rw [hxq] at hinv
        exact hinv.symm
      exact ⟨h1_cd, hfield_cd ξ, hfield_cd ξ'⟩

/-- `H.source (velDir ξ ξ' e) i' j` is `C¹` on the regular locus `H.core i' \ nodeSet H i' e`. -/
theorem velDir_contDiffOn_reg (hg : g.Good) (hp : p ∈ g.D.Ω) (hw_sp : w.SpacesAt p)
    {ξ : (w.f p).X} (hdom : ξ ∈ w.dom p) (ξ' : (w.f p).X)
    (e : MarkedCurve.Iso a.val.domain
      (dropAux (n := I.n) (r := g.D.S.stab.ℓ) (g.D.S.P.obj (g.D.base p)).val))
    (hmap : ∀ c, (w.tuple p ξ).map (g.D.S.P.realise (g.D.base p) (e.hom c)) = a.val.u c)
    (H : Cover a.val) (i' : Fin H.count) (j_dim : Fin H.dim) :
    ContDiffOn ℝ 1 (H.source (velDir (g := g) (p := p) ξ ξ' e) i' j_dim)
      (H.core i' \ nodeSet (g := g) (p := p) H i' e) := by
  letI := I.J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, I.V) ∞ I.X := I.J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, I.V) 1 I.X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ (g.D.Riem p) := (g.D.norm p).surface.smooth
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.val.domain.curve.N := a.val.domain.curve.surface.smooth
  intro x₀ ⟨hx₀_core, hx₀_nnode⟩
  let z_of : PlaneCoord → g.D.Riem p := fun x => normIso (g := g) (p := p) e ((H.coord i').symm x)
  let q_of : PlaneCoord → g.D.C p := fun x => (g.D.norm p).ν (z_of x)
  have hz_sm : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ z_of x₀ :=
    (contMDiff_normIso_real (g := g) (p := p) e _).comp x₀
      ((H.inv i').contMDiffAt ((H.coord i').open_target.mem_nhds ((H.compact i').2 (subset_closure hx₀_core))))
  let c₀ := chartAt I.V (H.center i')
  let c₁ := chartAt I.V (g.u p (q_of x₀))
  have htriple_cd := velChart_triple_contDiffAt hg hp hw_sp ξ ξ' e H i' hx₀_core hx₀_nnode
  have hE_at := (expChart_deriv_formula hg (g.u p (q_of x₀)) (H.center i') (g.u p (q_of x₀))
    (w.fld p ξ (q_of x₀)) (w.fld p ξ' (q_of x₀)) (mem_chart_source I.V _) (hdom.2.2.1 _)
    (by
      have hu_eq : g.tube.exp (g.u p (q_of x₀)) (w.fld p ξ (q_of x₀)) =
          a.val.u (a.val.domain.curve.ν ((H.coord i').symm x₀)) := by
        dsimp only [q_of, z_of]; rw [← hmap, normIso_ν]; rfl
      rw [hu_eq]; exact H.fits i' x₀ (subset_closure hx₀_core))).1
  have hfd_E : ContDiffAt ℝ 1 (fderiv ℝ (expChart g (g.u p (q_of x₀)) (H.center i')))
      (c₁ (g.u p (q_of x₀)), mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p (q_of x₀)) (w.fld p ξ (q_of x₀))) :=
    hE_at.fderiv_right (WithTop.coe_le_coe.mpr le_top)
  have hfull_cd : ContDiffAt ℝ 1 (fun x => H.frame (fderiv ℝ (expChart g (g.u p (q_of x₀)) (H.center i'))
      (c₁ (g.u p (q_of x)), mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p (q_of x)) (w.fld p ξ (q_of x)))
      (0, mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p (q_of x)) (w.fld p ξ' (q_of x)))) j_dim) x₀ :=
    ((ContinuousLinearMap.proj (R := ℝ) j_dim).comp H.frame.toContinuousLinearMap).contDiff.contDiffAt.comp x₀
      ((hfd_E.comp x₀ (htriple_cd.1.prod htriple_cd.2.1)).clm_apply (contDiffAt_const.prod htriple_cd.2.2))
  refine (hfull_cd.congr_of_eventuallyEq ?_).contDiffWithinAt
  have hu_src : ∀ᶠ x in 𝓝 x₀, g.u p (q_of x) ∈ c₁.source :=
    (((hg.2.2.2.2.1.2.2 p hp).1.continuous.continuousAt.comp hz_sm.continuousAt)).preimage_mem_nhds
      (c₁.open_source.mem_nhds (mem_chart_source I.V _))
  have hexp_src : ∀ᶠ x in 𝓝 x₀, g.tube.exp (g.u p (q_of x)) (w.fld p ξ (q_of x)) ∈ c₀.source := by
    filter_upwards [(H.isOpen i').mem_nhds hx₀_core] with x hx
    have hu_eq : g.tube.exp (g.u p (q_of x)) (w.fld p ξ (q_of x)) =
        a.val.u (a.val.domain.curve.ν ((H.coord i').symm x)) := by
      dsimp only [q_of, z_of]; rw [← hmap, normIso_ν]; rfl
    rw [hu_eq]; exact H.fits i' x (subset_closure hx)
  filter_upwards [hu_src, hexp_src] with x hux hexpx
  have hfm := (expChart_deriv_formula hg (g.u p (q_of x₀)) (H.center i') (g.u p (q_of x))
    (w.fld p ξ (q_of x)) (w.fld p ξ' (q_of x)) hux (hdom.2.2.1 _) hexpx).2
  have hq_norm : g.D.S.P.realise (g.D.base p) (e.hom (a.val.domain.curve.ν ((H.coord i').symm x))) = q_of x := by
    dsimp only [q_of, z_of]; exact (normIso_ν (g := g) (p := p) e ((H.coord i').symm x)).symm
  have hu_eq : a.val.u (a.val.domain.curve.ν ((H.coord i').symm x)) =
      g.tube.exp (g.u p (q_of x)) (w.fld p ξ (q_of x)) := by
    rw [← hmap, hq_norm]; rfl
  dsimp only [Cover.source, Cover.components, velDir]
  rw [hq_norm, hu_eq, hfm]

end VelChart

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization
