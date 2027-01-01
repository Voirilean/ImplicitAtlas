import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift.NodeDerivAux
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Neck

/-!
# Chart Residual Identity Near an Unsmoothed Node

On a punctured neighborhood of an unsmoothed node (inside `g.c.middle p 1`, where `pullback_zero`
kills `g.D.S.lam.pullback`), identifies `mfderiv χ (nodeBaseX B b y) (w.form p ((w.f p).F (s • x)) zz d₀)`
for small `s` with the chart-coordinate parallel transport of the Cauchy-Riemann residual of `nodeExpUf`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartPDE
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Neck

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift

variable {I : Context}

/-- For small `s`, the chart-coordinate image of `w.form p ((w.f p).F (s • x))` at `y ∈ U` agrees
with `nodeChartPT` applied to the Cauchy-Riemann residual of `nodeExpUf B x b x₀ (s, ·)`. -/
lemma nodeResidual_eq_rhs {g : G I} {w : W g} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (heq : w.EquationAt p)
    {r_emb : ℝ} (hr_emb : 0 < r_emb) (hdom_ball : ∀ ξ : (w.f p).X, ‖ξ‖ ≤ r_emb → ξ ∈ w.dom p)
    (B : BundleData I g p) (hsm : FrameSmooth B) (x : (w.f p).X)
    (b : B.A) (x₀ : I.X) {U : Set PlaneCoord} (hU : IsOpen U) (hUt : U ⊆ (B.bundle.S.chart b).target)
    (hx₀ : letI := I.J.ac.manifold; ∀ y' ∈ U, nodeBaseX B b y' ∈ (chartAt I.V x₀).source)
    {y : PlaneCoord} (hy : y ∈ U)
    (hreg : (point g p ((B.bundle.S.chart b).symm y)).val ∈ g.D.reg)
    (hmid : point g p ((B.bundle.S.chart b).symm y) ∈ g.c.middle p 1)
    (hc2 : ContDiffAt ℝ 2 (coordField g w p B x b) y) :
    letI := I.J.ac.manifold
    let χ := chartAt I.V x₀
    let zN := (B.bundle.S.chart b).symm y
    let zz := toRiem g p zN
    let d₀ : ℂ := mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ)
      (fun u' => toRiem g p ((B.bundle.S.chart b).symm u')) y (planeDir 0)
    let Uf := nodeExpUf B x b x₀
    let res : ℝ → I.V := fun s =>
      (1 / 2 : ℝ) • (fderiv ℝ (fun y' => Uf (s, y')) y (planeDir 0) +
        chartJ I.J χ (Uf (s, y)) (fderiv ℝ (fun y' => Uf (s, y')) y (planeDir 1)))
    (fun s : ℝ => (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (nodeBaseX B b y) : I.V →L[ℝ] I.V)
      (w.form p ((w.f p).F (s • x)) zz d₀)) =ᶠ[𝓝 0]
      fun s => nodeChartPT g x₀ (nodeUh B b x₀ y) (Uf (s, y)) (res s) := by
  letI := I.J.ac.manifold
  haveI : FiniteDimensional ℝ I.V := I.J.ac.finite
  let χ := chartAt I.V x₀
  let H := nodeExpH B x b
  let Uf := nodeExpUf B x b x₀
  let Jc := chartJ I.J χ
  let φ_chart : PlaneCoord → g.D.Riem p := fun u' => toRiem g p ((B.bundle.S.chart b).symm u')
  set zN := (B.bundle.S.chart b).symm y
  set zz := toRiem g p zN
  set d₀ : ℂ := mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) φ_chart y (planeDir 0)
  let dχ_y : I.V →L[ℝ] I.V := mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (nodeBaseX B b y)
  let res : ℝ → I.V := fun s =>
    (1 / 2 : ℝ) • (fderiv ℝ (fun y' => Uf (s, y')) y (planeDir 0) +
      Jc (Uf (s, y)) (fderiv ℝ (fun y' => Uf (s, y')) y (planeDir 1)))
  let rhs : ℝ → I.V := fun s => nodeChartPT g x₀ (nodeUh B b x₀ y) (Uf (s, y)) (res s)
  have hH_c2 := nodeExpH_contMDiffAt B x b x₀ hg hsm hU hUt hx₀ hy hc2
  have hH0 := nodeExpH_zero B x b hg
  have hUf_c2 := nodeExpUf_contDiffAt B x b x₀ hg hsm hU hUt hx₀ hy hc2
  have hsmall : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), ‖s • x‖ ≤ r_emb := by
    have hc : Continuous fun s : ℝ => ‖s • x‖ := (continuous_id.smul continuous_const).norm
    exact (hc.continuousAt.eventually_lt_const (by simpa using hr_emb)).mono fun _ h => h.le
  have hcs0 : ContinuousAt (fun s : ℝ => (s, y)) 0 := continuousAt_id.prod continuousAt_const
  have hH_src_2d : ∀ᶠ q : ℝ × PlaneCoord in 𝓝 (0, y), H q ∈ χ.source :=
    hH_c2.continuousAt.preimage_mem_nhds (χ.open_source.mem_nhds (by rw [hH0 y]; exact hx₀ y hy))
  have hH_src : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), H (s, y) ∈ χ.source := hcs0.eventually hH_src_2d
  have hUf_c2_ev : ∀ᶠ q : ℝ × PlaneCoord in 𝓝 (0, y), ContDiffAt ℝ 2 Uf q :=
    hUf_c2.eventually (by simp)
  have hH_slice_md : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ),
      MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) (fun y' => H (s, y')) y := by
    obtain ⟨t₁, ht₁, t₂, ht₂, hsub⟩ := mem_nhds_prod_iff.mp (hH_src_2d.and hUf_c2_ev)
    filter_upwards [ht₁] with s hs
    have hUs : ContDiffAt ℝ 2 (fun y' => Uf (s, y')) y :=
      ((hsub (Set.mk_mem_prod hs (mem_of_mem_nhds ht₂))).2).comp y
        (contDiffAt_const.prod contDiffAt_id)
    have hχs : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ.symm (Uf (s, y)) :=
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, I.V)) (x := x₀) (n := ∞)).mdifferentiableOn (by simp)).mdifferentiableAt
        (χ.open_target.mem_nhds (χ.map_source (hsub (Set.mk_mem_prod hs (mem_of_mem_nhds ht₂))).1))
    refine (hχs.comp y (hUs.contMDiffAt.mdifferentiableAt (by norm_num))).congr_of_eventuallyEq ?_
    filter_upwards [ht₂] with y' hy'
    exact (χ.left_inv (hsub (Set.mk_mem_prod hs hy')).1).symm
  filter_upwards [hsmall, hH_src, hH_slice_md] with s hs hHs hHmd
  obtain ⟨hx_pts, -, hRes⟩ := heq.1 (s • x) (hdom_ball (s • x) hs)
  have hR := hRes zz (by rwa [← point_eq_norm_nu]) d₀
  have hlam0 : g.D.S.lam.pullback (w.tuple p (s • x)).param (g.D.base p)
      (fun i => (w.pts p (s • x) i).val) (fun i => ⟨hx_pts i, (w.pts p (s • x) i).property⟩)
      zz ((w.tuple p (s • x)).map ((g.D.norm p).ν zz)) d₀ = 0 :=
    pullback_zero hg hp (by rwa [← point_eq_norm_nu])
  have hmap_eq : (w.tuple p (s • x)).map ((g.D.norm p).ν zz) = H (s, y) := by
    simp only [W.tuple, H, nodeExpH, nodeBaseX, fibMap_eq_u_point, map_smul, Pi.smul_apply,
      point_eq_norm_nu, zz, zN]
  rw [hR]
  simp only [gwResidual, antilinearPart, hlam0, add_zero, hmap_eq]
  let F_Riem : g.D.Riem p → I.X := fun z' => (w.tuple p (s • x)).map ((g.D.norm p).ν z')
  have hφ_md : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) φ_chart y :=
    ((toRiem_chart_symm_contMDiffOn B b).contMDiffAt
      ((B.bundle.S.isOpen_target b).mem_nhds (hUt hy))).mdifferentiableAt (by simp)
  have hcomp_eq : (fun y' => H (s, y')) = F_Riem ∘ φ_chart := by
    funext y'; simp only [Function.comp_apply, F_Riem, φ_chart, W.tuple, H, nodeExpH, nodeBaseX,
      fibMap_eq_u_point, point_eq_norm_nu, map_smul, Pi.smul_apply]
  have hFR_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) F_Riem zz := by
    let φ_inv : g.D.Riem p → PlaneCoord := fun z' =>
      B.bundle.S.chart b ((g.D.S.P.norm (g.D.base p)).symm z')
    have hns_sm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (g.D.S.P.norm (g.D.base p)).symm :=
      contMDiffOn_univ.mp (contMDiffOn_real_of_complex
        (g.D.S.P.norm (g.D.base p)).symm.contMDiff.contMDiffOn)
    have hinv_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) φ_inv zz := by
      have hch : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (B.bundle.S.chart b) zN :=
        (chart_contMDiffOn B b).contMDiffAt
          ((B.chart_holo b).1.mem_nhds ((B.bundle.S.chart b).map_target (hUt hy)))
      have hzz : (g.D.S.P.norm (g.D.base p)).symm zz = zN :=
        (g.D.S.P.norm (g.D.base p)).symm_apply_apply zN
      rw [← hzz] at hch
      exact (hch.comp zz hns_sm.contMDiffAt).mdifferentiableAt (by simp)
    have hopen : IsOpen ((g.D.S.P.norm (g.D.base p)).symm ⁻¹' (B.bundle.S.chart b).source) :=
      (B.chart_holo b).1.preimage hns_sm.continuous
    have hmem : zz ∈ (g.D.S.P.norm (g.D.base p)).symm ⁻¹' (B.bundle.S.chart b).source := by
      change (g.D.S.P.norm (g.D.base p)).symm (toRiem g p zN) ∈ (B.bundle.S.chart b).source
      dsimp only [toRiem]; rw [(g.D.S.P.norm (g.D.base p)).symm_apply_apply]
      exact (B.bundle.S.chart b).map_target (hUt hy)
    have hinv_zz : φ_inv zz = y := by
      simp only [φ_inv, zz, toRiem, (g.D.S.P.norm (g.D.base p)).symm_apply_apply, zN,
        (B.bundle.S.chart b).right_inv (hUt hy)]
    have hev : F_Riem =ᶠ[𝓝 zz] (fun y' => H (s, y')) ∘ φ_inv := by
      filter_upwards [hopen.mem_nhds hmem] with z' hz'
      rw [hcomp_eq]; simp only [Function.comp_apply, φ_chart, φ_inv, toRiem,
        (B.bundle.S.chart b).left_inv hz', (g.D.S.P.norm (g.D.base p)).apply_symm_apply]
    rw [← hinv_zz] at hHmd
    exact (hHmd.comp zz hinv_md).congr_of_eventuallyEq hev
  have hχHs_md : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (H (s, y)) :=
    ((contMDiffOn_chart (I := 𝓘(ℝ, I.V)) (x := x₀) (n := ∞)).mdifferentiableOn (by simp)).mdifferentiableAt
      (χ.open_source.mem_nhds hHs)
  have hχsHs_md : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ.symm (Uf (s, y)) :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ, I.V)) (x := x₀) (n := ∞)).mdifferentiableOn (by simp)).mdifferentiableAt
      (χ.open_target.mem_nhds (χ.map_source hHs))
  let dχHs : I.V →L[ℝ] I.V := mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (H (s, y))
  let dχsHs : I.V →L[ℝ] I.V := mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ.symm (Uf (s, y))
  have hderiv_dir : ∀ v : PlaneCoord,
      dχHs (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) F_Riem zz (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) φ_chart y v)) =
        fderiv ℝ (fun y' => Uf (s, y')) y v := fun v => by
    have h1 : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) (fun y' => H (s, y')) y =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) F_Riem zz).comp (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) φ_chart y) := by
      rw [hcomp_eq]; exact mfderiv_comp y hFR_md hφ_md
    have h2 : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) (fun y' => Uf (s, y')) y =
        (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (H (s, y))).comp
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) (fun y' => H (s, y')) y) :=
      mfderiv_comp y hχHs_md hHmd
    rw [← mfderiv_eq_fderiv, h2, h1]; rfl
  have hχ_id : dχsHs.comp dχHs = ContinuousLinearMap.id ℝ I.V := by
    have hev : (χ.symm ∘ χ) =ᶠ[𝓝 (H (s, y))] id :=
      Filter.eventually_of_mem (χ.open_source.mem_nhds hHs) fun q hq => χ.left_inv hq
    have h1 : mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) ((↑χ.symm : I.V → I.X) ∘ (↑χ : I.X → I.V)) (H (s, y)) =
        dχsHs.comp dχHs := mfderiv_comp (H (s, y)) hχsHs_md hχHs_md
    rw [hev.mfderiv_eq, mfderiv_id] at h1
    exact h1.symm
  have hj : (g.D.norm p).surface.j zz d₀ =
      mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) φ_chart y (planeDir 1) := (toRiem_chart_symm_holo B b (hUt hy)).symm
  let v0 : I.V := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) F_Riem zz d₀
  let v1 : I.V := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) F_Riem zz ((g.D.norm p).surface.j zz d₀)
  let Jv1 : I.V := I.J.ac.endo (H (s, y)) v1
  let vRes : I.V := (1 / 2 : ℝ) • (v0 + Jv1)
  let w1 : I.V := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) F_Riem zz
    (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) φ_chart y (planeDir 1))
  have hv1_eq : v1 = w1 := congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) F_Riem zz) hj
  have hJ_push : dχHs Jv1 = Jc (Uf (s, y)) (fderiv ℝ (fun y' => Uf (s, y')) y (planeDir 1)) := by
    have hid1 : dχsHs (dχHs w1) = w1 := congrArg (fun L : I.V →L[ℝ] I.V => L w1) hχ_id
    have hJ_pt : ∀ q' (hq' : q' = H (s, y)),
        (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ q') (I.J.ac.endo q' w1) =
          dχHs (I.J.ac.endo (H (s, y)) w1) := by rintro _ rfl; rfl
    have hJc_app : ∀ (q v : I.V), Jc q v =
        (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (χ.symm q))
          (I.J.ac.endo (χ.symm q) (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ.symm q v)) := fun _ _ => rfl
    calc dχHs Jv1
        = dχHs (I.J.ac.endo (H (s, y)) w1) :=
            congrArg (fun v : I.V => dχHs (I.J.ac.endo (H (s, y)) v)) hv1_eq
      _ = (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (χ.symm (Uf (s, y))))
            (I.J.ac.endo (χ.symm (Uf (s, y))) w1) := (hJ_pt _ (χ.left_inv hHs)).symm
      _ = (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (χ.symm (Uf (s, y))))
            (I.J.ac.endo (χ.symm (Uf (s, y))) (dχsHs (dχHs w1))) := by rw [hid1]
      _ = Jc (Uf (s, y)) (dχHs w1) := (hJc_app (Uf (s, y)) (dχHs w1)).symm
      _ = Jc (Uf (s, y)) (fderiv ℝ (fun y' => Uf (s, y')) y (planeDir 1)) := by
            rw [hderiv_dir (planeDir 1)]
  have hchi_res : dχHs vRes = res s :=
    ((dχHs.map_smul (1 / 2 : ℝ) (v0 + Jv1)).trans
      (congrArg ((1 / 2 : ℝ) • ·) (dχHs.map_add v0 Jv1))).trans
      (congrArg ((1 / 2 : ℝ) • ·) (congrArg₂ (· + ·) (hderiv_dir (planeDir 0)) hJ_push))
  have hpt_u : dχ_y (g.tube.pt (H (s, y)) (g.u p ((g.D.norm p).ν zz)) vRes) =
      dχ_y (g.tube.pt (H (s, y)) (nodeBaseX B b y) vRes) := by
    have h : ∀ q' (hq' : q' = nodeBaseX B b y),
        dχ_y (g.tube.pt (H (s, y)) q' vRes) =
        dχ_y (g.tube.pt (H (s, y)) (nodeBaseX B b y) vRes) := by rintro _ rfl; rfl
    exact h _ (fibMap_eq_u_norm_nu g p zN).symm
  have hid_res : dχsHs (dχHs vRes) = vRes := congrArg (fun L : I.V →L[ℝ] I.V => L vRes) hχ_id
  have hpt_rhs : ∀ q₁ q₂ (hq₁ : q₁ = H (s, y)) (hq₂ : q₂ = nodeBaseX B b y),
      (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ q₂) (g.tube.pt q₁ q₂ vRes) =
        dχ_y (g.tube.pt (H (s, y)) (nodeBaseX B b y) vRes) := by
    rintro _ _ rfl rfl; rfl
  have hPT_app : ∀ (p0 q0 v : I.V), nodeChartPT g x₀ p0 q0 v =
      (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (χ.symm p0))
        (g.tube.pt (χ.symm q0) (χ.symm p0) (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ.symm q0 v)) :=
    fun _ _ _ => rfl
  let Jv1_raw : I.V := I.J.ac.endo ((w.tuple p (s • x)).map ((g.D.norm p).ν zz)) v1
  have hJv1_eq : Jv1_raw = Jv1 := by
    have h : ∀ q' (hq' : q' = H (s, y)),
        (I.J.ac.endo q' v1 : I.V) = I.J.ac.endo (H (s, y)) v1 := by rintro _ rfl; rfl
    exact h _ hmap_eq
  have hvRes_eq : ((1 / 2 : ℝ) • (v0 + Jv1_raw)) = vRes :=
    congrArg (fun u : I.V => (1 / 2 : ℝ) • (v0 + u)) hJv1_eq
  have hgoal_vRes : dχ_y (g.tube.pt (H (s, y)) (g.u p ((g.D.norm p).ν zz)) vRes) = rhs s :=
    hpt_u.trans <|
      calc dχ_y (g.tube.pt (H (s, y)) (nodeBaseX B b y) vRes)
          = (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (χ.symm (nodeUh B b x₀ y)))
              (g.tube.pt (χ.symm (Uf (s, y))) (χ.symm (nodeUh B b x₀ y)) vRes) :=
            (hpt_rhs _ _ (χ.left_inv hHs) (χ.left_inv (hx₀ y hy))).symm
        _ = (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (χ.symm (nodeUh B b x₀ y)))
              (g.tube.pt (χ.symm (Uf (s, y))) (χ.symm (nodeUh B b x₀ y)) (dχsHs (dχHs vRes))) := by
            rw [hid_res]
        _ = (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (χ.symm (nodeUh B b x₀ y)))
              (g.tube.pt (χ.symm (Uf (s, y))) (χ.symm (nodeUh B b x₀ y)) (dχsHs (res s))) := by
            rw [hchi_res]
        _ = rhs s := (hPT_app (nodeUh B b x₀ y) (Uf (s, y)) (res s)).symm
  exact (congrArg (fun u : I.V => dχ_y (g.tube.pt (H (s, y)) (g.u p ((g.D.norm p).ν zz)) u)) hvRes_eq).trans
    hgoal_vRes

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift
end
