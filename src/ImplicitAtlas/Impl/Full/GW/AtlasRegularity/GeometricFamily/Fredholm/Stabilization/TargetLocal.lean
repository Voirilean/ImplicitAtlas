import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.TargetSmooth
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.TangentChart

/-!
# Local `C^{g.D.k - 1}` smoothness of `transportRaw` in target charts

Defines `transportRaw` (the parallel-transported ordinary `(0,1)`-form without the `g.D.reg`
cutoff), establishes a reusable chart-level smoothness lemma `contDiffAt_pt_chart` for parallel
transport along smooth curves, and proves `transportRaw_chart_contDiffAt`: pullback of
`transportRaw e (M.η y₀)` along any `C^∞` map `γ : E → g.D.Riem p` is `C^{g.D.k - 1}` in local
target charts, including at node preimages.
-/

noncomputable section

set_option maxHeartbeats 1500000

open scoped Manifold ContDiff Topology BigOperators
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.DM
open Set Filter Topology

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization

section TargetLocal

variable {I : Context} {g : G I} {w : W g} {p : g.D.P}
  {a : StableThickened I.J I.β (FinFam I.data I.B)}

/-- Parallel-transported `(0,1)`-form without the `g.D.reg` cutoff. Agrees with `transportForm`
on `g.D.reg` and stays smooth across node preimages. -/
def transportRaw
    (e : MarkedCurve.Iso a.val.domain
      (dropAux (n := I.n) (r := g.D.S.stab.ℓ) (g.D.S.P.obj (g.D.base p)).val))
    (η : ∀ z : a.val.domain.curve.N,
      TangentSpace 𝓘(ℝ, ℂ) z → TangentSpace 𝓘(ℝ, I.V) (a.val.u (a.val.domain.curve.ν z)))
    (z : g.D.Riem p) (v : ℂ) : I.V :=
  g.tube.pt (a.val.u (a.val.domain.curve.ν ((normIso (g := g) (p := p) e).symm z)))
    (g.u p ((g.D.norm p).ν z))
    (η ((normIso (g := g) (p := p) e).symm z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (normIso (g := g) (p := p) e).symm z v))

lemma transportForm_eq_raw_of_reg
    (e : MarkedCurve.Iso a.val.domain
      (dropAux (n := I.n) (r := g.D.S.stab.ℓ) (g.D.S.P.obj (g.D.base p)).val))
    (η : ∀ z : a.val.domain.curve.N,
      TangentSpace 𝓘(ℝ, ℂ) z → TangentSpace 𝓘(ℝ, I.V) (a.val.u (a.val.domain.curve.ν z)))
    {z : g.D.Riem p} (hreg : ((g.D.norm p).ν z).val ∈ g.D.reg) (v : ℂ) :
    transportForm (g := g) (p := p) e η z v = transportRaw (g := g) (p := p) e η z v := by
  classical
  simp only [transportForm, transportRaw, hreg, ↓reduceIte]

/-- Smoothness of parallel transport `g.tube.pt` read in local charts on `I.X`. -/
lemma contDiffAt_pt_chart {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hg : g.Good) {u_src u_dst : E → I.X} {x₀ : E} {x_src x_dst : I.X}
    (hu_src : letI := I.J.ac.manifold; ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, I.V) ∞ u_src x₀)
    (hu_dst : letI := I.J.ac.manifold; ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, I.V) ∞ u_dst x₀)
    (hsrc_c : u_src x₀ ∈ (chartAt I.V x_src).source)
    (hdst_c : u_dst x₀ ∈ (chartAt I.V x_dst).source)
    (htgt : (u_src x₀, u_dst x₀) ∈ g.tube.target) (v_const : I.V) :
    letI := I.J.ac.manifold
    ContDiffAt ℝ ∞
      (fun x => mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V x_dst) (u_dst x)
        (g.tube.pt (u_src x) (u_dst x)
          (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V x_src).symm
            (chartAt I.V x_src (u_src x)) v_const))) x₀ := by
  letI := I.J.ac.manifold
  let c_src := chartAt I.V x_src
  let c_dst := chartAt I.V x_dst
  have hq_src : ContDiffAt ℝ ∞ (fun x => c_src (u_src x)) x₀ :=
    ((contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, I.V)) (H := I.V) (x := x_src)).contMDiffAt
      (c_src.open_source.mem_nhds hsrc_c)).comp x₀ hu_src |>.contDiffAt
  let s_in : E → I.TX := fun x =>
    (extChartAt 𝓘(ℝ, I.V).tangent (⟨x_src, 0⟩ : I.TX)).symm (c_src (u_src x), v_const)
  have hmem_t : (c_src (u_src x₀), v_const) ∈
      (extChartAt 𝓘(ℝ, I.V).tangent (⟨x_src, 0⟩ : I.TX)).target :=
    (extChartAt_tangent_symm_val_and_mem x_src (c_src.map_source hsrc_c) v_const).1
  have hs_in_md : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, I.V).tangent ∞ s_in x₀ :=
    ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, I.V).tangent)
        (x := (⟨x_src, 0⟩ : I.TX))).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓘(ℝ, I.V).tangent) _).mem_nhds hmem_t)).comp x₀
      (hq_src.prod contDiffAt_const).contMDiffAt
  have hpt_open : IsOpen {t : I.TX × I.X | (t.1.1, t.2) ∈ g.tube.target} :=
    hg.2.2.2.1.2.1.preimage
      ((FiberBundle.continuous_proj I.V (TangentSpace 𝓘(ℝ, I.V)) |>.comp continuous_fst).prod_mk
        continuous_snd)
  have hs_in_0 : s_in x₀ = ⟨u_src x₀, mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c_src.symm (c_src (u_src x₀)) v_const⟩ := by
    dsimp only [s_in]
    rw [extChartAt_tangent_symm_val x_src (c_src.map_source hsrc_c) v_const, c_src.left_inv hsrc_c]
  let s_out : E → I.TX := fun x => ⟨u_dst x, g.tube.pt (s_in x).1 (u_dst x) (s_in x).2⟩
  have hs_out_md : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, I.V).tangent ∞ s_out x₀ := by
    have h0_mem : (s_in x₀, u_dst x₀) ∈ {t : I.TX × I.X | (t.1.1, t.2) ∈ g.tube.target} := by
      change ((s_in x₀).1, u_dst x₀) ∈ g.tube.target
      rw [hs_in_0]; exact htgt
    exact (hg.2.2.2.1.2.2.2.2.1.contMDiffAt (hpt_open.mem_nhds h0_mem)).comp x₀
      (hs_in_md.prod_mk hu_dst)
  have hs_out_src : s_out x₀ ∈ (chartAt (ModelProd I.V I.V) (⟨x_dst, 0⟩ : I.TX)).source := by
    simp only [FiberBundle.chartedSpace_chartAt, PartialHomeomorph.trans_source,
      PartialHomeomorph.prod_source, PartialHomeomorph.refl_source, mem_inter_iff,
      mem_preimage, mem_prod, mem_univ, and_true]
    refine ⟨hdst_c, ?_⟩
    change (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x_dst (s_out x₀)).1 ∈ c_dst.source
    rw [(trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x_dst).coe_fst
      (by rw [(trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x_dst).source_eq]; exact hdst_c)]
    exact hdst_c
  have hread_cd : ContDiffAt ℝ ∞
      (fun x => (extChartAt 𝓘(ℝ, I.V).tangent (⟨x_dst, 0⟩ : I.TX) (s_out x)).2) x₀ := by
    have h1 := ((contMDiffOn_extChartAt (I := 𝓘(ℝ, I.V).tangent)
        (x := (⟨x_dst, 0⟩ : I.TX))).contMDiffAt
        ((chartAt (ModelProd I.V I.V) (⟨x_dst, 0⟩ : I.TX)).open_source.mem_nhds hs_out_src)).comp
      x₀ hs_out_md
    exact contDiffAt_snd.comp x₀ (contMDiffAt_iff_contDiffAt.mp h1)
  refine hread_cd.congr_of_eventuallyEq ?_
  filter_upwards [hu_src.continuousAt.preimage_mem_nhds (c_src.open_source.mem_nhds hsrc_c),
    hu_dst.continuousAt.preimage_mem_nhds (c_dst.open_source.mem_nhds hdst_c)] with x hxa hxg
  have hsin : s_in x = ⟨u_src x, mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c_src.symm (c_src (u_src x)) v_const⟩ := by
    dsimp only [s_in]
    rw [extChartAt_tangent_symm_val x_src (c_src.map_source hxa) v_const, c_src.left_inv hxa]
  dsimp only [s_out]
  rw [hsin, extChartAt_tangent_val x_dst hxg]

/-- Pullback of `transportRaw e (M.η y₀)` along any `C^∞` map `γ : E → g.D.Riem p` is
`C^{g.D.k - 1}` at `x₀` in the local chart at `g.u p ((g.D.norm p).ν (γ x₀))`. -/
theorem transportRaw_chart_contDiffAt (hg : g.Good) (hp : p ∈ g.D.Ω)
    {ξ : (w.f p).X} (hdom : ξ ∈ w.dom p)
    (e : MarkedCurve.Iso a.val.domain
      (dropAux (n := I.n) (r := g.D.S.stab.ℓ) (g.D.S.P.obj (g.D.base p)).val))
    (hmap : ∀ c, (w.tuple p ξ).map (g.D.S.P.realise (g.D.base p) (e.hom c)) = a.val.u c)
    {k : ℕ} (M : Model a.val k 2) (hk : g.D.k + 2 ≤ k) (y₀ : M.Y)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {γ : E → g.D.Riem p} {x₀ : E}
    (hγ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ γ x₀) (v_dir : E) :
    letI := I.J.ac.manifold
    ContDiffAt ℝ ((g.D.k - 1 : ℕ) : WithTop ℕ∞)
      (fun x => mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V (g.u p ((g.D.norm p).ν (γ x₀))))
        (g.u p ((g.D.norm p).ν (γ x)))
        (transportRaw (g := g) (p := p) e (M.η y₀) (γ x)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) γ x v_dir))) x₀ := by
  letI := I.J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, I.V) 1 I.X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.val.domain.curve.N := a.val.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, ℂ) 1 a.val.domain.curve.N := IsManifold.of_le (n := ∞) (mod_cast le_top)
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ (g.D.Riem p) := (g.D.norm p).surface.smooth
  haveI : IsManifold 𝓘(ℝ, ℂ) 1 (g.D.Riem p) := IsManifold.of_le (n := ∞) (mod_cast le_top)
  have hg_k : 1 ≤ g.D.k := by have := hg.1.2.2.2.2.2.2.2.2.1; omega
  let Φ_inv := (normIso (g := g) (p := p) e).symm
  have hΦ_inv : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ_inv := contMDiff_normIso_symm_real (g := g) (p := p) e
  set w₀ : a.val.domain.curve.N := Φ_inv (γ x₀)
  obtain ⟨i', hw₀_src, hy₀_core⟩ := M.H.covers w₀
  let φ : E → PlaneCoord := fun x => M.H.coord i' (Φ_inv (γ x))
  have hψ_md : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x => Φ_inv (γ x)) x₀ :=
    (hΦ_inv.contMDiffAt).comp x₀ hγ
  have hφ_cd : ContDiffAt ℝ ∞ φ x₀ :=
    (((M.H.smooth i').contMDiffAt ((M.H.coord i').open_source.mem_nhds hw₀_src)).comp x₀ hψ_md).contDiffAt
  have hφ_core_nhds : ∀ᶠ x in 𝓝 x₀, φ x ∈ M.H.core i' :=
    hφ_cd.continuousAt.preimage_mem_nhds ((M.H.isOpen i').mem_nhds hy₀_core)
  have hψ_src_nhds : ∀ᶠ x in 𝓝 x₀, Φ_inv (γ x) ∈ (M.H.coord i').source :=
    hψ_md.continuousAt.preimage_mem_nhds ((M.H.coord i').open_source.mem_nhds hw₀_src)
  let c_src := chartAt I.V (M.H.center i')
  let x_tgt := g.u p ((g.D.norm p).ν (γ x₀))
  let c_tgt := chartAt I.V x_tgt
  let u_a : E → I.X := fun x => a.val.u (a.val.domain.curve.ν (Φ_inv (γ x)))
  let u_g : E → I.X := fun x => g.u p ((g.D.norm p).ν (γ x))
  have hu_a_md : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, I.V) ∞ u_a x₀ :=
    (a.val.smooth.contMDiffAt).comp x₀ hψ_md
  have hu_g_md : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, I.V) ∞ u_g x₀ :=
    ((hg.2.2.2.2.1.2.2 p hp).1.contMDiffAt).comp x₀ hγ
  have hu_a_c : u_a x₀ ∈ c_src.source := by
    have hfit := M.H.fits i' (φ x₀) (subset_closure hy₀_core)
    rwa [(M.H.coord i').left_inv hw₀_src] at hfit
  have hmem_tgt : (u_a x₀, u_g x₀) ∈ g.tube.target := by
    set q := (g.D.norm p).ν (γ x₀)
    have hu_eq : u_a x₀ = (w.tuple p ξ).map q := by
      dsimp only [u_a]
      rw [← hmap (a.val.domain.curve.ν (Φ_inv (γ x₀))), normIso_symm_ν (g := g) (p := p) e (γ x₀)]
    have ht1 : (u_g x₀, u_a x₀) ∈ g.tube.target := by
      rw [hu_eq]; exact (hg.2.2.2.1.2.2.2.2.2.2.1 _ (hdom.2.2.1 q)).1
    exact (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ ht1).1
  let B : Fin M.H.dim → E → I.V := fun r' x =>
    mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c_tgt (u_g x)
      (g.tube.pt (u_a x) (u_g x)
        (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c_src.symm (c_src (u_a x))
          (M.H.frame.symm (Pi.single r' (1 : ℝ)))))
  have hB_cd : ∀ r' : Fin M.H.dim, ContDiffAt ℝ ∞ (B r') x₀ := fun r' =>
    contDiffAt_pt_chart hg hu_a_md hu_g_md hu_a_c (mem_chart_source I.V x_tgt) hmem_tgt _
  let S : E → I.V := fun x =>
    ∑ d : Fin 2, ∑ r' : Fin M.H.dim,
      ((fderiv ℝ φ x v_dir d) * M.H.target (M.η y₀) d i' r' (φ x)) • B r' x
  have hle_inf : ((g.D.k - 1 : ℕ) : WithTop ℕ∞) ≤ ∞ :=
    WithTop.coe_le_coe.mpr (le_top : ((g.D.k - 1 : ℕ) : ℕ∞) ≤ ⊤)
  have hS_cd : ContDiffAt ℝ ((g.D.k - 1 : ℕ) : WithTop ℕ∞) S x₀ := by
    refine ContDiffAt.sum fun d _ => ContDiffAt.sum fun r' _ => ContDiffAt.smul ?_ ?_
    · have hfd : ContDiffAt ℝ ∞ (fun x => fderiv ℝ φ x v_dir d) x₀ :=
        ((EuclideanSpace.proj (𝕜 := ℝ) d).contDiff.contDiffAt).comp x₀
          ((hφ_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
      have htg_at : ContDiffAt ℝ ((g.D.k - 1 : ℕ) : WithTop ℕ∞)
          (M.H.target (M.η y₀) d i' r') (φ x₀) :=
        (target_contDiffOn (g := g) M hg_k hk y₀ d i' r').contDiffAt
          ((M.H.isOpen i').mem_nhds hy₀_core)
      have htg : ContDiffAt ℝ ((g.D.k - 1 : ℕ) : WithTop ℕ∞)
          (fun x => M.H.target (M.η y₀) d i' r' (φ x)) x₀ :=
        htg_at.comp x₀ (hφ_cd.of_le hle_inf)
      exact (hfd.of_le hle_inf).mul htg
    · exact (hB_cd r').of_le hle_inf
  refine hS_cd.congr_of_eventuallyEq ?_
  have hγ_nhds : ∀ᶠ x in 𝓝 x₀, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) γ x := by
    obtain ⟨U_γ, hU_γ_nhds, _, hU_γ_cd⟩ :=
      (hγ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contMDiffOn (m := 1) (by simp) (by simp)
    rw [insert_eq_of_mem (mem_univ x₀), nhdsWithin_univ] at hU_γ_nhds
    obtain ⟨V_γ, hV_sub, hV_open, hx₀V⟩ := mem_nhds_iff.mp hU_γ_nhds
    filter_upwards [hV_open.mem_nhds hx₀V] with x hx
    exact ((hU_γ_cd.mono hV_sub).mdifferentiableOn (by simp)).mdifferentiableAt
      (hV_open.mem_nhds hx)
  filter_upwards [hφ_core_nhds, hψ_src_nhds, hγ_nhds] with x hx_core hx_src hx_γ
  have hφ_inv : (M.H.coord i').symm (φ x) = Φ_inv (γ x) := (M.H.coord i').left_inv hx_src
  have hua_c : u_a x ∈ c_src.source := by
    have hfit := M.H.fits i' (φ x) (subset_closure hx_core)
    rwa [hφ_inv] at hfit
  have hd_Φ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ_inv (γ x) :=
    hΦ_inv.mdifferentiable (by simp) (γ x)
  have hd_coord : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (M.H.coord i') (Φ_inv (γ x)) :=
    ((M.H.smooth i').mdifferentiableOn (mod_cast le_top)).mdifferentiableAt
      ((M.H.coord i').open_source.mem_nhds hx_src)
  have hd_inv : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i').symm (φ x) :=
    ((M.H.inv i').mdifferentiableOn (mod_cast le_top)).mdifferentiableAt
      ((M.H.coord i').open_target.mem_nhds ((M.H.coord i').map_source hx_src))
  have hvec_exp : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ_inv (γ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) γ x v_dir) =
      ∑ d : Fin 2, (fderiv ℝ φ x v_dir d) •
        mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i').symm (φ x) (planeDir d) := by
    have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (M.H.coord i') (Φ_inv (γ x))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ_inv (γ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) γ x v_dir)) =
        fderiv ℝ φ x v_dir := by
      have hc1 := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) x hd_Φ hx_γ
      have hc2 := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, PlaneCoord)) x
        hd_coord (hd_Φ.comp x hx_γ)
      change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, PlaneCoord) φ x = _ at hc2
      rw [mfderiv_eq_fderiv] at hc2
      rw [hc2, hc1]; rfl
    have hev_id : (M.H.coord i').symm ∘ M.H.coord i' =ᶠ[𝓝 (Φ_inv (γ x))] id :=
      Filter.eventually_of_mem ((M.H.coord i').open_source.mem_nhds hx_src) fun q hq =>
        (M.H.coord i').left_inv hq
    have hcid : (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i').symm (φ x)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (M.H.coord i') (Φ_inv (γ x))) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) (Φ_inv (γ x))) := by
      have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, PlaneCoord)) (I'' := 𝓘(ℝ, ℂ))
        (Φ_inv (γ x)) hd_inv hd_coord
      change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((M.H.coord i').symm ∘ M.H.coord i') (Φ_inv (γ x)) = _ at hcomp
      rw [hev_id.mfderiv_eq, mfderiv_id] at hcomp
      exact hcomp.symm
    have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ_inv (γ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) γ x v_dir) =
        mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i').symm (φ x) (fderiv ℝ φ x v_dir) := by
      rw [← h1]
      exact (congrArg (fun L =>
        L (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ_inv (γ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) γ x v_dir))) hcid).symm
    have hbasis : fderiv ℝ φ x v_dir = ∑ d : Fin 2, (fderiv ℝ φ x v_dir d) • planeDir d := by
      ext r; fin_cases r <;> simp [Fin.sum_univ_two, planeDir]
    rw [h2]; conv_lhs => rw [hbasis]
    rw [map_sum]; exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _
  obtain ⟨Lη, hLη⟩ := (((M.target (M.η y₀)).mp ⟨y₀, rfl⟩).1 (Φ_inv (γ x))).1
  dsimp only [transportRaw, S]
  rw [hLη, hvec_exp]
  have hLη_sum : Lη (∑ d : Fin 2, (fderiv ℝ φ x v_dir d) •
        mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i').symm (φ x) (planeDir d)) =
      ∑ d : Fin 2, (fderiv ℝ φ x v_dir d) •
        M.η y₀ (Φ_inv (γ x)) (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i').symm (φ x) (planeDir d)) := by
    simp only [Fin.sum_univ_two, Lη.map_add, Lη.map_smul, ← hLη]
  rw [hLη_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_smul, map_smul]
  set vec : TangentSpace 𝓘(ℝ, I.V) (u_a x) :=
    M.η y₀ (Φ_inv (γ x)) (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i').symm (φ x) (planeDir d))
  have hvec_src : vec = ∑ r' : Fin M.H.dim,
      M.H.target (M.η y₀) d i' r' (φ x) •
        mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c_src.symm (c_src (u_a x))
          (M.H.frame.symm (Pi.single r' (1 : ℝ))) := by
    have h1 := (mfderiv_chart_symm_comp_chart (M.H.center i') hua_c vec).symm
    set coeffs : Fin M.H.dim → ℝ := M.H.frame (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c_src (u_a x) vec)
    have hcoeffs_eq : ∀ r', coeffs r' = M.H.target (M.η y₀) d i' r' (φ x) := fun r' => by
      dsimp only [coeffs, Cover.target, Cover.components, vec, u_a, c_src]
      rw [hφ_inv]
    have hexp : mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c_src (u_a x) vec =
        ∑ r' : Fin M.H.dim, coeffs r' • M.H.frame.symm (Pi.single r' (1 : ℝ)) := by
      have hc : coeffs = ∑ r' : Fin M.H.dim, coeffs r' • (Pi.single r' (1 : ℝ) : Fin M.H.dim → ℝ) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      calc mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c_src (u_a x) vec = M.H.frame.symm coeffs :=
            (M.H.frame.symm_apply_apply _).symm
        _ = M.H.frame.symm (∑ r', coeffs r' • (Pi.single r' (1 : ℝ) : Fin M.H.dim → ℝ)) := by
            conv_lhs => rw [hc]
        _ = _ := by rw [map_sum]; exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _
    conv_lhs => rw [h1, hexp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [map_smul, hcoeffs_eq r']
  conv_lhs => rw [hvec_src]
  rw [map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [map_smul, map_smul, smul_smul]

end TargetLocal

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization
