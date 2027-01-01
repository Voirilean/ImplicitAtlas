import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.VelChart
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.TransportGlue
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.DbarChart
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.DbarOp

/-!
# Linearization of `normalizedDbar` along the gluing ray

Proves `hasDerivAt_normalizedDbar_glue`: differentiating `normalizedDbar` along the gluing ray
`t ↦ (w.tuple p (ξ + t • ξ')).map ∘ realise ∘ e.hom` at `t = 0` on `H.core i' \ nodeSet H i' e`
yields `(dbarOp H i').applySmooth (H.source (velDir ξ ξ' e) i') y`, using Schwarz symmetry
(`ContDiffAt.isSymmSndFDerivAt`) on `expChart`.
(Parallel transport cancellation `hasDerivAt_transport_glue` is re-exported from `TransportGlue`.)
-/

noncomputable section

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 50000

open scoped Manifold ContDiff Topology BigOperators
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up
open Set Filter Topology Metric

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization

section DbarId

variable {I : Context} {g : G I} {w : W g} {p : g.D.P}
  {a : StableThickened I.J I.β (FinFam I.data I.B)}

local instance : FiniteDimensional ℝ I.V := I.J.ac.finite

/-- Linearization of `normalizedDbar` along the gluing ray `u_t t = (w.tuple p (ξ + t • ξ')).map`
on the regular locus `H.core i' \ nodeSet H i' e` of any ordinary cover chart. -/
theorem hasDerivAt_normalizedDbar_glue (hg : g.Good) (hp : p ∈ g.D.Ω) (hw_sp : w.SpacesAt p)
    {ξ : (w.f p).X} (hdom : ξ ∈ w.dom p) (ξ' : (w.f p).X)
    (e : MarkedCurve.Iso a.val.domain
      (dropAux (n := I.n) (r := g.D.S.stab.ℓ) (g.D.S.P.obj (g.D.base p)).val))
    (hmap : ∀ c, (w.tuple p ξ).map (g.D.S.P.realise (g.D.base p) (e.hom c)) = a.val.u c)
    (H : Cover a.val) (i' : Fin H.count)
    {y : PlaneCoord} (hy : y ∈ H.core i' \ nodeSet (g := g) (p := p) H i' e) :
    letI := I.J.ac.manifold
    let u_t : ℝ → a.val.domain.curve.C → I.X :=
      fun t c => (w.tuple p (ξ + t • ξ')).map (g.D.S.P.realise (g.D.base p) (e.hom c))
    HasDerivAt
      (fun t : ℝ => H.frame
        (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V (H.center i'))
          (u_t t (a.val.domain.curve.ν ((H.coord i').symm y)))
          (normalizedDbar I.J a.val.domain.curve.surface a.val.domain.curve.ν (u_t t) ((H.coord i').symm y)
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i').symm y (planeDir 0)))))
      ((dbarOp H i').applySmooth (fun x j => H.source (velDir (g := g) (p := p) ξ ξ' e) i' j x) y) 0 := by
  letI := I.J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, I.V) ∞ I.X := I.J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, I.V) 1 I.X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ (g.D.Riem p) := (g.D.norm p).surface.smooth
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.val.domain.curve.N := a.val.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, ℂ) 1 a.val.domain.curve.N := IsManifold.of_le (n := ∞) (mod_cast le_top)
  set z := (H.coord i').symm y
  let z_of : PlaneCoord → g.D.Riem p := fun x => normIso (g := g) (p := p) e ((H.coord i').symm x)
  let q_of : PlaneCoord → g.D.C p := fun x => (g.D.norm p).ν (z_of x)
  have hy_tgt : y ∈ (H.coord i').target := (H.compact i').2 (subset_closure hy.1)
  have hy_fit : a.val.u (a.val.domain.curve.ν z) ∈ (chartAt I.V (H.center i')).source :=
    H.fits i' y (subset_closure hy.1)
  let c₀ := chartAt I.V (H.center i')
  let c₁ := chartAt I.V (g.u p (q_of y))
  let E := expChart g (g.u p (q_of y)) (H.center i')
  let u_t : ℝ → a.val.domain.curve.C → I.X :=
    fun t c => (w.tuple p (ξ + t • ξ')).map (g.D.S.P.realise (g.D.base p) (e.hom c))
  let U_chart : ℝ → PlaneCoord → I.V := fun t x => c₀ (u_t t (a.val.domain.curve.ν ((H.coord i').symm x)))
  let U₀ : PlaneCoord → I.V := baseChartMap H i'
  let b : PlaneCoord → I.V := fun x => c₁ (g.u p (q_of x))
  let v₀_f : PlaneCoord → I.V := fun x => mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p (q_of x)) (w.fld p ξ (q_of x))
  let v'_f : PlaneCoord → I.V := fun x => mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p (q_of x)) (w.fld p ξ' (q_of x))
  let u_src : PlaneCoord → Fin H.dim → ℝ := fun x j => H.source (velDir (g := g) (p := p) ξ ξ' e) i' j x
  let ξ_V : PlaneCoord → I.V := fun x => H.frame.symm (u_src x)
  have htriple := velChart_triple_contDiffAt hg hp hw_sp ξ ξ' e H i' hy.1 hy.2
  have hb_cd : ContDiffAt ℝ 1 b y := htriple.1
  have hv0_cd : ContDiffAt ℝ 1 v₀_f y := htriple.2.1
  have hv'_cd : ContDiffAt ℝ 1 v'_f y := htriple.2.2
  have hE_at : ContDiffAt ℝ ∞ E (b y, v₀_f y) :=
    (expChart_deriv_formula hg (g.u p (q_of y)) (H.center i') (g.u p (q_of y))
      (w.fld p ξ (q_of y)) (w.fld p ξ' (q_of y)) (mem_chart_source I.V _) (hdom.2.2.1 _)
      (by
        have hu_eq : g.tube.exp (g.u p (q_of y)) (w.fld p ξ (q_of y)) = a.val.u (a.val.domain.curve.ν z) := by
          dsimp only [q_of, z_of, z]; rw [← hmap, normIso_ν]; rfl
        rw [hu_eq]; exact hy_fit)).1
  haveI : T1Space PlaneCoord := ⟨fun x => isOpen_compl_iff.mp (Metric.isOpen_iff.mpr fun y hy =>
    ⟨dist y x, dist_pos.mpr hy, fun z hz hzx => by
      rw [hzx, Metric.mem_ball, dist_comm] at hz; exact lt_irrefl _ hz⟩)⟩
  have hopen_reg : IsOpen (H.core i' \ nodeSet (g := g) (p := p) H i' e) :=
    (H.isOpen i').sdiff (nodeSet_finite hg hp H i' e).isClosed
  have hu_cd : ContDiffAt ℝ 1 u_src y := by
    rw [contDiffAt_pi]
    intro j
    exact (velDir_contDiffOn_reg hg hp hw_sp hdom ξ' e hmap H i' j).contDiffAt
      (hopen_reg.mem_nhds hy)
  have hz_sm : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ z_of y :=
    (contMDiff_normIso_real (g := g) (p := p) e _).comp y
      ((H.inv i').contMDiffAt ((H.coord i').open_target.mem_nhds hy_tgt))
  have hu_src : ∀ᶠ x in 𝓝 y, g.u p (q_of x) ∈ c₁.source :=
    ((hg.2.2.2.2.1.2.2 p hp).1.continuous.continuousAt.comp hz_sm.continuousAt).preimage_mem_nhds
      (c₁.open_source.mem_nhds (mem_chart_source I.V _))
  -- For `x` near `y`, `U_chart t x = E (b x, v₀_f x + t • v'_f x)`.
  have hU_eq_E : ∀ t : ℝ, ∀ᶠ x in 𝓝 y, U_chart t x = E (b x, v₀_f x + t • v'_f x) := fun t => by
    filter_upwards [hu_src] with x hux
    have hq_norm : g.D.S.P.realise (g.D.base p) (e.hom (a.val.domain.curve.ν ((H.coord i').symm x))) = q_of x := by
      dsimp only [q_of, z_of]; exact (normIso_ν (g := g) (p := p) e ((H.coord i').symm x)).symm
    have hfld_lin : w.fld p (ξ + t • ξ') (q_of x) = w.fld p ξ (q_of x) + t • w.fld p ξ' (q_of x) := by
      simp [map_add, map_smul]
    dsimp only [U_chart, u_t, E, expChart, b, v₀_f, v'_f]
    rw [hq_norm]
    change c₀ (g.tube.exp (g.u p (q_of x)) (w.fld p (ξ + t • ξ') (q_of x))) = _
    rw [hfld_lin, c₁.left_inv hux, map_add, map_smul]
    erw [mfderiv_chart_symm_comp_chart (g.u p (q_of y)) hux (w.fld p ξ (q_of x)),
         mfderiv_chart_symm_comp_chart (g.u p (q_of y)) hux (w.fld p ξ' (q_of x))]
  have hU0_eq : ∀ x, U_chart 0 x = U₀ x := fun x => by
    dsimp only [U_chart, U₀, baseChartMap, u_t]
    rw [zero_smul, add_zero, hmap]
  -- For `x` near `y`, `ξ_V x = fderiv ℝ E (b x, v₀_f x) (0, v'_f x)`.
  have hξ_eq : ∀ᶠ x in 𝓝 y, ξ_V x = fderiv ℝ E (b x, v₀_f x) (0, v'_f x) := by
    filter_upwards [hu_src, (H.isOpen i').mem_nhds hy.1] with x hux hx_core
    have hq_norm : g.D.S.P.realise (g.D.base p) (e.hom (a.val.domain.curve.ν ((H.coord i').symm x))) = q_of x := by
      dsimp only [q_of, z_of]; exact (normIso_ν (g := g) (p := p) e ((H.coord i').symm x)).symm
    have hu_eq : g.tube.exp (g.u p (q_of x)) (w.fld p ξ (q_of x)) =
        a.val.u (a.val.domain.curve.ν ((H.coord i').symm x)) := by
      rw [← hmap, hq_norm]; rfl
    have hfm := (expChart_deriv_formula hg (g.u p (q_of y)) (H.center i') (g.u p (q_of x))
      (w.fld p ξ (q_of x)) (w.fld p ξ' (q_of x)) hux (hdom.2.2.1 _)
      (by rw [hu_eq]; exact H.fits i' x (subset_closure hx_core))).2
    have hξ1 : ξ_V x = mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (a.val.u (a.val.domain.curve.ν ((H.coord i').symm x)))
        (velDir (g := g) (p := p) ξ ξ' e (a.val.domain.curve.ν ((H.coord i').symm x))) :=
      H.frame.symm_apply_apply _
    rw [hξ1]; dsimp only [velDir]; rw [hq_norm, ← hu_eq]; exact hfm
  -- (A) `HasDerivAt (fun t => U_chart t y) (ξ_V y) 0`.
  have hU_y_deriv : HasDerivAt (fun t : ℝ => U_chart t y) (ξ_V y) 0 := by
    have hline : HasDerivAt (fun t : ℝ => (b y, v₀_f y + t • v'_f y)) (0, v'_f y) 0 :=
      (hasDerivAt_const 0 (b y)).prod
        (by simpa using (hasDerivAt_const (0 : ℝ) (v₀_f y)).add ((hasDerivAt_id (0 : ℝ)).smul_const (v'_f y)))
    have hEd : HasFDerivAt E (fderiv ℝ E (b y, v₀_f y)) (b y, v₀_f y + (0 : ℝ) • v'_f y) := by
      simpa using (hE_at.differentiableAt (by simp)).hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ => E (b y, v₀_f y + t • v'_f y))
        (fderiv ℝ E (b y, v₀_f y) (0, v'_f y)) 0 := by
      simpa [Function.comp_def] using hEd.comp_hasDerivAt (0 : ℝ) hline
    rw [← hξ_eq.self_of_nhds] at hcomp
    exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t => (hU_eq_E t).self_of_nhds)
  -- (B) `∀ w, HasDerivAt (fun t => fderiv ℝ (U_chart t) y w) (fderiv ℝ ξ_V y w) 0` via Schwarz symmetry.
  have hDU_deriv : ∀ w : PlaneCoord,
      HasDerivAt (fun t : ℝ => fderiv ℝ (U_chart t) y w) (fderiv ℝ ξ_V y w) 0 := fun w => by
    have hE_ev : ∀ᶠ p_v in 𝓝 (b y, v₀_f y), ContDiffAt ℝ 1 E p_v :=
      (hE_at.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
    have hfd_E_cd : ContDiffAt ℝ ∞ (fderiv ℝ E) (b y, v₀_f y) := hE_at.fderiv_right (by simp)
    have hline : HasDerivAt (fun t : ℝ => (b y, v₀_f y + t • v'_f y)) (0, v'_f y) 0 :=
      (hasDerivAt_const 0 (b y)).prod
        (by simpa using (hasDerivAt_const (0 : ℝ) (v₀_f y)).add ((hasDerivAt_id (0 : ℝ)).smul_const (v'_f y)))
    have hline_tendsto : Filter.Tendsto (fun t : ℝ => (b y, v₀_f y + t • v'_f y)) (𝓝 0) (𝓝 (b y, v₀_f y)) := by
      simpa only [zero_smul, add_zero] using hline.continuousAt.tendsto
    have ht_E : ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ 1 E (b y, v₀_f y + t • v'_f y) :=
      hline_tendsto.eventually hE_ev
    have hd_fE : HasDerivAt (fun t : ℝ => fderiv ℝ E (b y, v₀_f y + t • v'_f y))
        (fderiv ℝ (fderiv ℝ E) (b y, v₀_f y) (0, v'_f y)) 0 := by
      have h1 : HasFDerivAt (fderiv ℝ E) (fderiv ℝ (fderiv ℝ E) (b y, v₀_f y))
          (b y, v₀_f y + (0 : ℝ) • v'_f y) := by
        simpa using (hfd_E_cd.differentiableAt (by simp)).hasFDerivAt
      simpa [Function.comp_def] using h1.comp_hasDerivAt (0 : ℝ) hline
    have hd_vec : HasDerivAt (fun t : ℝ => (fderiv ℝ b y w, fderiv ℝ v₀_f y w + t • fderiv ℝ v'_f y w))
        (0, fderiv ℝ v'_f y w) 0 :=
      (hasDerivAt_const 0 (fderiv ℝ b y w)).prod
        (by
          simpa using (hasDerivAt_const (0 : ℝ) (fderiv ℝ v₀_f y w)).add
            ((hasDerivAt_id (0 : ℝ)).smul_const (fderiv ℝ v'_f y w)))
    have hclm := hd_fE.clm_apply hd_vec
    have hξ_fderiv : fderiv ℝ ξ_V y w =
        fderiv ℝ (fderiv ℝ E) (b y, v₀_f y) (fderiv ℝ b y w, fderiv ℝ v₀_f y w) (0, v'_f y) +
        fderiv ℝ E (b y, v₀_f y) (0, fderiv ℝ v'_f y w) := by
      have hd_bv : HasFDerivAt (fun x => (b x, v₀_f x))
          ((fderiv ℝ b y).prod (fderiv ℝ v₀_f y)) y :=
        (hb_cd.differentiableAt (by simp)).hasFDerivAt.prod (hv0_cd.differentiableAt (by simp)).hasFDerivAt
      have hd_fE_x : HasFDerivAt (fun x => fderiv ℝ E (b x, v₀_f x))
          ((fderiv ℝ (fderiv ℝ E) (b y, v₀_f y)).comp ((fderiv ℝ b y).prod (fderiv ℝ v₀_f y))) y :=
        (hfd_E_cd.differentiableAt (by simp)).hasFDerivAt.comp y hd_bv
      have hd_0v' : HasFDerivAt (fun x => ((0 : I.V), v'_f x))
          ((0 : PlaneCoord →L[ℝ] I.V).prod (fderiv ℝ v'_f y)) y :=
        (hasFDerivAt_const (0 : I.V) y).prod (hv'_cd.differentiableAt (by simp)).hasFDerivAt
      have hfd := ((hd_fE_x.clm_apply hd_0v').congr_of_eventuallyEq hξ_eq).fderiv
      have hfd_w := congrArg (fun L => L w) hfd
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.zero_apply,
        ContinuousLinearMap.flip_apply] at hfd_w
      rw [hfd_w, add_comm]
    have hsymm : fderiv ℝ (fderiv ℝ E) (b y, v₀_f y) (0, v'_f y) (fderiv ℝ b y w, fderiv ℝ v₀_f y w) =
        fderiv ℝ (fderiv ℝ E) (b y, v₀_f y) (fderiv ℝ b y w, fderiv ℝ v₀_f y w) (0, v'_f y) :=
      (hE_at.isSymmSndFDerivAt (by simp [minSmoothness]; exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).eq _ _
    have hrhs_eq : (fderiv ℝ (fderiv ℝ E) (b y, v₀_f y) (0, v'_f y))
          (fderiv ℝ b y w, fderiv ℝ v₀_f y w + (0 : ℝ) • fderiv ℝ v'_f y w) +
        fderiv ℝ E (b y, v₀_f y + (0 : ℝ) • v'_f y) (0, fderiv ℝ v'_f y w) =
        fderiv ℝ ξ_V y w := by
      simp only [zero_smul, add_zero, hξ_fderiv, hsymm]
    rw [hrhs_eq] at hclm
    refine hclm.congr_of_eventuallyEq ?_
    filter_upwards [ht_E] with t htE
    have hd_g : HasFDerivAt (fun x => (b x, v₀_f x + t • v'_f x))
        ((fderiv ℝ b y).prod (fderiv ℝ v₀_f y + t • fderiv ℝ v'_f y)) y :=
      (hb_cd.differentiableAt (by simp)).hasFDerivAt.prod
        ((hv0_cd.differentiableAt (by simp)).hasFDerivAt.add
          ((hv'_cd.differentiableAt (by simp)).hasFDerivAt.const_smul t))
    have hEq_t : U_chart t =ᶠ[𝓝 y] (E ∘ fun x => (b x, v₀_f x + t • v'_f x)) := hU_eq_E t
    have hfd := (((htE.differentiableAt (by simp)).hasFDerivAt.comp y hd_g).congr_of_eventuallyEq hEq_t).fderiv
    have hfd_w := congrArg (fun L => L w) hfd
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply] at hfd_w
    exact hfd_w
  -- (C) Derivative of `t ↦ JChart I.J (H.center i') (U_chart t y) (fderiv ℝ (U_chart t) y (jCoord H i' y))`.
  have hJ_deriv : HasDerivAt
      (fun t : ℝ => JChart I.J (H.center i') (U_chart t y) (fderiv ℝ (U_chart t) y (jCoord H i' y)))
      ((fderiv ℝ (JChart I.J (H.center i')) (U₀ y) (ξ_V y)) (fderiv ℝ U₀ y (jCoord H i' y)) +
        JChart I.J (H.center i') (U₀ y) (fderiv ℝ ξ_V y (jCoord H i' y))) 0 := by
    have hq₀ : U₀ y ∈ c₀.target := c₀.map_source hy_fit
    have hd_J : HasFDerivAt (JChart I.J (H.center i'))
        (fderiv ℝ (JChart I.J (H.center i')) (U₀ y)) (U₀ y) :=
      (((JChart_contDiffOn H (H.center i')).contDiffAt
        (c₀.open_target.mem_nhds hq₀)).differentiableAt (by simp)).hasFDerivAt
    have hd_J' : HasFDerivAt (JChart I.J (H.center i'))
        (fderiv ℝ (JChart I.J (H.center i')) (U₀ y)) (U_chart 0 y) := by
      rw [hU0_eq y]; exact hd_J
    have hJt : HasDerivAt (fun t : ℝ => JChart I.J (H.center i') (U_chart t y))
        (fderiv ℝ (JChart I.J (H.center i')) (U₀ y) (ξ_V y)) 0 := by
      simpa only [Function.comp_def] using hd_J'.comp_hasDerivAt (0 : ℝ) hU_y_deriv
    have hDU0 : fderiv ℝ (U_chart 0) y (jCoord H i' y) = fderiv ℝ U₀ y (jCoord H i' y) := by
      have hev : U_chart 0 =ᶠ[𝓝 y] U₀ := Eventually.of_forall hU0_eq
      rw [hev.fderiv_eq]
    have hclm := hJt.clm_apply (hDU_deriv (jCoord H i' y))
    rw [hU0_eq y, hDU0] at hclm
    exact hclm
  -- Combine (B) for `planeDir 0` and (C), scale by `1/2`, and apply `H.frame`.
  have hcomb : HasDerivAt
      (fun t : ℝ => H.frame ((1 / 2 : ℝ) • (fderiv ℝ (U_chart t) y (planeDir 0) +
        JChart I.J (H.center i') (U_chart t y) (fderiv ℝ (U_chart t) y (jCoord H i' y)))))
      ((dbarOp H i').applySmooth u_src y) 0 := by
    have h1 := ((hDU_deriv (planeDir 0)).add hJ_deriv).const_smul (1 / 2 : ℝ)
    have h2 := H.frame.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    dsimp only [Function.comp_def, ContinuousLinearEquiv.coe_coe, ξ_V, U₀] at h2
    rw [dbarOp_applySmooth_eq H i' y u_src hu_cd] at h2
    exact h2
  -- Show the expression agrees with `normalizedDbar` in `chartAt I.V (H.center i')` for `t` near `0`.
  refine hcomb.congr_of_eventuallyEq ?_
  have ht_tube : ∀ᶠ t : ℝ in 𝓝 0,
      (⟨g.u p (q_of y), w.fld p (ξ + t • ξ') (q_of y)⟩ : I.TX) ∈ g.tube.source := by
    have hline : ContinuousAt (fun t : ℝ => (b y, v₀_f y + t • v'_f y)) 0 :=
      Filter.Tendsto.prod_mk_nhds continuousAt_const (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
    have hsymm_cd : ContMDiffAt 𝓘(ℝ, I.V × I.V) 𝓘(ℝ, I.V).tangent ∞
        (extChartAt 𝓘(ℝ, I.V).tangent (⟨g.u p (q_of y), (0 : I.V)⟩ : I.TX)).symm (b y, v₀_f y) :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, I.V).tangent)
        (x := (⟨g.u p (q_of y), (0 : I.V)⟩ : I.TX))).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓘(ℝ, I.V).tangent) _).mem_nhds
          (extChartAt_tangent_symm_val_and_mem (g.u p (q_of y))
            (c₁.map_source (mem_chart_source I.V _)) (v₀_f y)).1)
    have hpath_cont : ContinuousAt
        (fun t : ℝ => (⟨g.u p (q_of y), w.fld p (ξ + t • ξ') (q_of y)⟩ : I.TX)) 0 := by
      have hsymm_cd' : ContinuousAt
          (extChartAt 𝓘(ℝ, I.V).tangent (⟨g.u p (q_of y), (0 : I.V)⟩ : I.TX)).symm
          (b y, v₀_f y + (0 : ℝ) • v'_f y) := by
        rw [zero_smul, add_zero]; exact hsymm_cd.continuousAt
      have hcomp_t : ContinuousAt (fun t : ℝ =>
          (extChartAt 𝓘(ℝ, I.V).tangent (⟨g.u p (q_of y), (0 : I.V)⟩ : I.TX)).symm
            (b y, v₀_f y + t • v'_f y)) 0 :=
        hsymm_cd'.tendsto.comp hline.tendsto
      refine hcomp_t.congr (Eventually.of_forall fun t => ?_)
      dsimp only
      rw [extChartAt_tangent_symm_val (g.u p (q_of y)) (c₁.map_source (mem_chart_source I.V _))]
      exact Bundle.TotalSpace.ext (c₁.left_inv (mem_chart_source I.V _))
        (heq_of_eq (by
          rw [map_add, map_smul, map_add, map_smul]
          erw [mfderiv_chart_symm_comp_chart (g.u p (q_of y)) (mem_chart_source I.V _) (w.fld p ξ (q_of y)),
               mfderiv_chart_symm_comp_chart (g.u p (q_of y)) (mem_chart_source I.V _) (w.fld p ξ' (q_of y))]
          rfl))
    exact hpath_cont.preimage_mem_nhds (hg.2.2.2.1.1.mem_nhds (by rw [zero_smul, add_zero]; exact hdom.2.2.1 (q_of y)))
  have ht_src : ∀ᶠ t : ℝ in 𝓝 0, u_t t (a.val.domain.curve.ν z) ∈ c₀.source := by
    have hq_norm : g.D.S.P.realise (g.D.base p) (e.hom (a.val.domain.curve.ν z)) = q_of y := by
      dsimp only [q_of, z_of, z]; exact (normIso_ν (g := g) (p := p) e z).symm
    have hcont : ContinuousAt (fun t : ℝ => u_t t (a.val.domain.curve.ν z)) 0 :=
      (glue_ray_continuousAt hg hdom ξ' (q_of y)).congr
        (Eventually.of_forall fun t => by dsimp only [u_t]; rw [hq_norm])
    exact hcont.preimage_mem_nhds (by
      have h0 : u_t 0 (a.val.domain.curve.ν z) = a.val.u (a.val.domain.curve.ν z) := by
        dsimp only [u_t]; rw [zero_smul, add_zero, hmap]
      rw [h0]; exact c₀.open_source.mem_nhds hy_fit)
  filter_upwards [ht_tube, ht_src] with t ht_tb ht_s
  exact congrArg H.frame (dbar_pointwise_chart_eq hg hp hw_sp ξ' e H i' hy t ht_tb ht_s)

end DbarId

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization
