import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.VelChart
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.FormEval
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.TransportDeriv

/-!
# Parallel transport cancellation along the gluing ray

Proves `hasDerivAt_transport_glue`: parallel transport `g.tube.pt` drops out of the `t = 0`
derivative of the residual along the gluing ray when `(w.f p).F ξ = 0`.
-/

noncomputable section

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 40000

open scoped Manifold ContDiff Topology BigOperators
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up
open Set Filter Topology Metric

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization

section TransportGlue

variable {I : Context} {g : G I} {w : W g} {p : g.D.P}
  {a : StableThickened I.J I.β (FinFam I.data I.B)}

local instance : FiniteDimensional ℝ I.V := I.J.ac.finite

/-- Pointwise continuity of the gluing ray `t ↦ (w.tuple p (ξ + t • ξ')).map q` at `t = 0`. -/
lemma glue_ray_continuousAt (hg : g.Good) {ξ : (w.f p).X} (hdom : ξ ∈ w.dom p) (ξ' : (w.f p).X)
    (q : g.D.C p) :
    letI := I.J.ac.manifold
    ContinuousAt (fun t : ℝ => (w.tuple p (ξ + t • ξ')).map q) 0 := by
  letI := I.J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, I.V) ∞ I.X := I.J.ac.manifold
  let c₁ := chartAt I.V (g.u p q)
  have hline : ContinuousAt (fun t : ℝ => (c₁ (g.u p q),
      mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p q) (w.fld p ξ q) +
      t • mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p q) (w.fld p ξ' q))) 0 :=
    Filter.Tendsto.prod_mk_nhds continuousAt_const
      (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
  have hsymm_cd : ContMDiffAt 𝓘(ℝ, I.V × I.V) 𝓘(ℝ, I.V).tangent ∞
      (extChartAt 𝓘(ℝ, I.V).tangent (⟨g.u p q, (0 : I.V)⟩ : I.TX)).symm
      (c₁ (g.u p q), mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p q) (w.fld p ξ q)) :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, I.V).tangent)
      (x := (⟨g.u p q, (0 : I.V)⟩ : I.TX))).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, I.V).tangent) _).mem_nhds
        (extChartAt_tangent_symm_val_and_mem (g.u p q) (c₁.map_source (mem_chart_source I.V _)) _).1)
  have hsymm0 : (extChartAt 𝓘(ℝ, I.V).tangent (⟨g.u p q, (0 : I.V)⟩ : I.TX)).symm
      (c₁ (g.u p q), mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p q) (w.fld p ξ q)) =
      ⟨g.u p q, w.fld p ξ q⟩ := by
    rw [extChartAt_tangent_symm_val (g.u p q) (c₁.map_source (mem_chart_source I.V _))]
    exact Bundle.TotalSpace.ext (c₁.left_inv (mem_chart_source I.V _))
      (heq_of_eq (mfderiv_chart_symm_comp_chart (g.u p q) (mem_chart_source I.V _) _))
  have hexp_cd : ContMDiffAt 𝓘(ℝ, I.V).tangent 𝓘(ℝ, I.V) ∞
      (fun r : I.TX => g.tube.exp r.1 r.2)
      ((extChartAt 𝓘(ℝ, I.V).tangent (⟨g.u p q, (0 : I.V)⟩ : I.TX)).symm
        (c₁ (g.u p q), mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p q) (w.fld p ξ q))) := by
    rw [hsymm0]; exact hg.2.2.2.1.2.2.1.contMDiffAt (hg.2.2.2.1.1.mem_nhds (hdom.2.2.1 q))
  have hcomp_exp : ContinuousAt (fun r : I.V × I.V =>
      g.tube.exp ((extChartAt 𝓘(ℝ, I.V).tangent (⟨g.u p q, (0 : I.V)⟩ : I.TX)).symm r).1
        ((extChartAt 𝓘(ℝ, I.V).tangent (⟨g.u p q, (0 : I.V)⟩ : I.TX)).symm r).2)
      (c₁ (g.u p q), mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p q) (w.fld p ξ q) +
        (0 : ℝ) • mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p q) (w.fld p ξ' q)) := by
    simpa using hexp_cd.continuousAt.comp hsymm_cd.continuousAt
  have hcomp_t : ContinuousAt (fun t : ℝ =>
      g.tube.exp ((extChartAt 𝓘(ℝ, I.V).tangent (⟨g.u p q, (0 : I.V)⟩ : I.TX)).symm
        (c₁ (g.u p q), mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p q) (w.fld p ξ q) +
          t • mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p q) (w.fld p ξ' q))).1
        ((extChartAt 𝓘(ℝ, I.V).tangent (⟨g.u p q, (0 : I.V)⟩ : I.TX)).symm
          (c₁ (g.u p q), mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p q) (w.fld p ξ q) +
            t • mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p q) (w.fld p ξ' q))).2) 0 :=
    hcomp_exp.tendsto.comp hline.tendsto
  refine hcomp_t.congr (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [extChartAt_tangent_symm_val (g.u p q) (c₁.map_source (mem_chart_source I.V _)),
    c₁.left_inv (mem_chart_source I.V _)]
  dsimp only
  rw [map_add, map_smul]
  erw [mfderiv_chart_symm_comp_chart (g.u p q) (mem_chart_source I.V _) (w.fld p ξ q),
       mfderiv_chart_symm_comp_chart (g.u p q) (mem_chart_source I.V _) (w.fld p ξ' q)]
  rw [show w.fld p ξ q + t • w.fld p ξ' q = w.fld p (ξ + t • ξ') q from by simp [map_add, map_smul]]
  rfl

/-- Continuous family of continuous linear maps representing parallel transport
`g.tube.pt (g.u p q) (c₀.symm (c_ut t))` in the chart `c₀ = chartAt I.V (H.center i')`. -/
private lemma exists_transport_clm (hg : g.Good) (H : Cover a.val) (i' : Fin H.count)
    (q : g.D.C p) {x₀ : I.X} (hx₀_fit : x₀ ∈ (chartAt I.V (H.center i')).source)
    (htgt0 : (g.u p q, x₀) ∈ g.tube.target)
    {c_ut : ℝ → I.V} (hc0 : c_ut 0 = chartAt I.V (H.center i') x₀)
    (hc_cont : ContinuousAt c_ut 0) :
    letI := I.J.ac.manifold
    let c₀ := chartAt I.V (H.center i')
    ∃ T_clm : ℝ → (I.V →L[ℝ] I.V),
      (∀ t v, T_clm t v = mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (c₀.symm (c_ut t))
        (g.tube.pt (g.u p q) (c₀.symm (c_ut t)) v)) ∧
      ContinuousAt T_clm 0 := by
  letI := I.J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, I.V) ∞ I.X := I.J.ac.manifold
  let c₀ := chartAt I.V (H.center i')
  let c₁ := chartAt I.V (g.u p q)
  let T_lin : ℝ → (I.V →ₗ[ℝ] I.V) := fun t =>
    { toFun := fun v => mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (c₀.symm (c_ut t))
        (g.tube.pt (g.u p q) (c₀.symm (c_ut t)) v)
      map_add' := fun v₁ v₂ => by simp [map_add]
      map_smul' := fun r v => by simp [map_smul] }
  let T_clm : ℝ → (I.V →L[ℝ] I.V) := fun t => ∑ k : Fin H.dim,
    ((ContinuousLinearMap.proj (R := ℝ) k).comp H.frame.toContinuousLinearMap).smulRight
      (T_lin t (H.frame.symm (Pi.single k (1 : ℝ))))
  refine ⟨T_clm, fun t v => ?_, ?_⟩
  · have hv : v = ∑ k : Fin H.dim, H.frame v k • H.frame.symm (Pi.single k (1 : ℝ)) := by
      have h1 : H.frame v = ∑ k : Fin H.dim, H.frame v k • (Pi.single k (1 : ℝ) : Fin H.dim → ℝ) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      calc v = H.frame.symm (H.frame v) := (H.frame.symm_apply_apply v).symm
        _ = H.frame.symm (∑ k : Fin H.dim, H.frame v k • (Pi.single k (1 : ℝ) : Fin H.dim → ℝ)) := by
            conv_lhs => rw [h1]
        _ = _ := by rw [map_sum]; exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _
    change T_clm t v = T_lin t v
    conv_rhs => rw [hv]
    simp [T_clm, ContinuousLinearMap.sum_apply, map_sum, map_smul]
  · have hT_pt : ∀ v : I.V, ContinuousAt (fun t : ℝ => T_lin t v) 0 := fun v => by
      have hpt_at := (contDiffAt_pt_triple hg (g.u p q) (H.center i') (g.u p q)
        x₀ (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p q) v)
        (mem_chart_source I.V _) hx₀_fit htgt0).continuousAt
      rw [← hc0] at hpt_at
      have harg : ContinuousAt (fun t : ℝ =>
          ((c₁ (g.u p q), mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p q) v), c_ut t)) 0 :=
        Filter.Tendsto.prod_mk_nhds continuousAt_const hc_cont
      have hcomp : ContinuousAt (fun t : ℝ =>
          mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (c₀.symm (c_ut t))
            (g.tube.pt (c₁.symm (c₁ (g.u p q))) (c₀.symm (c_ut t))
              (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁.symm (c₁ (g.u p q))
                (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p q) v)))) 0 :=
        hpt_at.tendsto.comp harg.tendsto
      refine hcomp.congr (Eventually.of_forall fun t => ?_)
      have hv_eq : mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁.symm (c₁ (g.u p q))
          (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p q) v) = v :=
        mfderiv_chart_symm_comp_chart (g.u p q) (mem_chart_source I.V _) v
      have hq_eq : c₁.symm (c₁ (g.u p q)) = g.u p q := c₁.left_inv (mem_chart_source I.V _)
      change mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (c₀.symm (c_ut t))
          (g.tube.pt (c₁.symm (c₁ (g.u p q))) (c₀.symm (c_ut t))
            (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁.symm (c₁ (g.u p q))
              (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p q) v))) =
        mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (c₀.symm (c_ut t))
          (g.tube.pt (g.u p q) (c₀.symm (c_ut t)) v)
      rw [hv_eq, hq_eq]
    have hterm : ∀ k : Fin H.dim, ContinuousAt (fun t : ℝ =>
        ((ContinuousLinearMap.proj (R := ℝ) k).comp H.frame.toContinuousLinearMap).smulRight
          (T_lin t (H.frame.symm (Pi.single k (1 : ℝ))))) 0 := fun k =>
      (ContinuousLinearMap.smulRightL ℝ I.V I.V
        ((ContinuousLinearMap.proj (R := ℝ) k).comp H.frame.toContinuousLinearMap)).continuous.continuousAt.comp
        (hT_pt _)
    exact tendsto_finset_sum Finset.univ fun k _ => hterm k

/-- Parallel transport `g.tube.pt` drops out of the `t = 0` derivative of the residual along the
gluing ray `u_t t = (w.tuple p (ξ + t • ξ')).map` whenever `(w.f p).F ξ = 0`. -/
theorem hasDerivAt_transport_glue (hg : g.Good) (hp : p ∈ g.D.Ω) (hw_sp : w.SpacesAt p)
    {ξ : (w.f p).X} (hdom : ξ ∈ w.dom p) (hF0 : (w.f p).F ξ = 0)
    (hF_diff : DifferentiableAt ℝ (w.f p).F ξ) (ξ' : (w.f p).X)
    (e : MarkedCurve.Iso a.val.domain
      (dropAux (n := I.n) (r := g.D.S.stab.ℓ) (g.D.S.P.obj (g.D.base p)).val))
    (hmap : ∀ c, (w.tuple p ξ).map (g.D.S.P.realise (g.D.base p) (e.hom c)) = a.val.u c)
    (H : Cover a.val) (i' : Fin H.count)
    {y : PlaneCoord} (hy : y ∈ H.core i' \ nodeSet (g := g) (p := p) H i' e)
    {R : ℝ → I.V}
    (hR_eq : ∀ᶠ t : ℝ in 𝓝 0,
      w.form p ((w.f p).F (ξ + t • ξ')) (normIso (g := g) (p := p) e ((H.coord i').symm y))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (normIso (g := g) (p := p) e) ((H.coord i').symm y)
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i').symm y (planeDir 0))) =
      g.tube.pt ((w.tuple p (ξ + t • ξ')).map ((g.D.norm p).ν (normIso (g := g) (p := p) e ((H.coord i').symm y))))
        (g.u p ((g.D.norm p).ν (normIso (g := g) (p := p) e ((H.coord i').symm y)))) (R t))
    (hdom_ev : ∀ᶠ t : ℝ in 𝓝 0, ξ + t • ξ' ∈ w.dom p) :
    letI := I.J.ac.manifold
    let z := (H.coord i').symm y
    let q := (g.D.norm p).ν (normIso (g := g) (p := p) e z)
    let u_t : ℝ → a.val.domain.curve.C → I.X :=
      fun t c => (w.tuple p (ξ + t • ξ')).map (g.D.S.P.realise (g.D.base p) (e.hom c))
    HasDerivAt
      (fun t : ℝ => H.frame
        (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V (H.center i')) (u_t t (a.val.domain.curve.ν z)) (R t)))
      (H.frame (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V (H.center i')) (a.val.u (a.val.domain.curve.ν z))
        (g.tube.pt (g.u p q) (a.val.u (a.val.domain.curve.ν z))
          (w.form p (fderiv ℝ (w.f p).F ξ ξ') (normIso (g := g) (p := p) e z)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (normIso (g := g) (p := p) e) z
              (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i').symm y (planeDir 0))))))) 0 := by
  letI := I.J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, I.V) ∞ I.X := I.J.ac.manifold
  set z := (H.coord i').symm y
  set z_g := normIso (g := g) (p := p) e z
  set q := (g.D.norm p).ν z_g
  set v_g : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (normIso (g := g) (p := p) e) z
    (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i').symm y (planeDir 0))
  let c₀ := chartAt I.V (H.center i')
  let u_t : ℝ → a.val.domain.curve.C → I.X :=
    fun t c => (w.tuple p (ξ + t • ξ')).map (g.D.S.P.realise (g.D.base p) (e.hom c))
  have hq_norm : g.D.S.P.realise (g.D.base p) (e.hom (a.val.domain.curve.ν z)) = q :=
    (normIso_ν (g := g) (p := p) e z).symm
  have hu_eq : ∀ t, u_t t (a.val.domain.curve.ν z) = (w.tuple p (ξ + t • ξ')).map q := fun t => by
    dsimp only [u_t]; rw [hq_norm]
  have hu0 : u_t 0 (a.val.domain.curve.ν z) = a.val.u (a.val.domain.curve.ν z) := by
    dsimp only [u_t]; rw [zero_smul, add_zero, hmap]
  have hy_fit : a.val.u (a.val.domain.curve.ν z) ∈ c₀.source := H.fits i' y (subset_closure hy.1)
  have htgt0 : (g.u p q, a.val.u (a.val.domain.curve.ν z)) ∈ g.tube.target := by
    have h1 := (hg.2.2.2.1.2.2.2.2.2.2.1 _ (hdom.2.2.1 q)).1
    have huq : g.tube.exp (g.u p q) (w.fld p ξ q) = a.val.u (a.val.domain.curve.ν z) := by
      rw [← hmap, hq_norm]; rfl
    rwa [huq] at h1
  have hray_cont : ContinuousAt (fun t : ℝ => u_t t (a.val.domain.curve.ν z)) 0 :=
    (glue_ray_continuousAt hg hdom ξ' q).congr (Eventually.of_forall fun t => (hu_eq t).symm)
  let c_ut : ℝ → I.V := fun t => c₀ (u_t t (a.val.domain.curve.ν z))
  have hc0 : c_ut 0 = c₀ (a.val.u (a.val.domain.curve.ν z)) := by dsimp only [c_ut]; rw [hu0]
  have hc_cont : ContinuousAt c_ut 0 :=
    (c₀.continuousAt (by rw [hu0]; exact hy_fit)).comp hray_cont
  obtain ⟨T_clm, hT_apply, hT_cont⟩ := exists_transport_clm hg H i' q hy_fit htgt0 hc0 hc_cont
  have hF_deriv := hasDerivAt_form_F hg hp hw_sp hF_diff ξ' z_g v_g
  have hF_zero : w.form p ((w.f p).F (ξ + (0 : ℝ) • ξ')) z_g v_g = 0 := by
    rw [zero_smul, add_zero, hF0, map_zero]; rfl
  have hmain := hasDerivAt_clm_apply_of_zero hT_cont hF_zero hF_deriv
  have hT0 : T_clm 0 (w.form p (fderiv ℝ (w.f p).F ξ ξ') z_g v_g) =
      mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (a.val.u (a.val.domain.curve.ν z))
        (g.tube.pt (g.u p q) (a.val.u (a.val.domain.curve.ν z))
          (w.form p (fderiv ℝ (w.f p).F ξ ξ') z_g v_g)) := by
    rw [hT_apply, hc0, c₀.left_inv hy_fit]
  rw [hT0] at hmain
  have hframed := H.frame.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hmain
  refine hframed.congr_of_eventuallyEq ?_
  have ht_src : ∀ᶠ t : ℝ in 𝓝 0, u_t t (a.val.domain.curve.ν z) ∈ c₀.source :=
    hray_cont.preimage_mem_nhds (by rw [hu0]; exact c₀.open_source.mem_nhds hy_fit)
  filter_upwards [ht_src, hR_eq, hdom_ev] with t ht_s hRt hdt
  have hmem_tgt : (g.u p q, u_t t (a.val.domain.curve.ν z)) ∈ g.tube.target := by
    have h1 := (hg.2.2.2.1.2.2.2.2.2.2.1 _ (hdt.2.2.1 q)).1
    have huq : g.tube.exp (g.u p q) (w.fld p (ξ + t • ξ') q) = u_t t (a.val.domain.curve.ν z) := by
      rw [hu_eq]; rfl
    rwa [huq] at h1
  have hmem_rev : (u_t t (a.val.domain.curve.ν z), g.u p q) ∈ g.tube.target :=
    (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ hmem_tgt).1
  simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe, hT_apply, c_ut]
  rw [c₀.left_inv ht_s]
  refine congrArg (fun v => H.frame (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (u_t t (a.val.domain.curve.ν z)) v)) ?_
  rw [hRt, ← hu_eq t]
  exact ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ hmem_rev).2.2.2 (R t)).1.symm

end TransportGlue

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization
