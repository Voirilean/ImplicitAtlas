import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.VelChart
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.DbarOp

/-!
# Pointwise chart formula and algebraic identification for `normalizedDbar`

Helper lemmas factored out of `DbarId` to keep elaboration fast and modular:
1. `dbarOp_applySmooth_eq`: identifies the linearized `dbar` expression in `H.frame` with
   `(dbarOp H i').applySmooth u_src y`.
2. `dbar_pointwise_chart_eq`: rewrites `normalizedDbar` along the gluing ray in `chartAt I.V (H.center i')`
   using `fderiv ℝ (U_chart t) y` and `JChart`.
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

section DbarChart

variable {I : Context} {g : G I} {w : W g} {p : g.D.P}
  {a : StableThickened I.J I.β (FinFam I.data I.B)}

local instance : FiniteDimensional ℝ I.V := I.J.ac.finite

/-- Algebraic identification of the linearized `dbar` derivative in `H.frame` with
`(dbarOp H i').applySmooth u_src y`. -/
lemma dbarOp_applySmooth_eq (H : Cover a.val) (i' : Fin H.count) (y : PlaneCoord)
    (u_src : PlaneCoord → Fin H.dim → ℝ) (hu_cd : ContDiffAt ℝ 1 u_src y) :
    let ξ_V : PlaneCoord → I.V := fun x => H.frame.symm (u_src x)
    let U₀ : PlaneCoord → I.V := baseChartMap H i'
    H.frame ((1 / 2 : ℝ) • (fderiv ℝ ξ_V y (planeDir 0) +
      ((fderiv ℝ (JChart I.J (H.center i')) (U₀ y) (ξ_V y)) (fderiv ℝ U₀ y (jCoord H i' y)) +
        JChart I.J (H.center i') (U₀ y) (fderiv ℝ ξ_V y (jCoord H i' y))))) =
    (dbarOp H i').applySmooth u_src y := by
  intro ξ_V U₀
  have hframe_d : ∀ w : PlaneCoord, H.frame (fderiv ℝ ξ_V y w) = fderiv ℝ u_src y w := by
    intro w
    have h1 : fderiv ℝ ξ_V y = H.frame.symm.toContinuousLinearMap.comp (fderiv ℝ u_src y) :=
      (H.frame.symm.toContinuousLinearMap.hasFDerivAt.comp y
        (hu_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [h1]; exact H.frame.apply_symm_apply _
  have hbasis : ∀ v' : I.V,
      v' = ∑ k : Fin H.dim, H.frame v' k • H.frame.symm (Pi.single k (1 : ℝ)) := by
    intro v'
    have hfv : H.frame v' =
        ∑ k : Fin H.dim, H.frame v' k • (Pi.single k (1 : ℝ) : Fin H.dim → ℝ) := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    calc v' = H.frame.symm (H.frame v') := (H.frame.symm_apply_apply v').symm
      _ = H.frame.symm (∑ k : Fin H.dim,
            H.frame v' k • (Pi.single k (1 : ℝ) : Fin H.dim → ℝ)) := by conv_lhs => rw [hfv]
      _ = _ := by rw [map_sum]; exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _
  have hJmul : ∀ v' : I.V,
      H.frame (JChart I.J (H.center i') (U₀ y) v') = (JMat H i' y).mulVec (H.frame v') := by
    intro v'; ext j; conv_lhs => rw [hbasis v']
    simp [map_sum, map_smul, Finset.sum_apply, Matrix.mulVec, dotProduct, JMat, mul_comm, U₀]
  have hj_decomp : jCoord H i' y =
      jCoord H i' y 0 • planeDir 0 + jCoord H i' y 1 • planeDir 1 := by
    ext d; fin_cases d <;> simp [planeDir]
  have hBmul : H.frame ((fderiv ℝ (JChart I.J (H.center i')) (U₀ y) (ξ_V y))
      (fderiv ℝ U₀ y (jCoord H i' y))) =
      (2 : ℝ) • ((dbarOp H i').B y).mulVec (u_src y) := by
    ext j
    have hξ_exp : ξ_V y = ∑ k : Fin H.dim, u_src y k • H.frame.symm (Pi.single k (1 : ℝ)) := by
      simpa [ξ_V, H.frame.apply_symm_apply] using hbasis (ξ_V y)
    conv_lhs => rw [hξ_exp]
    simp only [map_sum, map_smul, ContinuousLinearMap.coe_sum', ContinuousLinearMap.coe_smul',
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, dbarOp, U₀]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; ring
  ext j
  simp only [map_smul, map_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    hframe_d, hJmul, hBmul]
  rw [hj_decomp, map_add, map_smul, map_smul]
  simp only [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet, Fin.sum_univ_two, dbarOp,
    ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, Pi.add_apply, Pi.smul_apply,
    Matrix.smul_mulVec_assoc, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_smul, smul_eq_mul]
  ring

/-- Pointwise expression for `normalizedDbar` along the gluing ray in `chartAt I.V (H.center i')`. -/
lemma dbar_pointwise_chart_eq (hg : g.Good) (hp : p ∈ g.D.Ω) (hw_sp : w.SpacesAt p)
    {ξ : (w.f p).X} (ξ' : (w.f p).X)
    (e : MarkedCurve.Iso a.val.domain
      (dropAux (n := I.n) (r := g.D.S.stab.ℓ) (g.D.S.P.obj (g.D.base p)).val))
    (H : Cover a.val) (i' : Fin H.count)
    {y : PlaneCoord} (hy : y ∈ H.core i' \ nodeSet (g := g) (p := p) H i' e)
    (t : ℝ)
    (ht_tb : (⟨g.u p ((g.D.norm p).ν (normIso (g := g) (p := p) e ((H.coord i').symm y))),
      w.fld p (ξ + t • ξ') ((g.D.norm p).ν (normIso (g := g) (p := p) e ((H.coord i').symm y)))⟩ : I.TX)
      ∈ g.tube.source)
    (ht_s : (w.tuple p (ξ + t • ξ')).map
        (g.D.S.P.realise (g.D.base p) (e.hom (a.val.domain.curve.ν ((H.coord i').symm y))))
      ∈ (chartAt I.V (H.center i')).source) :
    letI := I.J.ac.manifold
    let z := (H.coord i').symm y
    let u_t : a.val.domain.curve.C → I.X :=
      fun c => (w.tuple p (ξ + t • ξ')).map (g.D.S.P.realise (g.D.base p) (e.hom c))
    let U_chart : PlaneCoord → I.V := fun x => chartAt I.V (H.center i') (u_t (a.val.domain.curve.ν ((H.coord i').symm x)))
    mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V (H.center i')) (u_t (a.val.domain.curve.ν z))
      (normalizedDbar I.J a.val.domain.curve.surface a.val.domain.curve.ν u_t z
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i').symm y (planeDir 0))) =
    (1 / 2 : ℝ) • (fderiv ℝ U_chart y (planeDir 0) +
      JChart I.J (H.center i') (U_chart y) (fderiv ℝ U_chart y (jCoord H i' y))) := by
  letI := I.J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, I.V) ∞ I.X := I.J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, I.V) 1 I.X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ (g.D.Riem p) := (g.D.norm p).surface.smooth
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.val.domain.curve.N := a.val.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, ℂ) 1 a.val.domain.curve.N := IsManifold.of_le (n := ∞) (mod_cast le_top)
  set z := (H.coord i').symm y
  let z_of : PlaneCoord → g.D.Riem p := fun x => normIso (g := g) (p := p) e ((H.coord i').symm x)
  let q_of : PlaneCoord → g.D.C p := fun x => (g.D.norm p).ν (z_of x)
  let c₀ := chartAt I.V (H.center i')
  let c₁ := chartAt I.V (g.u p (q_of y))
  let u_t : a.val.domain.curve.C → I.X :=
    fun c => (w.tuple p (ξ + t • ξ')).map (g.D.S.P.realise (g.D.base p) (e.hom c))
  let U_chart : PlaneCoord → I.V := fun x => c₀ (u_t (a.val.domain.curve.ν ((H.coord i').symm x)))
  let b : PlaneCoord → I.V := fun x => c₁ (g.u p (q_of x))
  let v₀_f : PlaneCoord → I.V := fun x => mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p (q_of x)) (w.fld p ξ (q_of x))
  let v'_f : PlaneCoord → I.V := fun x => mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p (q_of x)) (w.fld p ξ' (q_of x))
  have hy_tgt : y ∈ (H.coord i').target := (H.compact i').2 (subset_closure hy.1)
  have htriple := velChart_triple_contDiffAt hg hp hw_sp ξ ξ' e H i' hy.1 hy.2
  have hb_cd : ContDiffAt ℝ 1 b y := htriple.1
  have hv0_cd : ContDiffAt ℝ 1 v₀_f y := htriple.2.1
  have hv'_cd : ContDiffAt ℝ 1 v'_f y := htriple.2.2
  have hz_sm : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ z_of y :=
    (contMDiff_normIso_real (g := g) (p := p) e _).comp y
      ((H.inv i').contMDiffAt ((H.coord i').open_target.mem_nhds hy_tgt))
  have hu_src : ∀ᶠ x in 𝓝 y, g.u p (q_of x) ∈ c₁.source :=
    ((hg.2.2.2.2.1.2.2 p hp).1.continuous.continuousAt.comp hz_sm.continuousAt).preimage_mem_nhds
      (c₁.open_source.mem_nhds (mem_chart_source I.V _))
  have hd_coord : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i') z :=
    (H.smooth i').mdifferentiableOn (mod_cast le_top) |>.mdifferentiableAt
      ((H.coord i').open_source.mem_nhds ((H.coord i').map_target hy_tgt))
  have hd_inv : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i').symm y :=
    (H.inv i').mdifferentiableOn (mod_cast le_top) |>.mdifferentiableAt
      ((H.coord i').open_target.mem_nhds hy_tgt)
  have hd_c₀ : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (u_t (a.val.domain.curve.ν z)) :=
    (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, I.V)) (H := I.V) (x := H.center i')).mdifferentiableOn
      (mod_cast le_top) |>.mdifferentiableAt (c₀.open_source.mem_nhds ht_s)
  have hd_ut : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (u_t ∘ a.val.domain.curve.ν) z := by
    let g_t : PlaneCoord → I.V × I.V := fun x => (b x, v₀_f x + t • v'_f x)
    have hd_gt : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V × I.V) g_t y :=
      ((hb_cd.differentiableAt (by simp)).prod
        ((hv0_cd.differentiableAt (by simp)).add ((hv'_cd.differentiableAt (by simp)).const_smul t))).mdifferentiableAt
    let s_t : I.V × I.V → I.TX :=
      (extChartAt 𝓘(ℝ, I.V).tangent (⟨g.u p (q_of y), (0 : I.V)⟩ : I.TX)).symm
    have hd_st : MDifferentiableAt 𝓘(ℝ, I.V × I.V) 𝓘(ℝ, I.V).tangent s_t (g_t y) :=
      ((contMDiffOn_extChartAt_symm (n := ∞) (I := 𝓘(ℝ, I.V).tangent)
        (x := (⟨g.u p (q_of y), (0 : I.V)⟩ : I.TX))).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓘(ℝ, I.V).tangent) _).mem_nhds
          (extChartAt_tangent_symm_val_and_mem (g.u p (q_of y))
            (c₁.map_source (mem_chart_source I.V _)) _).1)).mdifferentiableAt (by simp)
    have hs_y : s_t (g_t y) = ⟨g.u p (q_of y), w.fld p (ξ + t • ξ') (q_of y)⟩ := by
      dsimp only [s_t, g_t]
      rw [extChartAt_tangent_symm_val (g.u p (q_of y)) (c₁.map_source (mem_chart_source I.V _))]
      exact Bundle.TotalSpace.ext (c₁.left_inv (mem_chart_source I.V _))
        (heq_of_eq (by
          rw [map_add, map_smul, map_add, map_smul]
          erw [mfderiv_chart_symm_comp_chart (g.u p (q_of y)) (mem_chart_source I.V _) (w.fld p ξ (q_of y)),
               mfderiv_chart_symm_comp_chart (g.u p (q_of y)) (mem_chart_source I.V _) (w.fld p ξ' (q_of y))]
          rfl))
    have hd_exp : MDifferentiableAt 𝓘(ℝ, I.V).tangent 𝓘(ℝ, I.V)
        (fun r : I.TX => g.tube.exp r.1 r.2) (s_t (g_t y)) := by
      rw [hs_y]; exact (hg.2.2.2.1.2.2.1.contMDiffAt (hg.2.2.2.1.1.mem_nhds ht_tb)).mdifferentiableAt (by simp)
    have hcomp_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V)
        (fun z' => g.tube.exp (s_t (g_t (H.coord i' z'))).1 (s_t (g_t (H.coord i' z'))).2) z := by
      have h1 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V)
          (fun x => g.tube.exp (s_t (g_t x)).1 (s_t (g_t x)).2) (H.coord i' z) := by
        rw [(H.coord i').right_inv hy_tgt]
        exact (hd_exp.comp (g_t y) hd_st).comp y hd_gt
      exact h1.comp z hd_coord
    refine hcomp_md.congr_of_eventuallyEq ?_
    have hz_src : ∀ᶠ z' in 𝓝 z, z' ∈ (H.coord i').source :=
      (H.coord i').open_source.mem_nhds ((H.coord i').map_target hy_tgt)
    have hzu_src : ∀ᶠ z' in 𝓝 z, g.u p (q_of (H.coord i' z')) ∈ c₁.source :=
      hd_coord.continuousAt.eventually (by rw [(H.coord i').right_inv hy_tgt]; exact hu_src)
    filter_upwards [hz_src, hzu_src] with z' hz'_src hux
    have hinv_z' : (H.coord i').symm (H.coord i' z') = z' := (H.coord i').left_inv hz'_src
    have hq_norm : g.D.S.P.realise (g.D.base p) (e.hom (a.val.domain.curve.ν z')) = q_of (H.coord i' z') := by
      dsimp only [q_of, z_of]; rw [hinv_z']; exact (normIso_ν (g := g) (p := p) e z').symm
    dsimp only [Function.comp_apply, u_t, s_t, g_t]
    rw [extChartAt_tangent_symm_val (g.u p (q_of y)) (c₁.map_source hux),
      c₁.left_inv hux, hq_norm]
    dsimp only
    rw [map_add, map_smul]
    erw [mfderiv_chart_symm_comp_chart (g.u p (q_of y)) hux (w.fld p ξ (q_of (H.coord i' z'))),
         mfderiv_chart_symm_comp_chart (g.u p (q_of y)) hux (w.fld p ξ' (q_of (H.coord i' z')))]
    rw [show w.fld p ξ (q_of (H.coord i' z')) + t • w.fld p ξ' (q_of (H.coord i' z')) =
        w.fld p (ξ + t • ξ') (q_of (H.coord i' z')) from by rw [map_add, map_smul]; rfl]
    rfl
  have hcomp_U : ∀ w : PlaneCoord,
      mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (u_t (a.val.domain.curve.ν z))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (u_t ∘ a.val.domain.curve.ν) z
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i').symm y w)) =
      fderiv ℝ U_chart y w := by
    intro w
    have h1 := mfderiv_comp y (hd_c₀.comp z hd_ut) hd_inv
    have h2 := mfderiv_comp z hd_c₀ hd_ut
    have h3 : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) U_chart y =
        (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (u_t (a.val.domain.curve.ν z))).comp
          ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (u_t ∘ a.val.domain.curve.ν) z).comp
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i').symm y)) := by
      refine h1.trans ?_
      change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (c₀ ∘ u_t ∘ a.val.domain.curve.ν) z).comp
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i').symm y) = _
      rw [h2]; rfl
    rw [← mfderiv_eq_fderiv, h3]; rfl
  have hj_eq : a.val.domain.curve.surface.j z
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i').symm y (planeDir 0)) =
      mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i').symm y (jCoord H i' y) := by
    have hev : (H.coord i').symm ∘ (H.coord i') =ᶠ[𝓝 z] id :=
      Filter.eventually_of_mem ((H.coord i').open_source.mem_nhds ((H.coord i').map_target hy_tgt))
        fun z' hz' => (H.coord i').left_inv hz'
    have hcid : (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i').symm y).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (H.coord i') z) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) z) := by
      have hrl : H.coord i' z = y := (H.coord i').right_inv hy_tgt
      rw [← hrl, ← mfderiv_comp z (hrl.symm ▸ hd_inv) hd_coord, hev.mfderiv_eq, mfderiv_id]
    exact (congrArg (fun L => L (a.val.domain.curve.surface.j z
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i').symm y (planeDir 0)))) hcid).symm
  have hJ_conj : ∀ w : TangentSpace 𝓘(ℝ, I.V) (u_t (a.val.domain.curve.ν z)),
      mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (u_t (a.val.domain.curve.ν z))
        (I.J.ac.endo (u_t (a.val.domain.curve.ν z)) w) =
      JChart I.J (H.center i') (U_chart y)
        (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (u_t (a.val.domain.curve.ν z)) w) := by
    intro w
    have hinv_p : c₀.symm (U_chart y) = u_t (a.val.domain.curve.ν z) := c₀.left_inv ht_s
    have hev : c₀.symm ∘ c₀ =ᶠ[𝓝 (u_t (a.val.domain.curve.ν z))] id :=
      Filter.eventually_of_mem (c₀.open_source.mem_nhds ht_s) fun q hq => c₀.left_inv hq
    have hd_s : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀.symm (c₀ (u_t (a.val.domain.curve.ν z))) :=
      (contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, I.V)) (H := I.V) (x := H.center i')).mdifferentiableOn
        (mod_cast le_top) |>.mdifferentiableAt (c₀.open_target.mem_nhds (c₀.map_source ht_s))
    have hcid : (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀.symm (c₀ (u_t (a.val.domain.curve.ν z)))).comp
        (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (u_t (a.val.domain.curve.ν z))) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, I.V) (u_t (a.val.domain.curve.ν z))) := by
      rw [← mfderiv_comp (u_t (a.val.domain.curve.ν z)) hd_s hd_c₀, hev.mfderiv_eq, mfderiv_id]
    have hw : mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀.symm (U_chart y)
        (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (u_t (a.val.domain.curve.ν z)) w) = w :=
      congrArg (fun L => L w) hcid
    change mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (u_t (a.val.domain.curve.ν z))
        (I.J.ac.endo (u_t (a.val.domain.curve.ν z)) w) =
      mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (c₀.symm (U_chart y))
        (I.J.ac.endo (c₀.symm (U_chart y))
          (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀.symm (U_chart y)
            (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (u_t (a.val.domain.curve.ν z)) w)))
    rw [hw, hinv_p]
  unfold normalizedDbar curveDbar ImplicitAtlas.Full.AN.antilinearPart
  simp only [ContinuousLinearMap.coe_coe, map_smul, map_add, one_div]
  rw [hcomp_U (planeDir 0), hj_eq, hJ_conj, hcomp_U (jCoord H i' y)]

end DbarChart

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization
