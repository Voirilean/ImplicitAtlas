import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.VelChart
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.LiftPath

/-!
# Moving divisor intersection roots along the gluing ray and local bump compensators

1. `glueLift`: the moving lift `φ_t t j : a.val.domain.curve.C → (FinFam I.data I.B j).C`
   associated to the gluing ray `ξ + t • ξ'`.
2. `exists_moving_root_glue`: at a regular transverse intersection point `p₀` of `a.val.u` with
   `d.D.carrier`, builds a `C¹` moving root `x_path : ℝ → PlaneCoord` along the gluing ray
   `u_t t c = (w.tuple p (ξ + t • ξ')).map (g.D.S.P.realise (g.D.base p) (e.hom c))` with
   `x_path 0 = x₀` and `HasDerivAt x_path (-D.e₀.symm (D.π₀ (mfderiv c₀ (a.val.u p₀) (velDir ξ ξ' e p₀)))) 0`.
3. `exists_local_compensator_stab`: given bump sections `v₀, v₁ : M₁.U` whose normal derivatives
   at `p₀` are `(1, 0)` and `(0, 1)`, produces a `C¹` local compensator `δ_of : PlaneCoord → ℝ × ℝ`
   keeping `vary b₁` on `d.D.carrier`.
-/

noncomputable section

set_option maxHeartbeats 1500000

open scoped Manifold ContDiff ENNReal Topology BigOperators
open Filter Set Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization

section PertRoot

variable {I : Context} {g : G I} {w : W g} {p : g.D.P}
  {a : StableThickened I.J I.β (FinFam I.data I.B)}

/-- Moving lift on `a.val.domain.curve.C` induced by the gluing ray `ξ + t • ξ'`. -/
def glueLift (ξ ξ' : (w.f p).X)
    (e : MarkedCurve.Iso a.val.domain
      (dropAux (n := I.n) (r := g.D.S.stab.ℓ) (g.D.S.P.obj (g.D.base p)).val))
    (t : ℝ) (j : ↥I.B) (c : a.val.domain.curve.C) : (FinFam I.data I.B j).C :=
  g.D.S.lifting (fun k => (w.pts p (ξ + t • ξ') k).val) j
    (g.D.S.P.realise (g.D.base p) (e.hom c)).val

/-- Strict Fréchet derivative of `(t, x) ↦ D.π₀ (D.c₀ (u_t t (ν ((M₁.H.coord D.i₀).symm x))))`
at `(0, x₀)` along the gluing ray `ξ + t • ξ'`. -/
private theorem glue_chart_hasStrictFDerivAt (hg : g.Good) (hp : p ∈ g.D.Ω) (hw_sp : w.SpacesAt p)
    {ξ : (w.f p).X} (hdom : ξ ∈ w.dom p) (ξ' : (w.f p).X)
    (e : MarkedCurve.Iso a.val.domain
      (dropAux (n := I.n) (r := g.D.S.stab.ℓ) (g.D.S.P.obj (g.D.base p)).val))
    (hmap : ∀ c, (w.tuple p ξ).map (g.D.S.P.realise (g.D.base p) (e.hom c)) = a.val.u c)
    {k₁ : ℕ} (M₁ : Model a.val k₁ 2)
    {d : ThickeningDatum I.g I.n I.atlas I.J} {p₀ : a.val.domain.curve.C}
    (D : CodimTwoPointData M₁.H d p₀)
    (hx₀_reg : M₁.H.coord D.i₀ (branchAt a.val.domain p₀) ∉ nodeSet (g := g) (p := p) M₁.H D.i₀ e) :
    letI := I.J.ac.manifold
    let z₀ := branchAt a.val.domain p₀
    let x₀ := M₁.H.coord D.i₀ z₀
    let u_t : ℝ → a.val.domain.curve.C → I.X :=
      fun t c => (w.tuple p (ξ + t • ξ')).map (g.D.S.P.realise (g.D.base p) (e.hom c))
    let w_dir : ℝ × ℝ :=
      D.π₀ (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) D.c₀ (a.val.u p₀) (velDir (g := g) (w := w) (p := p) ξ ξ' e p₀))
    HasStrictFDerivAt
      (fun q : ℝ × PlaneCoord =>
        D.π₀ (D.c₀ (u_t q.1 (a.val.domain.curve.ν ((M₁.H.coord D.i₀).symm q.2)))))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w_dir).comp (ContinuousLinearMap.fst ℝ ℝ PlaneCoord) +
        D.e₀.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ PlaneCoord))
      (0, x₀) := by
  letI := I.J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.val.domain.curve.N := a.val.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, I.V) ∞ I.X := I.J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, I.V) 1 I.X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  haveI : FiniteDimensional ℝ I.V := I.J.ac.finite
  set z₀ := branchAt a.val.domain p₀
  have hνz₀ : a.val.domain.curve.ν z₀ = p₀ := branchAt_spec a.val.domain p₀
  set x₀ := M₁.H.coord D.i₀ z₀
  have hx₀_tgt : x₀ ∈ (M₁.H.coord D.i₀).target := (M₁.H.coord D.i₀).map_source D.hz₀_src
  have hinv_x₀ : (M₁.H.coord D.i₀).symm x₀ = z₀ := (M₁.H.coord D.i₀).left_inv D.hz₀_src
  set q₀_pt : g.D.C p := (g.D.norm p).ν (normIso (g := g) (p := p) e z₀)
  have hq₀_eq : g.D.S.P.realise (g.D.base p) (e.hom p₀) = q₀_pt := by
    rw [← hνz₀]; exact (normIso_ν (g := g) (p := p) e z₀).symm
  let c' := chartAt I.V (M₁.H.center D.i₀)
  let c₁ := chartAt I.V (g.u p q₀_pt)
  have hu_c' : a.val.u p₀ ∈ c'.source := by
    have := M₁.H.fits D.i₀ x₀ (subset_closure D.hx₀_core)
    rwa [hinv_x₀, hνz₀] at this
  have hq₀_exp : g.tube.exp (g.u p q₀_pt) (w.fld p ξ q₀_pt) = a.val.u p₀ := by
    rw [← hmap p₀, hq₀_eq]; rfl
  let q_of : PlaneCoord → g.D.C p :=
    fun x => (g.D.norm p).ν (normIso (g := g) (p := p) e ((M₁.H.coord D.i₀).symm x))
  have hq_of_x₀ : q_of x₀ = q₀_pt := by dsimp only [q_of]; rw [hinv_x₀]
  have htriple := velChart_triple_contDiffAt (a := a) hg hp hw_sp ξ ξ' e M₁.H D.i₀
    D.hx₀_core hx₀_reg
  have htriple' :
      ContDiffAt ℝ 1 (fun x => c₁ (g.u p (q_of x))) x₀ ∧
      ContDiffAt ℝ 1 (fun x => mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p (q_of x)) (w.fld p ξ (q_of x))) x₀ ∧
      ContDiffAt ℝ 1 (fun x => mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p (q_of x)) (w.fld p ξ' (q_of x))) x₀ := by
    have hstep : ∀ q₁ q₂ : g.D.C p, q₁ = q₂ →
        (ContDiffAt ℝ 1 (fun x => chartAt I.V (g.u p q₁) (g.u p (q_of x))) x₀ ∧
         ContDiffAt ℝ 1 (fun x => mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V (g.u p q₁)) (g.u p (q_of x)) (w.fld p ξ (q_of x))) x₀ ∧
         ContDiffAt ℝ 1 (fun x => mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V (g.u p q₁)) (g.u p (q_of x)) (w.fld p ξ' (q_of x))) x₀) →
        (ContDiffAt ℝ 1 (fun x => chartAt I.V (g.u p q₂) (g.u p (q_of x))) x₀ ∧
         ContDiffAt ℝ 1 (fun x => mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V (g.u p q₂)) (g.u p (q_of x)) (w.fld p ξ (q_of x))) x₀ ∧
         ContDiffAt ℝ 1 (fun x => mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V (g.u p q₂)) (g.u p (q_of x)) (w.fld p ξ' (q_of x))) x₀) := by
      rintro _ _ rfl h; exact h
    exact hstep (q_of x₀) q₀_pt hq_of_x₀ htriple
  have hb_cd := htriple'.1
  have hv0_cd := htriple'.2.1
  have hv'_cd := htriple'.2.2
  have hE := expChart_deriv_formula hg (g.u p q₀_pt) (M₁.H.center D.i₀) (g.u p q₀_pt)
    (w.fld p ξ q₀_pt) (w.fld p ξ' q₀_pt) (mem_chart_source I.V _) (hdom.2.2.1 q₀_pt)
    (hq₀_exp.symm ▸ hu_c')
  let χ : I.V → ℝ × ℝ := fun y => D.π₀ (D.c₀ (c'.symm y))
  have hχ_cd : ContDiffAt ℝ ∞ χ (c' (a.val.u p₀)) := by
    have h1 : ContMDiffAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) ∞ c'.symm (c' (a.val.u p₀)) :=
      (contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, I.V)) (H := I.V) (x := M₁.H.center D.i₀)).contMDiffAt
        (c'.open_target.mem_nhds (c'.map_source hu_c'))
    have h2 : ContMDiffAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) ∞ D.c₀ (c'.symm (c' (a.val.u p₀))) :=
      (contMDiffOn_of_mem_maximalAtlas D.hc₀_atlas).contMDiffAt
        (D.c₀.open_source.mem_nhds (by rw [c'.left_inv hu_c']; exact D.hu_src))
    exact D.π₀.contDiff.contDiffAt.comp _ (h2.comp _ h1).contDiffAt
  let arg : ℝ × PlaneCoord → I.V × I.V := fun q =>
    (c₁ (g.u p (q_of q.2)),
      mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p (q_of q.2)) (w.fld p ξ (q_of q.2)) +
      q.1 • mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p (q_of q.2)) (w.fld p ξ' (q_of q.2)))
  have harg0 : arg (0, x₀) = (c₁ (g.u p q₀_pt),
      mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p q₀_pt) (w.fld p ξ q₀_pt)) := by
    have hstep : ∀ q₁ q₂ : g.D.C p, q₁ = q₂ →
        (c₁ (g.u p q₁),
          mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p q₁) (w.fld p ξ q₁) +
          (0 : ℝ) • mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p q₁) (w.fld p ξ' q₁)) =
        (c₁ (g.u p q₂),
          mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p q₂) (w.fld p ξ q₂)) := by
      rintro _ _ rfl; simp
    exact hstep (q_of x₀) q₀_pt hq_of_x₀
  have harg_cd : ContDiffAt ℝ 1 arg (0, x₀) :=
    (hb_cd.comp (0, x₀) contDiffAt_snd).prod
      ((hv0_cd.comp (0, x₀) contDiffAt_snd).add
        (contDiffAt_fst.smul (hv'_cd.comp (0, x₀) contDiffAt_snd)))
  have hE0 : expChart g (g.u p q₀_pt) (M₁.H.center D.i₀) (arg (0, x₀)) = c' (a.val.u p₀) := by
    rw [harg0]
    dsimp only [expChart]
    rw [c₁.left_inv (mem_chart_source I.V _)]
    erw [mfderiv_chart_symm_comp_chart (g.u p q₀_pt) (mem_chart_source I.V _) (w.fld p ξ q₀_pt)]
    rw [hq₀_exp]
  let G : ℝ × PlaneCoord → ℝ × ℝ := fun q => χ (expChart g (g.u p q₀_pt) (M₁.H.center D.i₀) (arg q))
  have hχ_cd1 : ContDiffAt ℝ 1 χ (expChart g (g.u p q₀_pt) (M₁.H.center D.i₀) (arg (0, x₀))) := by
    rw [hE0]; exact hχ_cd.of_le (mod_cast le_top)
  have hE_cd1 : ContDiffAt ℝ 1 (expChart g (g.u p q₀_pt) (M₁.H.center D.i₀)) (arg (0, x₀)) := by
    rw [harg0]; exact hE.1.of_le (mod_cast le_top)
  have hG_cd : ContDiffAt ℝ 1 G (0, x₀) :=
    (hχ_cd1.comp (arg (0, x₀)) hE_cd1).comp (0, x₀) harg_cd
  have hG_strict : HasStrictFDerivAt G (fderiv ℝ G (0, x₀)) (0, x₀) :=
    hG_cd.hasStrictFDerivAt le_rfl
  -- Check agreement of `G` with the target function near `(0, x₀)`.
  have hG_eq : G =ᶠ[𝓝 (0, x₀)] (fun q : ℝ × PlaneCoord =>
      D.π₀ (D.c₀ ((w.tuple p (ξ + q.1 • ξ')).map
        (g.D.S.P.realise (g.D.base p) (e.hom (a.val.domain.curve.ν ((M₁.H.coord D.i₀).symm q.2))))))) := by
    have hu_c1_ev : ∀ᶠ q : ℝ × PlaneCoord in 𝓝 (0, x₀), g.u p (q_of q.2) ∈ c₁.source := by
      have hcont : ContinuousAt (fun x => g.u p (q_of x)) x₀ :=
        ((hg.2.2.2.2.1.2.2 p hp).1.continuous.continuousAt.comp
          (((contMDiff_normIso_real (g := g) (p := p) e).continuous.continuousAt).comp
            ((M₁.H.inv D.i₀).continuousOn.continuousAt
              ((M₁.H.coord D.i₀).open_target.mem_nhds hx₀_tgt))))
      have hcont2 : ContinuousAt (fun q : ℝ × PlaneCoord => g.u p (q_of q.2)) (0, x₀) :=
        ContinuousAt.comp (g := fun x => g.u p (q_of x)) (f := Prod.snd) hcont continuousAt_snd
      exact hcont2.eventually
        (c₁.open_source.mem_nhds (by dsimp only; rw [hq_of_x₀]; exact mem_chart_source I.V _))
    have hE_src_ev : ∀ᶠ q : ℝ × PlaneCoord in 𝓝 (0, x₀),
        (w.tuple p (ξ + q.1 • ξ')).map (q_of q.2) ∈ c'.source := by
      -- Prove via `exp` continuous on `g.tube.source` and `arg` continuous.
      have harg_cont : ContinuousAt arg (0, x₀) := harg_cd.continuousAt
      have hsymm_cd : ContMDiffAt 𝓘(ℝ, I.V × I.V) 𝓘(ℝ, I.V).tangent ∞
          (extChartAt 𝓘(ℝ, I.V).tangent (⟨g.u p q₀_pt, (0 : I.V)⟩ : I.TX)).symm (arg (0, x₀)) := by
        rw [harg0]
        exact (contMDiffOn_extChartAt_symm (n := ∞) (I := 𝓘(ℝ, I.V).tangent)
          (x := (⟨g.u p q₀_pt, (0 : I.V)⟩ : I.TX))).contMDiffAt
          ((isOpen_extChartAt_target (I := 𝓘(ℝ, I.V).tangent) _).mem_nhds
            (extChartAt_tangent_symm_val_and_mem (g.u p q₀_pt)
              (c₁.map_source (mem_chart_source I.V _)) _).1)
      have hsymm0 : (extChartAt 𝓘(ℝ, I.V).tangent (⟨g.u p q₀_pt, (0 : I.V)⟩ : I.TX)).symm (arg (0, x₀)) =
          ⟨g.u p q₀_pt, w.fld p ξ q₀_pt⟩ := by
        rw [harg0, extChartAt_tangent_symm_val (g.u p q₀_pt) (c₁.map_source (mem_chart_source I.V _))]
        exact Bundle.TotalSpace.ext (c₁.left_inv (mem_chart_source I.V _))
          (heq_of_eq (mfderiv_chart_symm_comp_chart (g.u p q₀_pt) (mem_chart_source I.V _) _))
      have hexp_cont : ContinuousAt (fun r : I.TX => g.tube.exp r.1 r.2)
          ((extChartAt 𝓘(ℝ, I.V).tangent (⟨g.u p q₀_pt, (0 : I.V)⟩ : I.TX)).symm (arg (0, x₀))) := by
        rw [hsymm0]; exact (hg.2.2.2.1.2.2.1.contMDiffAt (hg.2.2.2.1.1.mem_nhds (hdom.2.2.1 q₀_pt))).continuousAt
      have htot := (hexp_cont.comp hsymm_cd.continuousAt).comp harg_cont
      have htot_ev := htot.eventually (c'.open_source.mem_nhds (by
        dsimp only [Function.comp_apply]; rw [hsymm0, hq₀_exp]; exact hu_c'))
      filter_upwards [hu_c1_ev, htot_ev] with q hq1 hq2
      dsimp only [Function.comp_apply] at hq2
      rw [extChartAt_tangent_symm_val (g.u p q₀_pt) (c₁.map_source hq1), c₁.left_inv hq1] at hq2
      dsimp only at hq2
      rw [map_add, map_smul] at hq2
      erw [mfderiv_chart_symm_comp_chart (g.u p q₀_pt) hq1 (w.fld p ξ (q_of q.2)),
           mfderiv_chart_symm_comp_chart (g.u p q₀_pt) hq1 (w.fld p ξ' (q_of q.2))] at hq2
      have hsum : w.fld p ξ (q_of q.2) + q.1 • w.fld p ξ' (q_of q.2) = w.fld p (ξ + q.1 • ξ') (q_of q.2) := by
        rw [map_add, map_smul]; rfl
      rw [hsum] at hq2
      exact hq2
    filter_upwards [hu_c1_ev, hE_src_ev] with q hq1 hq2
    have hq_norm : g.D.S.P.realise (g.D.base p) (e.hom (a.val.domain.curve.ν ((M₁.H.coord D.i₀).symm q.2))) = q_of q.2 :=
      (normIso_ν (g := g) (p := p) e ((M₁.H.coord D.i₀).symm q.2)).symm
    rw [hq_norm]
    dsimp only [G, χ, expChart, arg]
    rw [c₁.left_inv hq1, map_add, map_smul]
    erw [mfderiv_chart_symm_comp_chart (g.u p q₀_pt) hq1 (w.fld p ξ (q_of q.2)),
         mfderiv_chart_symm_comp_chart (g.u p q₀_pt) hq1 (w.fld p ξ' (q_of q.2))]
    have hsum : w.fld p ξ (q_of q.2) + q.1 • w.fld p ξ' (q_of q.2) = w.fld p (ξ + q.1 • ξ') (q_of q.2) := by
      rw [map_add, map_smul]; rfl
    rw [hsum]
    have hval : g.tube.exp (g.u p (q_of q.2)) (w.fld p (ξ + q.1 • ξ') (q_of q.2)) =
        (w.tuple p (ξ + q.1 • ξ')).map (q_of q.2) := rfl
    rw [hval, c'.left_inv hq2]
  -- Identify `fderiv ℝ G (0, x₀)` via the two partial slices `(t, x₀)` and `(0, x)`.
  have hG_fd : HasFDerivAt G (fderiv ℝ G (0, x₀)) (0, x₀) := hG_strict.hasFDerivAt
  -- Slice 1: `x ↦ G (0, x)` agrees near `x₀` with `x ↦ D.π₀ (D.c₀ (a.val.u (ν ((M₁.H.coord D.i₀).symm x))))`.
  have hslice_x : ∀ dx : PlaneCoord, fderiv ℝ G (0, x₀) (0, dx) = D.e₀ dx := by
    intro dx
    have h1 := hG_fd.comp x₀ ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x₀).prod (hasFDerivAt_id (𝕜 := ℝ) x₀))
    have h2 : (fun x : PlaneCoord => G (0, x)) =ᶠ[𝓝 x₀]
        (fun x : PlaneCoord => D.π₀ (D.c₀ (a.val.u (a.val.domain.curve.ν ((M₁.H.coord D.i₀).symm x))))) := by
      have hcomp := (continuousAt_const.prod continuousAt_id).eventually hG_eq
      filter_upwards [hcomp] with x hx
      simp only [id_eq] at hx
      rw [hx, zero_smul, add_zero, hmap]
    have h3 := D.he₀.congr_of_eventuallyEq h2
    have heq := congrArg (fun L => L dx) (h1.unique h3)
    simpa using heq
  -- Slice 2: `t ↦ G (t, x₀)` has derivative `w_dir` at `0`.
  have hslice_t : fderiv ℝ G (0, x₀) (1, 0) =
      D.π₀ (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) D.c₀ (a.val.u p₀) (velDir (g := g) (w := w) (p := p) ξ ξ' e p₀)) := by
    have h1 : HasDerivAt (fun t : ℝ => G (t, x₀)) (fderiv ℝ G (0, x₀) (1, 0)) 0 := by
      have hc := hG_fd.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prod (hasDerivAt_const (0 : ℝ) x₀))
      simpa using hc
    -- Compute directly from `G (t, x₀) = χ (expChart (arg (t, x₀)))`.
    have harg_eq : (fun t : ℝ => arg (t, x₀)) = fun t : ℝ =>
        (c₁ (g.u p q₀_pt),
          (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p q₀_pt) (w.fld p ξ q₀_pt) : I.V) +
          t • (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p q₀_pt) (w.fld p ξ' q₀_pt) : I.V)) := by
      have hstep : ∀ q₁ q₂ : g.D.C p, q₁ = q₂ →
          (fun t : ℝ => (c₁ (g.u p q₁),
            (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p q₁) (w.fld p ξ q₁) : I.V) +
            t • (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p q₁) (w.fld p ξ' q₁) : I.V))) =
          (fun t : ℝ => (c₁ (g.u p q₂),
            (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p q₂) (w.fld p ξ q₂) : I.V) +
            t • (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p q₂) (w.fld p ξ' q₂) : I.V))) := by
        rintro _ _ rfl; rfl
      exact hstep (q_of x₀) q₀_pt hq_of_x₀
    let v₀_c : I.V := mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p q₀_pt) (w.fld p ξ q₀_pt)
    let v'_c : I.V := mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p q₀_pt) (w.fld p ξ' q₀_pt)
    have hline : HasDerivAt (fun t : ℝ => arg (t, x₀)) (0, v'_c) 0 := by
      rw [harg_eq]
      have := (hasDerivAt_const (0 : ℝ) (c₁ (g.u p q₀_pt))).prod
        ((hasDerivAt_const (0 : ℝ) v₀_c).add ((hasDerivAt_id (0 : ℝ)).smul_const v'_c))
      simpa using this
    have hE_fd : HasFDerivAt (expChart g (g.u p q₀_pt) (M₁.H.center D.i₀))
        (fderiv ℝ (expChart g (g.u p q₀_pt) (M₁.H.center D.i₀)) (arg (0, x₀))) (arg (0, x₀)) := by
      rw [harg0]; exact (hE.1.differentiableAt (by simp)).hasFDerivAt
    have hχ_fd : HasFDerivAt χ (fderiv ℝ χ (c' (a.val.u p₀))) (expChart g (g.u p q₀_pt) (M₁.H.center D.i₀) (arg (0, x₀))) := by
      rw [hE0]; exact (hχ_cd.differentiableAt (by simp)).hasFDerivAt
    have h2 := (hχ_fd.comp (arg (0, x₀)) hE_fd).comp_hasDerivAt (0 : ℝ) hline
    have huniq := h1.unique h2
    rw [huniq]
    simp only [ContinuousLinearMap.comp_apply]
    rw [harg0, ← hE.2, hq₀_exp]
    -- Show `fderiv ℝ χ (c' (a.val.u p₀)) (mfderiv c' (a.val.u p₀) (mfderiv (g.tube.exp ...) ...)) = D.π₀ (mfderiv D.c₀ (a.val.u p₀) (velDir ... p₀))`.
    have hvel : mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (g.tube.exp (g.u p q₀_pt)) (w.fld p ξ q₀_pt) (w.fld p ξ' q₀_pt) =
        velDir (g := g) (w := w) (p := p) ξ ξ' e p₀ := by
      unfold velDir; rw [hq₀_eq]
    erw [hvel]
    have hd_π : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, ℝ × ℝ) D.π₀ (D.c₀ (a.val.u p₀)) :=
      D.π₀.differentiableAt.mdifferentiableAt
    have hd_c₀ : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) D.c₀ (a.val.u p₀) :=
      (contMDiffOn_of_mem_maximalAtlas D.hc₀_atlas).mdifferentiableOn (mod_cast le_top)
        |>.mdifferentiableAt (D.c₀.open_source.mem_nhds D.hu_src)
    have hd_csymm : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c'.symm (c' (a.val.u p₀)) :=
      (contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, I.V)) (H := I.V) (x := M₁.H.center D.i₀)).mdifferentiableOn
        (mod_cast le_top) |>.mdifferentiableAt (c'.open_target.mem_nhds (c'.map_source hu_c'))
    have hd_c' : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c' (a.val.u p₀) :=
      (contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, I.V)) (H := I.V) (x := M₁.H.center D.i₀)).mdifferentiableOn
        (mod_cast le_top) |>.mdifferentiableAt (c'.open_source.mem_nhds hu_c')
    have hmf_χ : fderiv ℝ χ (c' (a.val.u p₀)) =
        (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, ℝ × ℝ) D.π₀ (D.c₀ (a.val.u p₀))).comp
          ((mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) D.c₀ (a.val.u p₀)).comp
            (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c'.symm (c' (a.val.u p₀)))) := by
      rw [← mfderiv_eq_fderiv]
      have hd_c₀' : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) D.c₀ (c'.symm (c' (a.val.u p₀))) := by
        rw [c'.left_inv hu_c']; exact hd_c₀
      have h12 : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (D.c₀ ∘ c'.symm) (c' (a.val.u p₀)) :=
        hd_c₀'.comp _ hd_csymm
      have hd_π' : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, ℝ × ℝ) D.π₀ ((D.c₀ ∘ c'.symm) (c' (a.val.u p₀))) := by
        rw [Function.comp_apply, c'.left_inv hu_c']; exact hd_π
      have hc1 := mfderiv_comp (c' (a.val.u p₀)) hd_π' h12
      have hc2 := mfderiv_comp (c' (a.val.u p₀)) hd_c₀' hd_csymm
      change mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, ℝ × ℝ) (D.π₀ ∘ (D.c₀ ∘ c'.symm)) (c' (a.val.u p₀)) = _
      rw [hc1, hc2]
      have hstep : ∀ y₁ y₂ : I.X, y₁ = y₂ → ∀ v : I.V,
          mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, ℝ × ℝ) D.π₀ (D.c₀ y₁) (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) D.c₀ y₁ v) =
          mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, ℝ × ℝ) D.π₀ (D.c₀ y₂) (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) D.c₀ y₂ v) := by
        rintro _ _ rfl _; rfl
      ext v
      simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
      exact hstep _ _ (c'.left_inv hu_c') _
    rw [hmf_χ]
    change (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, ℝ × ℝ) D.π₀ (D.c₀ (a.val.u p₀)))
      ((mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) D.c₀ (a.val.u p₀))
        ((mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c'.symm (c' (a.val.u p₀)))
          ((mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c' (a.val.u p₀)) (velDir (g := g) (w := w) (p := p) ξ ξ' e p₀)))) = _
    rw [mfderiv_chart_symm_comp_chart (M₁.H.center D.i₀) hu_c', mfderiv_eq_fderiv, D.π₀.fderiv]
    rfl
  refine (hG_strict.congr_of_eventuallyEq hG_eq).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨dt, dx⟩ => ?_
  have hsplit : (dt, dx) = dt • ((1 : ℝ), (0 : PlaneCoord)) + ((0 : ℝ), dx) :=
    Prod.ext (by simp) (by simp)
  conv_lhs => rw [hsplit]
  rw [map_add, map_smul, hslice_t, hslice_x]
  simp [ContinuousLinearMap.smulRight_apply]

/-- Existence of a `C¹` moving divisor intersection root `x_path : ℝ → PlaneCoord` along the
gluing ray `u_t t c = (w.tuple p (ξ + t • ξ')).map (g.D.S.P.realise (g.D.base p) (e.hom c))`. -/
theorem exists_moving_root_glue (hg : g.Good) (hp : p ∈ g.D.Ω) (hw_sp : w.SpacesAt p)
    {ξ : (w.f p).X} (hdom : ξ ∈ w.dom p) (ξ' : (w.f p).X)
    (e : MarkedCurve.Iso a.val.domain
      (dropAux (n := I.n) (r := g.D.S.stab.ℓ) (g.D.S.P.obj (g.D.base p)).val))
    (hmap : ∀ c, (w.tuple p ξ).map (g.D.S.P.realise (g.D.base p) (e.hom c)) = a.val.u c)
    {k₁ : ℕ} (M₁ : Model a.val k₁ 2)
    {d : ThickeningDatum I.g I.n I.atlas I.J} {p₀ : a.val.domain.curve.C}
    (D : CodimTwoPointData M₁.H d p₀) (hmem : a.val.u p₀ ∈ d.D.carrier)
    (hx₀_reg : M₁.H.coord D.i₀ (branchAt a.val.domain p₀) ∉ nodeSet (g := g) (p := p) M₁.H D.i₀ e) :
    letI := I.J.ac.manifold
    let z₀ := branchAt a.val.domain p₀
    let x₀ := M₁.H.coord D.i₀ z₀
    let u_t : ℝ → a.val.domain.curve.C → I.X :=
      fun t c => (w.tuple p (ξ + t • ξ')).map (g.D.S.P.realise (g.D.base p) (e.hom c))
    ∃ x_path : ℝ → PlaneCoord,
      x_path 0 = x₀ ∧
      HasDerivAt x_path
        (-D.e₀.symm (D.π₀ (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) D.c₀ (a.val.u p₀)
          (velDir (g := g) (w := w) (p := p) ξ ξ' e p₀)))) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ),
        u_t t (a.val.domain.curve.ν ((M₁.H.coord D.i₀).symm (x_path t))) ∈ d.D.carrier := by
  letI := I.J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.val.domain.curve.N := a.val.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, I.V) ∞ I.X := I.J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, I.V) 1 I.X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  haveI : FiniteDimensional ℝ I.V := I.J.ac.finite
  set z₀ := branchAt a.val.domain p₀
  have hνz₀ : a.val.domain.curve.ν z₀ = p₀ := branchAt_spec a.val.domain p₀
  set x₀ := M₁.H.coord D.i₀ z₀
  let u_t : ℝ → a.val.domain.curve.C → I.X :=
    fun t c => (w.tuple p (ξ + t • ξ')).map (g.D.S.P.realise (g.D.base p) (e.hom c))
  let w_dir : ℝ × ℝ :=
    D.π₀ (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) D.c₀ (a.val.u p₀) (velDir (g := g) (w := w) (p := p) ξ ξ' e p₀))
  let Φ : ℝ × PlaneCoord → ℝ × (ℝ × ℝ) := fun q =>
    (q.1, D.π₀ (D.c₀ (u_t q.1 (a.val.domain.curve.ν ((M₁.H.coord D.i₀).symm q.2)))))
  let L_equiv : (ℝ × PlaneCoord) ≃L[ℝ] (ℝ × (ℝ × ℝ)) :=
    { toFun := fun q => (q.1, q.1 • w_dir + D.e₀ q.2)
      invFun := fun q => (q.1, D.e₀.symm (q.2 - q.1 • w_dir))
      left_inv := fun ⟨t, x⟩ => by ext <;> simp
      right_inv := fun ⟨t, y⟩ => by ext <;> simp
      map_add' := fun ⟨t₁, x₁⟩ ⟨t₂, x₂⟩ => by ext <;> simp [add_smul] <;> abel
      map_smul' := fun c ⟨t, x⟩ => by ext <;> simp [smul_add, mul_smul]
      continuous_toFun := continuous_fst.prod_mk ((continuous_fst.smul continuous_const).add (D.e₀.continuous.comp continuous_snd))
      continuous_invFun := continuous_fst.prod_mk (D.e₀.symm.continuous.comp (continuous_snd.sub (continuous_fst.smul continuous_const))) }
  have hΦ_strict : HasStrictFDerivAt Φ L_equiv.toContinuousLinearMap (0, x₀) := by
    have h2 := glue_chart_hasStrictFDerivAt hg hp hw_sp hdom ξ' e hmap M₁ D hx₀_reg
    refine (hasStrictFDerivAt_fst.prod h2).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨dt, dx⟩ => Prod.ext rfl ?_
    simp [ContinuousLinearMap.smulRight_apply]; rfl
  have hΦ0 : Φ (0, x₀) = (0, (0, 0)) := by
    refine Prod.ext rfl ?_
    dsimp only [Φ, u_t]
    rw [(M₁.H.coord D.i₀).left_inv D.hz₀_src, hνz₀, zero_smul, add_zero, hmap p₀]
    exact (D.hcar (a.val.u p₀) D.hu_src).1.mp hmem
  let Ψ := hΦ_strict.localInverse Φ L_equiv (0, x₀)
  let x_path : ℝ → PlaneCoord := fun t => (Ψ (t, (0, 0))).2
  have hx0 : x_path 0 = x₀ := by
    dsimp only [x_path, Ψ]
    have h := hΦ_strict.localInverse_apply_image (f := Φ) (f' := L_equiv) (a := (0, x₀))
    rw [hΦ0] at h
    exact congrArg Prod.snd h
  have hx_deriv : HasDerivAt x_path (-D.e₀.symm w_dir) 0 := by
    have hΨ_fd := hΦ_strict.to_localInverse
    rw [hΦ0] at hΨ_fd
    have hcomp := (hasStrictFDerivAt_snd.comp (0, (0, 0)) hΨ_fd).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).prod (hasDerivAt_const (0 : ℝ) ((0 : ℝ), (0 : ℝ))))
    convert hcomp using 1
    symm
    change D.e₀.symm (((0 : ℝ), (0 : ℝ)) - (1 : ℝ) • w_dir) = -D.e₀.symm w_dir
    simp
  have h_in_D : ∀ᶠ t in 𝓝 (0 : ℝ),
      u_t t (a.val.domain.curve.ν ((M₁.H.coord D.i₀).symm (x_path t))) ∈ d.D.carrier := by
    have h_right := hΦ_strict.eventually_right_inverse
    rw [hΦ0] at h_right
    have hΦ_eq : ∀ᶠ t : ℝ in 𝓝 0, Φ (Ψ (t, (0, 0))) = (t, (0, 0)) :=
      (continuousAt_id.prod continuousAt_const).eventually h_right
    -- Continuity of `t ↦ u_t t (ν ((M₁.H.coord D.i₀).symm (x_path t)))` at `0` so it stays in `D.c₀.source`.
    set q₀_pt : g.D.C p := (g.D.norm p).ν (normIso (g := g) (p := p) e z₀)
    have hq₀_eq : g.D.S.P.realise (g.D.base p) (e.hom p₀) = q₀_pt := by
      rw [← hνz₀]; exact (normIso_ν (g := g) (p := p) e z₀).symm
    let c₁ := chartAt I.V (g.u p q₀_pt)
    let q_of : PlaneCoord → g.D.C p :=
      fun x => (g.D.norm p).ν (normIso (g := g) (p := p) e ((M₁.H.coord D.i₀).symm x))
    have hq_of_x₀ : q_of x₀ = q₀_pt := by dsimp only [q_of]; rw [(M₁.H.coord D.i₀).left_inv D.hz₀_src]
    have htriple := velChart_triple_contDiffAt (a := a) hg hp hw_sp ξ ξ' e M₁.H D.i₀
      D.hx₀_core hx₀_reg
    have htriple' :
        ContDiffAt ℝ 1 (fun x => c₁ (g.u p (q_of x))) x₀ ∧
        ContDiffAt ℝ 1 (fun x => mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p (q_of x)) (w.fld p ξ (q_of x))) x₀ ∧
        ContDiffAt ℝ 1 (fun x => mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p (q_of x)) (w.fld p ξ' (q_of x))) x₀ := by
      have hstep : ∀ q₁ q₂ : g.D.C p, q₁ = q₂ →
          (ContDiffAt ℝ 1 (fun x => chartAt I.V (g.u p q₁) (g.u p (q_of x))) x₀ ∧
           ContDiffAt ℝ 1 (fun x => mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V (g.u p q₁)) (g.u p (q_of x)) (w.fld p ξ (q_of x))) x₀ ∧
           ContDiffAt ℝ 1 (fun x => mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V (g.u p q₁)) (g.u p (q_of x)) (w.fld p ξ' (q_of x))) x₀) →
          (ContDiffAt ℝ 1 (fun x => chartAt I.V (g.u p q₂) (g.u p (q_of x))) x₀ ∧
           ContDiffAt ℝ 1 (fun x => mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V (g.u p q₂)) (g.u p (q_of x)) (w.fld p ξ (q_of x))) x₀ ∧
           ContDiffAt ℝ 1 (fun x => mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V (g.u p q₂)) (g.u p (q_of x)) (w.fld p ξ' (q_of x))) x₀) := by
        rintro _ _ rfl h; exact h
      exact hstep (q_of x₀) q₀_pt hq_of_x₀ htriple
    have hb_cont : ContinuousAt (fun x => c₁ (g.u p (q_of x))) (x_path 0) := by
      rw [hx0]; exact htriple'.1.continuousAt
    have hv0_cont : ContinuousAt
        (fun x => mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p (q_of x)) (w.fld p ξ (q_of x))) (x_path 0) := by
      rw [hx0]; exact htriple'.2.1.continuousAt
    have hv'_cont : ContinuousAt
        (fun x => mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p (q_of x)) (w.fld p ξ' (q_of x))) (x_path 0) := by
      rw [hx0]; exact htriple'.2.2.continuousAt
    let arg_t : ℝ → I.V × I.V := fun t =>
      (c₁ (g.u p (q_of (x_path t))),
        mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p (q_of (x_path t))) (w.fld p ξ (q_of (x_path t))) +
        t • mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p (q_of (x_path t))) (w.fld p ξ' (q_of (x_path t))))
    have harg_cont : ContinuousAt arg_t 0 :=
      (hb_cont.comp hx_deriv.continuousAt).prod
        ((hv0_cont.comp hx_deriv.continuousAt).add
          (continuousAt_id.smul (hv'_cont.comp hx_deriv.continuousAt)))
    have harg0 : arg_t 0 = (c₁ (g.u p q₀_pt),
        mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p q₀_pt) (w.fld p ξ q₀_pt)) := by
      have hstep : ∀ q₁ q₂ : g.D.C p, q₁ = q₂ →
          (c₁ (g.u p q₁),
            mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p q₁) (w.fld p ξ q₁) +
            (0 : ℝ) • mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p q₁) (w.fld p ξ' q₁)) =
          (c₁ (g.u p q₂),
            mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p q₂) (w.fld p ξ q₂)) := by
        rintro _ _ rfl; simp
      exact hstep (q_of (x_path 0)) q₀_pt (by rw [hx0, hq_of_x₀])
    have hsymm_cd : ContMDiffAt 𝓘(ℝ, I.V × I.V) 𝓘(ℝ, I.V).tangent ∞
        (extChartAt 𝓘(ℝ, I.V).tangent (⟨g.u p q₀_pt, (0 : I.V)⟩ : I.TX)).symm (arg_t 0) := by
      rw [harg0]
      exact (contMDiffOn_extChartAt_symm (n := ∞) (I := 𝓘(ℝ, I.V).tangent)
        (x := (⟨g.u p q₀_pt, (0 : I.V)⟩ : I.TX))).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓘(ℝ, I.V).tangent) _).mem_nhds
          (extChartAt_tangent_symm_val_and_mem (g.u p q₀_pt)
            (c₁.map_source (mem_chart_source I.V _)) _).1)
    have hsymm0 : (extChartAt 𝓘(ℝ, I.V).tangent (⟨g.u p q₀_pt, (0 : I.V)⟩ : I.TX)).symm (arg_t 0) =
        ⟨g.u p q₀_pt, w.fld p ξ q₀_pt⟩ := by
      rw [harg0, extChartAt_tangent_symm_val (g.u p q₀_pt) (c₁.map_source (mem_chart_source I.V _))]
      exact Bundle.TotalSpace.ext (c₁.left_inv (mem_chart_source I.V _))
        (heq_of_eq (mfderiv_chart_symm_comp_chart (g.u p q₀_pt) (mem_chart_source I.V _) _))
    have hexp_cont : ContinuousAt (fun r : I.TX => g.tube.exp r.1 r.2)
        ((extChartAt 𝓘(ℝ, I.V).tangent (⟨g.u p q₀_pt, (0 : I.V)⟩ : I.TX)).symm (arg_t 0)) := by
      rw [hsymm0]; exact (hg.2.2.2.1.2.2.1.contMDiffAt (hg.2.2.2.1.1.mem_nhds (hdom.2.2.1 q₀_pt))).continuousAt
    have hq₀_exp : g.tube.exp (g.u p q₀_pt) (w.fld p ξ q₀_pt) = a.val.u p₀ := by
      rw [← hmap p₀, hq₀_eq]; rfl
    have h_ev1 := ((hexp_cont.comp hsymm_cd.continuousAt).comp harg_cont).eventually
      (D.c₀.open_source.mem_nhds (by dsimp only [Function.comp_apply]; rw [hsymm0, hq₀_exp]; exact D.hu_src))
    have h_ev2 : ∀ᶠ t : ℝ in 𝓝 0, g.u p (q_of (x_path t)) ∈ c₁.source := by
      have hcont : ContinuousAt (fun x => g.u p (q_of x)) (x_path 0) := by
        rw [hx0]
        exact ((hg.2.2.2.2.1.2.2 p hp).1.continuous.continuousAt.comp
          (((contMDiff_normIso_real (g := g) (p := p) e).continuous.continuousAt).comp
            ((M₁.H.inv D.i₀).continuousOn.continuousAt
              ((M₁.H.coord D.i₀).open_target.mem_nhds ((M₁.H.coord D.i₀).map_source D.hz₀_src)))))
      exact (hcont.comp hx_deriv.continuousAt).eventually
        (c₁.open_source.mem_nhds (by dsimp only [Function.comp_apply]; rw [hx0, hq_of_x₀]; exact mem_chart_source I.V _))
    filter_upwards [hΦ_eq, h_ev1, h_ev2] with t hΦt h1 h2
    have hfst : (Ψ (t, (0, 0))).1 = t := congrArg Prod.fst hΦt
    have hsnd : D.π₀ (D.c₀ (u_t (Ψ (t, (0, 0))).1
        (a.val.domain.curve.ν ((M₁.H.coord D.i₀).symm (x_path t))))) = (0, 0) :=
      congrArg Prod.snd hΦt
    rw [hfst] at hsnd
    have h_in_c₀ : u_t t (a.val.domain.curve.ν ((M₁.H.coord D.i₀).symm (x_path t))) ∈ D.c₀.source := by
      dsimp only [Function.comp_apply] at h1
      rw [extChartAt_tangent_symm_val (g.u p q₀_pt) (c₁.map_source h2), c₁.left_inv h2] at h1
      dsimp only at h1
      rw [map_add, map_smul] at h1
      erw [mfderiv_chart_symm_comp_chart (g.u p q₀_pt) h2 (w.fld p ξ (q_of (x_path t))),
           mfderiv_chart_symm_comp_chart (g.u p q₀_pt) h2 (w.fld p ξ' (q_of (x_path t)))] at h1
      have hsum : w.fld p ξ (q_of (x_path t)) + t • w.fld p ξ' (q_of (x_path t)) =
          w.fld p (ξ + t • ξ') (q_of (x_path t)) := by rw [map_add, map_smul]; rfl
      rw [hsum] at h1
      have hq_norm : g.D.S.P.realise (g.D.base p)
          (e.hom (a.val.domain.curve.ν ((M₁.H.coord D.i₀).symm (x_path t)))) = q_of (x_path t) :=
        (normIso_ν (g := g) (p := p) e ((M₁.H.coord D.i₀).symm (x_path t))).symm
      change (w.tuple p (ξ + t • ξ')).map
        (g.D.S.P.realise (g.D.base p) (e.hom (a.val.domain.curve.ν ((M₁.H.coord D.i₀).symm (x_path t))))) ∈ D.c₀.source
      rw [hq_norm]
      exact h1
    exact (D.hcar _ h_in_c₀).1.mpr hsnd
  exact ⟨x_path, hx0, hx_deriv, h_in_D⟩

end PertRoot

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization
