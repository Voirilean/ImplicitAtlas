import ImplicitAtlas.Specs.Full.GW.AtlasFamilyResidualDiff
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist.FieldReg

/-!
# Pointwise Formula for `g.neckForm p (diffForm w p ξ ζ) j b` (`PointwiseFormula`)

Proves:
1. `neckForm_eq_nform2_strip`: on `r.strip`, `g.neckForm p (w.form p ((w.f p).F η)) j b y (a, i)`
   equals `nform2 g j (cst a) i` applied to `(flatPlane, neckField)` and its directional derivatives.
2. `neckForm_eq_nform2_valid`: extends (1) to all of `{y | valid (p.1 j) (y 1)}` by continuity of
   both sides (`w.SpacesAt p` gives `ContinuousOn` of the LHS).
3. `neckForm_diffForm_eq`, `neckForm_diffForm_continuousOn`, `neckForm_diffForm_periodic`:
   differentiating at `t = 0` via `hasDerivAt_nform2` gives `dnform2 ...` on all of
   `{y | valid (p.1 j) (y 1)}`, hence continuity and `1`-periodicity.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW.AtlasFamilyResidualDiff
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Neck
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.NeckGeom
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
open Set MeasureTheory Filter
open scoped Topology ContDiff Classical Manifold

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist

set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

variable {I : Context}

private lemma t2Space_of_metric {α : Type*} [MetricSpace α] : T2Space α :=
  ⟨fun x y hxy => by
    refine ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
      Metric.isOpen_ball, Metric.isOpen_ball,
      Metric.mem_ball_self (half_pos (dist_pos.mpr hxy)),
      Metric.mem_ball_self (half_pos (dist_pos.mpr hxy)),
      Set.disjoint_left.mpr fun z hzx hzy => ?_⟩
    rw [Metric.mem_ball] at hzx hzy
    linarith [dist_triangle x z y, dist_comm z x]⟩

private lemma tuple_map_endPt_eq_exp2 {g : G I} {w : W g} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (η : (w.f p).X) (j : Fin g.D.N) (b : Bool) {y : PlaneCoord}
    (hval : valid (p.1 j) (y 1)) :
    (w.tuple p η).map (g.c.endPt p j b y) =
      exp2 g j (flatPlane g p j b y, g.neckField p (w.fld p η) j b y) := by
  have hpre := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y hval
  have hpre1 : g.u p (g.c.endPt p j b y) = g.tube.exp (g.node j) (flatPlane g p j b y) := hpre.1
  have htar1 := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, flatPlane g p j b y⟩ hpre.2.1).1
  have htar1' := (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htar1).1
  have hpt_inv : g.tube.pt (g.node j) (g.tube.exp (g.node j) (flatPlane g p j b y))
      ((g.nodeFrame j).symm (g.neckField p (w.fld p η) j b y)) =
      w.fld p η (g.c.endPt p j b y) := by
    rw [G.neckField, G.anchored, LinearEquiv.symm_apply_apply, hpre1]
    exact (((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htar1').2.2.2 _).1)
  change g.tube.exp (g.u p (g.c.endPt p j b y)) (w.fld p η (g.c.endPt p j b y)) = _
  dsimp only [exp2]
  rw [hpt_inv, ← hpre1]

private lemma mem_exp2Dom_of_dom {g : G I} {w : W g} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) {η : (w.f p).X} (hdom : η ∈ w.dom p) (j : Fin g.D.N) (b : Bool)
    {y : PlaneCoord} (hval : valid (p.1 j) (y 1)) :
    (flatPlane g p j b y, g.neckField p (w.fld p η) j b y) ∈ exp2Dom g j := by
  have hpre := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y hval
  have hpre1 : g.u p (g.c.endPt p j b y) = g.tube.exp (g.node j) (flatPlane g p j b y) := hpre.1
  have htar1 := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, flatPlane g p j b y⟩ hpre.2.1).1
  have htar1' := (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htar1).1
  have hpt_inv : g.tube.pt (g.node j) (g.tube.exp (g.node j) (flatPlane g p j b y))
      ((g.nodeFrame j).symm (g.neckField p (w.fld p η) j b y)) =
      w.fld p η (g.c.endPt p j b y) := by
    rw [G.neckField, G.anchored, LinearEquiv.symm_apply_apply, hpre1]
    exact (((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htar1').2.2.2 _).1)
  refine ⟨hpre.2.1, ?_⟩
  rw [hpt_inv, ← hpre1]
  exact hdom.2.2.1 (g.c.endPt p j b y)

private lemma strip_mem_valid {g : G I} {p : g.D.P} {j : Fin g.D.N} {y : PlaneCoord}
    (hy : y ∈ (neckKind g p j).region.strip) : valid (p.1 j) (y 1) := by
  by_cases ha : p.1 j = 0
  · simp only [neckKind, ha, ↓reduceIte, PieceKind.region, CylinderRegion.strip, mem_setOf_eq] at hy
    exact ⟨hy.le, Or.inl ha⟩
  · simp only [neckKind, ha, ↓reduceIte, PieceKind.region, CylinderRegion.strip, mem_setOf_eq] at hy
    exact ⟨hy.1.le, Or.inr hy.2.le⟩

/-- On the open strip `r.strip`, `g.neckForm p (w.form p ((w.f p).F η)) j b y (a, i)` equals
`nform2 g j (cst a) i` of `(flatPlane, neckField)` and its directional derivatives. -/
lemma neckForm_eq_nform2_strip {g : G I} {w : W g} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {η : (w.f p).X} (hdom : η ∈ w.dom p) (hres : w.ResidueAt p η ((w.f p).F η))
    (hsrc : g.SourceSq p (w.fld p η) (w.coeff p η) (‖η‖ ^ 2))
    (j : Fin g.D.N) (b : Bool) (hb : p.1 j = 0 ∨ b = true)
    {y : PlaneCoord} (hy : y ∈ (neckKind g p j).region.strip)
    (a : Fin 2) (i : G.UnitFrame (I := I)) :
    g.neckForm p (w.form p ((w.f p).F η)) j b y (a, i) =
      nform2 g j (cst a) i
        ((flatPlane g p j b y, g.neckField p (w.fld p η) j b y),
         (fderiv ℝ (flatPlane g p j b) y (planeDir a),
          fderiv ℝ (g.neckField p (w.fld p η) j b) y (planeDir a)),
         (fderiv ℝ (flatPlane g p j b) y (planeDir (1 - a)),
          fderiv ℝ (g.neckField p (w.fld p η) j b) y (planeDir (1 - a)))) := by
  letI := I.J.ac.manifold
  have hval : valid (p.1 j) (y 1) := strip_mem_valid hy
  have hy0 : 0 < y 1 := by
    by_cases ha : p.1 j = 0
    · simpa [neckKind, ha, PieceKind.region, CylinderRegion.strip] using hy
    · exact (by simpa [neckKind, ha, PieceKind.region, CylinderRegion.strip] using hy :
        0 < y 1 ∧ y 1 < 6 * length (p.1 j)).1
  have hy' : p.1 j = 0 ∨ y 1 < 6 * length (p.1 j) := by
    by_cases ha : p.1 j = 0
    · exact Or.inl ha
    · exact Or.inr (by simpa [neckKind, ha, PieceKind.region, CylinderRegion.strip] using hy :
        0 < y 1 ∧ y 1 < 6 * length (p.1 j)).2
  have hwide : y ∈ wide (p.1 j) := valid_mem_wide_pf hval
  have hnode := (hg.2.2.1.2 p hp).2.2 j
  have hN := (hnode.2.2.2 b).2 y hwide
  have hsm := (hnode.2.2.2 b).1
  have hcyl : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) y :=
    (hsm.contMDiffAt ((wide_open _).mem_nhds hwide)).mdifferentiableAt (by exact_mod_cast le_top)
  have hreg : ((g.D.norm p).ν (g.c.cyl p j b y)).val ∈ g.D.reg := hN.2.1
  have hd0 : g.deriv p (g.c.cyl p j b) y (planeDir 0) =
      (2 * Real.pi) • (Complex.I * g.deriv p (g.c.cyl p j b) y (planeDir 1)) := hN.2.2.2.1
  have h2π : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hrel : ∀ a : Fin 2, Complex.I * g.deriv p (g.c.cyl p j b) y (planeDir a) =
      cst a • g.deriv p (g.c.cyl p j b) y (planeDir (1 - a)) := by
    rw [Fin.forall_fin_two]
    constructor
    · show Complex.I * g.deriv p (g.c.cyl p j b) y (planeDir 0) =
        (-(2 * Real.pi)) • g.deriv p (g.c.cyl p j b) y (planeDir 1)
      rw [hd0, mul_smul_comm, ← mul_assoc, Complex.I_mul_I, neg_one_mul, smul_neg, neg_smul]
    · show Complex.I * g.deriv p (g.c.cyl p j b) y (planeDir 1) =
        (2 * Real.pi)⁻¹ • g.deriv p (g.c.cyl p j b) y (planeDir 0)
      rw [hd0, inv_smul_smul₀ h2π]
  have hmid : (g.D.norm p).ν (g.c.cyl p j b y) ∈ g.c.middle p 1 := by
    refine (endPt_mem_middle_iff hg hp j b hwide one_le_two).mpr ?_
    have h := (box_mem_ann_exp_neg (a := p.1 j) (b := b) (y := y) (r := 0)).mpr
      ⟨hy0, hy'.imp_right fun h => by linarith⟩
    rwa [neg_zero, Real.exp_zero] at h
  let z : PlaneCoord → I.V × I.R := fun y' => (flatPlane g p j b y', g.neckField p (w.fld p η) j b y')
  obtain ⟨ε, hε0, _, hsm_f, _⟩ := flatPlane_smooth_and_decay hg hp j b hb
  have hU_open : IsOpen {y' : PlaneCoord | -ε < y' 1 ∧ (p.1 j = 0 ∨ y' 1 < 6 * length (p.1 j) + ε)} := by
    by_cases ha : p.1 j = 0
    · have : {y' : PlaneCoord | -ε < y' 1 ∧ (p.1 j = 0 ∨ y' 1 < 6 * length (p.1 j) + ε)} =
          {y' | -ε < y' 1} := by ext y'; simp [ha]
      rw [this]; exact isOpen_lt continuous_const coord1_cont
    · have : {y' : PlaneCoord | -ε < y' 1 ∧ (p.1 j = 0 ∨ y' 1 < 6 * length (p.1 j) + ε)} =
          {y' | -ε < y' 1} ∩ {y' | y' 1 < 6 * length (p.1 j) + ε} := by ext y'; simp [ha]
      rw [this]; exact (isOpen_lt continuous_const coord1_cont).inter (isOpen_lt coord1_cont continuous_const)
  have hf_diff : DifferentiableAt ℝ (flatPlane g p j b) y :=
    (hsm_f.contDiffAt (hU_open.mem_nhds ⟨by linarith [hval.1], hval.2.imp id fun h => by linarith⟩)).differentiableAt (by simp)
  have hk2 : 1 ≤ g.D.k - 2 := by have := hg.1.2.2.2.2.2.2.2.2.1; omega
  have hv_diff : DifferentiableAt ℝ (g.neckField p (w.fld p η) j b) y :=
    (neckField_contDiffAt_valid hg hp hsrc j b hb hval).differentiableAt (by exact_mod_cast hk2)
  have hz_diff : DifferentiableAt ℝ z y := hf_diff.prod hv_diff
  have hz_mem : z y ∈ exp2Dom g j := mem_exp2Dom_of_dom hg hp hdom j b hval
  have hexp2_md : MDifferentiableAt 𝓘(ℝ, I.V × I.R) 𝓘(ℝ, I.V) (exp2 g j) (z y) :=
    ((exp2_smooth hg j).contMDiffAt ((exp2Dom_open hg j).mem_nhds hz_mem)).mdifferentiableAt
      (by exact_mod_cast le_top)
  have hmap_ev : (fun y' => (w.tuple p η).map ((g.D.norm p).ν (g.c.cyl p j b y'))) =ᶠ[𝓝 y]
      fun y' => exp2 g j (z y') := by
    filter_upwards [(neckKind g p j).region.isOpen_strip.mem_nhds hy] with y' hy'
    exact tuple_map_endPt_eq_exp2 hg hp η j b (strip_mem_valid hy')
  have hmap_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V)
      (fun l => (w.tuple p η).map ((g.D.norm p).ν l)) (g.c.cyl p j b y) := by
    let x₀ := g.c.cyl p j b y
    let ch := chartAt ℂ x₀
    let F : PlaneCoord → ℂ := fun y' => ch (g.c.cyl p j b y')
    have hch_has : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ch x₀ (ContinuousLinearMap.id ℝ ℂ) := by
      refine ⟨ch.continuousAt (mem_chart_source ℂ x₀), ?_⟩
      have hev : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) x₀ ch =ᶠ[𝓝 (extChartAt 𝓘(ℝ, ℂ) x₀ x₀)] id := by
        filter_upwards [ch.open_target.mem_nhds (ch.map_source (mem_chart_source ℂ x₀))] with z hz
        simpa [writtenInExtChartAt, extChartAt, ch] using ch.right_inv hz
      exact (hasFDerivAt_id _).hasFDerivWithinAt.congr_of_eventuallyEq
        (hev.filter_mono nhdsWithin_le_nhds)
        (by simp [writtenInExtChartAt, extChartAt, ch, ch.right_inv (ch.map_source (mem_chart_source ℂ x₀))])
    have hF_sm : ∀ᶠ y' in 𝓝 y, ContDiffAt ℝ ∞ F y' := by
      have hopen : IsOpen (wide (p.1 j) ∩ (g.c.cyl p j b) ⁻¹' ch.source) :=
        hsm.continuousOn.isOpen_inter_preimage (wide_open _) ch.open_source
      filter_upwards [hopen.mem_nhds ⟨hwide, mem_chart_source ℂ x₀⟩] with y' hy'
      have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (g.c.cyl p j b) y' :=
        hsm.contMDiffAt ((wide_open _).mem_nhds hy'.1)
      have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ch (g.c.cyl p j b y') :=
        (contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := x₀)).contMDiffAt (ch.open_source.mem_nhds hy'.2)
      exact contMDiffAt_iff_contDiffAt.mp (h2.comp y' h1)
    have hF_bij : Function.Bijective (fderiv ℝ F y) := by
      have hmf : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) F y =
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ch x₀).comp (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) y) :=
        mfderiv_comp y hch_has.mdifferentiableAt hcyl
      have hch_id : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ch x₀ = ContinuousLinearMap.id ℝ ℂ := hch_has.mfderiv
      rw [← mfderiv_eq_fderiv, hmf, hch_id]
      exact hN.2.2.1
    obtain ⟨e, hy_e, he_eq, he_symm_sm⟩ := local_diffeo_plane_complex hF_sm hF_bij
    have hFy_mem : ch x₀ ∈ e.target := by
      change F y ∈ e.target
      rw [← he_eq y hy_e]; exact e.map_source hy_e
    let ψ : g.D.Riem p → PlaneCoord := fun l => e.symm (ch l)
    have hψ_at : ψ x₀ = y := by
      change e.symm (F y) = y
      rw [← he_eq y hy_e, e.left_inv hy_e]
    have hψ_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ψ x₀ := by
      have hes_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) e.symm (ch x₀) :=
        (he_symm_sm.contDiffAt (e.open_target.mem_nhds hFy_mem)).contMDiffAt.mdifferentiableAt
          (by exact_mod_cast le_top)
      exact hes_md.comp x₀ hch_has.mdifferentiableAt
    have hψ_eq : (fun l => (w.tuple p η).map ((g.D.norm p).ν l)) =ᶠ[𝓝 x₀]
        fun l => exp2 g j (z (ψ l)) := by
      have hψ_cont : ContinuousAt ψ x₀ := hψ_md.continuousAt
      have h1 : ∀ᶠ l in 𝓝 x₀, l ∈ ch.source := ch.open_source.mem_nhds (mem_chart_source ℂ x₀)
      have h2 : ∀ᶠ l in 𝓝 x₀, ch l ∈ e.target :=
        (ch.continuousAt (mem_chart_source ℂ x₀)).preimage_mem_nhds (e.open_target.mem_nhds hFy_mem)
      have h3 : ∀ᶠ l in 𝓝 x₀, ψ l ∈ (neckKind g p j).region.strip :=
        hψ_cont.preimage_mem_nhds ((neckKind g p j).region.isOpen_strip.mem_nhds (hψ_at ▸ hy))
      have h4 : ∀ᶠ l in 𝓝 x₀, ψ l ∈ wide (p.1 j) ∩ (g.c.cyl p j b) ⁻¹' ch.source :=
        hψ_cont.preimage_mem_nhds
          ((hsm.continuousOn.isOpen_inter_preimage (wide_open _) ch.open_source).mem_nhds
            (hψ_at ▸ ⟨hwide, mem_chart_source ℂ x₀⟩))
      filter_upwards [h1, h2, h3, h4] with l hl1 hl2 hl3 hl4
      have hψ_src : ψ l ∈ e.source := e.map_target hl2
      have hch_eq : ch (g.c.cyl p j b (ψ l)) = ch l := by
        change F (ψ l) = ch l
        rw [← he_eq (ψ l) hψ_src]; exact e.right_inv hl2
      have hcyl_mem : g.c.cyl p j b (ψ l) ∈ ch.source := hl4.2
      have hl_eq : g.c.cyl p j b (ψ l) = l := ch.injOn hcyl_mem hl1 hch_eq
      have h : (w.tuple p η).map ((g.D.norm p).ν (g.c.cyl p j b (ψ l))) = exp2 g j (z (ψ l)) :=
        tuple_map_endPt_eq_exp2 hg hp η j b (strip_mem_valid hl3)
      rwa [hl_eq] at h
    have hcomp_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (fun l => exp2 g j (z (ψ l))) x₀ := by
      have h1 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) (exp2 g j ∘ z) (ψ x₀) := by
        rw [hψ_at]; exact hexp2_md.comp y hz_diff.mdifferentiableAt
      exact h1.comp x₀ hψ_md
    exact hcomp_md.congr_of_eventuallyEq hψ_eq
  have hchain : ∀ e : PlaneCoord,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (fun l => (w.tuple p η).map ((g.D.norm p).ν l)) (g.c.cyl p j b y)
        (g.deriv p (g.c.cyl p j b) y e) =
      mfderiv 𝓘(ℝ, I.V × I.R) 𝓘(ℝ, I.V) (exp2 g j) (z y) (fderiv ℝ z y e) := by
    intro e
    have hc1 := mfderiv_comp y hmap_md hcyl
    have hc2 := mfderiv_comp y hexp2_md hz_diff.mdifferentiableAt
    have h2 : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V)
        ((fun l => (w.tuple p η).map ((g.D.norm p).ν l)) ∘ g.c.cyl p j b) y =
        mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) (exp2 g j ∘ z) y := hmap_ev.mfderiv_eq
    rw [hc1, hc2, mfderiv_eq_fderiv] at h2
    exact DFunLike.congr_fun h2 e
  have hfz : ∀ e : PlaneCoord, fderiv ℝ z y e =
      (fderiv ℝ (flatPlane g p j b) y e, fderiv ℝ (g.neckField p (w.fld p η) j b) y e) := fun e => by
    rw [(hf_diff.hasFDerivAt.prod hv_diff.hasFDerivAt).fderiv]; rfl
  obtain ⟨hx, _, hform⟩ := hres
  have h1 := hform (g.c.cyl p j b y) hreg (g.deriv p (g.c.cyl p j b) y (planeDir a))
  have hend : (g.D.norm p).ν (g.c.cyl p j b y) = g.c.endPt p j b y := rfl
  have hpt_u : (w.tuple p η).map (g.c.endPt p j b y) = exp2 g j (z y) :=
    tuple_map_endPt_eq_exp2 hg hp η j b hval
  have hpre := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y hval
  have hpre1 : g.u p (g.c.endPt p j b y) = g.tube.exp (g.node j) (flatPlane g p j b y) := hpre.1
  have htar1 := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, flatPlane g p j b y⟩ hpre.2.1).1
  have htar2 := (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htar1).1
  have hJ_u : ∀ v, g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j)
      (I.J.ac.endo (g.u p (g.c.endPt p j b y)) v) =
      endoL g j (g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j) v) := by
    intro v; rw [hpre1]; exact ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htar2).2.2.2 v).2
  have htar_exp : (g.u p (g.c.endPt p j b y), exp2 g j (z y)) ∈ g.tube.target := by
    rw [← hpt_u]
    exact (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.u p (g.c.endPt p j b y), w.fld p η (g.c.endPt p j b y)⟩
      (hdom.2.2.1 (g.c.endPt p j b y))).1
  have htar_exp' := (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htar_exp).1
  have hJ_exp : ∀ v, g.tube.pt (exp2 g j (z y)) (g.u p (g.c.endPt p j b y))
      (I.J.ac.endo (exp2 g j (z y)) v) =
      I.J.ac.endo (g.u p (g.c.endPt p j b y))
        (g.tube.pt (exp2 g j (z y)) (g.u p (g.c.endPt p j b y)) v) := fun v =>
    ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htar_exp').2.2.2 v).2
  have hform' : g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j)
      (w.form p ((w.f p).F η) (g.c.cyl p j b y) (g.deriv p (g.c.cyl p j b) y (planeDir a))) =
      (1 / 2 : ℝ) • (tubeD2 g j (z y, fderiv ℝ z y (planeDir a)) +
        cst a • endoL g j (tubeD2 g j (z y, fderiv ℝ z y (planeDir (1 - a))))) := by
    rw [h1, ImplicitAtlas.Impl.Full.AN.LocalEquations.gwResidual_apply, pullback_zero hg hp hmid, add_zero, hend]
    have hj : (g.D.norm p).surface.j (g.c.cyl p j b y)
        (g.deriv p (g.c.cyl p j b) y (planeDir a)) =
        cst a • g.deriv p (g.c.cyl p j b) y (planeDir (1 - a)) := hrel a
    rw [hj, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul, hchain, hchain,
      _root_.map_smul, _root_.map_smul, _root_.map_add, _root_.map_smul, hpt_u, hJ_exp,
      _root_.map_add, _root_.map_smul, hJ_u, hpre1]
    rfl
  have hfinal := congrArg (fun v => g.nodeFrame j v i) hform'
  simpa only [G.neckForm, G.anchored, nform2, hfz] using hfinal

/-- Extend `neckForm_eq_nform2_strip` to all of `{y | valid (p.1 j) (y 1)}` by continuity. -/
lemma neckForm_eq_nform2_valid {g : G I} {w : W g} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (hsp : w.SpacesAt p) (heq : w.EquationAt p)
    {η : (w.f p).X} (hdom : η ∈ w.dom p)
    (j : Fin g.D.N) (b : Bool) (hb : p.1 j = 0 ∨ b = true)
    {y : PlaneCoord} (hval : valid (p.1 j) (y 1))
    (a : Fin 2) (i : G.UnitFrame (I := I)) :
    g.neckForm p (w.form p ((w.f p).F η)) j b y (a, i) =
      nform2 g j (cst a) i
        ((flatPlane g p j b y, g.neckField p (w.fld p η) j b y),
         (fderiv ℝ (flatPlane g p j b) y (planeDir a),
          fderiv ℝ (g.neckField p (w.fld p η) j b) y (planeDir a)),
         (fderiv ℝ (flatPlane g p j b) y (planeDir (1 - a)),
          fderiv ℝ (g.neckField p (w.fld p η) j b) y (planeDir (1 - a)))) := by
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  haveI : T2Space I.V := t2Space_of_metric
  haveI : T2Space I.R := t2Space_of_metric
  haveI : T2Space ℝ := t2Space_of_metric
  have hsrc : g.SourceSq p (w.fld p η) (w.coeff p η) (‖η‖ ^ 2) := hsp.2.2.1 η
  have hres : w.ResidueAt p η ((w.f p).F η) := heq.1 η hdom
  have hlhs_cont : ContinuousOn (fun y' => g.neckForm p (w.form p ((w.f p).F η)) j b y' (a, i))
      {y' | valid (p.1 j) (y' 1)} := by
    obtain ⟨_, _, b_sq, _, hcyl, _⟩ := hsp.2.2.2.1 ((w.f p).F η)
    have hcj := hcyl j
    have hc : ContinuousOn (g.neckForm p (w.form p ((w.f p).F η)) j b) {y' | valid (p.1 j) (y' 1)} := by
      by_cases ha : p.1 j = 0
      · simp only [CylSq, ha, ↓reduceIte] at hcj
        rcases hcj with ⟨x, y', hx, hy', _⟩
        rw [ha]; cases b; exact hy'.1; exact hx.1
      · have hbt : b = true := hb.resolve_left ha; subst hbt
        simp only [CylSq, ha, ↓reduceIte] at hcj
        rcases hcj with ⟨c, hc⟩; exact hc.1
    exact (continuous_apply (a, i)).comp_continuousOn hc
  have hrhs_cont : ContinuousAt (fun y' =>
      nform2 g j (cst a) i
        ((flatPlane g p j b y', g.neckField p (w.fld p η) j b y'),
         (fderiv ℝ (flatPlane g p j b) y' (planeDir a),
          fderiv ℝ (g.neckField p (w.fld p η) j b) y' (planeDir a)),
         (fderiv ℝ (flatPlane g p j b) y' (planeDir (1 - a)),
          fderiv ℝ (g.neckField p (w.fld p η) j b) y' (planeDir (1 - a))))) y := by
    obtain ⟨ε, hε0, _, hsm_f, _⟩ := flatPlane_smooth_and_decay hg hp j b hb
    have hU_open : IsOpen {y' : PlaneCoord | -ε < y' 1 ∧ (p.1 j = 0 ∨ y' 1 < 6 * length (p.1 j) + ε)} := by
      by_cases ha : p.1 j = 0
      · have : {y' : PlaneCoord | -ε < y' 1 ∧ (p.1 j = 0 ∨ y' 1 < 6 * length (p.1 j) + ε)} =
            {y' | -ε < y' 1} := by ext y'; simp [ha]
        rw [this]; exact isOpen_lt continuous_const coord1_cont
      · have : {y' : PlaneCoord | -ε < y' 1 ∧ (p.1 j = 0 ∨ y' 1 < 6 * length (p.1 j) + ε)} =
            {y' | -ε < y' 1} ∩ {y' | y' 1 < 6 * length (p.1 j) + ε} := by ext y'; simp [ha]
        rw [this]; exact (isOpen_lt continuous_const coord1_cont).inter (isOpen_lt coord1_cont continuous_const)
    have hf_cd := hsm_f.contDiffAt (hU_open.mem_nhds ⟨by linarith [hval.1], hval.2.imp id fun h => by linarith⟩)
    have hv_cd := neckField_contDiffAt_valid hg hp hsrc j b hb hval
    have hk2 : 1 ≤ g.D.k - 2 := by have := hg.1.2.2.2.2.2.2.2.2.1; omega
    have hfd_f : ContinuousAt (fun y' => fderiv ℝ (flatPlane g p j b) y') y :=
      (hf_cd.fderiv_right (m := 0) (by simp)).continuousAt
    have hfd_v : ContinuousAt (fun y' => fderiv ℝ (g.neckField p (w.fld p η) j b) y') y :=
      (hv_cd.fderiv_right (m := 0) (by exact_mod_cast hk2)).continuousAt
    have hq_mem : (flatPlane g p j b y, g.neckField p (w.fld p η) j b y) ∈ exp2Dom g j :=
      mem_exp2Dom_of_dom hg hp hdom j b hval
    have hnf_cont : ContinuousAt (nform2 g j (cst a) i)
        ((flatPlane g p j b y, g.neckField p (w.fld p η) j b y),
         (fderiv ℝ (flatPlane g p j b) y (planeDir a),
          fderiv ℝ (g.neckField p (w.fld p η) j b) y (planeDir a)),
         (fderiv ℝ (flatPlane g p j b) y (planeDir (1 - a)),
          fderiv ℝ (g.neckField p (w.fld p η) j b) y (planeDir (1 - a)))) := by
      have hsm_nf : ContDiffOn ℝ ∞ (nform2 g j (cst a) i) (exp2Dom g j ×ˢ univ ×ˢ univ) := by
        have h1 : ContDiffOn ℝ ∞
            (fun q : (I.V × I.R) × (I.V × I.R) × (I.V × I.R) => tubeD2 g j (q.1, q.2.1))
            (exp2Dom g j ×ˢ univ ×ˢ univ) :=
          (tubeD2_smooth hg j).comp
            (contDiffOn_fst.prod (contDiff_fst.comp contDiff_snd).contDiffOn)
            (fun q hq => ⟨hq.1, mem_univ _⟩)
        have h2 : ContDiffOn ℝ ∞
            (fun q : (I.V × I.R) × (I.V × I.R) × (I.V × I.R) => tubeD2 g j (q.1, q.2.2))
            (exp2Dom g j ×ˢ univ ×ˢ univ) :=
          (tubeD2_smooth hg j).comp
            (contDiffOn_fst.prod (contDiff_snd.comp contDiff_snd).contDiffOn)
            (fun q hq => ⟨hq.1, mem_univ _⟩)
        have hlin : ContDiff ℝ ∞ (fun v : I.V => g.nodeFrame j v i) :=
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).comp
            (g.nodeFrame j).toLinearMap.toContinuousLinearMap).contDiff
        exact hlin.comp_contDiffOn
          ((h1.add ((endoL g j).toContinuousLinearMap.contDiff.comp_contDiffOn h2 |>.const_smul (cst a))).const_smul (1 / 2 : ℝ))
      exact (hsm_nf.contDiffAt (((exp2Dom_open hg j).prod (isOpen_univ.prod isOpen_univ)).mem_nhds
        ⟨hq_mem, trivial, trivial⟩)).continuousAt
    have hfd_f_a : ContinuousAt (fun y' => fderiv ℝ (flatPlane g p j b) y' (planeDir a)) y :=
      (ContinuousLinearMap.apply ℝ I.V (planeDir a)).continuous.continuousAt.comp hfd_f
    have hfd_v_a : ContinuousAt (fun y' => fderiv ℝ (g.neckField p (w.fld p η) j b) y' (planeDir a)) y :=
      (ContinuousLinearMap.apply ℝ I.R (planeDir a)).continuous.continuousAt.comp hfd_v
    have hfd_f_b : ContinuousAt (fun y' => fderiv ℝ (flatPlane g p j b) y' (planeDir (1 - a))) y :=
      (ContinuousLinearMap.apply ℝ I.V (planeDir (1 - a))).continuous.continuousAt.comp hfd_f
    have hfd_v_b : ContinuousAt (fun y' => fderiv ℝ (g.neckField p (w.fld p η) j b) y' (planeDir (1 - a))) y :=
      (ContinuousLinearMap.apply ℝ I.R (planeDir (1 - a))).continuous.continuousAt.comp hfd_v
    exact ContinuousAt.comp (g := nform2 g j (cst a) i) hnf_cont
      ((hf_cd.continuousAt.prod hv_cd.continuousAt).prod
        ((hfd_f_a.prod hfd_v_a).prod (hfd_f_b.prod hfd_v_b)))
  -- Approximate `y` from the interior `r.strip`
  let dir : ℝ := if y 1 ≤ 1 then 1 else -1
  let seq : ℕ → PlaneCoord := fun n => y + (dir / ((n : ℝ) + 2)) • planeDir 1
  have hseq_tend : Tendsto seq atTop (𝓝 y) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have hsub : seq n - y = (dir / ((n : ℝ) + 2)) • planeDir 1 := by simp [seq]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_div]
    have hdir : |dir| = 1 := by dsimp [dir]; split_ifs <;> norm_num
    have hpd : ‖planeDir 1‖ = 1 := by simp [planeDir, EuclideanSpace.norm_single]
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [hdir, hpd, mul_one, abs_of_pos hpos]
    have hN' : 1 / ε < (n : ℝ) + 2 := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    exact (div_lt_iff₀ hpos).mpr (by have := (div_lt_iff₀ hε).mp hN'; linarith)
  have hseq_strip : ∀ᶠ n in atTop, seq n ∈ (neckKind g p j).region.strip := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hstep_pos : 0 < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
    have hstep_le : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 3 := by
      have : (3 : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast (show 3 ≤ n + 2 by omega)
      exact one_div_le_one_div_of_le (by norm_num) this
    have hcoord : (seq n) 1 = y 1 + dir / ((n : ℝ) + 2) := by
      simp [seq, planeDir, EuclideanSpace.single_apply]
    by_cases ha : p.1 j = 0
    · simp only [neckKind, ha, ↓reduceIte, PieceKind.region, CylinderRegion.strip, mem_setOf_eq, hcoord]
      by_cases hy1 : y 1 ≤ 1
      · simp only [dir, hy1, ↓reduceIte]; linarith [hval.1]
      · simp only [dir, hy1, ↓reduceIte]; push_neg at hy1
        have hneg : -1 / ((n : ℝ) + 2) = -(1 / ((n : ℝ) + 2)) := by ring
        rw [hneg]; linarith
    · have hS : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
      have hy_hi : y 1 ≤ 6 * length (p.1 j) := hval.2.resolve_left ha
      simp only [neckKind, ha, ↓reduceIte, PieceKind.region, CylinderRegion.strip, mem_setOf_eq, hcoord]
      by_cases hy1 : y 1 ≤ 1
      · simp only [dir, hy1, ↓reduceIte]; exact ⟨by linarith [hval.1], by linarith⟩
      · simp only [dir, hy1, ↓reduceIte]; push_neg at hy1
        have hneg : -1 / ((n : ℝ) + 2) = -(1 / ((n : ℝ) + 2)) := by ring
        rw [hneg]; exact ⟨by linarith, by linarith⟩
  have hseq_within : Tendsto seq atTop (𝓝[{y' | valid (p.1 j) (y' 1)}] y) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_tend
      (hseq_strip.mono fun n hn => strip_mem_valid hn)
  have ht1 := (hlhs_cont y hval).tendsto.comp hseq_within
  have ht2 := hrhs_cont.tendsto.comp hseq_tend
  have heq_seq : ∀ᶠ n in atTop,
      g.neckForm p (w.form p ((w.f p).F η)) j b (seq n) (a, i) =
        nform2 g j (cst a) i
          ((flatPlane g p j b (seq n), g.neckField p (w.fld p η) j b (seq n)),
           (fderiv ℝ (flatPlane g p j b) (seq n) (planeDir a),
            fderiv ℝ (g.neckField p (w.fld p η) j b) (seq n) (planeDir a)),
           (fderiv ℝ (flatPlane g p j b) (seq n) (planeDir (1 - a)),
            fderiv ℝ (g.neckField p (w.fld p η) j b) (seq n) (planeDir (1 - a)))) :=
    hseq_strip.mono fun n hn => neckForm_eq_nform2_strip hg hp hdom hres hsrc j b hb hn a i
  exact tendsto_nhds_unique ht1 (ht2.congr' (heq_seq.mono fun _ h => h.symm))

/-- Pointwise formula for `g.neckForm p (diffForm w p ξ ζ) j b y (a, i)` on all of `valid`. -/
lemma neckForm_diffForm_eq {g : G I} {w : W g} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (hsp : w.SpacesAt p) (heq : w.EquationAt p)
    {ξ ζ : (w.f p).X} (hdom_nhds : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ξ + t • ζ ∈ w.dom p)
    (j : Fin g.D.N) (b : Bool) (hb : p.1 j = 0 ∨ b = true)
    {y : PlaneCoord} (hval : valid (p.1 j) (y 1))
    (a : Fin 2) (i : G.UnitFrame (I := I)) :
    g.neckForm p (diffForm w p ξ ζ) j b y (a, i) =
      dnform2 g j (cst a) i
        (flatPlane g p j b y) (g.neckField p (w.fld p ξ) j b y) (g.neckField p (w.fld p ζ) j b y)
        (fderiv ℝ (flatPlane g p j b) y (planeDir a))
        (fderiv ℝ (flatPlane g p j b) y (planeDir (1 - a)))
        (fderiv ℝ (g.neckField p (w.fld p ξ) j b) y (planeDir a))
        (fderiv ℝ (g.neckField p (w.fld p ξ) j b) y (planeDir (1 - a)))
        (fderiv ℝ (g.neckField p (w.fld p ζ) j b) y (planeDir a))
        (fderiv ℝ (g.neckField p (w.fld p ζ) j b) y (planeDir (1 - a))) := by
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  haveI : T2Space I.V := t2Space_of_metric
  haveI : T2Space I.R := t2Space_of_metric
  have hdom0 : ξ ∈ w.dom p := by simpa using hdom_nhds.self_of_nhds
  have hq : (flatPlane g p j b y, g.neckField p (w.fld p ξ) j b y) ∈ exp2Dom g j :=
    mem_exp2Dom_of_dom hg hp hdom0 j b hval
  have hsrc_ξ := hsp.2.2.1 ξ
  have hsrc_ζ := hsp.2.2.1 ζ
  have hk2 : 1 ≤ g.D.k - 2 := by have := hg.1.2.2.2.2.2.2.2.2.1; omega
  have hv_diff : DifferentiableAt ℝ (g.neckField p (w.fld p ξ) j b) y :=
    (neckField_contDiffAt_valid hg hp hsrc_ξ j b hb hval).differentiableAt (by exact_mod_cast hk2)
  have hw_diff : DifferentiableAt ℝ (g.neckField p (w.fld p ζ) j b) y :=
    (neckField_contDiffAt_valid hg hp hsrc_ζ j b hb hval).differentiableAt (by exact_mod_cast hk2)
  have hlin_val : ∀ (t : ℝ) (y' : PlaneCoord),
      g.neckField p (w.fld p (ξ + t • ζ)) j b y' =
        g.neckField p (w.fld p ξ) j b y' + t • g.neckField p (w.fld p ζ) j b y' := fun t y' => by
    simp only [G.neckField, G.anchored, _root_.map_add, _root_.map_smul, Pi.add_apply, Pi.smul_apply]
  have hlin_fd : ∀ (t : ℝ) (e : PlaneCoord),
      fderiv ℝ (g.neckField p (w.fld p (ξ + t • ζ)) j b) y e =
        fderiv ℝ (g.neckField p (w.fld p ξ) j b) y e +
          t • fderiv ℝ (g.neckField p (w.fld p ζ) j b) y e := fun t e => by
    have hfun : g.neckField p (w.fld p (ξ + t • ζ)) j b =
        fun y' => g.neckField p (w.fld p ξ) j b y' + t • g.neckField p (w.fld p ζ) j b y' :=
      funext (hlin_val t)
    rw [hfun, (hv_diff.hasFDerivAt.add (hw_diff.hasFDerivAt.const_smul t)).fderiv]
    rfl
  have hline : (fun t : ℝ => g.neckForm p (w.form p ((w.f p).F (ξ + t • ζ))) j b y (a, i)) =ᶠ[𝓝 0]
      fun t : ℝ => nform2 g j (cst a) i
        ((flatPlane g p j b y, g.neckField p (w.fld p ξ) j b y + t • g.neckField p (w.fld p ζ) j b y),
         (fderiv ℝ (flatPlane g p j b) y (planeDir a),
          fderiv ℝ (g.neckField p (w.fld p ξ) j b) y (planeDir a) +
            t • fderiv ℝ (g.neckField p (w.fld p ζ) j b) y (planeDir a)),
         (fderiv ℝ (flatPlane g p j b) y (planeDir (1 - a)),
          fderiv ℝ (g.neckField p (w.fld p ξ) j b) y (planeDir (1 - a)) +
            t • fderiv ℝ (g.neckField p (w.fld p ζ) j b) y (planeDir (1 - a)))) := by
    filter_upwards [hdom_nhds] with t ht
    rw [neckForm_eq_nform2_valid hg hp hsp heq ht j b hb hval a i, hlin_val, hlin_fd, hlin_fd]
  have hderiv_nform := hasDerivAt_nform2 hg j (cst a) i
    (w := g.neckField p (w.fld p ζ) j b y) hq
    (fderiv ℝ (flatPlane g p j b) y (planeDir a))
    (fderiv ℝ (flatPlane g p j b) y (planeDir (1 - a)))
    (fderiv ℝ (g.neckField p (w.fld p ξ) j b) y (planeDir a))
    (fderiv ℝ (g.neckField p (w.fld p ξ) j b) y (planeDir (1 - a)))
    (fderiv ℝ (g.neckField p (w.fld p ζ) j b) y (planeDir a))
    (fderiv ℝ (g.neckField p (w.fld p ζ) j b) y (planeDir (1 - a)))
  have hderiv_lhs := hderiv_nform.congr_of_eventuallyEq hline
  have hlin_L : ∀ (L : I.V →L[ℝ] ℝ) (φ : ℝ → I.V),
      DifferentiableAt ℝ φ 0 → L (deriv φ 0) = deriv (fun t => L (φ t)) 0 := fun L φ hφ =>
    ((L.hasFDerivAt.comp_hasDerivAt 0 hφ.hasDerivAt).deriv).symm
  let L : I.V →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).comp
      ((g.nodeFrame j).toLinearMap.toContinuousLinearMap.comp
        (g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j)).toLinearMap.toContinuousLinearMap)
  have hL_diff : g.neckForm p (diffForm w p ξ ζ) j b y (a, i) =
      L (deriv (fun t : ℝ => w.form p ((w.f p).F (ξ + t • ζ)) (g.c.cyl p j b y)
        (g.deriv p (g.c.cyl p j b) y (planeDir a))) 0) := rfl
  have hφ_diff : DifferentiableAt ℝ
      (fun t : ℝ => w.form p ((w.f p).F (ξ + t • ζ)) (g.c.cyl p j b y)
        (g.deriv p (g.c.cyl p j b) y (planeDir a))) 0 := by
    let E : I.V ≃L[ℝ] I.R :=
      ((g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j)).trans (g.nodeFrame j)).toContinuousLinearEquiv
    have hE_diff : DifferentiableAt ℝ
        (fun t : ℝ => E (w.form p ((w.f p).F (ξ + t • ζ)) (g.c.cyl p j b y)
          (g.deriv p (g.c.cyl p j b) y (planeDir a)))) 0 := by
      rw [differentiableAt_pi]
      intro i'
      have hline' : (fun t : ℝ => g.neckForm p (w.form p ((w.f p).F (ξ + t • ζ))) j b y (a, i')) =ᶠ[𝓝 0]
          fun t : ℝ => nform2 g j (cst a) i'
            ((flatPlane g p j b y, g.neckField p (w.fld p ξ) j b y + t • g.neckField p (w.fld p ζ) j b y),
             (fderiv ℝ (flatPlane g p j b) y (planeDir a),
              fderiv ℝ (g.neckField p (w.fld p ξ) j b) y (planeDir a) +
                t • fderiv ℝ (g.neckField p (w.fld p ζ) j b) y (planeDir a)),
             (fderiv ℝ (flatPlane g p j b) y (planeDir (1 - a)),
              fderiv ℝ (g.neckField p (w.fld p ξ) j b) y (planeDir (1 - a)) +
                t • fderiv ℝ (g.neckField p (w.fld p ζ) j b) y (planeDir (1 - a)))) := by
        filter_upwards [hdom_nhds] with t ht
        rw [neckForm_eq_nform2_valid hg hp hsp heq ht j b hb hval a i', hlin_val, hlin_fd, hlin_fd]
      exact ((hasDerivAt_nform2 hg j (cst a) i' (w := g.neckField p (w.fld p ζ) j b y) hq _ _ _ _ _ _).congr_of_eventuallyEq hline').differentiableAt
    have hcomp := E.symm.differentiableAt.comp 0 hE_diff
    simpa [Function.comp_def] using hcomp
  rw [hL_diff, hlin_L L _ hφ_diff]
  exact hderiv_lhs.deriv

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
