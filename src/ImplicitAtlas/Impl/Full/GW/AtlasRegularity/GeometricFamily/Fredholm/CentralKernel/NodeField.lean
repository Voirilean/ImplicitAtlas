import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular.NodeEstimate
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel.Cyl
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel.Puncture

/-!
# The central kernel at the nodal preimages
-/

noncomputable section

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open Set Metric Topology Filter
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartPDE

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel

variable {I : Context} {g : G I} {w : W g}

set_option maxHeartbeats 3200000 in
/-- The kernel field, transported to the tangent space at the node, is continuous at a nodal
preimage and its derivative has the neck decay. -/
lemma node_anchor (hg : g.Good) (hw : w.Good) (κ : w.K) {z₀ : g.D.Riem 0}
    (cd : NodeCoordData g 0 z₀) :
    letI := I.J.ac.manifold
    let zc : ℂ → g.D.Riem 0 := fun w' =>
      (extChartAt 𝓘(ℝ, ℂ) z₀).symm (w' + extChartAt 𝓘(ℝ, ℂ) z₀ z₀)
    let v : ℂ → I.V := fun w' => g.tube.pt (g.u 0 ((g.D.norm 0).ν (zc w'))) (g.node cd.j)
      (w.fld 0 κ.val ((g.D.norm 0).ν (zc w')))
    ContinuousAt v 0 ∧ ∃ K : ℝ, ∀ w' ∈ ball (0 : ℂ) cd.ρ \ {0},
      DifferentiableAt ℝ v w' ∧ ‖fderiv ℝ v w'‖ ≤ K * ‖w'‖ ^ (g.D.δ - 1) := by
  letI := I.J.ac.manifold
  haveI : FiniteDimensional ℝ I.V := I.J.ac.finite
  intro zc v
  have h0Ω : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hk6 : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hδ_pos : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, htube_zero, -, -⟩ := hg.2.2.2.1
  obtain ⟨-, -, -, hpre_node⟩ := hg.2.2.2.2.1.2.2 0 h0Ω
  have hu0 : g.u 0 (g.c.pair 0 cd.j 0) = g.node cd.j := (hpre_node cd.j).1 cd.ha
  have hsp : w.SpacesAt 0 := (hw.2.2.2.2.2.self_of_nhds).1
  obtain ⟨C, r, hC, -, hemb⟩ := hw.2.2.2.2.1
  have hemb_node := (hemb.self_of_nhds κ.val).2.2.2
  obtain ⟨_, _, b_neck, _, hneck, _⟩ := hsp.2.2.1 κ.val
  have hnj := hneck cd.j
  simp only [CylSq, cd.ha, ↓reduceIte] at hnj
  obtain ⟨x₁, x₂, htrue_sp, _, _⟩ := hnj
  have hemb_j := hemb_node cd.j
  simp only [cd.ha, ↓reduceIte] at hemb_j
  obtain ⟨c, hc_const, -, hc_est⟩ := hemb_j
  have hc_eq : c = g.nodeFrame cd.j (w.fld 0 κ.val (g.c.pair 0 cd.j 0)) :=
    bubbleEnd_isConstant_unique hc_const htrue_sp.2.2.1
  have hstrip_open : IsOpen PieceKind.bubbleEnd.region.strip :=
    PieceKind.bubbleEnd.region.isOpen_strip
  have hc1_neck : ContDiffOn ℝ 1 (g.neckField 0 (w.fld 0 κ.val) cd.j cd.b)
      PieceKind.bubbleEnd.region.strip :=
    (central_neck_two hg hw κ cd.j cd.b).of_le one_le_two
  set NFinv : I.R →L[ℝ] I.V := (g.nodeFrame cd.j).symm.toLinearMap.toContinuousLinearMap
    with hNF
  have hzc0 : zc 0 = z₀ := by
    simp only [zc, zero_add]
    exact (extChartAt 𝓘(ℝ, ℂ) z₀).left_inv (mem_extChartAt_source (I := 𝓘(ℝ, ℂ)) z₀)
  have hv0 : v 0 = w.fld 0 κ.val (g.c.pair 0 cd.j 0) := by
    simp only [v, hzc0, cd.hν₀, hu0]
    exact (htube_zero (g.node cd.j)).2.2.2 _
  have hNFinv_c : NFinv c = v 0 := by
    simp only [hNF, hc_eq, hv0, LinearMap.coe_toContinuousLinearMap',
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  have hv_eq_cyl : ∀ {w' : ℂ} {y : PlaneCoord}, g.c.cyl 0 cd.j cd.b y = zc w' →
      v w' = NFinv (g.neckField 0 (w.fld 0 κ.val) cd.j cd.b y) := by
    intro w' y hcyl
    have hend : g.c.endPt 0 cd.j cd.b y = (g.D.norm 0).ν (zc w') := by
      simp only [Cover.endPt, hcyl]
    simp only [hNF, G.neckField, G.anchored, hend, LinearMap.coe_toContinuousLinearMap',
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, v]
  have hcont0 : ContinuousAt v 0 := by
    have hbd : ∀ w' ∈ ball (0 : ℂ) cd.ρ,
        ‖v w' - v 0‖ ≤ ‖NFinv‖ * C * (cd.c₂ * ‖w'‖) ^ g.D.δ * ‖κ.val‖ := by
      intro w' hw'
      by_cases hw0 : w' = 0
      · subst hw0
        simp only [sub_self, norm_zero, mul_zero, Real.zero_rpow hδ_pos.ne', zero_mul, le_refl]
      · obtain ⟨y, hval, _, hy1, hcyl, _, _⟩ := cd.hcyl w' ⟨hw', hw0⟩
        have hζ_pos : 0 < ‖cd.ζ w'‖ := lt_of_lt_of_le
          (mul_pos cd.hc₁_pos (norm_pos_iff.2 hw0)) (cd.hζ_lower w' hw')
        have h0 := hc_est cd.b y hval 0 (by omega)
        rw [norm_iteratedFDeriv_zero] at h0
        have hexp : Real.exp (-g.D.δ * PieceKind.bubbleEnd.region.distance y)
            = ‖cd.ζ w'‖ ^ g.D.δ := by
          simp only [PieceKind.region, CylinderRegion.distance, hy1, sub_zero]
          rw [Real.rpow_def_of_pos hζ_pos]; congr 1; ring
        rw [hexp] at h0
        have hrpow : ‖cd.ζ w'‖ ^ g.D.δ ≤ (cd.c₂ * ‖w'‖) ^ g.D.δ :=
          Real.rpow_le_rpow (norm_nonneg _) (cd.hζ_upper w' hw') hδ_pos.le
        rw [hv_eq_cyl hcyl, ← hNFinv_c, ← map_sub]
        calc ‖NFinv (g.neckField 0 (w.fld 0 κ.val) cd.j cd.b y - c)‖
            ≤ ‖NFinv‖ * ‖g.neckField 0 (w.fld 0 κ.val) cd.j cd.b y - c‖ := NFinv.le_opNorm _
          _ ≤ ‖NFinv‖ * (C * (cd.c₂ * ‖w'‖) ^ g.D.δ * ‖κ.val‖) :=
              mul_le_mul_of_nonneg_left (h0.trans (by gcongr)) (norm_nonneg _)
          _ = ‖NFinv‖ * C * (cd.c₂ * ‖w'‖) ^ g.D.δ * ‖κ.val‖ := by ring
    have htend0 : Tendsto (fun w' : ℂ => ‖NFinv‖ * C * (cd.c₂ * ‖w'‖) ^ g.D.δ * ‖κ.val‖)
        (𝓝 0) (𝓝 0) := by
      have h1 : ContinuousAt (fun w' : ℂ => (cd.c₂ * ‖w'‖) ^ g.D.δ) 0 :=
        (continuous_const.mul continuous_norm).continuousAt.rpow_const (Or.inr hδ_pos.le)
      simpa [Real.zero_rpow hδ_pos.ne'] using
        ((continuousAt_const.mul h1).mul continuousAt_const).tendsto
    rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff]
    exact squeeze_zero_norm' (by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self cd.hρ_pos)] with w' hw'
      exact hbd w' hw') htend0
  refine ⟨hcont0, ‖NFinv‖ * C * cd.c₂ ^ g.D.δ * ‖κ.val‖ * (cd.c₂ / cd.c₁), fun w' hw' => ?_⟩
  set Kv : ℝ := ‖NFinv‖ * C * cd.c₂ ^ g.D.δ * ‖κ.val‖ * (cd.c₂ / cd.c₁) with hKv
  obtain ⟨y, hval, _, hy1, _, _, ψ, hψ_cd, hψ_val, hcyl_ψ, hψ_bd⟩ := cd.hcyl w' hw'
  have hw_pos : 0 < ‖w'‖ := norm_pos_iff.2 hw'.2
  have hζ_pos : 0 < ‖cd.ζ w'‖ := lt_of_lt_of_le (mul_pos cd.hc₁_pos hw_pos)
    (cd.hζ_lower w' hw'.1)
  have hy_strip : y ∈ PieceKind.bubbleEnd.region.strip := by
    rw [mem_bubbleEnd_strip, hy1]
    have hlt1 : ‖cd.ζ w'‖ < 1 :=
      (cd.hζ_lt_exp w' hw'.1).trans (Real.exp_lt_one_iff.2 (by norm_num))
    linarith [Real.log_neg hζ_pos hlt1]
  have hneck_d : DifferentiableAt ℝ
      (fun z => g.neckField 0 (w.fld 0 κ.val) cd.j cd.b z - c) y :=
    ((hc1_neck.contDiffAt (hstrip_open.mem_nhds hy_strip)).differentiableAt le_rfl).sub
      (differentiableAt_const c)
  have hneck_d' : DifferentiableAt ℝ
      (fun z => g.neckField 0 (w.fld 0 κ.val) cd.j cd.b z - c) (ψ w') := by
    rwa [hψ_val]
  have hψ_d : DifferentiableAt ℝ ψ w' := hψ_cd.differentiableAt (by simp)
  have hv_ev : v =ᶠ[𝓝 w'] (fun w'' =>
      NFinv (g.neckField 0 (w.fld 0 κ.val) cd.j cd.b (ψ w'') - c) + NFinv c) :=
    hcyl_ψ.mono fun w'' hw'' => by
      dsimp only
      rw [hv_eq_cyl hw'', map_sub, sub_add_cancel]
  have hv_d : DifferentiableAt ℝ v w' :=
    (((NFinv.differentiableAt.comp (ψ w') hneck_d').comp w' hψ_d).add
      (differentiableAt_const _)).congr_of_eventuallyEq hv_ev
  refine ⟨hv_d, ?_⟩
  have hfd_eq : fderiv ℝ v w' = NFinv.comp ((fderiv ℝ
      (fun z => g.neckField 0 (w.fld 0 κ.val) cd.j cd.b z - c) y).comp (fderiv ℝ ψ w')) := by
    rw [hv_ev.fderiv_eq, fderiv_add_const]
    have h1 := fderiv_comp w' (NFinv.differentiableAt.comp (ψ w') hneck_d') hψ_d
    have h2 := fderiv_comp (ψ w') NFinv.differentiableAt hneck_d'
    rw [hψ_val, NFinv.fderiv] at h2
    change fderiv ℝ ((⇑NFinv ∘ fun z => g.neckField 0 (w.fld 0 κ.val) cd.j cd.b z - c) ∘ ψ) w' = _
    rw [h1, hψ_val, h2, ContinuousLinearMap.comp_assoc]
  have h1 := hc_est cd.b y hval 1 (by omega)
  have hfd1_le : ‖fderiv ℝ (fun z => g.neckField 0 (w.fld 0 κ.val) cd.j cd.b z - c) y‖ ≤
      ‖iteratedFDeriv ℝ 1 (fun z => g.neckField 0 (w.fld 0 κ.val) cd.j cd.b z - c) y‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun a => ?_
    have ha_eq : (fderiv ℝ (fun z => g.neckField 0 (w.fld 0 κ.val) cd.j cd.b z - c) y) a =
        iteratedFDeriv ℝ 1 (fun z => g.neckField 0 (w.fld 0 κ.val) cd.j cd.b z - c) y
          (fun _ => a) := by rw [iteratedFDeriv_one_apply]
    rw [ha_eq]
    simpa [Fin.prod_univ_one] using
      (iteratedFDeriv ℝ 1 (fun z => g.neckField 0 (w.fld 0 κ.val) cd.j cd.b z - c) y).le_opNorm
        (fun _ => a)
  have h1' := hfd1_le.trans h1
  have hexp : Real.exp (-g.D.δ * PieceKind.bubbleEnd.region.distance y)
      = ‖cd.ζ w'‖ ^ g.D.δ := by
    simp only [PieceKind.region, CylinderRegion.distance, hy1, sub_zero]
    rw [Real.rpow_def_of_pos hζ_pos]; congr 1; ring
  rw [hexp] at h1'
  have hrpow : ‖cd.ζ w'‖ ^ g.D.δ ≤ cd.c₂ ^ g.D.δ * ‖w'‖ ^ g.D.δ := by
    rw [← Real.mul_rpow cd.hc₂_pos.le (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (cd.hζ_upper w' hw'.1) hδ_pos.le
  have hfd_neck : ‖fderiv ℝ (fun z => g.neckField 0 (w.fld 0 κ.val) cd.j cd.b z - c) y‖ ≤
      C * cd.c₂ ^ g.D.δ * ‖w'‖ ^ g.D.δ * ‖κ.val‖ :=
    h1'.trans (by
      calc C * ‖cd.ζ w'‖ ^ g.D.δ * ‖κ.val‖
          ≤ C * (cd.c₂ ^ g.D.δ * ‖w'‖ ^ g.D.δ) * ‖κ.val‖ := by gcongr
        _ = C * cd.c₂ ^ g.D.δ * ‖w'‖ ^ g.D.δ * ‖κ.val‖ := by ring)
  have hrpow_div : ‖w'‖ ^ g.D.δ / ‖w'‖ = ‖w'‖ ^ (g.D.δ - 1) := by
    rw [Real.rpow_sub hw_pos, Real.rpow_one]
  have h0_le : 0 ≤ C * cd.c₂ ^ g.D.δ * ‖w'‖ ^ g.D.δ * ‖κ.val‖ := by
    have := cd.hc₂_pos; positivity
  calc ‖fderiv ℝ v w'‖
      = ‖NFinv.comp ((fderiv ℝ (fun z => g.neckField 0 (w.fld 0 κ.val) cd.j cd.b z - c) y).comp
          (fderiv ℝ ψ w'))‖ := by rw [hfd_eq]
    _ ≤ ‖NFinv‖ * (‖fderiv ℝ (fun z => g.neckField 0 (w.fld 0 κ.val) cd.j cd.b z - c) y‖ *
          ‖fderiv ℝ ψ w'‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ ‖NFinv‖ * ((C * cd.c₂ ^ g.D.δ * ‖w'‖ ^ g.D.δ * ‖κ.val‖) *
          (cd.c₂ / (cd.c₁ * ‖w'‖))) := by gcongr
    _ = Kv * (‖w'‖ ^ g.D.δ / ‖w'‖) := by
        rw [hKv]; field_simp [cd.hc₁_pos.ne', hw_pos.ne']; ring
    _ = Kv * ‖w'‖ ^ (g.D.δ - 1) := by rw [hrpow_div]

set_option maxHeartbeats 6400000 in
/-- The central kernel is smooth at the nodal preimages. -/
lemma node_smooth (hg : g.Good) (hw : w.Good) (κ : w.K) {z₀ : g.D.Riem 0}
    (hnotreg : ((g.D.norm 0).ν z₀).val ∉ g.D.reg) :
    letI := I.J.ac.manifold
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V).tangent ∞
      (fun y : g.D.Riem 0 => (⟨g.u 0 ((g.D.norm 0).ν y),
        w.fld 0 κ.val ((g.D.norm 0).ν y)⟩ : I.TX)) z₀ := by
  letI := I.J.ac.manifold
  letI := I.J.ac.finite
  have h0Ω : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hδ_pos : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  have hδ_lt : g.D.δ < 1 := hg.1.2.2.2.2.2.2.2.2.2.2.1
  have h2n : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  obtain ⟨cd⟩ := exists_nodeCoordData hg h0Ω hnotreg
  obtain ⟨hv_cont, K, hK⟩ := node_anchor hg hw κ cd
  obtain ⟨_, htube_tgt_open, _, _, htube_pt_sm, htube_zero, htube_src, htube_tgt⟩ := hg.2.2.2.1
  obtain ⟨hu_sm, _, _, hpre_node⟩ := hg.2.2.2.2.1.2.2 0 h0Ω
  have hu0 : g.u 0 (g.c.pair 0 cd.j 0) = g.node cd.j := (hpre_node cd.j).1 cd.ha
  let c : ℂ := extChartAt 𝓘(ℝ, ℂ) z₀ z₀
  let zc : ℂ → g.D.Riem 0 := fun w' => (extChartAt 𝓘(ℝ, ℂ) z₀).symm (w' + c)
  let u₀ : ℂ → I.X := fun w' => g.u 0 ((g.D.norm 0).ν (zc w'))
  let vf : ℂ → I.V := fun w' => w.fld 0 κ.val ((g.D.norm 0).ν (zc w'))
  let v : ℂ → I.V := fun w' => g.tube.pt (u₀ w') (g.node cd.j) (vf w')
  change ContinuousAt v 0 at hv_cont
  change ∀ w' ∈ ball (0 : ℂ) cd.ρ \ {0},
    DifferentiableAt ℝ v w' ∧ ‖fderiv ℝ v w'‖ ≤ K * ‖w'‖ ^ (g.D.δ - 1) at hK
  let x₀ : I.X := g.node cd.j
  let χ : PartialHomeomorph I.X I.V := chartAt I.V x₀
  let e := trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀
  have hzc0 : zc 0 = z₀ := by
    simp only [zc, c, zero_add]
    exact (extChartAt 𝓘(ℝ, ℂ) z₀).left_inv (mem_extChartAt_source (I := 𝓘(ℝ, ℂ)) z₀)
  have hfz : g.u 0 ((g.D.norm 0).ν z₀) = x₀ := (congrArg (g.u 0) cd.hν₀).trans hu0
  have hu₀0 : u₀ 0 = x₀ := by simp only [u₀, hzc0, hfz]
  have hzc_sm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ zc (ball 0 cd.ρ) :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, ℂ)) z₀).comp
      (contMDiffOn_id.add contMDiffOn_const) (fun w' hw' => cd.hφ_tgt w' hw')
  have hu₀_sm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ u₀ (ball 0 cd.ρ) :=
    hu_sm.comp_contMDiffOn hzc_sm
  have hu₀_at0 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ u₀ 0 :=
    hu₀_sm.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self cd.hρ_pos))
  -- the transport back to the moving point, read in the trivialization at the node
  let G2 : ℂ × I.V → I.V := fun q =>
    (e ⟨u₀ q.1, g.tube.pt (g.node cd.j) (u₀ q.1) q.2⟩).2
  have hdiag_tgt : (g.node cd.j, g.node cd.j) ∈ g.tube.target := by
    have h := (htube_src ⟨g.node cd.j, 0⟩ (htube_zero (g.node cd.j)).1).1
    rwa [(htube_zero (g.node cd.j)).2.1] at h
  have hG_cd : ContDiffAt ℝ ∞ G2 (0, v 0) := by
    have hu_at : ContMDiffAt 𝓘(ℝ, ℂ × I.V) 𝓘(ℝ, I.V) ∞ (u₀ ∘ Prod.fst) (0, v 0) :=
      ContMDiffAt.comp (0, v 0) hu₀_at0 (contMDiffAt_iff_contDiffAt.2 contDiffAt_fst)
    have hvec_at : ContMDiffAt 𝓘(ℝ, ℂ × I.V) 𝓘(ℝ, I.V).tangent ∞
        (fun q : ℂ × I.V => (⟨g.node cd.j, q.2⟩ : I.TX)) (0, v 0) := by
      rw [Bundle.contMDiffAt_totalSpace]; refine ⟨contMDiffAt_const, ?_⟩
      let L : I.V →L[ℝ] I.V := fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V)
        (g.node cd.j) (extChartAt 𝓘(ℝ, I.V) (g.node cd.j))) (range 𝓘(ℝ, I.V))
        (extChartAt 𝓘(ℝ, I.V) (g.node cd.j) (g.node cd.j))
      have htriv : ∀ a : I.V,
          (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) (g.node cd.j)
            (⟨g.node cd.j, a⟩ : I.TX)).2 = L a :=
        fun a => by rw [TangentBundle.trivializationAt_apply]; rfl
      simpa [htriv] using contMDiffAt_iff_contDiffAt.2
        (L.contDiff.contDiffAt.comp (0, v 0) contDiffAt_snd)
    have hpt_open : IsOpen {t : I.TX × I.X | (t.1.1, t.2) ∈ g.tube.target} :=
      htube_tgt_open.preimage
        (((FiberBundle.continuous_proj I.V (TangentSpace 𝓘(ℝ, I.V))).comp continuous_fst).prod_mk
          continuous_snd)
    have hpt_at : ContMDiffAt 𝓘(ℝ, ℂ × I.V) 𝓘(ℝ, I.V).tangent ∞
        (fun q : ℂ × I.V =>
          (⟨u₀ q.1, g.tube.pt (g.node cd.j) (u₀ q.1) q.2⟩ : I.TX)) (0, v 0) :=
      (htube_pt_sm.contMDiffAt (hpt_open.mem_nhds
        (show (g.node cd.j, u₀ 0) ∈ g.tube.target by rw [hu₀0]; exact hdiag_tgt))).comp
        (0, v 0) (hvec_at.prod_mk hu_at)
    have hb : u₀ 0 ∈ e.baseSet := by rw [hu₀0]; exact mem_chart_source I.V x₀
    exact contMDiffAt_iff_contDiffAt.1
      ((e.contMDiffAt_iff (e.mem_source.2 hb)).1 hpt_at).2
  let M : ℝ := ‖fderiv ℝ G2 (0, v 0)‖ + 1
  have hM_nonneg : 0 ≤ M := by positivity
  have hG_nhds : ∀ᶠ q in 𝓝 (0, v 0), DifferentiableAt ℝ G2 q ∧ ‖fderiv ℝ G2 q‖ ≤ M := by
    obtain ⟨U, hU_nhds, hU_cd⟩ := hG_cd.contDiffOn (m := 1) (by exact_mod_cast le_top) (by simp)
    obtain ⟨V, hV_sub, hV_open, h0V⟩ := _root_.mem_nhds_iff.1 hU_nhds
    have hfd_cont : ContinuousAt (fderiv ℝ G2) (0, v 0) :=
      ((hU_cd.mono hV_sub).continuousOn_fderiv_of_isOpen hV_open le_rfl).continuousAt
        (hV_open.mem_nhds h0V)
    have hfd_bd : ∀ᶠ q in 𝓝 (0, v 0), ‖fderiv ℝ G2 q‖ ≤ M := by
      filter_upwards [hfd_cont.eventually
        (Metric.ball_mem_nhds (fderiv ℝ G2 (0, v 0)) zero_lt_one)] with q hq
      rw [dist_eq_norm] at hq
      change ‖fderiv ℝ G2 q‖ ≤ ‖fderiv ℝ G2 (0, v 0)‖ + 1
      linarith [norm_sub_norm_le (fderiv ℝ G2 q) (fderiv ℝ G2 (0, v 0))]
    filter_upwards [hV_open.mem_nhds h0V, hfd_bd] with q hqV hqbd
    exact ⟨((hU_cd.mono hV_sub).contDiffAt (hV_open.mem_nhds hqV)).differentiableAt le_rfl, hqbd⟩
  have htgt_nhds : ∀ᶠ w' in 𝓝 (0 : ℂ), (u₀ w', g.node cd.j) ∈ g.tube.target :=
    (hu₀_at0.continuousAt.prod continuousAt_const).preimage_mem_nhds
      (htube_tgt_open.mem_nhds (by rw [hu₀0]; exact hdiag_tgt))
  have hsrc_nhds : ∀ᶠ w' in 𝓝 (0 : ℂ), u₀ w' ∈ χ.source :=
    hu₀_at0.continuousAt.preimage_mem_nhds
      (χ.open_source.mem_nhds (by rw [hu₀0]; exact mem_chart_source I.V x₀))
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem htgt_nhds (Filter.inter_mem hsrc_nhds
      ((continuousAt_id.prod hv_cont).eventually hG_nhds)))
  let ρ' : ℝ := min ρ₁ cd.ρ
  have hρ' : 0 < ρ' := lt_min hρ₁_pos cd.hρ_pos
  have hρ'₁ : ball (0 : ℂ) ρ' ⊆ ball 0 ρ₁ := ball_subset_ball (min_le_left _ _)
  have hρ'c : ball (0 : ℂ) ρ' ⊆ ball 0 cd.ρ := ball_subset_ball (min_le_right _ _)
  have hsrc : ∀ w' ∈ ball (0 : ℂ) ρ', u₀ w' ∈ χ.source := fun w' hw' =>
    (hρ₁_sub (hρ'₁ hw')).2.1
  let wh : ℂ → I.V := fun w' => (e (⟨u₀ w', vf w'⟩ : I.TX)).2
  have hwG : ∀ w' ∈ ball (0 : ℂ) ρ', wh w' = G2 (w', v w') := by
    intro w' hw'
    have hpt_inv : g.tube.pt (g.node cd.j) (u₀ w') (v w') = vf w' :=
      ((htube_tgt (u₀ w') (g.node cd.j) (hρ₁_sub (hρ'₁ hw')).1).2.2.2 (vf w')).1
    show (e (⟨u₀ w', vf w'⟩ : I.TX)).2 = (e ⟨u₀ w', g.tube.pt (g.node cd.j) (u₀ w') (v w')⟩).2
    rw [hpt_inv]
  have hcylpt : ∀ w' ∈ ball (0 : ℂ) ρ' \ {0},
      ∃ y : PlaneCoord, 0 < y 1 ∧ g.c.cyl 0 cd.j cd.b y = zc w' := by
    intro w' hw'
    have hwc : w' ∈ ball (0 : ℂ) cd.ρ \ {0} := ⟨hρ'c hw'.1, hw'.2⟩
    obtain ⟨y, _, _, hy1, hcyl, _, _⟩ := cd.hcyl w' hwc
    have hζ_pos : 0 < ‖cd.ζ w'‖ := lt_of_lt_of_le
      (mul_pos cd.hc₁_pos (norm_pos_iff.2 hw'.2)) (cd.hζ_lower w' hwc.1)
    have hlt1 : ‖cd.ζ w'‖ < 1 :=
      (cd.hζ_lt_exp w' hwc.1).trans (Real.exp_lt_one_iff.2 (by norm_num))
    exact ⟨y, by rw [hy1]; linarith [Real.log_neg hζ_pos hlt1], hcyl⟩
  have hσsm : ∀ w' ∈ ball (0 : ℂ) ρ' \ {0}, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V).tangent ∞
      (fun y : g.D.Riem 0 => (⟨g.u 0 ((g.D.norm 0).ν y),
        w.fld 0 κ.val ((g.D.norm 0).ν y)⟩ : I.TX)) (zc w') := by
    intro w' hw'
    obtain ⟨y, hy, hcyl⟩ := hcylpt w' hw'
    rw [← hcyl]
    exact cyl_smooth hg hw κ cd.j cd.b hy
  have hwh_sm : ∀ w' ∈ ball (0 : ℂ) ρ' \ {0}, ContDiffAt ℝ ∞ wh w' := by
    intro w' hw'
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V).tangent ∞
        (fun t : ℂ => (⟨u₀ t, vf t⟩ : I.TX)) w' :=
      (hσsm w' hw').comp w' (hzc_sm.contMDiffAt (isOpen_ball.mem_nhds (hρ'c hw'.1)))
    have hb : u₀ w' ∈ e.baseSet := hsrc w' hw'.1
    exact contMDiffAt_iff_contDiffAt.1 ((e.contMDiffAt_iff (e.mem_source.2 hb)).1 h1).2
  have hwh_c : ContinuousOn wh (ball 0 ρ') := fun w' hw' => by
    refine ContinuousAt.continuousWithinAt ?_
    by_cases h : w' = 0
    · subst h
      have hev : wh =ᶠ[𝓝 (0 : ℂ)] fun t => G2 (t, v t) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hw') hwG
      have hG_c : ContinuousAt G2 (0, v 0) := hG_cd.continuousAt
      exact (hG_c.comp (f := fun t : ℂ => (t, v t)) (continuousAt_id.prod hv_cont)).congr
        hev.symm
    · exact (hwh_sm w' ⟨hw', h⟩).continuousAt
  -- the derivative bound
  have hbd : ∀ w' ∈ ball (0 : ℂ) ρ' \ {0},
      ‖fderiv ℝ wh w'‖ ≤ M * (1 + max K 0) * ‖w'‖ ^ (g.D.δ - 1) := by
    intro w' hw'
    have hwc : w' ∈ ball (0 : ℂ) cd.ρ \ {0} := ⟨hρ'c hw'.1, hw'.2⟩
    obtain ⟨hv_d, hv_bd⟩ := hK w' hwc
    have hw_pos : 0 < ‖w'‖ := norm_pos_iff.2 hw'.2
    have hG := (hρ₁_sub (hρ'₁ hw'.1)).2.2
    have hev : wh =ᶠ[𝓝 w'] fun t => G2 (t, v t) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hw'.1) hwG
    have hfd : fderiv ℝ wh w' =
        (fderiv ℝ G2 (w', v w')).comp ((ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ v w')) := by
      rw [hev.fderiv_eq]
      change fderiv ℝ (G2 ∘ fun x : ℂ => (id x, v x)) w' = _
      rw [fderiv_comp w' hG.1 (differentiableAt_id.prod hv_d)]
      congr 1
      exact ((hasFDerivAt_id w').prod hv_d.hasFDerivAt).fderiv
    have hprod_le : ‖(ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ v w')‖ ≤
        1 + ‖fderiv ℝ v w'‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, Prod.norm_def]
      exact max_le (by nlinarith [norm_nonneg a, norm_nonneg (fderiv ℝ v w')])
        (((fderiv ℝ v w').le_opNorm a).trans (by nlinarith [norm_nonneg a]))
    have h1_le : (1 : ℝ) ≤ ‖w'‖ ^ (g.D.δ - 1) := by
      have hw_le1 : ‖w'‖ ≤ 1 := by
        have hlt : ‖w'‖ < cd.ρ := by simpa [mem_ball_zero_iff] using hwc.1
        linarith [cd.hρ_le]
      simpa using Real.rpow_le_rpow_of_nonpos hw_pos hw_le1 (by linarith : g.D.δ - 1 ≤ 0)
    have hv_bd' : ‖fderiv ℝ v w'‖ ≤ max K 0 * ‖w'‖ ^ (g.D.δ - 1) :=
      hv_bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (norm_nonneg _) _))
    calc ‖fderiv ℝ wh w'‖
        = ‖(fderiv ℝ G2 (w', v w')).comp
            ((ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ v w'))‖ := by rw [hfd]
      _ ≤ ‖fderiv ℝ G2 (w', v w')‖ * ‖(ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ v w')‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M * (1 + ‖fderiv ℝ v w'‖) :=
          mul_le_mul hG.2 hprod_le (norm_nonneg _) hM_nonneg
      _ ≤ M * (1 * ‖w'‖ ^ (g.D.δ - 1) + max K 0 * ‖w'‖ ^ (g.D.δ - 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) hM_nonneg
      _ = M * (1 + max K 0) * ‖w'‖ ^ (g.D.δ - 1) := by ring
  -- the two equations
  have hatlas : χ ∈ IsManifold.maximalAtlas 𝓘(ℝ, I.V) ∞ I.X :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, I.V)) x₀
  set J : I.V → I.V →L[ℝ] I.V := chartJ I.J χ with hJdef
  have hJ : ContDiffOn ℝ ∞ J χ.target := chartJ_contDiffOn I.J χ hatlas
  have hsq : ∀ y ∈ χ.target, ∀ a, J y (J y a) = -a := fun y hy a =>
    chartJ_sq I.J χ hatlas hy a
  let uh : ℂ → I.V := fun t => χ (u₀ t)
  have huh : ContDiffOn ℝ ∞ uh (ball 0 ρ') :=
    contMDiffOn_iff_contDiffOn.1
      ((contMDiffOn_chart (I := 𝓘(ℝ, I.V)) (x := x₀)).comp (hu₀_sm.mono hρ'c) hsrc)
  have hmU : MapsTo uh (ball 0 ρ') χ.target := fun t ht => χ.map_source (hsrc t ht)
  have hΩ : IsOpen (ball (0 : ℂ) ρ' \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have heqs : ∀ ζ ∈ ball (0 : ℂ) ρ' \ {0},
      fderiv ℝ uh ζ Complex.I = J (uh ζ) (fderiv ℝ uh ζ 1) ∧
      fderiv ℝ wh ζ Complex.I = J (uh ζ) (fderiv ℝ wh ζ 1) +
        fderiv ℝ J (uh ζ) (wh ζ) (fderiv ℝ uh ζ 1) := by
    intro ζ hζ
    have hζc : ζ ∈ ball (0 : ℂ) cd.ρ \ {0} := ⟨hρ'c hζ.1, hζ.2⟩
    obtain ⟨y, hy, hcyl⟩ := hcylpt ζ hζ
    have htg : ζ + c ∈ (chartAt ℂ z₀).target := by
      have h := cd.hφ_tgt ζ hζc.1
      rw [extChartAt_target] at h
      exact h.1
    have hmd : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) zc ζ := by
      have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ z₀).symm (ζ + c) :=
        ((contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := ω) (x := z₀)).contMDiffAt
          ((chartAt ℂ z₀).open_target.mem_nhds htg)).mdifferentiableAt le_top
      have h2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun t : ℂ => t + c) ζ :=
        (differentiableAt_id.add_const c).mdifferentiableAt
      exact h1.comp ζ h2
    have h := chart_equation hg hw κ hΩ (z := zc)
      (hzc_sm.mono (diff_subset.trans hρ'c)) hζ (mfderiv_real_I hmd) (cd.hreg ζ hζc)
      (fun t ht => (hσsm t ht).of_le h2n) x₀ (fun t ht => hsrc t ht.1)
      (M := ℝ) (m := fun _ => 0) (m' := 0) (hasDerivAt_const (0 : ℝ) (0 : ℝ))
      (Φ := fun _ => 0) (O := univ) isOpen_univ contDiffOn_const (mem_univ _)
      (Filter.Eventually.of_forall fun s hx => by
        intro T
        have hv : valid ((0 : g.D.P).1 cd.j) (y 1) := ⟨hy.le, Or.inl cd.ha⟩
        have h0 := lam_pullback_eq_zero_on_valid hg h0Ω cd.j cd.b (y := y) hv
          (w.tuple 0 (s • κ.val)).param (w.pts 0 (s • κ.val)) hx T
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) zc ζ (1 : ℂ))
        rw [hcyl] at h0
        erw [h0, map_zero])
    dsimp only at h
    simp only [map_zero, smul_zero, add_zero, fderiv_const, Pi.zero_apply,
      ContinuousLinearMap.zero_apply] at h
    exact h
  have eu : ∀ ζ ∈ ball (0 : ℂ) ρ', fderiv ℝ uh ζ Complex.I = J (uh ζ) (fderiv ℝ uh ζ 1) := by
    have cu := huh.continuousOn_fderiv_of_isOpen isOpen_ball (by exact_mod_cast le_top)
    have cJ : ContinuousOn (fun ζ => J (uh ζ)) (ball 0 ρ') :=
      hJ.continuousOn.comp huh.continuousOn hmU
    have key : EqOn (fun ζ => fderiv ℝ uh ζ Complex.I)
        (fun ζ => J (uh ζ) (fderiv ℝ uh ζ 1)) (ball 0 ρ' \ {0}) := fun ζ hζ => (heqs ζ hζ).1
    refine key.of_subset_closure (cu.clm_apply continuousOn_const)
      (cJ.clm_apply (cu.clm_apply continuousOn_const)) diff_subset ?_
    rw [diff_eq]
    exact (dense_compl_singleton (0 : ℂ)).open_subset_closure_inter isOpen_ball
  -- rescale to the unit disk
  let s : ℂ →L[ℝ] ℂ := ρ' • ContinuousLinearMap.id ℝ ℂ
  have hsa : ∀ t, s t = ρ' • t := fun t => rfl
  have hns : ∀ t, ‖s t‖ = ρ' * ‖t‖ := fun t => by
    rw [hsa, norm_smul, Real.norm_eq_abs, abs_of_pos hρ']
  have hs : MapsTo s (ball 0 1) (ball 0 ρ') := fun t ht => by
    rw [mem_ball_zero_iff] at ht ⊢
    rw [hns]
    exact mul_lt_of_lt_one_right hρ' ht
  have hsp : MapsTo s (ball 0 1 \ {0}) (ball 0 ρ' \ {0}) := fun t ht => by
    refine ⟨hs ht.1, fun h => ht.2 ?_⟩
    have h' : ρ' • t = 0 := h
    exact (smul_eq_zero.1 h').resolve_left hρ'.ne'
  have du : ∀ t ∈ ball (0 : ℂ) 1, HasFDerivAt (uh ∘ s) ((fderiv ℝ uh (s t)).comp s) t :=
    fun t ht => ((huh.contDiffAt (isOpen_ball.mem_nhds (hs ht))).differentiableAt
      (by exact_mod_cast le_top)).hasFDerivAt.comp t s.hasFDerivAt
  have dw : ∀ t ∈ ball (0 : ℂ) 1 \ {0}, HasFDerivAt (wh ∘ s) ((fderiv ℝ wh (s t)).comp s) t :=
    fun t ht => ((hwh_sm _ (hsp ht)).differentiableAt
      (by exact_mod_cast le_top)).hasFDerivAt.comp t s.hasFDerivAt
  have hsmooth : ContDiffAt ℝ ∞ (wh ∘ s) 0 := by
    refine smooth_puncture (U := χ.target) χ.open_target hJ hsq (u := uh ∘ s) (w := wh ∘ s)
      (huh.comp s.contDiff.contDiffOn hs) (fun t ht => hmU (hs ht))
      (hwh_c.comp s.continuous.continuousOn hs)
      (fun t ht => (hwh_sm _ (hsp ht)).comp t s.contDiff.contDiffAt |>.contDiffWithinAt)
      (fun t ht => ?_) (fun t ht => ?_)
      (C := M * (1 + max K 0) * ρ' ^ (g.D.δ - 1) * ρ') (β := g.D.δ) hδ_pos (fun t ht => ?_)
    · rw [(du t ht).fderiv]
      simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, hsa, map_smul]
      rw [← hsa, eu _ (hs ht)]
    · rw [(dw t ht).fderiv, (du t ht.1).fderiv]
      simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, hsa, map_smul]
      rw [← hsa, (heqs _ (hsp ht)).2, smul_add]
    · rw [(dw t ht).fderiv]
      have hsn : ‖s‖ ≤ ρ' :=
        ContinuousLinearMap.opNorm_le_bound _ hρ'.le fun a => (hns a).le
      have h1 := hbd _ (hsp ht)
      rw [hns, Real.mul_rpow hρ'.le (norm_nonneg _)] at h1
      have h0 : 0 ≤ M * (1 + max K 0) * (ρ' ^ (g.D.δ - 1) * ‖t‖ ^ (g.D.δ - 1)) :=
        (norm_nonneg _).trans h1
      calc ‖(fderiv ℝ wh (s t)).comp s‖ ≤ ‖fderiv ℝ wh (s t)‖ * ‖s‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (M * (1 + max K 0) * (ρ' ^ (g.D.δ - 1) * ‖t‖ ^ (g.D.δ - 1))) * ρ' :=
            mul_le_mul h1 hsn (norm_nonneg _) h0
        _ = M * (1 + max K 0) * ρ' ^ (g.D.δ - 1) * ρ' * ‖t‖ ^ (g.D.δ - 1) := by ring
  have hwh0 : ContDiffAt ℝ ∞ wh 0 := by
    let n : ℂ → ℂ := fun t => ρ'⁻¹ • t
    have cn : ContDiff ℝ ∞ n := contDiff_id.const_smul _
    have hn0 : n 0 = 0 := by simp [n]
    have h1 : ContDiffAt ℝ ∞ (wh ∘ s) (n 0) := by rwa [hn0]
    refine (h1.comp 0 cn.contDiffAt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    show wh t = wh (ρ' • ρ'⁻¹ • t)
    rw [smul_inv_smul₀ hρ'.ne']
  have hwsm : ContDiffAt ℝ ∞ (fun y => wh (y - c)) (extChartAt 𝓘(ℝ, ℂ) z₀ z₀) := by
    have h1 : ContDiffAt ℝ ∞ wh (c - c) := by rwa [sub_self]
    exact ContDiffAt.comp (g := wh) (f := fun y : ℂ => y - c) c h1
      (contDiffAt_id.sub contDiffAt_const)
  refine contMDiffAt_tangent_of_coord (f := fun y : g.D.Riem 0 => g.u 0 ((g.D.norm 0).ν y))
    (v := fun y : g.D.Riem 0 => w.fld 0 κ.val ((g.D.norm 0).ν y)) (w := fun y => wh (y - c))
    hu_sm.contMDiffAt hwsm ?_
  filter_upwards [(chartAt ℂ z₀).open_source.mem_nhds (mem_chart_source ℂ z₀)] with y hy
  have h1 : zc (extChartAt 𝓘(ℝ, ℂ) z₀ y - c) = y := by
    simp only [zc, sub_add_cancel]
    exact (extChartAt 𝓘(ℝ, ℂ) z₀).left_inv (by rwa [extChartAt_source])
  rw [hfz]
  show _ = (e (⟨g.u 0 ((g.D.norm 0).ν (zc (extChartAt 𝓘(ℝ, ℂ) z₀ y - c))),
    w.fld 0 κ.val ((g.D.norm 0).ν (zc (extChartAt 𝓘(ℝ, ℂ) z₀ y - c)))⟩ : I.TX)).2
  rw [h1]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel
