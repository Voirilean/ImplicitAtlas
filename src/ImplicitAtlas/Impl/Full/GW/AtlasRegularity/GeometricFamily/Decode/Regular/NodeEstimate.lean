import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular.NodeCoord
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular.C1

/-!
# Continuity and `O(‖w‖^(δ-1))` derivative bound near a node preimage

Using `NodeCoordData` and the `G_map` factorization through `g.tube.exp` and `g.tube.pt`, proves
that the chart representation `u w' = ψX (f (Φ w'))` of a small zero is continuous on a small disc
around `0`, maps into `ψX.target`, and satisfies `‖fderiv ℝ u w'‖ ≤ K * ‖w'‖ ^ (g.D.δ - 1)` on the
punctured disc.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasFamily
open Set Metric Topology Filter AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular

set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

/-- The asymptotic limit `c` of a `bubbleEnd` function is unique. -/
lemma bubbleEnd_isConstant_unique {ι : Type*} [Fintype ι] {f : PlaneCoord → ι → ℝ}
    {c₁ c₂ : ι → ℝ} (h₁ : PieceKind.bubbleEnd.IsConstant f c₁)
    (h₂ : PieceKind.bubbleEnd.IsConstant f c₂) : c₁ = c₂ := by
  by_contra hne
  have hpos : 0 < ‖c₁ - c₂‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨R₁, hR₁⟩ := h₁ (‖c₁ - c₂‖ / 2) (half_pos hpos)
  obtain ⟨R₂, hR₂⟩ := h₂ (‖c₁ - c₂‖ / 2) (half_pos hpos)
  let s : ℝ := max 1 (max R₁ R₂)
  let y : PlaneCoord := !₂[0, s]
  have hy : y 1 = s := by simp [y]
  have ha := hR₁ y (hy ▸ lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (hy ▸ (le_max_left _ _).trans (le_max_right _ _))
  have hb := hR₂ y (hy ▸ lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (hy ▸ (le_max_right _ _).trans (le_max_right _ _))
  have htri : ‖c₁ - c₂‖ ≤ ‖f y - c₁‖ + ‖f y - c₂‖ := by
    calc ‖c₁ - c₂‖ = ‖-(f y - c₁) + (f y - c₂)‖ := by congr 1; abel
      _ ≤ ‖-(f y - c₁)‖ + ‖f y - c₂‖ := norm_add_le _ _
      _ = ‖f y - c₁‖ + ‖f y - c₂‖ := by rw [norm_neg]
  linarith

/-- Near a node preimage `z₀`, the chart representation `u w' = ψX (f (Φ w'))` is continuous on a
small ball `ball 0 ρ'`, maps it into `ψX.target`, and satisfies `‖fderiv ℝ u w'‖ ≤ K * ‖w'‖^(δ-1)`
on `ball 0 ρ' \ {0}`. -/
theorem node_map_continuousOn_and_deriv_bound {I : Context} {g : G I} {w : W g}
    (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {ξ : (w.f p).X} (hdom : ξ ∈ w.dom p) (hsp : w.SpacesAt p)
    {C : ℝ} (hC : 0 < C)
    (hemb_node : ∀ j, let a := p.1 j
      let f := g.neckField p (w.fld p ξ) j
      let kind := if a = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length a)
      ∃ c, kind.IsConstant (f true) c ∧ ‖c‖ ≤ C * ‖ξ‖ ∧
        ∀ b (y : PlaneCoord), valid a (y 1) → ∀ l : ℕ, l + 2 ≤ g.D.k →
          ‖iteratedFDeriv ℝ l (fun z => f b z - c) y‖ ≤
            C * Real.exp (-g.D.δ * kind.region.distance y) * ‖ξ‖)
    {z₀ : g.D.Riem p} (cd : NodeCoordData g p z₀) :
    letI := I.J.ac.manifold
    let f : g.D.Riem p → I.X := fun z => (w.tuple p ξ).map ((g.D.norm p).ν z)
    let φ := extChartAt 𝓘(ℝ, ℂ) z₀
    let Φ : ℂ → g.D.Riem p := fun w' => φ.symm (w' + φ z₀)
    let ψX := extChartAt 𝓘(ℝ, I.V) (f z₀)
    let u : ℂ → I.V := fun w' => ψX (f (Φ w'))
    ∃ ρ' K : ℝ, 0 < ρ' ∧ ρ' ≤ cd.ρ ∧ ContinuousOn u (ball 0 ρ') ∧
      MapsTo (fun w' => f (Φ w')) (ball 0 ρ') ψX.source ∧
      MapsTo u (ball 0 ρ') ψX.target ∧
      ∀ w' ∈ ball (0 : ℂ) ρ' \ {0}, ‖fderiv ℝ u w'‖ ≤ K * ‖w'‖ ^ (g.D.δ - 1) := by
  letI := I.J.ac.manifold
  haveI : FiniteDimensional ℝ I.V := I.J.ac.finite
  have hk6 : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hδ_pos : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  have hδ_lt : g.D.δ < 1 := hg.1.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨htube_src_open, htube_tgt_open, htube_exp_sm, _, htube_pt_sm,
    htube_zero, htube_src, htube_tgt⟩ := hg.2.2.2.1
  obtain ⟨hu_sm, _, _, hpre_node⟩ := hg.2.2.2.2.1.2.2 p hp
  have hu0 : g.u p (g.c.pair p cd.j 0) = g.node cd.j := (hpre_node cd.j).1 cd.ha
  -- Identify the constant mode `c` with `g.nodeFrame cd.j (w.fld p ξ (g.c.pair p cd.j 0))`
  obtain ⟨_, _, b_neck, _, hneck, _⟩ := hsp.2.2.1 ξ
  have hnj := hneck cd.j
  simp only [CylSq, cd.ha, ↓reduceIte] at hnj
  obtain ⟨x₁, x₂, htrue_sp, hfalse_sp, _⟩ := hnj
  have hemb_j := hemb_node cd.j
  simp only [cd.ha, ↓reduceIte] at hemb_j
  obtain ⟨c, hc_const, _, hc_est⟩ := hemb_j
  have hc_eq : c = g.nodeFrame cd.j (w.fld p ξ (g.c.pair p cd.j 0)) :=
    bubbleEnd_isConstant_unique hc_const htrue_sp.2.2.1
  -- C¹ regularity of `neckField` on `PieceKind.bubbleEnd.region.strip`
  have hpieces := ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Basic.proved
    (Fin (Module.finrank ℝ I.V)) g.D.k (by omega)
  have hpiece : AtlasFamilyFibresPieces.OpenPiece true g.D.k g.D.δ .bubbleEnd
      (g.neckField p (w.fld p ξ) cd.j cd.b)
      (g.nodeFrame cd.j (w.fld p ξ (g.c.pair p cd.j 0))) (if cd.b then x₁ else x₂) := by
    cases cd.b
    · exact ⟨hfalse_sp.1.mono fun y' hy' => by
        simp only [PieceKind.region, CylinderRegion.strip, mem_setOf_eq] at hy'
        exact ⟨hy'.le, Or.inl rfl⟩, hfalse_sp.2.1, hfalse_sp.2.2.1, hfalse_sp.2.2.2⟩
    · exact ⟨htrue_sp.1.mono fun y' hy' => by
        simp only [PieceKind.region, CylinderRegion.strip, mem_setOf_eq] at hy'
        exact ⟨hy'.le, Or.inl rfl⟩, htrue_sp.2.1, htrue_sp.2.2.1, htrue_sp.2.2.2⟩
  have hstrip_open : IsOpen PieceKind.bubbleEnd.region.strip := PieceKind.bubbleEnd.region.isOpen_strip
  have hc1_neck : ContDiffOn ℝ 1 (g.neckField p (w.fld p ξ) cd.j cd.b)
      PieceKind.bubbleEnd.region.strip :=
    contDiffOn_one_of_isChartSobolevLocVec hstrip_open (by omega) hpiece.1
      (hpieces.2.2.2.1 true g.D.δ hδ_pos .bubbleEnd (Or.inl rfl) _ _ _ hpiece)
  -- Local chart representations
  let φ := extChartAt 𝓘(ℝ, ℂ) z₀
  let Φ : ℂ → g.D.Riem p := fun w' => φ.symm (w' + φ z₀)
  let f : g.D.Riem p → I.X := fun z => (w.tuple p ξ).map ((g.D.norm p).ν z)
  let ψX := extChartAt 𝓘(ℝ, I.V) (f z₀)
  let u : ℂ → I.V := fun w' => ψX (f (Φ w'))
  let u₀ : ℂ → I.X := fun w' => g.u p ((g.D.norm p).ν (Φ w'))
  let v_field : ℂ → I.V := fun w' => w.fld p ξ ((g.D.norm p).ν (Φ w'))
  let v_anc : ℂ → I.V := fun w' => g.tube.pt (u₀ w') (g.node cd.j) (v_field w')
  let NFinv : I.R →L[ℝ] I.V := (g.nodeFrame cd.j).symm.toLinearMap.toContinuousLinearMap
  have hΦ0 : Φ 0 = z₀ := by
    simp only [Φ, zero_add]; exact φ.left_inv (mem_extChartAt_source (I := 𝓘(ℝ, ℂ)) z₀)
  have hu₀_zero : u₀ 0 = g.node cd.j := by simp only [u₀, hΦ0, cd.hν₀]; exact hu0
  have hv_anc_zero : v_anc 0 = w.fld p ξ (g.c.pair p cd.j 0) := by
    simp only [v_anc, hu₀_zero, v_field, hΦ0, cd.hν₀]; exact (htube_zero (g.node cd.j)).2.2.2 _
  have hNFinv_c : NFinv c = v_anc 0 := by
    simp only [NFinv, hc_eq, hv_anc_zero, LinearMap.coe_toContinuousLinearMap',
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  have hΦ_sm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ (ball 0 cd.ρ) :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, ℂ)) z₀).comp
      (contMDiffOn_id.add contMDiffOn_const) (fun w' hw' => cd.hφ_tgt w' hw')
  have hu₀_sm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ u₀ (ball 0 cd.ρ) :=
    hu_sm.comp_contMDiffOn hΦ_sm
  have hv_anc_eq_cyl : ∀ {w' : ℂ} {y : PlaneCoord}, g.c.cyl p cd.j cd.b y = Φ w' →
      v_anc w' = NFinv (g.neckField p (w.fld p ξ) cd.j cd.b y) := by
    intro w' y hcyl
    have hend : g.c.endPt p cd.j cd.b y = (g.D.norm p).ν (Φ w') := by simp only [Cover.endPt, hcyl]
    simp only [NFinv, G.neckField, G.anchored, hend, LinearMap.coe_toContinuousLinearMap',
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, v_anc, u₀, v_field]
  -- Continuity of `v_anc` at `0` from the `l = 0` decay estimate
  have hv_anc_cont0 : ContinuousAt v_anc 0 := by
    have hbd : ∀ w' ∈ ball (0 : ℂ) cd.ρ,
        ‖v_anc w' - v_anc 0‖ ≤ ‖NFinv‖ * C * (cd.c₂ * ‖w'‖) ^ g.D.δ * ‖ξ‖ := by
      intro w' hw'
      by_cases hw0 : w' = 0
      · subst hw0; simp only [sub_self, norm_zero, mul_zero, Real.zero_rpow hδ_pos.ne', zero_mul, le_refl]
      · obtain ⟨y, hval, _, hy1, hcyl, _, _⟩ := cd.hcyl w' ⟨hw', hw0⟩
        have hζ_pos : 0 < ‖cd.ζ w'‖ := lt_of_lt_of_le (mul_pos cd.hc₁_pos (norm_pos_iff.2 hw0))
          (cd.hζ_lower w' hw')
        have h0 := hc_est cd.b y hval 0 (by omega)
        rw [norm_iteratedFDeriv_zero] at h0
        have hexp : Real.exp (-g.D.δ * PieceKind.bubbleEnd.region.distance y) = ‖cd.ζ w'‖ ^ g.D.δ := by
          simp only [PieceKind.region, CylinderRegion.distance, hy1, sub_zero]
          rw [Real.rpow_def_of_pos hζ_pos]; congr 1; ring
        rw [hexp] at h0
        have hrpow : ‖cd.ζ w'‖ ^ g.D.δ ≤ (cd.c₂ * ‖w'‖) ^ g.D.δ :=
          Real.rpow_le_rpow (norm_nonneg _) (cd.hζ_upper w' hw') hδ_pos.le
        rw [hv_anc_eq_cyl hcyl, ← hNFinv_c, ← map_sub]
        calc ‖NFinv (g.neckField p (w.fld p ξ) cd.j cd.b y - c)‖
            ≤ ‖NFinv‖ * ‖g.neckField p (w.fld p ξ) cd.j cd.b y - c‖ := NFinv.le_opNorm _
          _ ≤ ‖NFinv‖ * (C * (cd.c₂ * ‖w'‖) ^ g.D.δ * ‖ξ‖) :=
              mul_le_mul_of_nonneg_left (h0.trans (by gcongr)) (norm_nonneg _)
          _ = ‖NFinv‖ * C * (cd.c₂ * ‖w'‖) ^ g.D.δ * ‖ξ‖ := by ring
    have htend0 : Tendsto (fun w' : ℂ => ‖NFinv‖ * C * (cd.c₂ * ‖w'‖) ^ g.D.δ * ‖ξ‖) (𝓝 0) (𝓝 0) := by
      have h1 : ContinuousAt (fun w' : ℂ => (cd.c₂ * ‖w'‖) ^ g.D.δ) 0 :=
        (continuous_const.mul continuous_norm).continuousAt.rpow_const (Or.inr hδ_pos.le)
      simpa [Real.zero_rpow hδ_pos.ne'] using ((continuousAt_const.mul h1).mul continuousAt_const).tendsto
    rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff]
    exact squeeze_zero_norm' (by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self cd.hρ_pos)] with w' hw'; exact hbd w' hw') htend0
  -- Smooth factorization `G_map : ℂ × I.V → I.V`
  let G_exp : ℂ × I.V → I.X := fun q => g.tube.exp (u₀ q.1) (g.tube.pt (g.node cd.j) (u₀ q.1) q.2)
  let G_map : ℂ × I.V → I.V := fun q => ψX (G_exp q)
  have hdiag_tgt : (g.node cd.j, g.node cd.j) ∈ g.tube.target := by
    have h := (htube_src ⟨g.node cd.j, 0⟩ (htube_zero (g.node cd.j)).1).1
    rwa [(htube_zero (g.node cd.j)).2.1] at h
  have hpt0 : g.tube.pt (g.node cd.j) (u₀ 0) (v_anc 0) = v_field 0 := by
    rw [hu₀_zero, (htube_zero (g.node cd.j)).2.2.2, hv_anc_zero]; simp [v_field, hΦ0, cd.hν₀]
  have hG_exp0 : G_exp (0, v_anc 0) = f z₀ := by
    dsimp only [G_exp]; rw [hpt0]; simp only [f, W.tuple, u₀, v_field, hΦ0]
  have hG_exp_at : ContMDiffAt 𝓘(ℝ, ℂ × I.V) 𝓘(ℝ, I.V) ∞ G_exp (0, v_anc 0) := by
    have hu₀_at : ContMDiffAt 𝓘(ℝ, ℂ × I.V) 𝓘(ℝ, I.V) ∞ (u₀ ∘ Prod.fst) (0, v_anc 0) :=
      ContMDiffAt.comp (0, v_anc 0)
        (hu₀_sm.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self cd.hρ_pos)))
        (contMDiffAt_iff_contDiffAt.2 contDiffAt_fst)
    have hvec_at : ContMDiffAt 𝓘(ℝ, ℂ × I.V) 𝓘(ℝ, I.V).tangent ∞
        (fun q : ℂ × I.V => (⟨g.node cd.j, q.2⟩ : I.TX)) (0, v_anc 0) := by
      rw [Bundle.contMDiffAt_totalSpace]; refine ⟨contMDiffAt_const, ?_⟩
      let L : I.V →L[ℝ] I.V := fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (g.node cd.j)
        (extChartAt 𝓘(ℝ, I.V) (g.node cd.j))) (range 𝓘(ℝ, I.V)) (extChartAt 𝓘(ℝ, I.V) (g.node cd.j) (g.node cd.j))
      have htriv : ∀ v : I.V,
          (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) (g.node cd.j) (⟨g.node cd.j, v⟩ : I.TX)).2 = L v :=
        fun v => by rw [TangentBundle.trivializationAt_apply]; rfl
      simpa [htriv] using contMDiffAt_iff_contDiffAt.2 (L.contDiff.contDiffAt.comp (0, v_anc 0) contDiffAt_snd)
    have hpt_open : IsOpen {t : I.TX × I.X | (t.1.1, t.2) ∈ g.tube.target} :=
      htube_tgt_open.preimage
        (((FiberBundle.continuous_proj I.V (TangentSpace 𝓘(ℝ, I.V))).comp continuous_fst).prod_mk continuous_snd)
    have hpt_at := (htube_pt_sm.contMDiffAt (hpt_open.mem_nhds (by simpa [hu₀_zero] using hdiag_tgt))).comp
      (0, v_anc 0) (hvec_at.prod_mk hu₀_at)
    have hsrc0 : (⟨u₀ 0, g.tube.pt (g.node cd.j) (u₀ 0) (v_anc 0)⟩ : I.TX) ∈ g.tube.source := by
      rw [hpt0]; exact hdom.2.2.1 ((g.D.norm p).ν (Φ 0))
    exact (htube_exp_sm.contMDiffAt (htube_src_open.mem_nhds hsrc0)).comp (0, v_anc 0) hpt_at
  have hG_cd : ContDiffAt ℝ ∞ G_map (0, v_anc 0) := by
    have hψ_at : ContMDiffAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) ∞ ψX (G_exp (0, v_anc 0)) := by
      rw [hG_exp0]; exact contMDiffAt_extChartAt (I := 𝓘(ℝ, I.V)) (n := ∞)
    exact contMDiffAt_iff_contDiffAt.1 (hψ_at.comp (0, v_anc 0) hG_exp_at)
  -- Shrink radius to `ρ'` where `G_map` is `C¹` with bounded derivative and `u w' = G_map (w', v_anc w') ∈ ψX.target`
  let M : ℝ := ‖fderiv ℝ G_map (0, v_anc 0)‖ + 1
  have hG_nhds : ∀ᶠ q in 𝓝 (0, v_anc 0),
      DifferentiableAt ℝ G_map q ∧ ‖fderiv ℝ G_map q‖ ≤ M ∧ G_exp q ∈ ψX.source := by
    obtain ⟨U, hU_nhds, hU_cd⟩ := hG_cd.contDiffOn (m := 1) (by simp) (by simp)
    obtain ⟨V, hV_sub, hV_open, h0V⟩ := _root_.mem_nhds_iff.1 hU_nhds
    have hfd_cont : ContinuousAt (fderiv ℝ G_map) (0, v_anc 0) :=
      ((hU_cd.mono hV_sub).continuousOn_fderiv_of_isOpen hV_open (by simp)).continuousAt (hV_open.mem_nhds h0V)
    have hfd_bd : ∀ᶠ q in 𝓝 (0, v_anc 0), ‖fderiv ℝ G_map q‖ ≤ M := by
      filter_upwards [hfd_cont.eventually (Metric.ball_mem_nhds (fderiv ℝ G_map (0, v_anc 0)) zero_lt_one)] with q hq
      rw [dist_eq_norm] at hq
      change ‖fderiv ℝ G_map q‖ ≤ ‖fderiv ℝ G_map (0, v_anc 0)‖ + 1
      linarith [norm_sub_norm_le (fderiv ℝ G_map q) (fderiv ℝ G_map (0, v_anc 0))]
    have hmem_src : ∀ᶠ q in 𝓝 (0, v_anc 0), G_exp q ∈ ψX.source :=
      hG_exp_at.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source (I := 𝓘(ℝ, I.V)) (f z₀)).mem_nhds
          (by rw [hG_exp0]; exact mem_extChartAt_source (I := 𝓘(ℝ, I.V)) (f z₀)))
    filter_upwards [hV_open.mem_nhds h0V, hfd_bd, hmem_src] with q hqV hqbd hqsrc
    exact ⟨((hU_cd.mono hV_sub).contDiffAt (hV_open.mem_nhds hqV)).differentiableAt (by simp), hqbd, hqsrc⟩
  have htgt_nhds : ∀ᶠ w' in 𝓝 (0 : ℂ), (u₀ w', g.node cd.j) ∈ g.tube.target :=
    ((hu₀_sm.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self cd.hρ_pos))).continuousAt.prod
      continuousAt_const).preimage_mem_nhds (htube_tgt_open.mem_nhds (by simpa [hu₀_zero] using hdiag_tgt))
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem htgt_nhds ((continuousAt_id.prod hv_anc_cont0).eventually hG_nhds))
  let ρ' : ℝ := min ρ₁ cd.ρ
  have hρ'_pos : 0 < ρ' := lt_min hρ₁_pos cd.hρ_pos
  have hρ'_le : ρ' ≤ cd.ρ := min_le_right _ _
  have hρ'_sub_ρ₁ : ball (0 : ℂ) ρ' ⊆ ball 0 ρ₁ := ball_subset_ball (min_le_left _ _)
  have hρ'_sub_cd : ball (0 : ℂ) ρ' ⊆ ball 0 cd.ρ := ball_subset_ball hρ'_le
  have hu_eq_G : ∀ w' ∈ ball (0 : ℂ) ρ', u w' = G_map (w', v_anc w') := fun w' hw' => by
    have hpt_inv : g.tube.pt (g.node cd.j) (u₀ w') (v_anc w') = v_field w' :=
      ((htube_tgt (u₀ w') (g.node cd.j) (hρ₁_sub (hρ'_sub_ρ₁ hw')).1).2.2.2 (v_field w')).1
    simp only [u, G_map, G_exp, f, W.tuple, hpt_inv, u₀, v_field]
  have hf_maps_src : MapsTo (fun w' => f (Φ w')) (ball 0 ρ') ψX.source := fun w' hw' => by
    have hpt_inv : g.tube.pt (g.node cd.j) (u₀ w') (v_anc w') = v_field w' :=
      ((htube_tgt (u₀ w') (g.node cd.j) (hρ₁_sub (hρ'_sub_ρ₁ hw')).1).2.2.2 (v_field w')).1
    simpa [G_exp, f, W.tuple, hpt_inv, u₀, v_field] using (hρ₁_sub (hρ'_sub_ρ₁ hw')).2.2.2
  have hu_maps : MapsTo u (ball 0 ρ') ψX.target := fun w' hw' => ψX.map_source (hf_maps_src hw')
  have hy_strip_of : ∀ {w' : ℂ} {y : PlaneCoord}, w' ∈ ball (0 : ℂ) cd.ρ \ {0} →
      y 1 = -Real.log ‖cd.ζ w'‖ → y ∈ PieceKind.bubbleEnd.region.strip := fun {w' y} hw' hy1 => by
    simp only [PieceKind.region, CylinderRegion.strip, mem_setOf_eq, hy1]
    have hζ_pos : 0 < ‖cd.ζ w'‖ := lt_of_lt_of_le (mul_pos cd.hc₁_pos (norm_pos_iff.2 hw'.2)) (cd.hζ_lower w' hw'.1)
    have hlt1 : ‖cd.ζ w'‖ < 1 := (cd.hζ_lt_exp w' hw'.1).trans (Real.exp_lt_one_iff.2 (by norm_num))
    linarith [Real.log_neg hζ_pos hlt1]
  -- Continuity of `u` on `ball 0 ρ'`
  have hu_cont : ContinuousOn u (ball 0 ρ') := fun w' hw' => ContinuousAt.continuousWithinAt <| by
    have hv_cont : ContinuousAt v_anc w' := by
      by_cases hw0 : w' = 0
      · subst hw0; exact hv_anc_cont0
      · obtain ⟨y, _, _, hy1, _, _, ψ, hψ_cd, hψ_val, hcyl_ψ, _⟩ := cd.hcyl w' ⟨hρ'_sub_cd hw', hw0⟩
        have hneck_c : ContinuousAt (g.neckField p (w.fld p ξ) cd.j cd.b) (ψ w') := by
          rw [hψ_val]
          exact hc1_neck.continuousOn.continuousAt (hstrip_open.mem_nhds
            (hy_strip_of ⟨hρ'_sub_cd hw', hw0⟩ hy1))
        have hcomp_cont : ContinuousAt (fun w'' => NFinv (g.neckField p (w.fld p ξ) cd.j cd.b (ψ w''))) w' :=
          NFinv.continuous.continuousAt.comp (hneck_c.comp hψ_cd.continuousAt)
        exact hcomp_cont.congr (hcyl_ψ.mono fun w'' hw'' => (hv_anc_eq_cyl hw'').symm)
    have hev : u =ᶠ[𝓝 w'] (fun w'' => G_map (w'', v_anc w'')) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hw') fun w'' hw'' => hu_eq_G w'' hw''
    have hG_c : ContinuousAt G_map (w', v_anc w') := (hρ₁_sub (hρ'_sub_ρ₁ hw')).2.1.continuousAt
    exact (hG_c.comp (f := fun w'' : ℂ => (w'', v_anc w'')) (continuousAt_id.prod hv_cont)).congr hev.symm
  -- Derivative bound on `ball 0 ρ' \ {0}`
  let Kv : ℝ := ‖NFinv‖ * C * cd.c₂ ^ g.D.δ * ‖ξ‖ * (cd.c₂ / cd.c₁)
  refine ⟨ρ', M * (1 + Kv), hρ'_pos, hρ'_le, hu_cont, hf_maps_src, hu_maps, fun w' hw' => ?_⟩
  obtain ⟨y, hval, _, hy1, _, _, ψ, hψ_cd, hψ_val, hcyl_ψ, hψ_bd⟩ := cd.hcyl w' ⟨hρ'_sub_cd hw'.1, hw'.2⟩
  have hw_pos : 0 < ‖w'‖ := norm_pos_iff.2 hw'.2
  have hζ_pos : 0 < ‖cd.ζ w'‖ := lt_of_lt_of_le (mul_pos cd.hc₁_pos hw_pos) (cd.hζ_lower w' (hρ'_sub_cd hw'.1))
  have hneck_d : DifferentiableAt ℝ (fun z => g.neckField p (w.fld p ξ) cd.j cd.b z - c) y :=
    ((hc1_neck.contDiffAt (hstrip_open.mem_nhds (hy_strip_of ⟨hρ'_sub_cd hw'.1, hw'.2⟩ hy1))).differentiableAt
      (by simp)).sub (differentiableAt_const c)
  have hneck_d' : DifferentiableAt ℝ (fun z => g.neckField p (w.fld p ξ) cd.j cd.b z - c) (ψ w') := by
    rwa [hψ_val]
  have hψ_d : DifferentiableAt ℝ ψ w' := hψ_cd.differentiableAt (by simp)
  have hv_ev : v_anc =ᶠ[𝓝 w'] (fun w'' => NFinv (g.neckField p (w.fld p ξ) cd.j cd.b (ψ w'') - c) + NFinv c) :=
    hcyl_ψ.mono fun w'' hw'' => by dsimp only; rw [hv_anc_eq_cyl hw'', map_sub, sub_add_cancel]
  have hv_d : DifferentiableAt ℝ v_anc w' :=
    (((NFinv.differentiableAt.comp (ψ w') hneck_d').comp w' hψ_d).add
      (differentiableAt_const _)).congr_of_eventuallyEq hv_ev
  have hv_fd_bd : ‖fderiv ℝ v_anc w'‖ ≤ Kv * ‖w'‖ ^ (g.D.δ - 1) := by
    have hfd_eq : fderiv ℝ v_anc w' =
        NFinv.comp ((fderiv ℝ (fun z => g.neckField p (w.fld p ξ) cd.j cd.b z - c) y).comp (fderiv ℝ ψ w')) := by
      rw [hv_ev.fderiv_eq, fderiv_add_const]
      have h1 := fderiv_comp w' (NFinv.differentiableAt.comp (ψ w') hneck_d') hψ_d
      have h2 := fderiv_comp (ψ w') NFinv.differentiableAt hneck_d'
      rw [hψ_val, NFinv.fderiv] at h2
      change fderiv ℝ ((⇑NFinv ∘ fun z => g.neckField p (w.fld p ξ) cd.j cd.b z - c) ∘ ψ) w' = _
      rw [h1, hψ_val, h2, ContinuousLinearMap.comp_assoc]
    have h1 := hc_est cd.b y hval 1 (by omega)
    have hfd1_le : ‖fderiv ℝ (fun z => g.neckField p (w.fld p ξ) cd.j cd.b z - c) y‖ ≤
        ‖iteratedFDeriv ℝ 1 (fun z => g.neckField p (w.fld p ξ) cd.j cd.b z - c) y‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
      have hv_eq : (fderiv ℝ (fun z => g.neckField p (w.fld p ξ) cd.j cd.b z - c) y) v =
          iteratedFDeriv ℝ 1 (fun z => g.neckField p (w.fld p ξ) cd.j cd.b z - c) y (fun _ => v) := by rw [iteratedFDeriv_one_apply]
      rw [hv_eq]; simpa [Fin.prod_univ_one] using (iteratedFDeriv ℝ 1 (fun z => g.neckField p (w.fld p ξ) cd.j cd.b z - c) y).le_opNorm (fun _ => v)
    have h1' := hfd1_le.trans h1
    have hexp : Real.exp (-g.D.δ * PieceKind.bubbleEnd.region.distance y) = ‖cd.ζ w'‖ ^ g.D.δ := by
      simp only [PieceKind.region, CylinderRegion.distance, hy1, sub_zero]; rw [Real.rpow_def_of_pos hζ_pos]; congr 1; ring
    rw [hexp] at h1'
    have hrpow : ‖cd.ζ w'‖ ^ g.D.δ ≤ cd.c₂ ^ g.D.δ * ‖w'‖ ^ g.D.δ := by
      rw [← Real.mul_rpow cd.hc₂_pos.le (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (cd.hζ_upper w' (hρ'_sub_cd hw'.1)) hδ_pos.le
    have hfd_neck : ‖fderiv ℝ (fun z => g.neckField p (w.fld p ξ) cd.j cd.b z - c) y‖ ≤
        C * cd.c₂ ^ g.D.δ * ‖w'‖ ^ g.D.δ * ‖ξ‖ :=
      h1'.trans (by calc C * ‖cd.ζ w'‖ ^ g.D.δ * ‖ξ‖ ≤ C * (cd.c₂ ^ g.D.δ * ‖w'‖ ^ g.D.δ) * ‖ξ‖ := by gcongr
        _ = C * cd.c₂ ^ g.D.δ * ‖w'‖ ^ g.D.δ * ‖ξ‖ := by ring)
    have hrpow_div : ‖w'‖ ^ g.D.δ / ‖w'‖ = ‖w'‖ ^ (g.D.δ - 1) := by rw [Real.rpow_sub hw_pos, Real.rpow_one]
    have h0_le : 0 ≤ C * cd.c₂ ^ g.D.δ * ‖w'‖ ^ g.D.δ * ‖ξ‖ := by have := cd.hc₂_pos; positivity
    calc ‖fderiv ℝ v_anc w'‖
        = ‖NFinv.comp ((fderiv ℝ (fun z => g.neckField p (w.fld p ξ) cd.j cd.b z - c) y).comp (fderiv ℝ ψ w'))‖ := by
            rw [hfd_eq]
      _ ≤ ‖NFinv‖ * (‖fderiv ℝ (fun z => g.neckField p (w.fld p ξ) cd.j cd.b z - c) y‖ * ‖fderiv ℝ ψ w'‖) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ ‖NFinv‖ * ((C * cd.c₂ ^ g.D.δ * ‖w'‖ ^ g.D.δ * ‖ξ‖) * (cd.c₂ / (cd.c₁ * ‖w'‖))) := by gcongr
      _ = Kv * (‖w'‖ ^ g.D.δ / ‖w'‖) := by dsimp only [Kv]; field_simp [cd.hc₁_pos.ne', hw_pos.ne']; ring
      _ = Kv * ‖w'‖ ^ (g.D.δ - 1) := by rw [hrpow_div]
  have hu_ev : u =ᶠ[𝓝 w'] (fun w'' => G_map (w'', v_anc w'')) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hw'.1) fun w'' hw'' => hu_eq_G w'' hw''
  have hu_fd : fderiv ℝ u w' =
      (fderiv ℝ G_map (w', v_anc w')).comp ((ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ v_anc w')) := by
    rw [hu_ev.fderiv_eq]
    change fderiv ℝ (G_map ∘ fun x : ℂ => (id x, v_anc x)) w' = _
    rw [fderiv_comp w' (hρ₁_sub (hρ'_sub_ρ₁ hw'.1)).2.1 (differentiableAt_id.prod hv_d)]
    congr 1; exact ((hasFDerivAt_id w').prod hv_d.hasFDerivAt).fderiv
  have hprod_le : ‖(ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ v_anc w')‖ ≤ 1 + ‖fderiv ℝ v_anc w'‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, Prod.norm_def]
    exact max_le (by nlinarith [norm_nonneg v, norm_nonneg (fderiv ℝ v_anc w')])
      (((fderiv ℝ v_anc w').le_opNorm v).trans (by nlinarith [norm_nonneg v]))
  have h1_le_rpow : (1 : ℝ) ≤ ‖w'‖ ^ (g.D.δ - 1) := by
    have hw_le1 : ‖w'‖ ≤ 1 := by
      have hlt : ‖w'‖ < ρ' := by simpa [mem_ball_zero_iff] using hw'.1
      linarith [cd.hρ_le]
    simpa using Real.rpow_le_rpow_of_nonpos hw_pos hw_le1 (by linarith : g.D.δ - 1 ≤ 0)
  have hM_nonneg : 0 ≤ M := by positivity
  calc ‖fderiv ℝ u w'‖
      = ‖(fderiv ℝ G_map (w', v_anc w')).comp ((ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ v_anc w'))‖ := by rw [hu_fd]
    _ ≤ ‖fderiv ℝ G_map (w', v_anc w')‖ * ‖(ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ v_anc w')‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ M * (1 + ‖fderiv ℝ v_anc w'‖) :=
          mul_le_mul (hρ₁_sub (hρ'_sub_ρ₁ hw'.1)).2.2.1 hprod_le (norm_nonneg _) hM_nonneg
    _ ≤ M * (1 * ‖w'‖ ^ (g.D.δ - 1) + Kv * ‖w'‖ ^ (g.D.δ - 1)) :=
          mul_le_mul_of_nonneg_left (by linarith [hv_fd_bd, h1_le_rpow]) hM_nonneg
    _ = M * (1 + Kv) * ‖w'‖ ^ (g.D.δ - 1) := by ring

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular
