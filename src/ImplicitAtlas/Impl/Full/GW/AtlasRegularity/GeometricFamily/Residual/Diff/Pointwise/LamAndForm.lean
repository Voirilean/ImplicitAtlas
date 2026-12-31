import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise.LamHelpers

/-!
# Perturbation Pullback & Full Moving Residual Differentiability

Proves `DifferentiableAt ℝ (fun ξ' => w.form p ((w.f p).F ξ') z v) ξ` on the smooth locus
by combining:
1. `mdifferentiableAt_du_section` for `s₁` and (composed with `I.J.smooth`) `s₂`,
2. `MovingPoints` + finite basis expansion of `g.D.S.E` + `g.D.S.lam.smooth` for `lam_term`,
3. `differentiableAt_pt` for parallel transport to `g.u p q`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyResidualDiff
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open Set Topology Filter Metric
open scoped Manifold ContDiff

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise

/-- Pointwise evaluation `ξ' ↦ w.fld p ξ' q` is a continuous linear map for every smooth point `q`. -/
lemma continuous_eval_fld_reg {I : Context} {g : G I} {w : W g}
    (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {C_emb : ℝ} (hC_emb : 0 < C_emb)
    (hEmb_core : ∀ ξ : (w.f p).X, ∀ i z, z ∈ disk 1 → ∀ l : ℕ, l + 2 ≤ g.D.k →
      ‖iteratedFDeriv ℝ l (g.coreField p (w.fld p ξ) i) z‖ ≤ C_emb * ‖ξ‖)
    (hEmb_neck : ∀ ξ : (w.f p).X, ∀ j,
      let a := p.1 j
      let f := g.neckField p (w.fld p ξ) j
      let kind := if a = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length a)
      ∃ c, kind.IsConstant (f true) c ∧ ‖c‖ ≤ C_emb * ‖ξ‖ ∧
        ∀ b (y : PlaneCoord), valid a (y 1) → ∀ l : ℕ, l + 2 ≤ g.D.k →
          ‖iteratedFDeriv ℝ l (fun z => f b z - c) y‖ ≤
            C_emb * Real.exp (-g.D.δ * kind.region.distance y) * ‖ξ‖)
    {q : g.D.C p} (hq_reg : q.val ∈ g.D.reg) :
    ∃ L : (w.f p).X →L[ℝ] I.V, ∀ ξ', L ξ' = w.fld p ξ' q := by
  have hk6 : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hδ_pos : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  haveI : FiniteDimensional ℝ I.V := I.J.ac.finite
  by_cases hmid : q ∈ g.c.middle p (Real.exp (-1 / 4))
  · obtain ⟨j, b, y₀, _, _, _, _, hy_val, hy_strip, hq_eq⟩ :=
      middle_as_endPt hg hp hmid hq_reg
    have hPreg_p := hg.2.2.2.2.1.2.2 p hp
    have hpt_node_tgt : (g.node j, g.u p (g.c.endPt p j b y₀)) ∈ g.tube.target := by
      have hpr := (hPreg_p.2.2.2 j).2 b y₀ hy_val
      have ht := hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, g.flat p j b (y₀ 1, y₀ 0)⟩ hpr.2.1
      simpa [← hpr.1] using ht.1
    have hpt_cancel : ∀ v : I.V,
        g.tube.pt (g.node j) (g.u p (g.c.endPt p j b y₀))
          ((g.nodeFrame j).symm (g.anchored p j b y₀ v)) = v := fun v => by
      simp only [G.anchored, LinearEquiv.symm_apply_apply]
      have htgt := (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ hpt_node_tgt).1
      exact ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt).2.2.2 v).1
    have hdist_nonneg : 0 ≤ (if p.1 j = 0 then PieceKind.bubbleEnd
        else PieceKind.bubbleNeck (length (p.1 j))).region.distance y₀ := by
      by_cases ha : p.1 j = 0
      · simp only [ha, ↓reduceIte, PieceKind.region, CylinderRegion.strip, mem_setOf_eq] at hy_strip
        simp only [ha, ↓reduceIte, PieceKind.region, CylinderRegion.distance]; linarith
      · simp only [ha, ↓reduceIte, PieceKind.region, CylinderRegion.strip, mem_setOf_eq] at hy_strip
        simp only [ha, ↓reduceIte, PieceKind.region, CylinderRegion.distance, le_min_iff]
        constructor <;> linarith
    have hexp_le1 : Real.exp (-g.D.δ * (if p.1 j = 0 then PieceKind.bubbleEnd
        else PieceKind.bubbleNeck (length (p.1 j))).region.distance y₀) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    let L_raw : (w.f p).X →ₗ[ℝ] I.R :=
      { toFun := fun ξ' => g.neckField p (w.fld p ξ') j b y₀
        map_add' := fun a b' => by simp [G.neckField, G.anchored, map_add]
        map_smul' := fun c a => by simp [G.neckField, G.anchored, map_smul] }
    have hL_raw_bd : ∀ ξ', ‖L_raw ξ'‖ ≤ (2 * C_emb) * ‖ξ'‖ := fun ξ' => by
      rcases hEmb_neck ξ' j with ⟨c₀, _, hc₀, hbd⟩
      have h0 := hbd b y₀ hy_val 0 (by omega)
      rw [norm_iteratedFDeriv_zero] at h0
      have hle1 : ‖L_raw ξ' - c₀‖ ≤ C_emb * ‖ξ'‖ :=
        le_trans h0 (by
          calc C_emb * Real.exp (-g.D.δ * _) * ‖ξ'‖ ≤ C_emb * 1 * ‖ξ'‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le1 (le_of_lt hC_emb)) (norm_nonneg _)
            _ = C_emb * ‖ξ'‖ := by ring)
      calc ‖L_raw ξ'‖ = ‖(L_raw ξ' - c₀) + c₀‖ := by simp [sub_add_cancel]
        _ ≤ ‖L_raw ξ' - c₀‖ + ‖c₀‖ := norm_add_le _ _
        _ ≤ C_emb * ‖ξ'‖ + C_emb * ‖ξ'‖ := add_le_add hle1 hc₀
        _ = (2 * C_emb) * ‖ξ'‖ := by ring
    let L_back : I.R →L[ℝ] I.V :=
      ((g.tube.pt (g.node j) (g.u p (g.c.endPt p j b y₀))).toLinearMap.comp
        (g.nodeFrame j).symm.toLinearMap).toContinuousLinearMap
    refine ⟨L_back.comp (L_raw.mkContinuous (2 * C_emb) hL_raw_bd), fun ξ' => ?_⟩
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.comp_apply, LinearEquiv.coe_coe, L_back, LinearMap.mkContinuous_apply, L_raw,
      G.neckField, hq_eq]
    exact hpt_cancel (w.fld p ξ' (g.c.endPt p j b y₀))
  · have hq_disks : q ∈ g.c.disks p 1 := (hg.2.1.2 p hp).2.1 hmid
    rcases hq_disks with ⟨i, y₀, hy₀_d1, hq_eq⟩
    let L_raw : (w.f p).X →ₗ[ℝ] I.R :=
      { toFun := fun ξ' => g.coreField p (w.fld p ξ') i y₀
        map_add' := fun a b' => by simp [G.coreField, map_add]
        map_smul' := fun c a => by simp [G.coreField, map_smul] }
    have hL_raw_bd : ∀ ξ', ‖L_raw ξ'‖ ≤ C_emb * ‖ξ'‖ := fun ξ' => by
      simpa [L_raw, norm_iteratedFDeriv_zero] using hEmb_core ξ' i y₀ hy₀_d1 0 (by omega)
    let L_back : I.R →L[ℝ] I.V := (g.frame i y₀).symm.toLinearMap.toContinuousLinearMap
    refine ⟨L_back.comp (L_raw.mkContinuous C_emb hL_raw_bd), fun ξ' => ?_⟩
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      LinearEquiv.coe_coe, L_back, LinearMap.mkContinuous_apply, L_raw, G.coreField, ← hq_eq]
    exact (g.frame i y₀).symm_apply_apply _

/-- Differentiability of `ξ' ↦ w.form p ((w.f p).F ξ') z v` at `ξ` for a smooth point `z`. -/
theorem differentiableAt_form_reg {I : Context} {g : G I} {w : W g}
    (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (hSp : w.SpacesAt p) (hEq : w.EquationAt p)
    {C_emb r_emb : ℝ} (hC_emb : 0 < C_emb)
    (hEmb : ∀ ξ : (w.f p).X,
      (‖ξ‖ ≤ r_emb → ξ ∈ w.dom p) ∧ ‖w.coeff p ξ‖ ≤ C_emb * ‖ξ‖ ∧
      (∀ i z, z ∈ disk 1 → ∀ l : ℕ, l + 2 ≤ g.D.k →
        ‖iteratedFDeriv ℝ l (g.coreField p (w.fld p ξ) i) z‖ ≤ C_emb * ‖ξ‖) ∧
      ∀ j, let a := p.1 j
           let f := g.neckField p (w.fld p ξ) j
           let kind := if a = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length a)
           ∃ c, kind.IsConstant (f true) c ∧ ‖c‖ ≤ C_emb * ‖ξ‖ ∧
             ∀ b (y : PlaneCoord), valid a (y 1) → ∀ l : ℕ, l + 2 ≤ g.D.k →
               ‖iteratedFDeriv ℝ l (fun z => f b z - c) y‖ ≤
                 C_emb * Real.exp (-g.D.δ * kind.region.distance y) * ‖ξ‖)
    {R_mp : ℝ} {idx : Fin I.r → Fin g.c.m}
    {ζ : Fin I.r → (w.f p).X → PlaneCoord}
    (hζ : ∀ i : Fin I.r,
      ContDiffOn ℝ 2 (ζ i) (Metric.ball 0 (2 * R_mp)) ∧
      ∀ ξ' ∈ Metric.ball (0 : (w.f p).X) (2 * R_mp),
        ζ i ξ' ∈ disk 1 ∧ w.pts p ξ' i = g.c.pos p (idx i) (ζ i ξ'))
    {ξ : (w.f p).X} (hξ_r : ‖ξ‖ < r_emb) (hξ_mp : ‖ξ‖ < 2 * R_mp)
    (z : g.D.Riem p) (hq_reg : ((g.D.norm p).ν z).val ∈ g.D.reg) (v : ℂ) :
    DifferentiableAt ℝ (fun ξ' => w.form p ((w.f p).F ξ') z v) ξ := by
  letI := I.J.ac.manifold
  letI := g.D.S.P.geom.total
  haveI : FiniteDimensional ℝ g.D.S.E := g.D.S.lam.finite
  let q := (g.D.norm p).ν z
  let x₀ := g.u p q
  let B : Set (w.f p).X := Metric.ball 0 (min r_emb (2 * R_mp))
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hξB : ξ ∈ B := by
    simp only [B, Metric.mem_ball, dist_zero_right, lt_min_iff]
    exact ⟨hξ_r, hξ_mp⟩
  have hB_dom : ∀ ξ' ∈ B, ξ' ∈ w.dom p := fun ξ' hξ' =>
    (hEmb ξ').1 (le_of_lt (lt_of_lt_of_le (by simpa [B] using hξ') (min_le_left _ _)))
  have hB_mp : B ⊆ Metric.ball 0 (2 * R_mp) := Metric.ball_subset_ball (min_le_right _ _)
  have hξ_dom : ξ ∈ w.dom p := hB_dom ξ hξB
  have htgt_ξ : ((w.tuple p ξ).map q, x₀) ∈ g.tube.target := by
    have h1 := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨x₀, w.fld p ξ q⟩ (hξ_dom.2.2.1 q)).1
    exact (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ h1).1
  -- Term 1: du(v)
  have hs1_v := mdifferentiableAt_du_section hg hp hSp hC_emb hEmb hξ_dom z hq_reg v
  have hd_t1 : DifferentiableAt ℝ
      (fun ξ' => g.tube.pt ((w.tuple p ξ').map q) x₀
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (fun l => (w.tuple p ξ').map ((g.D.norm p).ν l)) z v)) ξ :=
    differentiableAt_pt hg hs1_v htgt_ξ
  -- Term 2: J(du(j_z v))
  have hs1_jv := mdifferentiableAt_du_section hg hp hSp hC_emb hEmb hξ_dom z hq_reg
    ((g.D.norm p).surface.j z v)
  have hs2 : MDifferentiableAt 𝓘(ℝ, (w.f p).X) 𝓘(ℝ, I.V).tangent
      (fun ξ' => (⟨(w.tuple p ξ').map q,
        I.J.ac.endo ((w.tuple p ξ').map q)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (fun l => (w.tuple p ξ').map ((g.D.norm p).ν l)) z
            ((g.D.norm p).surface.j z v))⟩ : I.TX)) ξ :=
    (I.J.smooth _).mdifferentiableAt (by simp) |>.comp ξ hs1_jv
  have hd_t2 : DifferentiableAt ℝ
      (fun ξ' => g.tube.pt ((w.tuple p ξ').map q) x₀
        (I.J.ac.endo ((w.tuple p ξ').map q)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (fun l => (w.tuple p ξ').map ((g.D.norm p).ν l)) z
            ((g.D.norm p).surface.j z v)))) ξ :=
    differentiableAt_pt hg hs2 htgt_ξ
  -- Term 3: perturbation pullback via basis expansion + ContMDiffOn.comp
  obtain ⟨L_fld, hL_fld⟩ := continuous_eval_fld_reg hg hp hC_emb
    (fun ξ' => (hEmb ξ').2.2.1) (fun ξ' => (hEmb ξ').2.2.2) hq_reg
  let sec_x : (w.f p).X → I.TX := fun ξ' => ⟨x₀, L_fld ξ'⟩
  have hsec_cd : ContMDiff 𝓘(ℝ, (w.f p).X) 𝓘(ℝ, I.V).tangent ∞ sec_x :=
    contMDiff_tangent_const_base_clm x₀ L_fld
  let U_x : Set (w.f p).X := sec_x ⁻¹' g.tube.source
  have hU_x_open : IsOpen U_x := hg.2.2.2.1.1.preimage hsec_cd.continuous
  have hξUx : ξ ∈ U_x := by
    change (⟨x₀, L_fld ξ⟩ : I.TX) ∈ g.tube.source
    rw [hL_fld]; exact hξ_dom.2.2.1 q
  have hx_on : ContMDiffOn 𝓘(ℝ, (w.f p).X) 𝓘(ℝ, I.V) 1
      (fun ξ' => (w.tuple p ξ').map q) U_x := by
    have heq : (fun ξ' => (w.tuple p ξ').map q) = fun ξ' => g.tube.exp (sec_x ξ').1 (sec_x ξ').2 := by
      ext ξ'; simp [W.tuple, x₀, q, sec_x, hL_fld]
    rw [heq]
    exact ((hg.2.2.2.1.2.2.1.comp hsec_cd.contMDiffOn fun _ h => h).of_le (by simp))
  let U := B ∩ U_x
  have hU_open : IsOpen U := hB_open.inter hU_x_open
  have hξU : ξ ∈ U := ⟨hξB, hξUx⟩
  have hpts_on : ContMDiffOn 𝓘(ℝ, (w.f p).X)
      (ModelWithCorners.pi fun _ : Fin I.r => 𝓘(ℝ, DM.TotalModel I.g (I.n + g.D.S.stab.ℓ))) 1
      (fun ξ' i => (w.pts p ξ' i).val) U := by
    have hcomp_i : ∀ i : Fin I.r, ContMDiffOn 𝓘(ℝ, (w.f p).X)
        𝓘(ℝ, DM.TotalModel I.g (I.n + g.D.S.stab.ℓ)) 1 (fun ξ' => (w.pts p ξ' i).val) U := by
      intro i
      have hCA := hg.2.1.1 (idx i)
      have hfrom_cd := hCA.2.2.1
      have hζ1 : ContDiffOn ℝ 1 (ζ i) U :=
        ((hζ i).1.mono (Subset.trans inter_subset_left hB_mp)).of_le (by norm_num)
      have hpair_cd : ContMDiffOn 𝓘(ℝ, (w.f p).X) 𝓘(ℝ, g.D.P × PlaneCoord) 1
          (fun ξ' => (p, ζ i ξ')) U :=
        (contDiffOn_const.prod hζ1).contMDiffOn
      have hmaps : MapsTo (fun ξ' => (p, ζ i ξ')) U (g.D.Ω ×ˢ disk 2) := fun ξ' hξ' =>
        ⟨hp, Metric.ball_subset_ball (by norm_num) ((hζ i).2 ξ' (hB_mp hξ'.1)).1⟩
      have hcomp := (hfrom_cd.of_le (by simp)).comp hpair_cd hmaps
      refine hcomp.congr fun ξ' hξ' => ?_
      simp [Cover.fromDisk, ((hζ i).2 ξ' (hB_mp hξ'.1)).2]
    intro ξ' hξ'
    rw [contMDiffWithinAt_iff]
    refine ⟨continuousWithinAt_pi.2 fun i => (hcomp_i i ξ' hξ').continuousWithinAt, ?_⟩
    exact contDiffWithinAt_pi.2 fun i => (contMDiffWithinAt_iff.1 (hcomp_i i ξ' hξ')).2
  have hpts_reg : ∀ ξ' ∈ U, ∀ i : Fin I.r, (w.pts p ξ' i).val ∈ g.D.reg := fun ξ' hξ' i => by
    have h1 := (hζ i).2 ξ' (hB_mp hξ'.1)
    rw [h1.2]
    exact (((hg.2.1.2 p hp).2.2.2.1 (idx i)).2 (ζ i ξ')
      (Metric.ball_subset_ball (by norm_num) h1.1)).1
  let b_E := Module.finBasis ℝ g.D.S.E
  have hd_t3 : DifferentiableAt ℝ
      (fun ξ' => ∑ k, (b_E.repr (g.D.S.center.param + w.coeff p ξ') k) •
        g.tube.pt ((w.tuple p ξ').map q) x₀
          ((g.D.S.lam.smooth (b_E k)).choose
            (fun i => (w.pts p ξ' i).val, ⟨q.val, ((g.D.norm p).dν z v).val⟩,
              (w.tuple p ξ').map q)).2) ξ := by
    refine DifferentiableAt.sum fun k _ => ?_
    have hcoord : DifferentiableAt ℝ (fun ξ' => b_E.repr (g.D.S.center.param + w.coeff p ξ') k) ξ := by
      let L_k : g.D.S.E →L[ℝ] ℝ :=
        { toLinearMap := b_E.coord k
          cont := (b_E.coord k).continuous_of_finiteDimensional }
      exact L_k.differentiableAt.comp ξ ((differentiableAt_const _).add (w.coeff p).differentiableAt)
    exact hcoord.smul
      (differentiableAt_lam_basis hg hq_reg v hU_open hξU hpts_reg hpts_on
        (hx_on.mono inter_subset_right) htgt_ξ (b_E k))
  -- Combine Terms 1, 2, 3 and match `w.form p ((w.f p).F ξ') z v` on `U`
  have hd_sum : DifferentiableAt ℝ
      (fun ξ' => (1 / 2 : ℝ) •
        (g.tube.pt ((w.tuple p ξ').map q) x₀
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (fun l => (w.tuple p ξ').map ((g.D.norm p).ν l)) z v) +
         g.tube.pt ((w.tuple p ξ').map q) x₀
          (I.J.ac.endo ((w.tuple p ξ').map q)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (fun l => (w.tuple p ξ').map ((g.D.norm p).ν l)) z
              ((g.D.norm p).surface.j z v)))) +
        ∑ k, (b_E.repr (g.D.S.center.param + w.coeff p ξ') k) •
          g.tube.pt ((w.tuple p ξ').map q) x₀
            ((g.D.S.lam.smooth (b_E k)).choose
              (fun i => (w.pts p ξ' i).val, ⟨q.val, ((g.D.norm p).dν z v).val⟩,
                (w.tuple p ξ').map q)).2) ξ :=
    ((hd_t1.add hd_t2).const_smul (1 / 2 : ℝ)).add hd_t3
  refine hd_sum.congr_of_eventuallyEq ?_
  filter_upwards [hU_open.mem_nhds hξU] with ξ' hξ'
  have hres := hEq.1 ξ' (hB_dom ξ' hξ'.1)
  rcases hres with ⟨hx_reg, _, hform⟩
  rw [hform z hq_reg v]
  conv_lhs => simp only [gwResidual, antilinearPart, map_add, map_smul]
  exact congrArg _ (lam_pullback_eq_sum hq_reg v hx_reg)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise
end
