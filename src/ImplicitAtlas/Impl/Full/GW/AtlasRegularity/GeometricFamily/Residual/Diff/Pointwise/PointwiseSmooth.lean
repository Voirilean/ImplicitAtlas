import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise.SobolevC2
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise.EndInvert
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise.TangentLift

/-!
# Pointwise Differentiability of the Moving GW Residual on the Smooth Locus

Assembles the core-chart and neck/end-chart cases for `s₁ ξ' = ⟨x ξ', du ξ' a⟩`, composes with
`I.J.smooth` for `s₂`, handles the finite-dimensional perturbation `lam_term` via `MovingPoints`,
and combines all three terms via `differentiableAt_pt` to prove `DifferentiableAt ℝ` of
`ξ' ↦ w.form p ((w.f p).F ξ') z v`.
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

lemma opNorm_fderiv_le_iteratedFDeriv_one {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) : ‖fderiv ℝ f x‖ ≤ ‖iteratedFDeriv ℝ 1 f x‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => by
    have h := (iteratedFDeriv ℝ 1 f x).le_opNorm (fun _ : Fin 1 => u)
    simpa [iteratedFDeriv_one_apply] using h

/-- Continuous linearity of pointwise evaluation and first derivative of a linear family
`F_vec : E → PlaneCoord → I.R` bounded in `C^1` at `y₀`. -/
lemma differentiableAt_eval_and_fderiv_of_linear_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {F_vec : E → PlaneCoord → F} {y₀ : PlaneCoord} {C : ℝ} (hC : 0 ≤ C)
    (hadd : ∀ ξ₁ ξ₂ y, F_vec (ξ₁ + ξ₂) y = F_vec ξ₁ y + F_vec ξ₂ y)
    (hsmul : ∀ (c : ℝ) ξ y, F_vec (c • ξ) y = c • F_vec ξ y)
    (hdiff : ∀ ξ, DifferentiableAt ℝ (F_vec ξ) y₀)
    (hbound0 : ∀ ξ, ‖F_vec ξ y₀‖ ≤ C * ‖ξ‖)
    (hbound1 : ∀ ξ, ‖fderiv ℝ (F_vec ξ) y₀‖ ≤ C * ‖ξ‖)
    (ξ : E) :
    DifferentiableAt ℝ (fun ξ' => F_vec ξ' y₀) ξ ∧
    ∀ u : PlaneCoord, DifferentiableAt ℝ (fun ξ' => fderiv ℝ (F_vec ξ') y₀ u) ξ := by
  let L0 : E →ₗ[ℝ] F :=
    { toFun := fun ξ' => F_vec ξ' y₀
      map_add' := fun a b => hadd a b y₀
      map_smul' := fun c a => hsmul c a y₀ }
  have hL0 : DifferentiableAt ℝ (fun ξ' => F_vec ξ' y₀) ξ :=
    (L0.mkContinuous C hbound0).differentiableAt
  refine ⟨hL0, fun u => ?_⟩
  let L1 : E →ₗ[ℝ] F :=
    { toFun := fun ξ' => fderiv ℝ (F_vec ξ') y₀ u
      map_add' := fun a b => by
        dsimp only
        have hfun : F_vec (a + b) = fun y => F_vec a y + F_vec b y := funext fun y => hadd a b y
        rw [hfun, fderiv_add (hdiff a) (hdiff b), ContinuousLinearMap.add_apply]
      map_smul' := fun c a => by
        dsimp only
        have hfun : F_vec (c • a) = fun y => c • F_vec a y := funext fun y => hsmul c a y
        rw [hfun, fderiv_const_smul (hdiff a), ContinuousLinearMap.smul_apply, RingHom.id_apply] }
  have hL1_bound : ∀ ξ', ‖L1 ξ'‖ ≤ (C * ‖u‖) * ‖ξ'‖ := fun ξ' => by
    calc ‖fderiv ℝ (F_vec ξ') y₀ u‖ ≤ ‖fderiv ℝ (F_vec ξ') y₀‖ * ‖u‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C * ‖ξ'‖) * ‖u‖ := mul_le_mul_of_nonneg_right (hbound1 ξ') (norm_nonneg u)
      _ = (C * ‖u‖) * ‖ξ'‖ := by ring
  exact (L1.mkContinuous (C * ‖u‖) hL1_bound).differentiableAt

/-- Differentiability of `ξ' ↦ ⟨x ξ', du ξ' a⟩` on a smooth point `z` of the normalization. -/
lemma mdifferentiableAt_du_section {I : Context} {g : G I} {w : W g}
    (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (hSp : w.SpacesAt p) {C_emb r_emb : ℝ} (hC_emb : 0 < C_emb)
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
    {ξ : (w.f p).X} (hξ_dom : ξ ∈ w.dom p)
    (z : g.D.Riem p) (hq_reg : ((g.D.norm p).ν z).val ∈ g.D.reg) (a : ℂ) :
    letI := I.J.ac.manifold
    MDifferentiableAt 𝓘(ℝ, (w.f p).X) 𝓘(ℝ, I.V).tangent
      (fun ξ' =>
        (⟨(w.tuple p ξ').map ((g.D.norm p).ν z),
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (fun l => (w.tuple p ξ').map ((g.D.norm p).ν l)) z a⟩ : I.TX))
      ξ := by
  letI := I.J.ac.manifold
  have hk6 : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hδ_pos : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  have hexp_smooth := hg.2.2.2.1.2.2.1
  have hexp_open : IsOpen g.tube.source := hg.2.2.2.1.1
  let q := (g.D.norm p).ν z
  by_cases hmid : q ∈ g.c.middle p (Real.exp (-1 / 4))
  · -- Neck / End case
    obtain ⟨j, b, y₀, hb_true, ht0, ht1, hy_wide, hy_val, hy_strip, hq_eq⟩ :=
      middle_as_endPt hg hp hmid hq_reg
    have hq_reg' : (g.c.endPt p j b y₀).val ∈ g.D.reg := by rwa [← hq_eq]
    have hz_eq : g.c.cyl p j b y₀ = z :=
      (g.D.norm p).unique_lift (g.c.cyl p j b y₀) z hq_reg' hq_eq.symm
    have hNA_j := (hg.2.2.1.2 p hp).2.2 j
    have hcyl_smooth := (hNA_j.2.2.2 b).1
    have hcyl_bij := ((hNA_j.2.2.2 b).2 y₀ hy_wide).2.2.1
    have hcont1 : Continuous (fun y : PlaneCoord => y 1) := continuous_apply 1
    have hwide_open : IsOpen (wide (p.1 j)) := by
      unfold wide
      refine (isOpen_lt continuous_const hcont1).inter ?_
      by_cases ha : p.1 j = 0
      · simp only [ha, true_or, setOf_true]; exact isOpen_univ
      · simp only [ha, false_or]; exact isOpen_lt hcont1 continuous_const
    let Ψ : PlaneCoord × I.R → I.X := fun t =>
      g.tube.exp (g.u p (g.c.endPt p j b t.1))
        (g.tube.pt (g.node j) (g.u p (g.c.endPt p j b t.1)) ((g.nodeFrame j).symm t.2))
    let F_vec : (w.f p).X → PlaneCoord → I.R := fun ξ' y => g.neckField p (w.fld p ξ') j b y
    have hPreg_p := hg.2.2.2.2.1.2.2 p hp
    have hu_cyl_cd : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) ∞
        (fun y => g.u p (g.c.endPt p j b y)) (wide (p.1 j)) := fun y hy =>
      ((hPreg_p.1 (g.c.cyl p j b y)).comp y
        (hcyl_smooth.contMDiffAt (hwide_open.mem_nhds hy))).contMDiffWithinAt
    have hpt_node_tgt : ∀ y, valid (p.1 j) (y 1) →
        (g.node j, g.u p (g.c.endPt p j b y)) ∈ g.tube.target := fun y hy => by
      have hpr := (hPreg_p.2.2.2 j).2 b y hy
      have ht := hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, g.flat p j b (y 1, y 0)⟩ hpr.2.1
      simpa [← hpr.1] using ht.1
    have hpt_cancel : ∀ (y : PlaneCoord), valid (p.1 j) (y 1) → ∀ v : I.V,
        g.tube.pt (g.node j) (g.u p (g.c.endPt p j b y))
          ((g.nodeFrame j).symm (g.anchored p j b y v)) = v := fun y hy v => by
      simp only [G.anchored, LinearEquiv.symm_apply_apply]
      have htgt := (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ (hpt_node_tgt y hy)).1
      exact (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt).2.2.2 v |>.1
    let lift_n : PlaneCoord × I.R → I.TX := fun t =>
      ⟨g.u p (g.c.endPt p j b t.1),
        g.tube.pt (g.node j) (g.u p (g.c.endPt p j b t.1)) ((g.nodeFrame j).symm t.2)⟩
    have hstrip_open : IsOpen (if p.1 j = 0 then PieceKind.bubbleEnd
        else PieceKind.bubbleNeck (length (p.1 j))).region.strip :=
      CylinderRegion.isOpen_strip _
    have hstrip_valid : ∀ y ∈ (if p.1 j = 0 then PieceKind.bubbleEnd
        else PieceKind.bubbleNeck (length (p.1 j))).region.strip, valid (p.1 j) (y 1) := by
      intro y hy
      by_cases ha : p.1 j = 0
      · simp only [ha, ↓reduceIte, PieceKind.region, CylinderRegion.strip, mem_setOf_eq] at hy
        exact ⟨le_of_lt hy, Or.inl ha⟩
      · simp only [ha, ↓reduceIte, PieceKind.region, CylinderRegion.strip, mem_setOf_eq] at hy
        exact ⟨le_of_lt hy.1, Or.inr (le_of_lt hy.2)⟩
    have hlift_cd : ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V).tangent ∞ lift_n
        (((if p.1 j = 0 then PieceKind.bubbleEnd
          else PieceKind.bubbleNeck (length (p.1 j))).region.strip) ×ˢ univ) := by
      have h1 : ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) (𝓘(ℝ, I.V).tangent.prod 𝓘(ℝ, I.V)) ∞
          (fun t : PlaneCoord × I.R =>
            ((⟨g.node j, (g.nodeFrame j).symm t.2⟩ : I.TX), g.u p (g.c.endPt p j b t.1)))
          (((if p.1 j = 0 then PieceKind.bubbleEnd
            else PieceKind.bubbleNeck (length (p.1 j))).region.strip) ×ˢ univ) := by
        have hcomp1 : ContMDiff 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V).tangent ∞
            (fun t : PlaneCoord × I.R => (⟨g.node j, (g.nodeFrame j).symm t.2⟩ : I.TX)) :=
          (contMDiff_tangent_const_base_clm (g.node j)
            (g.nodeFrame j).symm.toContinuousLinearMap).comp
            (ContinuousLinearMap.snd ℝ PlaneCoord I.R).contDiff.contMDiff
        refine hcomp1.contMDiffOn.prod_mk ?_
        have hsub_w : (if p.1 j = 0 then PieceKind.bubbleEnd
            else PieceKind.bubbleNeck (length (p.1 j))).region.strip ⊆ wide (p.1 j) := fun y hy => by
          have hv := hstrip_valid y hy
          exact ⟨by linarith [hv.1], hv.2.imp id fun h => by linarith⟩
        exact (hu_cyl_cd.mono hsub_w).comp
          (ContinuousLinearMap.fst ℝ PlaneCoord I.R).contDiff.contMDiff.contMDiffOn fun t ht => ht.1
      exact hg.2.2.2.1.2.2.2.2.1.comp h1 fun t ht => hpt_node_tgt t.1 (hstrip_valid t.1 ht.1)
    let UΨ_n : Set (PlaneCoord × I.R) :=
      (((if p.1 j = 0 then PieceKind.bubbleEnd
        else PieceKind.bubbleNeck (length (p.1 j))).region.strip) ×ˢ univ) ∩
      (lift_n ⁻¹' g.tube.source)
    have hUΨ_n_open : IsOpen UΨ_n :=
      hlift_cd.continuousOn.isOpen_inter_preimage (hstrip_open.prod isOpen_univ) hexp_open
    have hmemΨ_n : (y₀, F_vec ξ y₀) ∈ UΨ_n := by
      refine ⟨⟨hy_strip, mem_univ _⟩, ?_⟩
      change (⟨g.u p (g.c.endPt p j b y₀),
          g.tube.pt (g.node j) (g.u p (g.c.endPt p j b y₀))
            ((g.nodeFrame j).symm (F_vec ξ y₀))⟩ : I.TX) ∈ g.tube.source
      simp only [F_vec, G.neckField]
      rw [hpt_cancel y₀ hy_val]
      exact hξ_dom.2.2.1 (g.c.endPt p j b y₀)
    have hΨ_cd : ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) ∞ Ψ UΨ_n :=
      hexp_smooth.comp (hlift_cd.mono inter_subset_left) fun t ht => ht.2
    have hF_diff : ∀ ξ' : (w.f p).X, DifferentiableAt ℝ (F_vec ξ') y₀ := fun ξ' => by
      have hSrc := (hSp.2.2.1 ξ').2
      rcases hSrc with ⟨a_c, b_c, _, hCyl, _⟩
      have hj_cyl := hCyl j
      unfold CylSq at hj_cyl
      by_cases ha : p.1 j = 0
      · simp only [ha, ↓reduceIte] at hj_cyl hy_strip
        rcases hj_cyl with ⟨x1, x2, ht_p, hf_p, _⟩
        have hsub0 : PieceKind.bubbleEnd.region.strip ⊆ {y : PlaneCoord | valid 0 (y 1)} :=
          fun y hy => by
            simp only [PieceKind.region, CylinderRegion.strip, mem_setOf_eq] at hy
            exact ⟨le_of_lt hy, Or.inl rfl⟩
        have hcd2 : ContDiffAt ℝ 2 (F_vec ξ') y₀ := by
          cases b
          · exact pieceNormSq_contDiffAt (by omega) (le_of_lt hδ_pos)
              (hf_p.1.mono hsub0) hf_p.2.1 hf_p.2.2.2 hy_strip ht0 ht1
          · exact pieceNormSq_contDiffAt (by omega) (le_of_lt hδ_pos)
              (ht_p.1.mono hsub0) ht_p.2.1 ht_p.2.2.2 hy_strip ht0 ht1
        exact hcd2.differentiableAt (by norm_num)
      · simp only [ha, ↓reduceIte] at hj_cyl hy_strip
        have hb : b = true := hb_true ha
        subst hb
        rcases hj_cyl with ⟨c₀, hcont_b, hper_b, _, hP_b⟩
        have hsub1 : (PieceKind.bubbleNeck (length (p.1 j))).region.strip ⊆
            {y : PlaneCoord | valid (p.1 j) (y 1)} := fun y hy => by
          simp only [PieceKind.region, CylinderRegion.strip, mem_setOf_eq] at hy
          exact ⟨le_of_lt hy.1, Or.inr (le_of_lt hy.2)⟩
        have hcd2 := pieceNormSq_contDiffAt (by omega) (le_of_lt hδ_pos)
          (hcont_b.mono hsub1) hper_b hP_b hy_strip ht0 ht1
        exact hcd2.differentiableAt (by norm_num)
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
    have ⟨hF_eval, hF_deriv⟩ := differentiableAt_eval_and_fderiv_of_linear_bound
      (C := 2 * C_emb) (by linarith)
      (fun ξ₁ ξ₂ y => by simp [F_vec, G.neckField, G.anchored, map_add])
      (fun c ξ' y => by simp [F_vec, G.neckField, G.anchored, map_smul])
      hF_diff
      (fun ξ' => by
        rcases (hEmb ξ').2.2.2 j with ⟨c₀, _, hc₀, hbd⟩
        have h0 := hbd b y₀ hy_val 0 (by omega)
        rw [norm_iteratedFDeriv_zero] at h0
        have hle1 : ‖F_vec ξ' y₀ - c₀‖ ≤ C_emb * ‖ξ'‖ :=
          le_trans h0 (by
            calc C_emb * Real.exp (-g.D.δ * _) * ‖ξ'‖ ≤ C_emb * 1 * ‖ξ'‖ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le1 (le_of_lt hC_emb)) (norm_nonneg _)
              _ = C_emb * ‖ξ'‖ := by ring)
        calc ‖F_vec ξ' y₀‖ = ‖(F_vec ξ' y₀ - c₀) + c₀‖ := by simp [sub_add_cancel]
          _ ≤ ‖F_vec ξ' y₀ - c₀‖ + ‖c₀‖ := norm_add_le _ _
          _ ≤ C_emb * ‖ξ'‖ + C_emb * ‖ξ'‖ := add_le_add hle1 hc₀
          _ = 2 * C_emb * ‖ξ'‖ := by ring)
      (fun ξ' => by
        rcases (hEmb ξ').2.2.2 j with ⟨c₀, _, _, hbd⟩
        have h1 := le_trans (opNorm_fderiv_le_iteratedFDeriv_one _ y₀) (hbd b y₀ hy_val 1 (by omega))
        have hfeq : fderiv ℝ (fun y => F_vec ξ' y - c₀) y₀ = fderiv ℝ (F_vec ξ') y₀ :=
          ((hF_diff ξ').hasFDerivAt.sub_const c₀).fderiv
        rw [hfeq] at h1
        have hle1 : ‖fderiv ℝ (F_vec ξ') y₀‖ ≤ C_emb * ‖ξ'‖ :=
          le_trans h1 (by
            calc C_emb * Real.exp (-g.D.δ * _) * ‖ξ'‖ ≤ C_emb * 1 * ‖ξ'‖ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le1 (le_of_lt hC_emb)) (norm_nonneg _)
              _ = C_emb * ‖ξ'‖ := by ring)
        nlinarith [norm_nonneg ξ'])
      ξ
    have hmatch : ∀ᶠ ξ' in 𝓝 ξ, ∀ᶠ y in 𝓝 y₀,
        (w.tuple p ξ').map ((g.D.norm p).ν (g.c.cyl p j b y)) = Ψ (y, F_vec ξ' y) := by
      refine Filter.Eventually.of_forall fun ξ' => ?_
      filter_upwards [hstrip_open.mem_nhds hy_strip] with y hy
      simp only [Ψ, F_vec, W.tuple, G.neckField]
      rw [hpt_cancel y (hstrip_valid y hy)]
    have hres := mdifferentiableAt_mfderiv_comp_chart
      (u_map := fun ξ' l => (w.tuple p ξ').map ((g.D.norm p).ν l))
      hwide_open hy_wide hcyl_smooth hcyl_bij hUΨ_n_open hmemΨ_n hΨ_cd
      (Filter.Eventually.of_forall hF_diff) hF_eval hF_deriv hmatch a
    rwa [hz_eq] at hres
  · -- Core disk case
    have hq_disks : q ∈ g.c.disks p 1 := (hg.2.1.2 p hp).2.1 hmid
    rcases hq_disks with ⟨i, y₀, hy₀_d1, hq_eq⟩
    have hy₀_d2 : y₀ ∈ disk 2 := Metric.ball_subset_ball (by norm_num) hy₀_d1
    have hq_reg' : (g.c.pos p i y₀).val ∈ g.D.reg := by rwa [hq_eq]
    have hz_eq : g.c.patch p i y₀ = z :=
      (g.D.norm p).unique_lift (g.c.patch p i y₀) z hq_reg' hq_eq
    have hpatch := (hg.2.1.2 p hp).2.2.2.1 i
    have hpatch_smooth := hpatch.1
    have hpatch_bij := (hpatch.2 y₀ hy₀_d2).2
    let Ψ : PlaneCoord × I.R → I.X := fun t =>
      g.tube.exp (g.u 0 (g.c.pos 0 i t.1)) ((g.frame i t.1).symm t.2)
    let F_vec : (w.f p).X → PlaneCoord → I.R := fun ξ' y => g.coreField p (w.fld p ξ') i y
    have hframe_smooth : ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V).tangent ∞
        (fun t : PlaneCoord × I.R => (⟨g.u 0 (g.c.pos 0 i t.1), (g.frame i t.1).symm t.2⟩ : I.TX))
        (disk 2 ×ˢ univ) := hg.2.2.2.2.1.2.1 i
    have hu_eq : ∀ y ∈ disk 2, g.u p (g.c.pos p i y) = g.u 0 (g.c.pos 0 i y) :=
      (hg.2.2.2.2.1.2.2 p hp).2.1 i
    let lift_c : PlaneCoord × I.R → I.TX := fun t =>
      ⟨g.u 0 (g.c.pos 0 i t.1), (g.frame i t.1).symm t.2⟩
    let UΨ_c : Set (PlaneCoord × I.R) := (disk 2 ×ˢ univ) ∩ (lift_c ⁻¹' g.tube.source)
    have hUΨ_c_open : IsOpen UΨ_c :=
      hframe_smooth.continuousOn.isOpen_inter_preimage (Metric.isOpen_ball.prod isOpen_univ) hexp_open
    have hmemΨ_c : (y₀, F_vec ξ y₀) ∈ UΨ_c := by
      refine ⟨⟨hy₀_d2, mem_univ _⟩, ?_⟩
      change (⟨g.u 0 (g.c.pos 0 i y₀), (g.frame i y₀).symm (F_vec ξ y₀)⟩ : I.TX) ∈ g.tube.source
      simp only [F_vec, G.coreField, LinearEquiv.symm_apply_apply]
      rw [← hu_eq y₀ hy₀_d2]
      exact hξ_dom.2.2.1 (g.c.pos p i y₀)
    have hΨ_cd : ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) ∞ Ψ UΨ_c :=
      hexp_smooth.comp (hframe_smooth.mono inter_subset_left) fun t ht => ht.2
    have hF_diff : ∀ ξ' : (w.f p).X, DifferentiableAt ℝ (F_vec ξ') y₀ := fun ξ' => by
      rcases (hSp.2.2.1 ξ').2 with ⟨a_c, _, hComp, _, _⟩
      exact ((compactSq_contDiffOn (by omega) (hComp i)).contDiffAt
        (Metric.isOpen_ball.mem_nhds hy₀_d1)).differentiableAt (by norm_num)
    have ⟨hF_eval, hF_deriv⟩ := differentiableAt_eval_and_fderiv_of_linear_bound
      (C := C_emb) (le_of_lt hC_emb)
      (fun ξ₁ ξ₂ y => by simp [F_vec, G.coreField, map_add])
      (fun c ξ' y => by simp [F_vec, G.coreField, map_smul])
      hF_diff
      (fun ξ' => by simpa [norm_iteratedFDeriv_zero] using (hEmb ξ').2.2.1 i y₀ hy₀_d1 0 (by omega))
      (fun ξ' => le_trans (opNorm_fderiv_le_iteratedFDeriv_one _ y₀)
        ((hEmb ξ').2.2.1 i y₀ hy₀_d1 1 (by omega)))
      ξ
    have hmatch : ∀ᶠ ξ' in 𝓝 ξ, ∀ᶠ y in 𝓝 y₀,
        (w.tuple p ξ').map ((g.D.norm p).ν (g.c.patch p i y)) = Ψ (y, F_vec ξ' y) := by
      refine Filter.Eventually.of_forall fun ξ' => ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hy₀_d2] with y hy
      simp only [Ψ, F_vec, W.tuple, G.coreField, LinearEquiv.symm_apply_apply]
      rw [hu_eq y hy]
    have hres := mdifferentiableAt_mfderiv_comp_chart
      (u_map := fun ξ' l => (w.tuple p ξ').map ((g.D.norm p).ν l))
      Metric.isOpen_ball hy₀_d2 hpatch_smooth hpatch_bij hUΨ_c_open hmemΨ_c hΨ_cd
      (Filter.Eventually.of_forall hF_diff) hF_eval hF_deriv hmatch a
    rwa [hz_eq] at hres

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise
end
