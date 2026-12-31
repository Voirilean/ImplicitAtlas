import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders.BaseMapAux

/-!
# Base Preglued Map Data on Infinite Ends (`p.1 j = 0`)

Proves `flatPlane_data_end`: regularity on an open buffered half-plane `U_base ⊇ {0 ≤ y 1}`,
`exp` representation on `U_base`, compact range `K_u` inside `{u | (u, 0) ∈ nodeDom g j}`,
and weighted Sobolev bounds `GoodReg` / `GoodDecay` from `oldPlane_smooth_and_decay`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders

set_option maxHeartbeats 2500000

lemma flatPlane_data_end {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (b : Bool) (ha : p.1 j = 0) :
    let r := PieceKind.bubbleEnd.region
    ∃ (U_base : Set PlaneCoord) (K_u : Set I.R) (M_u L_u : ℝ),
      IsOpen U_base ∧ {y : PlaneCoord | valid (p.1 j) (y 1)} ⊆ U_base ∧
      ContDiffOn ℝ ∞ (flatPlane g p j b) U_base ∧
      (∀ y ∈ U_base,
        g.u p (g.c.endPt p j b y) =
          g.tube.exp (g.node j) ((g.nodeFrame j).symm (flatPlane g p j b y)) ∧
        (⟨g.node j, (g.nodeFrame j).symm (flatPlane g p j b y)⟩ : I.TX) ∈ g.tube.source) ∧
      (∀ y ∈ r.strip, flatPlane g p j b (y + planeDir 0) = flatPlane g p j b y) ∧
      IsCompact K_u ∧ (∀ u ∈ K_u, (u, (0 : I.R)) ∈ nodeDom g j) ∧
      (∀ y : PlaneCoord, valid (p.1 j) (y 1) → flatPlane g p j b y ∈ K_u) ∧
      0 ≤ M_u ∧ 0 ≤ L_u ∧
      (∀ i : Component I, GoodReg r g.D.k g.D.δ (g.D.k - 1)
        (fun y => flatPlane g p j b y i) M_u L_u) ∧
      (∀ (i : Component I) (d : Fin 2), GoodDecay r g.D.k g.D.δ (g.D.k - 1)
        (fun y => fderiv ℝ (fun z => flatPlane g p j b z i) y (planeDir d)) M_u L_u) := by
  letI := I.J.ac.manifold
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  have hk : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hδ1 : g.D.δ < 1 := hg.1.2.2.2.2.2.2.2.2.2.2.1
  have htube := hg.2.2.2.1
  have hprep := hg.2.2.2.2.1.2.2 p hp
  have hdom0 : ((0 : I.R), (0 : I.R)) ∈ nodeDom g j := by
    refine ⟨?_, ?_⟩
    · simp only [map_zero]; exact (htube.2.2.2.2.2.1 (g.node j)).1
    · simp only [map_zero]; exact (htube.2.2.2.2.2.1 _).1
  obtain ⟨ε₁, hε₁_pos, _, hold_sm, hold_per, C_old, hC_old_nn, hold_dec⟩ :=
    oldPlane_smooth_and_decay g hg j b
  obtain ⟨ε₂, hε₂_pos, _, hcol⟩ := collar_u_eq_exp_oldPlane hg hp j b
  let ε : ℝ := min ε₁ ε₂
  have hε_pos : 0 < ε := lt_min hε₁_pos hε₂_pos
  let U_base : Set PlaneCoord := {y : PlaneCoord | -ε < y 1}
  have hU_open : IsOpen U_base :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have hflat_eq : ∀ y : PlaneCoord, flatPlane g p j b y = nodeFrameCLM' g j (oldPlane g j b y) := by
    intro y; simp [flatPlane, G.flat, ha, oldPlane, nodeFrameCLM']
  have hU_sm : ContDiffOn ℝ ∞ (flatPlane g p j b) U_base := by
    have h1 : ContDiffOn ℝ ∞ (fun y => nodeFrameCLM' g j (oldPlane g j b y)) U_base :=
      (nodeFrameCLM' g j).contDiff.comp_contDiffOn
        (hold_sm.mono fun y hy => show -ε₁ < y 1 from
          lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hy)
    exact h1.congr fun y _ => hflat_eq y
  have hU_u : ∀ y ∈ U_base,
      g.u p (g.c.endPt p j b y) =
        g.tube.exp (g.node j) ((g.nodeFrame j).symm (flatPlane g p j b y)) ∧
      (⟨g.node j, (g.nodeFrame j).symm (flatPlane g p j b y)⟩ : I.TX) ∈ g.tube.source := by
    intro y hy
    have hsymm : (g.nodeFrame j).symm (flatPlane g p j b y) = oldPlane g j b y := by
      simp [flatPlane, G.flat, ha, oldPlane]
    rw [hsymm]
    by_cases hy0 : 0 ≤ y 1
    · have hval : valid (p.1 j) (y 1) := ⟨hy0, Or.inl ha⟩
      have hpr := (hprep.2.2.2 j).2 b y hval
      refine ⟨by simpa [G.flat, ha, oldPlane] using hpr.1,
        by simpa [G.flat, ha, oldPlane] using hpr.2.1⟩
    · exact hcol y (lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hy) (le_of_not_ge hy0)
  have hU_per : ∀ y ∈ U_base, flatPlane g p j b (y + planeDir 0) = flatPlane g p j b y := by
    intro y hy
    rw [hflat_eq, hflat_eq,
      hold_per y (lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hy)]
  have hopen0 : IsOpen {u : I.R | (u, (0 : I.R)) ∈ nodeDom g j} :=
    (nodeDom_isOpen hg j).preimage (continuous_id.prod_mk continuous_const)
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hopen0 0 hdom0
  let M₀ : ℝ := ‖nodeFrameCLM' g j‖ * C_old
  have hM₀_nn : 0 ≤ M₀ := mul_nonneg (norm_nonneg _) hC_old_nn
  let R₀ : ℝ := max 0 (Real.log ((M₀ + 1) / (r₀ / 2)))
  let K_u : Set I.R :=
    (flatPlane g p j b '' {y : PlaneCoord | y 0 ∈ Icc 0 1 ∧ y 1 ∈ Icc 0 R₀}) ∪
      closedBall (0 : I.R) (r₀ / 2)
  have hK_u_cpt : IsCompact K_u :=
    ((isCompact_planeBox 0 R₀).image_of_continuousOn
      (hU_sm.continuousOn.mono fun y hy => lt_of_lt_of_le (neg_lt_zero.mpr hε_pos) hy.2.1)).union
      (isCompact_closedBall 0 (r₀ / 2))
  have hK_u_dom : ∀ u ∈ K_u, (u, (0 : I.R)) ∈ nodeDom g j := by
    rintro u (⟨y, hy, rfl⟩ | hu)
    · have hyU : y ∈ U_base := lt_of_lt_of_le (neg_lt_zero.mpr hε_pos) hy.2.1
      refine ⟨(hU_u y hyU).2, ?_⟩
      simp only [map_zero]; exact (htube.2.2.2.2.2.1 _).1
    · exact hr₀_sub (closedBall_subset_ball (half_lt_self hr₀_pos) hu)
  have hK_u_mem : ∀ y : PlaneCoord, valid (p.1 j) (y 1) → flatPlane g p j b y ∈ K_u := by
    intro y hy
    by_cases hyR : y 1 ≤ R₀
    · left
      let m : ℤ := ⌊y 0⌋
      let y' : PlaneCoord := y + ((-m : ℤ) : ℝ) • planeDir 0
      have hy'1 : y' 1 = y 1 := by simp [y', planeDir, EuclideanSpace.single_apply]
      have hy'0 : y' 0 ∈ Icc 0 1 := by
        have h : y' 0 = Int.fract (y 0) := by
          rw [Int.fract]; change (y + ((-m : ℤ) : ℝ) • planeDir 0) 0 = y 0 - (⌊y 0⌋ : ℝ)
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planeDir,
            EuclideanSpace.single_apply, ↓reduceIte, mul_one, Int.cast_neg, m]; ring
        rw [h]; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      have hyU : y ∈ U_base := lt_of_lt_of_le (neg_lt_zero.mpr hε_pos) hy.1
      have hper_eq : flatPlane g p j b y' = flatPlane g p j b y :=
        periodic_int_shift (fun k z hz => by
          change -ε < (z + (k : ℝ) • planeDir 0) 1
          simpa [planeDir, EuclideanSpace.single_apply] using hz) hU_per (-m) y hyU
      exact ⟨y', ⟨hy'0, hy'1 ▸ ⟨hy.1, hyR⟩⟩, hper_eq⟩
    · right
      rw [mem_closedBall, dist_zero_right, hflat_eq]
      have hexp_le : Real.exp (-y 1) ≤ (r₀ / 2) / (M₀ + 1) := by
        have hlog : Real.log ((M₀ + 1) / (r₀ / 2)) ≤ y 1 :=
          (le_max_right 0 _).trans (le_of_not_ge hyR)
        have hpos1 : 0 < (M₀ + 1) / (r₀ / 2) := by positivity
        have h1 : (M₀ + 1) / (r₀ / 2) ≤ Real.exp (y 1) := by
          rw [← Real.exp_log hpos1]; exact Real.exp_le_exp.mpr hlog
        rw [Real.exp_neg]
        simpa [inv_div] using inv_anti₀ hpos1 h1
      calc ‖nodeFrameCLM' g j (oldPlane g j b y)‖
          ≤ ‖nodeFrameCLM' g j‖ * ‖oldPlane g j b y‖ := (nodeFrameCLM' g j).le_opNorm _
        _ ≤ ‖nodeFrameCLM' g j‖ * (C_old * Real.exp (-y 1)) :=
            mul_le_mul_of_nonneg_left (hold_dec y hy.1).1 (norm_nonneg _)
        _ = M₀ * Real.exp (-y 1) := by dsimp only [M₀]; ring
        _ ≤ (M₀ + 1) * ((r₀ / 2) / (M₀ + 1)) :=
            mul_le_mul (by linarith) hexp_le (Real.exp_pos _).le (by positivity)
        _ = r₀ / 2 := mul_div_cancel₀ _ (by positivity)
  have hint_exp := exp_neg_weighted_integrable hδ1
  let I₀ : ℝ := max (∫ y in (CylinderRegion.positive 0).period, Real.exp (-2 * (1 - g.D.δ) * y 1)) 0
  have hI₀_nn : 0 ≤ I₀ := le_max_right _ _
  let L_u : ℝ := M₀ * Real.sqrt I₀
  have hL_u_nn : 0 ≤ L_u := mul_nonneg hM₀_nn (Real.sqrt_nonneg _)
  have hboth : ∀ i : Component I,
      GoodReg PieceKind.bubbleEnd.region g.D.k g.D.δ (g.D.k - 1)
        (fun y => flatPlane g p j b y i) M₀ L_u ∧
      ∀ d : Fin 2, GoodDecay PieceKind.bubbleEnd.region g.D.k g.D.δ (g.D.k - 1)
        (fun y => fderiv ℝ (fun z => flatPlane g p j b z i) y (planeDir d)) M₀ L_u := by
    intro i
    have hsm_i : ContDiffOn ℝ ∞ (fun y => flatPlane g p j b y i) PieceKind.bubbleEnd.region.strip :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Component I => ℝ) i).contDiff.comp_contDiffOn
        hU_sm).mono fun y hy => lt_of_lt_of_le (neg_lt_zero.mpr hε_pos) (le_of_lt hy)
    have hpw_bd : ∀ w : List (Fin 2), w.length ≤ g.D.k →
        ∀ y ∈ PieceKind.bubbleEnd.region.strip,
          |partialWord w (fun z => flatPlane g p j b z i) y| ≤ M₀ * Real.exp (-y 1) := by
      intro w hw y hy
      have hstrip_sub : PieceKind.bubbleEnd.region.strip ⊆ U_base := fun z hz =>
        lt_of_lt_of_le (neg_lt_zero.mpr hε_pos) (le_of_lt hz)
      have hT : partialWord w (fun z => flatPlane g p j b z i) y =
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Component I => ℝ) i).comp
            (nodeFrameCLM' g j)) (partialWord w (oldPlane g j b) y) := by
        have heq : EqOn (fun z => flatPlane g p j b z i)
            (fun z => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Component I => ℝ) i).comp
              (nodeFrameCLM' g j)) (oldPlane g j b z)) PieceKind.bubbleEnd.region.strip :=
          fun z _ => by simp [hflat_eq]
        rw [partialWord_congr_open PieceKind.bubbleEnd.region.isOpen_strip heq w hy]
        exact partialWord_comp_clm PieceKind.bubbleEnd.region.isOpen_strip _
          (hold_sm.mono fun z hz => show -ε₁ < z 1 from
            lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) (hstrip_sub hz)) w y hy
      rw [hT, ← Real.norm_eq_abs]
      have hnorm_le : ‖partialWord w (oldPlane g j b) y‖ ≤ C_old * Real.exp (-y 1) := by
        cases w with
        | nil => exact (hold_dec y (le_of_lt hy)).1
        | cons d w' => exact (hold_dec y (le_of_lt hy)).2 (d :: w') (by simp) hw
      calc ‖((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Component I => ℝ) i).comp
            (nodeFrameCLM' g j)) (partialWord w (oldPlane g j b) y)‖
          ≤ ‖nodeFrameCLM' g j (partialWord w (oldPlane g j b) y)‖ := norm_le_pi_norm _ i
        _ ≤ ‖nodeFrameCLM' g j‖ * ‖partialWord w (oldPlane g j b) y‖ :=
            (nodeFrameCLM' g j).le_opNorm _
        _ ≤ ‖nodeFrameCLM' g j‖ * (C_old * Real.exp (-y 1)) :=
            mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg _)
        _ = M₀ * Real.exp (-y 1) := by dsimp only [M₀]; ring
    refine smooth_to_goodReg_and_deriv hk hM₀_nn hL_u_nn hsm_i ?_ ?_
    · intro w hw y hy
      have h1 : Real.exp (-y 1) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [show (0 : ℝ) < y 1 from hy])
      calc |partialWord w (fun z => flatPlane g p j b z i) y|
          ≤ M₀ * Real.exp (-y 1) := hpw_bd w hw y hy
        _ ≤ M₀ * 1 := mul_le_mul_of_nonneg_left h1 hM₀_nn
        _ = M₀ := mul_one M₀
    · intro w _ hwk
      have hmeas : AEStronglyMeasurable (partialWord w (fun z => flatPlane g p j b z i))
          (volume.restrict PieceKind.bubbleEnd.region.period) :=
        ((partialWord_contDiffOn PieceKind.bubbleEnd.region.isOpen_strip hsm_i w).continuousOn.aestronglyMeasurable
          PieceKind.bubbleEnd.region.isOpen_strip.measurableSet).mono_measure
          (restrict_period_le_strip _)
      have hpt : ∀ᵐ y ∂(volume.restrict PieceKind.bubbleEnd.region.period),
          (partialWord w (fun z => flatPlane g p j b z i) y) ^ 2 *
            Real.exp (2 * g.D.δ * PieceKind.bubbleEnd.region.distance y) ≤
          M₀ ^ 2 * Real.exp (-2 * (1 - g.D.δ) * y 1) := by
        filter_upwards [period_ae_mem_strip PieceKind.bubbleEnd.region] with y hy
        have hdist : PieceKind.bubbleEnd.region.distance y = y 1 := by
          simp [PieceKind.region, CylinderRegion.distance]
        have hsq : (partialWord w (fun z => flatPlane g p j b z i) y) ^ 2 ≤
            (M₀ * Real.exp (-y 1)) ^ 2 := by
          rw [← sq_abs]
          exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hM₀_nn (Real.exp_pos _).le)).mpr
            (hpw_bd w hwk y hy)
        rw [hdist]
        calc (partialWord w (fun z => flatPlane g p j b z i) y) ^ 2 * Real.exp (2 * g.D.δ * y 1)
            ≤ (M₀ * Real.exp (-y 1)) ^ 2 * Real.exp (2 * g.D.δ * y 1) :=
              mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
          _ = M₀ ^ 2 * (Real.exp (-y 1) * Real.exp (-y 1) * Real.exp (2 * g.D.δ * y 1)) := by ring
          _ = M₀ ^ 2 * Real.exp (-2 * (1 - g.D.δ) * y 1) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
      have hint : Integrable (fun y => (partialWord w (fun z => flatPlane g p j b z i) y) ^ 2 *
          Real.exp (2 * g.D.δ * PieceKind.bubbleEnd.region.distance y))
          (volume.restrict PieceKind.bubbleEnd.region.period) := by
        refine (hint_exp.const_mul (M₀ ^ 2)).mono' ?_ ?_
        · exact (hmeas.pow 2).mul
            (Real.continuous_exp.comp
              (continuous_const.mul PieceKind.bubbleEnd.region.continuous_distance)).aestronglyMeasurable
        · filter_upwards [hpt] with y hy
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
          exact hy
      refine ⟨hL_u_nn, hmeas, hint, ?_⟩
      calc ∫ y in PieceKind.bubbleEnd.region.period,
            (partialWord w (fun z => flatPlane g p j b z i) y) ^ 2 *
              Real.exp (2 * g.D.δ * PieceKind.bubbleEnd.region.distance y)
          ≤ ∫ y in PieceKind.bubbleEnd.region.period,
            M₀ ^ 2 * Real.exp (-2 * (1 - g.D.δ) * y 1) :=
            integral_mono_ae hint (hint_exp.const_mul (M₀ ^ 2)) hpt
        _ = M₀ ^ 2 * ∫ y in PieceKind.bubbleEnd.region.period,
            Real.exp (-2 * (1 - g.D.δ) * y 1) := integral_mul_left _ _
        _ ≤ M₀ ^ 2 * I₀ := mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg M₀)
        _ = L_u ^ 2 := by
            change M₀ ^ 2 * I₀ = (M₀ * Real.sqrt I₀) ^ 2
            rw [mul_pow M₀ (Real.sqrt I₀) 2, Real.sq_sqrt hI₀_nn]
  exact ⟨U_base, K_u, M₀, L_u, hU_open, fun y hy => lt_of_lt_of_le (neg_lt_zero.mpr hε_pos) hy.1,
    hU_sm, hU_u, fun y hy => hU_per y (lt_of_lt_of_le (neg_lt_zero.mpr hε_pos) (le_of_lt hy)),
    hK_u_cpt, hK_u_dom, hK_u_mem, hM₀_nn, hL_u_nn, fun i => (hboth i).1, fun i d => (hboth i).2 d⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders
