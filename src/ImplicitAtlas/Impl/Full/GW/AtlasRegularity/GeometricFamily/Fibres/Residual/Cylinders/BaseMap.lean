import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders.BaseMapEnd

/-!
# Base Preglued Map Data on Finite Necks and Unified Theorem

Proves `flatPlane_data_neck` (`p.1 j ≠ 0`) and exports the unified `flatPlane_data` theorem
covering both infinite ends and finite necks.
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

private lemma flatPlane_data_neck {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (b : Bool) (ha : p.1 j ≠ 0) :
    let S := length (p.1 j)
    let r := (PieceKind.bubbleNeck S).region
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
  have htube := hg.2.2.2.1
  have hprep := hg.2.2.2.2.1.2.2 p hp
  set S : ℝ := length (p.1 j)
  have hS : 4 < S := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  obtain ⟨ε₁, hε₁_pos, _, hold1_sm, hold1_per, _⟩ := oldPlane_smooth_and_decay g hg j b
  obtain ⟨ε₂, hε₂_pos, _, hold2_sm, hold2_per, _⟩ := oldPlane_smooth_and_decay g hg j (!b)
  obtain ⟨ε₃, hε₃_pos, _, hcol1⟩ := collar_u_eq_exp_oldPlane hg hp j b
  obtain ⟨ε₄, hε₄_pos, _, hcol2⟩ := collar_u_eq_exp_oldPlane hg hp j (!b)
  let ε : ℝ := min (min ε₁ ε₂) (min ε₃ (min ε₄ (1 / 8)))
  have hε_pos : 0 < ε :=
    lt_min (lt_min hε₁_pos hε₂_pos) (lt_min hε₃_pos (lt_min hε₄_pos (by norm_num)))
  have hε_lt : ε < 1 / 4 :=
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt (by norm_num)
  let U_base : Set PlaneCoord := {y : PlaneCoord | -ε < y 1 ∧ y 1 < 6 * S + ε}
  have hU_open : IsOpen U_base :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const)
  have hflat_formula : ∀ y ∈ U_base,
      g.flat p j b (y 1, y 0) =
        g.blend.χ (S - y 1) • oldPlane g j b y +
        g.blend.χ (y 1 - 5 * S) • oldPlane g j (!b) (seam (p.1 j) y) := by
    intro y _
    simp only [G.flat, ha, ↓reduceIte, pregluedBubbleMap]
    change (if y 1 ≤ S - 1 then g.old j b (y 1, y 0)
      else if y 1 ≤ S then flattenEnd g.blend.χ S (y 1) (g.old j b (y 1, y 0))
      else if y 1 ≤ 5 * S then 0
      else if y 1 ≤ 5 * S + 1 then
        flattenEnd g.blend.χ S (bubbleSeamPoint S (twist (p.1 j)) (y 1, y 0)).1
          (g.old j (!b) (bubbleSeamPoint S (twist (p.1 j)) (y 1, y 0)))
      else g.old j (!b) (bubbleSeamPoint S (twist (p.1 j)) (y 1, y 0))) = _
    have hseam_old : g.old j (!b) (bubbleSeamPoint S (twist (p.1 j)) (y 1, y 0)) =
        oldPlane g j (!b) (seam (p.1 j) y) := by
      simp [bubbleSeamPoint, bubbleSeam, oldPlane, seam, plane, S]
    have hseam_fst : (bubbleSeamPoint S (twist (p.1 j)) (y 1, y 0)).1 = 6 * S - y 1 := rfl
    by_cases h1 : y 1 ≤ S - 1
    · have hχ1 : g.blend.χ (S - y 1) = 1 := g.blend.one_of_one_le _ (by linarith)
      have hχ2 : g.blend.χ (y 1 - 5 * S) = 0 := g.blend.zero_of_nonpos _ (by linarith)
      simp [h1, hχ1, hχ2, oldPlane]
    · by_cases h2 : y 1 ≤ S
      · have hχ2 : g.blend.χ (y 1 - 5 * S) = 0 := g.blend.zero_of_nonpos _ (by linarith)
        simp [h1, h2, hχ2, flattenEnd, oldPlane]
      · by_cases h3 : y 1 ≤ 5 * S
        · have hχ1 : g.blend.χ (S - y 1) = 0 := g.blend.zero_of_nonpos _ (by linarith)
          have hχ2 : g.blend.χ (y 1 - 5 * S) = 0 := g.blend.zero_of_nonpos _ (by linarith)
          simp [h1, h2, h3, hχ1, hχ2]
        · by_cases h4 : y 1 ≤ 5 * S + 1
          · have hχ1 : g.blend.χ (S - y 1) = 0 := g.blend.zero_of_nonpos _ (by linarith)
            simp only [h1, h2, h3, h4, ↓reduceIte, flattenEnd, hseam_fst, hseam_old, hχ1,
              zero_smul, zero_add]
            congr 2; ring
          · have hχ1 : g.blend.χ (S - y 1) = 0 := g.blend.zero_of_nonpos _ (by linarith)
            have hχ2 : g.blend.χ (y 1 - 5 * S) = 1 := g.blend.one_of_one_le _ (by linarith)
            simp [h1, h2, h3, h4, hseam_old, hχ1, hχ2]
  have hseam_smooth : ContDiff ℝ ∞ (seam (p.1 j)) := by
    have h0 : ContDiff ℝ ∞ (fun y : PlaneCoord => twist (p.1 j) - y 0) :=
      contDiff_const.sub (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
    have h1 : ContDiff ℝ ∞ (fun y : PlaneCoord => 6 * S - y 1) :=
      contDiff_const.sub (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
    have hpi : ContDiff ℝ ∞ (fun y : PlaneCoord => fun i : Fin 2 => seam (p.1 j) y i) :=
      contDiff_pi.mpr fun i => by fin_cases i; exact h0; exact h1
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi
  have hU_sm : ContDiffOn ℝ ∞ (flatPlane g p j b) U_base := by
    have h1 : ContDiffOn ℝ ∞ (fun y => g.blend.χ (S - y 1) • oldPlane g j b y) U_base :=
      (g.blend.smooth.comp (contDiff_const.sub
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff)).contDiffOn.smul
        (hold1_sm.mono fun y hy => show -ε₁ < y 1 from
          lt_of_le_of_lt (neg_le_neg ((min_le_left _ _).trans (min_le_left _ _))) hy.1)
    have h2 : ContDiffOn ℝ ∞
        (fun y => g.blend.χ (y 1 - 5 * S) • oldPlane g j (!b) (seam (p.1 j) y)) U_base :=
      (g.blend.smooth.comp
        ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.sub contDiff_const)).contDiffOn.smul
        (hold2_sm.comp hseam_smooth.contDiffOn fun y hy => by
          change -ε₂ < seam (p.1 j) y 1
          rw [seam_apply_one]
          have hε2 : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
          linarith [hy.2])
    exact ((nodeFrameCLM' g j).contDiff.comp_contDiffOn (h1.add h2)).congr fun y hy => by
      simp [flatPlane, nodeFrameCLM', hflat_formula y hy]
  have hU_u : ∀ y ∈ U_base,
      g.u p (g.c.endPt p j b y) =
        g.tube.exp (g.node j) ((g.nodeFrame j).symm (flatPlane g p j b y)) ∧
      (⟨g.node j, (g.nodeFrame j).symm (flatPlane g p j b y)⟩ : I.TX) ∈ g.tube.source := by
    intro y hy
    have hsymm : (g.nodeFrame j).symm (flatPlane g p j b y) = g.flat p j b (y 1, y 0) := by
      simp [flatPlane]
    rw [hsymm]
    by_cases hval : valid (p.1 j) (y 1)
    · have hpr := (hprep.2.2.2 j).2 b y hval
      exact ⟨hpr.1, hpr.2.1⟩
    · by_cases hy0 : y 1 ≤ 0
      · have hfeq : g.flat p j b (y 1, y 0) = oldPlane g j b y := by
          rw [hflat_formula y hy,
            g.blend.one_of_one_le _ (by linarith),
            g.blend.zero_of_nonpos _ (by linarith)]
          simp
        rw [hfeq]
        exact hcol1 y
          (lt_of_le_of_lt (neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))) hy.1) hy0
      · have hy6 : 6 * S ≤ y 1 := by
          by_contra hlt
          exact hval ⟨le_of_not_ge hy0, Or.inr (le_of_not_ge hlt)⟩
        have hfeq : g.flat p j b (y 1, y 0) = oldPlane g j (!b) (seam (p.1 j) y) := by
          rw [hflat_formula y hy,
            g.blend.zero_of_nonpos _ (by linarith),
            g.blend.one_of_one_le _ (by linarith)]
          simp
        have hyw : y ∈ wide (p.1 j) := ⟨by linarith [hy.1], Or.inr (by linarith [hy.2])⟩
        rw [hfeq, endPt_seam hg hp j ha b hyw]
        have hε4 : ε ≤ ε₄ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        exact hcol2 (seam (p.1 j) y) (by rw [seam_apply_one]; linarith [hy.2])
          (by rw [seam_apply_one]; linarith)
  have hU_per : ∀ y ∈ U_base, flatPlane g p j b (y + planeDir 0) = flatPlane g p j b y := by
    intro y hy
    have hy' : y + planeDir 0 ∈ U_base := by
      simpa [U_base, planeDir, EuclideanSpace.single_apply] using hy
    have hy1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
    have h1 : oldPlane g j b (y + planeDir 0) = oldPlane g j b y :=
      hold1_per y (lt_of_le_of_lt (neg_le_neg ((min_le_left _ _).trans (min_le_left _ _))) hy.1)
    have h2 : oldPlane g j (!b) (seam (p.1 j) (y + planeDir 0)) =
        oldPlane g j (!b) (seam (p.1 j) y) := by
      have hsm_sh : seam (p.1 j) (y + planeDir 0) + planeDir 0 = seam (p.1 j) y := by
        ext i
        fin_cases i
        · simp [seam, plane, planeDir, EuclideanSpace.single_apply]; ring
        · simp [seam, plane, planeDir, EuclideanSpace.single_apply]
      rw [← hsm_sh]
      have hε2 : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
      exact (hold2_per _ (by rw [seam_apply_one, hy1]; linarith [hy.2])).symm
    unfold flatPlane
    rw [hflat_formula _ hy', hflat_formula _ hy, hy1, h1, h2]
  let K_u : Set I.R :=
    flatPlane g p j b '' {y : PlaneCoord | y 0 ∈ Icc 0 1 ∧ y 1 ∈ Icc 0 (6 * S)}
  have hbox_sub : {y : PlaneCoord | y 0 ∈ Icc 0 1 ∧ y 1 ∈ Icc 0 (6 * S)} ⊆ U_base := fun y hy =>
    ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩
  have hK_u_cpt : IsCompact K_u :=
    (isCompact_planeBox 0 (6 * S)).image_of_continuousOn (hU_sm.continuousOn.mono hbox_sub)
  have hK_u_dom : ∀ u ∈ K_u, (u, (0 : I.R)) ∈ nodeDom g j := by
    rintro u ⟨y, hy, rfl⟩
    refine ⟨(hU_u y (hbox_sub hy)).2, ?_⟩
    simp only [map_zero]; exact (htube.2.2.2.2.2.1 _).1
  have hK_u_mem : ∀ y : PlaneCoord, valid (p.1 j) (y 1) → flatPlane g p j b y ∈ K_u := by
    intro y hy
    have hy_le : y 1 ≤ 6 * S := hy.2.resolve_left ha
    have hyU : y ∈ U_base := ⟨by linarith [hy.1], by linarith⟩
    let m : ℤ := ⌊y 0⌋
    let y' : PlaneCoord := y + ((-m : ℤ) : ℝ) • planeDir 0
    have hy'1 : y' 1 = y 1 := by simp [y', planeDir, EuclideanSpace.single_apply]
    have hy'0 : y' 0 ∈ Icc 0 1 := by
      have h : y' 0 = Int.fract (y 0) := by
        rw [Int.fract]; change (y + ((-m : ℤ) : ℝ) • planeDir 0) 0 = y 0 - (⌊y 0⌋ : ℝ)
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planeDir,
          EuclideanSpace.single_apply, ↓reduceIte, mul_one, Int.cast_neg, m]; ring
      rw [h]; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have hper_eq : flatPlane g p j b y' = flatPlane g p j b y :=
      periodic_int_shift (fun k z hz => by
        simpa [U_base, planeDir, EuclideanSpace.single_apply] using hz) hU_per (-m) y hyU
    exact ⟨y', ⟨hy'0, hy'1 ▸ ⟨hy.1, hy_le⟩⟩, hper_eq⟩
  have hbd_each : ∀ (i : Component I) (m : Fin (g.D.k + 1)) (w : Fin m.1 → Fin 2),
      ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ U_base,
        |partialWord (List.ofFn w) (fun z => flatPlane g p j b z i) y| ≤ B ∨
        y ∉ (PieceKind.bubbleNeck S).region.strip := by
    intro i m w
    have hsm_i : ContDiffOn ℝ ∞ (fun z => flatPlane g p j b z i) U_base :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Component I => ℝ) i).contDiff.comp_contDiffOn
        hU_sm
    have hcont : ContinuousOn (partialWord (List.ofFn w) (fun z => flatPlane g p j b z i))
        {y : PlaneCoord | y 0 ∈ Icc 0 1 ∧ y 1 ∈ Icc 0 (6 * S)} :=
      (partialWord_contDiffOn hU_open hsm_i (List.ofFn w)).continuousOn.mono hbox_sub
    obtain ⟨B, hB⟩ := (isCompact_planeBox 0 (6 * S)).exists_bound_of_continuousOn hcont
    refine ⟨max B 0, le_max_right _ _, fun y hy => ?_⟩
    by_cases hst : y ∈ (PieceKind.bubbleNeck S).region.strip
    · left
      have hper_w : ∀ z ∈ U_base,
          partialWord (List.ofFn w) (fun x => flatPlane g p j b x i) (z + planeDir 0) =
            partialWord (List.ofFn w) (fun x => flatPlane g p j b x i) z :=
        partialWord_periodic hU_open
          (fun z hz => by simpa [U_base, planeDir, EuclideanSpace.single_apply] using hz)
          (fun z hz => congrFun (hU_per z hz) i) (List.ofFn w)
      let n : ℤ := ⌊y 0⌋
      let y' : PlaneCoord := y + ((-n : ℤ) : ℝ) • planeDir 0
      have hy'1 : y' 1 = y 1 := by simp [y', planeDir, EuclideanSpace.single_apply]
      have hy'0 : y' 0 ∈ Icc 0 1 := by
        have h : y' 0 = Int.fract (y 0) := by
          rw [Int.fract]; change (y + ((-n : ℤ) : ℝ) • planeDir 0) 0 = y 0 - (⌊y 0⌋ : ℝ)
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planeDir,
            EuclideanSpace.single_apply, ↓reduceIte, mul_one, Int.cast_neg, n]; ring
        rw [h]; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      have heq : partialWord (List.ofFn w) (fun x => flatPlane g p j b x i) y' =
          partialWord (List.ofFn w) (fun x => flatPlane g p j b x i) y :=
        periodic_int_shift (fun k z hz => by
          simpa [U_base, planeDir, EuclideanSpace.single_apply] using hz) hper_w (-n) y hy
      have hy'_bd : |partialWord (List.ofFn w) (fun x => flatPlane g p j b x i) y'| ≤ B := by
        simpa [Real.norm_eq_abs] using hB y' ⟨hy'0, hy'1 ▸ ⟨hst.1.le, hst.2.le⟩⟩
      rw [← heq]
      exact hy'_bd.trans (le_max_left _ _)
    · exact Or.inr hst
  choose Bf hBf_nn hBf_bd using hbd_each
  let M_u : ℝ := ∑ i : Component I, ∑ m : Fin (g.D.k + 1), ∑ w : Fin m.1 → Fin 2, Bf i m w
  have hM_u_nn : 0 ≤ M_u :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun w _ =>
      hBf_nn i m w
  have hint_fin := finite_period_exp_integrable S g.D.δ
  let I_fin : ℝ := max (∫ y in (PieceKind.bubbleNeck S).region.period,
    Real.exp (2 * g.D.δ * (PieceKind.bubbleNeck S).region.distance y)) 0
  have hI_fin_nn : 0 ≤ I_fin := le_max_right _ _
  let L_u : ℝ := M_u * Real.sqrt I_fin
  have hL_u_nn : 0 ≤ L_u := mul_nonneg hM_u_nn (Real.sqrt_nonneg _)
  have hstrip_sub : (PieceKind.bubbleNeck S).region.strip ⊆ U_base := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hbd_all : ∀ (i : Component I) (w : List (Fin 2)), w.length ≤ g.D.k →
      ∀ y ∈ (PieceKind.bubbleNeck S).region.strip,
        |partialWord w (fun z => flatPlane g p j b z i) y| ≤ M_u := by
    intro i w hw y hy
    let m : Fin (g.D.k + 1) := ⟨w.length, Nat.lt_succ_of_le hw⟩
    let wf : Fin m.1 → Fin 2 := fun l => w[l.1]'l.2
    have hweq : List.ofFn wf = w := by
      apply List.ext_getElem (by simp [m])
      intro l hl1 hl2; simp [wf]
    have h1 : |partialWord w (fun z => flatPlane g p j b z i) y| ≤ Bf i m wf := by
      rw [← hweq]
      exact (hBf_bd i m wf y (hstrip_sub hy)).resolve_right (not_not.mpr hy)
    have h2 : Bf i m wf ≤ M_u := by
      have h2a : Bf i m wf ≤ ∑ u : Fin m.1 → Fin 2, Bf i m u :=
        Finset.single_le_sum (f := fun u : Fin m.1 → Fin 2 => Bf i m u)
          (fun u _ => hBf_nn i m u) (Finset.mem_univ wf)
      have h2b : (∑ u : Fin m.1 → Fin 2, Bf i m u) ≤
          ∑ m' : Fin (g.D.k + 1), ∑ u : Fin m'.1 → Fin 2, Bf i m' u :=
        Finset.single_le_sum (f := fun m' : Fin (g.D.k + 1) => ∑ u : Fin m'.1 → Fin 2, Bf i m' u)
          (fun m' _ => Finset.sum_nonneg fun u _ => hBf_nn i m' u) (Finset.mem_univ m)
      have h2c : (∑ m' : Fin (g.D.k + 1), ∑ u : Fin m'.1 → Fin 2, Bf i m' u) ≤ M_u :=
        Finset.single_le_sum
          (f := fun i' : Component I => ∑ m' : Fin (g.D.k + 1), ∑ u : Fin m'.1 → Fin 2, Bf i' m' u)
          (fun i' _ => Finset.sum_nonneg fun m' _ => Finset.sum_nonneg fun u _ => hBf_nn i' m' u)
          (Finset.mem_univ i)
      exact h2a.trans (h2b.trans h2c)
    exact h1.trans h2
  have hL2_all : ∀ (i : Component I) (w : List (Fin 2)), 1 ≤ w.length → w.length ≤ g.D.k →
      WeightedL2 (PieceKind.bubbleNeck S).region g.D.δ
        (partialWord w (fun z => flatPlane g p j b z i)) L_u := by
    intro i w _ hwk
    have hsm_i : ContDiffOn ℝ ∞ (fun z => flatPlane g p j b z i) (PieceKind.bubbleNeck S).region.strip :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Component I => ℝ) i).contDiff.comp_contDiffOn
        hU_sm).mono hstrip_sub
    have hmeas : AEStronglyMeasurable (partialWord w (fun z => flatPlane g p j b z i))
        (volume.restrict (PieceKind.bubbleNeck S).region.period) :=
      ((partialWord_contDiffOn (PieceKind.bubbleNeck S).region.isOpen_strip hsm_i w).continuousOn.aestronglyMeasurable
        (PieceKind.bubbleNeck S).region.isOpen_strip.measurableSet).mono_measure
        (restrict_period_le_strip _)
    have hpt : ∀ᵐ y ∂(volume.restrict (PieceKind.bubbleNeck S).region.period),
        (partialWord w (fun z => flatPlane g p j b z i) y) ^ 2 *
          Real.exp (2 * g.D.δ * (PieceKind.bubbleNeck S).region.distance y) ≤
        M_u ^ 2 * Real.exp (2 * g.D.δ * (PieceKind.bubbleNeck S).region.distance y) := by
      filter_upwards [period_ae_mem_strip (PieceKind.bubbleNeck S).region] with y hy
      have hsq : (partialWord w (fun z => flatPlane g p j b z i) y) ^ 2 ≤ M_u ^ 2 := by
        rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) hM_u_nn).mpr (hbd_all i w hwk y hy)
      exact mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
    have hint : Integrable (fun y => (partialWord w (fun z => flatPlane g p j b z i) y) ^ 2 *
        Real.exp (2 * g.D.δ * (PieceKind.bubbleNeck S).region.distance y))
        (volume.restrict (PieceKind.bubbleNeck S).region.period) := by
      refine (hint_fin.const_mul (M_u ^ 2)).mono' ?_ ?_
      · exact (hmeas.pow 2).mul
          (Real.continuous_exp.comp
            (continuous_const.mul (PieceKind.bubbleNeck S).region.continuous_distance)).aestronglyMeasurable
      · filter_upwards [hpt] with y hy
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
        exact hy
    refine ⟨hL_u_nn, hmeas, hint, ?_⟩
    calc ∫ y in (PieceKind.bubbleNeck S).region.period,
          (partialWord w (fun z => flatPlane g p j b z i) y) ^ 2 *
            Real.exp (2 * g.D.δ * (PieceKind.bubbleNeck S).region.distance y)
        ≤ ∫ y in (PieceKind.bubbleNeck S).region.period,
          M_u ^ 2 * Real.exp (2 * g.D.δ * (PieceKind.bubbleNeck S).region.distance y) :=
          integral_mono_ae hint (hint_fin.const_mul (M_u ^ 2)) hpt
      _ = M_u ^ 2 * ∫ y in (PieceKind.bubbleNeck S).region.period,
          Real.exp (2 * g.D.δ * (PieceKind.bubbleNeck S).region.distance y) := integral_mul_left _ _
      _ ≤ M_u ^ 2 * I_fin := mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg M_u)
      _ = L_u ^ 2 := by
          change M_u ^ 2 * I_fin = (M_u * Real.sqrt I_fin) ^ 2
          rw [mul_pow M_u (Real.sqrt I_fin) 2, Real.sq_sqrt hI_fin_nn]
  have hboth : ∀ i : Component I,
      GoodReg (PieceKind.bubbleNeck S).region g.D.k g.D.δ (g.D.k - 1)
        (fun y => flatPlane g p j b y i) M_u L_u ∧
      ∀ d : Fin 2, GoodDecay (PieceKind.bubbleNeck S).region g.D.k g.D.δ (g.D.k - 1)
        (fun y => fderiv ℝ (fun z => flatPlane g p j b z i) y (planeDir d)) M_u L_u := fun i =>
    smooth_to_goodReg_and_deriv hk hM_u_nn hL_u_nn
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Component I => ℝ) i).contDiff.comp_contDiffOn
        hU_sm).mono hstrip_sub) (hbd_all i) (hL2_all i)
  exact ⟨U_base, K_u, M_u, L_u, hU_open,
    fun y hy => ⟨by linarith [hy.1], by linarith [hy.2.resolve_left ha]⟩,
    hU_sm, hU_u, fun y hy => hU_per y (hstrip_sub hy), hK_u_cpt, hK_u_dom, hK_u_mem,
    hM_u_nn, hL_u_nn, fun i => (hboth i).1, fun i d => (hboth i).2 d⟩

/-- Complete base-map regularity, compactness, and weighted Sobolev data on either an infinite end
(`p.1 j = 0`) or a finite neck (`p.1 j ≠ 0`). -/
theorem flatPlane_data {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (b : Bool) :
    let kind := if p.1 j = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length (p.1 j))
    let r := kind.region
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
  by_cases ha : p.1 j = 0
  · dsimp only; simp only [if_pos ha]; exact flatPlane_data_end hg hp j b ha
  · dsimp only; simp only [if_neg ha]; exact flatPlane_data_neck hg hp j b ha

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders
