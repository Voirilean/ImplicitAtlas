import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist.FlatAndField
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.HalfNeckPrep

/-!
# Uniform-in-`p` Decay and Compact Image for `flatPlane` (`FlatUniform`)

Provides two parameter-uniform estimates for `flatPlane g p j b` as `p → 0`:
1. `flatPlane_uniform_decay`: `‖partialWord w (flatPlane g p j b) y‖ ≤ C * exp (-r.distance y)`
   for all `p ∈ g.D.Ω`, `y ∈ r.strip`, and `w.length ≤ g.D.k`, with `C` independent of `p`.
2. `flatPlane_uniform_compact_ball`: a fixed compact set `K_x ⊆ expDom g (g.node j)` and radius
   `r_v > 0` with `K_x ×ˢ closedBall 0 r_v ⊆ exp2Dom g j` containing `flatPlane g p j b y`
   for all `p` sufficiently close to `0`.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Neck
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.NeckGeom
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open Set MeasureTheory Filter
open scoped Topology ContDiff Classical

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Lip

set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

variable {I : Context}

/-! ### 1. Reflection identity for `partialWord` and uniform decay of `flatPlane` -/

private lemma partialWord_comp_sub_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set PlaneCoord} (hU : IsOpen U) {c : PlaneCoord} {f : PlaneCoord → E}
    (hf : ContDiffOn ℝ ∞ f U) :
    ∀ (w : List (Fin 2)) (y : PlaneCoord), c - y ∈ U →
      partialWord w (fun z => f (c - z)) y = (-1 : ℝ) ^ w.length • partialWord w f (c - y)
  | [], y, _ => by simp [partialWord]
  | d :: w, y, hy => by
    have hV : IsOpen ((fun z : PlaneCoord => c - z) ⁻¹' U) :=
      hU.preimage (continuous_const.sub continuous_id)
    have hev : partialWord w (fun z => f (c - z)) =ᶠ[𝓝 y]
        fun z => (-1 : ℝ) ^ w.length • partialWord w f (c - z) := by
      filter_upwards [hV.mem_nhds hy] with z hz
      exact partialWord_comp_sub_left hU hf w z hz
    have hdiff : DifferentiableAt ℝ (partialWord w f) (c - y) :=
      ((partialWord_contDiffOn_open hU hf w).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    have hsub : HasFDerivAt (fun z : PlaneCoord => c - z)
        (-(ContinuousLinearMap.id ℝ PlaneCoord)) y := by
      simpa using (hasFDerivAt_const c y).sub (hasFDerivAt_id (𝕜 := ℝ) y)
    have hcomp : HasFDerivAt (fun z => (-1 : ℝ) ^ w.length • partialWord w f (c - z))
        ((-1 : ℝ) ^ w.length •
          ((fderiv ℝ (partialWord w f) (c - y)).comp (-(ContinuousLinearMap.id ℝ PlaneCoord)))) y :=
      (hdiff.hasFDerivAt.comp y hsub).const_smul ((-1 : ℝ) ^ w.length)
    change fderiv ℝ (partialWord w (fun z => f (c - z))) y (planeDir d) = _
    rw [hev.fderiv_eq, hcomp.fderiv]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.neg_apply, ContinuousLinearMap.id_apply, map_neg, smul_neg,
      List.length_cons, pow_succ, mul_neg, mul_one, neg_smul, partialWord]

private lemma norm_partialWord_flatLeft_le {g : G I} {j : Fin g.D.N} {b : Bool} {S ε Cχ C_old : ℝ}
    (hCχ : 0 ≤ Cχ) (hC_old : 0 ≤ C_old)
    (hCχ_bdd : ∀ n ≤ g.D.k, ∀ x : ℝ, |iteratedDeriv n g.blend.χ x| ≤ Cχ)
    (hsm : ContDiffOn ℝ ∞ (oldPlane g j b) {y : PlaneCoord | -ε < y 1})
    (hdec : ∀ y : PlaneCoord, 0 ≤ y 1 →
      ‖oldPlane g j b y‖ ≤ C_old * Real.exp (-y 1) ∧
      ∀ w : List (Fin 2), 1 ≤ w.length → w.length ≤ g.D.k →
        ‖partialWord w (oldPlane g j b) y‖ ≤ C_old * Real.exp (-y 1))
    {y : PlaneCoord} (hy : -ε < y 1) (hy0 : 0 ≤ y 1) {w : List (Fin 2)} (hw : w.length ≤ g.D.k) :
    ‖partialWord w (flatLeft g j b S) y‖ ≤
      ((2 : ℝ) ^ g.D.k * Cχ * C_old) * Real.exp (-y 1) := by
  have hsm_le := norm_partialWord_smul_le (isOpen_lt continuous_const coord1_cont)
    ((g.blend.smooth.comp (contDiff_const.sub
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff)).contDiffOn)
    hsm (w := w) hy hCχ (mul_nonneg hC_old (Real.exp_pos _).le)
    (fun u hu => by
      have := partialWord_comp_coord1_bound g.blend.smooth hCχ hCχ_bdd S (-1) (by norm_num)
        (hu.trans hw) y
      simpa [sub_eq_add_neg] using this)
    (fun u hu => by
      cases u with
      | nil => exact (hdec y hy0).1
      | cons d u' => exact (hdec y hy0).2 (d :: u') (by simp) (hu.trans hw))
  have hlen : ((leibnizTerms w).length : ℝ) ≤ (2 : ℝ) ^ g.D.k := by
    rw [leibnizTerms_length, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) hw
  calc ‖partialWord w (flatLeft g j b S) y‖
      ≤ ((leibnizTerms w).length : ℝ) * Cχ * (C_old * Real.exp (-y 1)) := hsm_le
    _ ≤ (2 : ℝ) ^ g.D.k * Cχ * (C_old * Real.exp (-y 1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlen hCχ)
          (mul_nonneg hC_old (Real.exp_pos _).le)
    _ = ((2 : ℝ) ^ g.D.k * Cχ * C_old) * Real.exp (-y 1) := by ring

/-- Uniform-in-`p` exponential decay (rate `1`) for `flatPlane g p j b` and its derivatives up to
order `g.D.k` on `(neckKind g p j).region.strip`. -/
theorem flatPlane_uniform_decay {g : G I} (hg : g.Good) (j : Fin g.D.N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : g.D.P} (_hp : p ∈ g.D.Ω) (b : Bool) (_hb : p.1 j = 0 ∨ b = true),
      ∀ y ∈ (neckKind g p j).region.strip, ∀ w : List (Fin 2), w.length ≤ g.D.k →
        ‖partialWord w (flatPlane g p j b) y‖ ≤
          C * Real.exp (-(neckKind g p j).region.distance y) := by
  obtain ⟨ε₁, hε₁0, _, hsm₁, _, C₁, hC₁0, hdec₁⟩ := oldPlane_smooth_and_decay g hg j true
  obtain ⟨ε₂, hε₂0, _, hsm₂, _, C₂, hC₂0, hdec₂⟩ := oldPlane_smooth_and_decay g hg j false
  obtain ⟨Cχ, hCχ0, hCχ_bdd⟩ := pregluingCutoff_iteratedDeriv_bound g.blend g.D.k
  let C_old : ℝ := max C₁ C₂
  have hC_old0 : 0 ≤ C_old := le_trans hC₁0 (le_max_left _ _)
  let C : ℝ := max C_old ((2 : ℝ) ^ g.D.k * Cχ * C_old)
  refine ⟨C, le_trans hC_old0 (le_max_left _ _), fun {p} hp b hb y hy w hw => ?_⟩
  by_cases ha : p.1 j = 0
  · have hy1 : 0 < y 1 := by simpa [neckKind, ha, PieceKind.region, CylinderRegion.strip] using hy
    have hd : (neckKind g p j).region.distance y = y 1 := by
      simp [neckKind, ha, PieceKind.region, CylinderRegion.distance]
    have heq : flatPlane g p j b = oldPlane g j b := by
      funext z; simp [flatPlane, G.flat, ha, oldPlane]
    rw [hd, heq]
    have hbd : ‖partialWord w (oldPlane g j b) y‖ ≤ C_old * Real.exp (-y 1) := by
      cases b
      · cases w with
        | nil => exact (hdec₂ y hy1.le).1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
        | cons d w' =>
          exact ((hdec₂ y hy1.le).2 (d :: w') (by simp) hw).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
      · cases w with
        | nil => exact (hdec₁ y hy1.le).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
        | cons d w' =>
          exact ((hdec₁ y hy1.le).2 (d :: w') (by simp) hw).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    exact hbd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hbt : b = true := hb.resolve_left ha; subst hbt
    have hS : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
    have hy_strip : 0 < y 1 ∧ y 1 < 6 * length (p.1 j) := by
      simpa [neckKind, ha, PieceKind.region, CylinderRegion.strip] using hy
    have hd : (neckKind g p j).region.distance y = min (y 1) (6 * length (p.1 j) - y 1) := by
      simp [neckKind, ha, PieceKind.region, CylinderRegion.distance]
    rw [hd]
    by_cases hmid : y 1 ≤ 3 * length (p.1 j)
    · rw [min_eq_left (by linarith)]
      have hU₁ : IsOpen {z : PlaneCoord | -ε₁ < z 1 ∧ z 1 < 5 * length (p.1 j)} :=
        (isOpen_lt continuous_const coord1_cont).inter (isOpen_lt coord1_cont continuous_const)
      have hev : flatPlane g p j true =ᶠ[𝓝 y] flatLeft g j true (length (p.1 j)) := by
        filter_upwards [hU₁.mem_nhds ⟨by linarith, by linarith⟩] with z hz
        exact flat_window ha true (show (z 1, z 0).1 ≤ 5 * length (p.1 j) from hz.2.le)
      rw [(Small.partialWord_eventuallyEq hev w).self_of_nhds]
      have h1 := norm_partialWord_flatLeft_le (g := g) (j := j) (b := true) (S := length (p.1 j))
        hCχ0 hC_old0 hCχ_bdd hsm₁
        (fun z hz => ⟨(hdec₁ z hz).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le),
          fun u hu1 huk => ((hdec₁ z hz).2 u hu1 huk).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩)
        (by linarith) hy_strip.1.le hw
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    · push_neg at hmid
      rw [min_eq_right (by linarith)]
      have hU₂ : IsOpen {z : PlaneCoord | length (p.1 j) < z 1 ∧ z 1 < 6 * length (p.1 j) + ε₂} :=
        (isOpen_lt continuous_const coord1_cont).inter (isOpen_lt coord1_cont continuous_const)
      let c_seam : PlaneCoord := !₂[twist (p.1 j), 6 * length (p.1 j)]
      have hseam_eq : ∀ z : PlaneCoord, seam (p.1 j) z = c_seam - z :=
        Fibres.Insert.seam_eq_sub (p.1 j)
      have hev : flatPlane g p j true =ᶠ[𝓝 y]
          fun z => flatLeft g j false (length (p.1 j)) (c_seam - z) := by
        filter_upwards [hU₂.mem_nhds ⟨by linarith, by linarith⟩] with z hz
        have hs := flat_seam (g := g) ha hS true (z 1, z 0)
        have hq : bubbleSeamPoint (length (p.1 j)) (twist (p.1 j)) (z 1, z 0) =
            ((seam (p.1 j) z) 1, (seam (p.1 j) z) 0) := by
          rw [seam_apply_one_pf, seam_apply_zero_pf]; rfl
        have h5' : (seam (p.1 j) z) 1 ≤ 5 * length (p.1 j) := by
          rw [seam_apply_one_pf]; linarith [hz.1]
        change g.flat p j true (z 1, z 0) = _
        rw [← hs, hq, flat_window ha (!true) h5', ← hseam_eq z]; rfl
      rw [(Small.partialWord_eventuallyEq hev w).self_of_nhds]
      have hfl_sm : ContDiffOn ℝ ∞ (flatLeft g j false (length (p.1 j))) {z : PlaneCoord | -ε₂ < z 1} :=
        ((g.blend.smooth.comp (contDiff_const.sub
          (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff)).contDiffOn).smul hsm₂
      have hcy1 : (c_seam - y) 1 = 6 * length (p.1 j) - y 1 := by
        rw [← hseam_eq y, seam_apply_one_pf]
      have hcy_mem : c_seam - y ∈ {z : PlaneCoord | -ε₂ < z 1} := by
        change -ε₂ < (c_seam - y) 1; rw [hcy1]; linarith [hy_strip.2]
      rw [partialWord_comp_sub_left (isOpen_lt continuous_const coord1_cont) hfl_sm w y hcy_mem,
        norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul, ← hcy1]
      have h1 := norm_partialWord_flatLeft_le (g := g) (j := j) (b := false) (S := length (p.1 j))
        hCχ0 hC_old0 hCχ_bdd hsm₂
        (fun z hz => ⟨(hdec₂ z hz).1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le),
          fun u hu1 huk => ((hdec₂ z hz).2 u hu1 huk).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)⟩)
        hcy_mem (by rw [hcy1]; linarith [hy_strip.2]) hw
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

/-! ### 2. Uniform compact image of `flatPlane` and tube ball inside `exp2Dom` -/

private lemma oldPlane_add_int_valid {g : G I} (j : Fin g.D.N) (b : Bool)
    {ε : ℝ} (hper : ∀ y : PlaneCoord, -ε < y 1 → oldPlane g j b (y + planeDir 0) = oldPlane g j b y)
    {y : PlaneCoord} (hy : -ε < y 1) (m : ℤ) :
    oldPlane g j b (y + (m : ℝ) • planeDir 0) = oldPlane g j b y := by
  have h1 : ∀ (r : ℝ) (z : PlaneCoord), (z + r • planeDir 0) 1 = z 1 := fun r z => by
    simp [planeDir, EuclideanSpace.single_apply]
  induction m using Int.induction_on with
  | hz => simp
  | hp n ih =>
    have hstep : y + (((n : ℤ) + 1 : ℤ) : ℝ) • planeDir 0 =
        (y + ((n : ℤ) : ℝ) • planeDir 0) + planeDir 0 := by
      push_cast; rw [add_smul, one_smul, add_assoc]
    rw [hstep, hper _ (by rw [h1]; exact hy), ih]
  | hn n ih =>
    have hstep : y + (((-(n : ℤ) : ℤ) : ℝ) • planeDir 0) =
        (y + (((-(n : ℤ) - 1 : ℤ) : ℝ) • planeDir 0)) + planeDir 0 := by
      push_cast; rw [sub_smul, one_smul]; abel
    have hprev := hper (y + (((-(n : ℤ) - 1 : ℤ) : ℝ) • planeDir 0)) (by rw [h1]; exact hy)
    rw [← hstep, ih] at hprev; exact hprev.symm

/-- Fixed compact set `K_x ⊆ expDom g (g.node j)` and radius `r_v > 0` such that
`K_x ×ˢ closedBall 0 r_v ⊆ exp2Dom g j` and `flatPlane g p j b y ∈ K_x` for all `p` near `0`. -/
theorem flatPlane_uniform_compact_ball {g : G I} (hg : g.Good) (j : Fin g.D.N) :
    ∃ (K_x : Set I.V) (r_v : ℝ), IsCompact K_x ∧ 0 < r_v ∧
      K_x ×ˢ Metric.closedBall (0 : I.R) r_v ⊆ exp2Dom g j ∧
      ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ (b : Bool), p.1 j = 0 ∨ b = true →
        ∀ y : PlaneCoord, valid (p.1 j) (y 1) → flatPlane g p j b y ∈ K_x := by
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  obtain ⟨ε₁, hε₁0, _, hsm₁, hper₁, C₁, hC₁0, hdec₁⟩ := oldPlane_smooth_and_decay g hg j true
  obtain ⟨ε₂, hε₂0, _, hsm₂, hper₂, C₂, hC₂0, hdec₂⟩ := oldPlane_smooth_and_decay g hg j false
  obtain ⟨r₀, hr₀_pos, hr₀_src, _⟩ := transportMat_smooth g hg j
  let ρ : ℝ := r₀ / 2
  have hρ_pos : 0 < ρ := half_pos hr₀_pos
  have hball_sub : Metric.closedBall (0 : I.V) ρ ⊆ expDom g (g.node j) := fun v hv =>
    hr₀_src v (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hv).trans_lt (half_lt_self hr₀_pos)))
  let C_old : ℝ := max C₁ C₂
  have hC_old0 : 0 ≤ C_old := le_trans hC₁0 (le_max_left _ _)
  let S₀ : ℝ := max 1 (Real.log ((C_old + 1) / ρ))
  have hS₀_exp : C_old * Real.exp (-S₀) ≤ ρ := by
    have hexp : Real.exp (-S₀) ≤ ρ / (C_old + 1) := by
      rw [Real.exp_neg]
      have h1 : (C_old + 1) / ρ ≤ Real.exp S₀ :=
        (Real.exp_log (by positivity)).symm.le.trans (Real.exp_le_exp.mpr (le_max_right _ _))
      simpa [inv_div] using inv_anti₀ (by positivity) h1
    calc C_old * Real.exp (-S₀) ≤ (C_old + 1) * (ρ / (C_old + 1)) := by gcongr; linarith
      _ = ρ := mul_div_cancel₀ ρ (by positivity)
  let K_rect : Set PlaneCoord := planeProdEquiv ⁻¹' (Icc 0 1 ×ˢ Icc 0 S₀)
  have hK_rect_cpt : IsCompact K_rect := by
    have hcont : Continuous planeProdEquiv.symm :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun i => by fin_cases i; exact continuous_fst; exact continuous_snd)
    have h := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := S₀))).image hcont
    convert h using 1; ext y; constructor
    · intro hy; exact ⟨planeProdEquiv y, hy, planeProdEquiv.symm_apply_apply y⟩
    · rintro ⟨q, hq, rfl⟩; simp only [K_rect, mem_preimage, planeProdEquiv.apply_symm_apply]; exact hq
  let K_x : Set I.V :=
    (oldPlane g j true '' K_rect) ∪ (oldPlane g j false '' K_rect) ∪ Metric.closedBall (0 : I.V) ρ
  have hK_x_cpt : IsCompact K_x :=
    ((hK_rect_cpt.image_of_continuousOn
      (hsm₁.continuousOn.mono fun y hy => by
        simp only [K_rect, mem_preimage, mem_prod, mem_Icc, planeProdEquiv_apply] at hy
        change -ε₁ < y 1; linarith [hy.2.1])).union
      (hK_rect_cpt.image_of_continuousOn
        (hsm₂.continuousOn.mono fun y hy => by
          simp only [K_rect, mem_preimage, mem_prod, mem_Icc, planeProdEquiv_apply] at hy
          change -ε₂ < y 1; linarith [hy.2.1]))).union
      (isCompact_closedBall (0 : I.V) ρ)
  have hK_x_sub : K_x ⊆ expDom g (g.node j) := by
    have hp0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hpre0 := (hg.2.2.2.2.1.2.2 0 hp0).2.2.2 j
    have hold_exp : ∀ (b : Bool) (y : PlaneCoord), 0 ≤ y 1 → oldPlane g j b y ∈ expDom g (g.node j) :=
      fun b y hy => by simpa [G.flat, oldPlane] using (hpre0.2 b y ⟨hy, Or.inl rfl⟩).2.1
    rintro x ((⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | hx)
    · exact hold_exp true y hy.2.1
    · exact hold_exp false y hy.2.1
    · exact hball_sub hx
  have hK0_sub : K_x ×ˢ ({(0 : I.R)} : Set I.R) ⊆ exp2Dom g j := by
    rintro ⟨x, v⟩ ⟨hx, hv⟩; rw [mem_singleton_iff] at hv; subst hv
    refine ⟨hK_x_sub hx, ?_⟩; simp only [_root_.map_zero]; exact (hg.2.2.2.1.2.2.2.2.2.1 _).1
  obtain ⟨δ_th, hδ_th0, hthick⟩ :=
    (hK_x_cpt.prod isCompact_singleton).exists_thickening_subset_open (exp2Dom_open hg j) hK0_sub
  refine ⟨K_x, δ_th / 2, hK_x_cpt, half_pos hδ_th0, ?_, ?_⟩
  · rintro ⟨x, v⟩ ⟨hx, hv⟩
    refine hthick (Metric.mem_thickening_iff.mpr ⟨(x, 0), ⟨hx, rfl⟩, ?_⟩)
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact (Metric.mem_closedBall.mp hv).trans_lt (half_lt_self hδ_th0)
  have hΩ_nhds : ∀ᶠ p in 𝓝 (0 : g.D.P), p ∈ g.D.Ω :=
    hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1.mem_nhds hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsmall_nhds : ∀ᶠ p in 𝓝 (0 : g.D.P), ‖p.1 j‖ < Real.exp (-6 * (S₀ + 1)) := by
    have hcont : Continuous (fun p : g.D.P => ‖p.1 j‖) := ((continuous_apply j).comp continuous_fst).norm
    exact (isOpen_lt hcont continuous_const).mem_nhds (by change ‖(0 : ℂ)‖ < _; rw [norm_zero]; exact Real.exp_pos _)
  filter_upwards [hΩ_nhds, hsmall_nhds] with p hp hsmall b hb y hval
  have hold_in_K : ∀ (b' : Bool) (z : PlaneCoord), 0 ≤ z 1 → oldPlane g j b' z ∈ K_x := by
    intro b' z hz
    by_cases hzS : z 1 ≤ S₀
    · let m : ℤ := -⌊z 0⌋
      let z' : PlaneCoord := z + (m : ℝ) • planeDir 0
      have hz'_rect : z' ∈ K_rect := by
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · change 0 ≤ (z + (m : ℝ) • planeDir 0) 0
          simp only [planeDir, EuclideanSpace.single_apply, PiLp.add_apply, PiLp.smul_apply,
            ↓reduceIte, smul_eq_mul, mul_one, m, Int.cast_neg]; linarith [Int.floor_le (z 0)]
        · change (z + (m : ℝ) • planeDir 0) 0 ≤ 1
          simp only [planeDir, EuclideanSpace.single_apply, PiLp.add_apply, PiLp.smul_apply,
            ↓reduceIte, smul_eq_mul, mul_one, m, Int.cast_neg]; linarith [Int.lt_floor_add_one (z 0)]
        · change 0 ≤ (z + (m : ℝ) • planeDir 0) 1
          simp only [planeDir, EuclideanSpace.single_apply, PiLp.add_apply, PiLp.smul_apply]; norm_num; exact hz
        · change (z + (m : ℝ) • planeDir 0) 1 ≤ S₀
          simp only [planeDir, EuclideanSpace.single_apply, PiLp.add_apply, PiLp.smul_apply]; norm_num; exact hzS
      cases b'
      · rw [← oldPlane_add_int_valid j false hper₂ (by linarith) m]; exact Or.inl (Or.inr ⟨z', hz'_rect, rfl⟩)
      · rw [← oldPlane_add_int_valid j true hper₁ (by linarith) m]; exact Or.inl (Or.inl ⟨z', hz'_rect, rfl⟩)
    · push_neg at hzS
      refine Or.inr (Metric.mem_closedBall.mpr ?_); rw [dist_zero_right]
      have h1 : ‖oldPlane g j b' z‖ ≤ C_old * Real.exp (-z 1) := by
        cases b'
        · exact (hdec₂ z hz).1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
        · exact (hdec₁ z hz).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      exact h1.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC_old0).trans hS₀_exp)
  by_cases ha : p.1 j = 0
  · have heq : flatPlane g p j b y = oldPlane g j b y := by simp [flatPlane, G.flat, ha, oldPlane]
    rw [heq]; exact hold_in_K b y hval.1
  · have hbt : b = true := hb.resolve_left ha; subst hbt
    have hS : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
    have hS_ge : S₀ + 1 ≤ length (p.1 j) := by
      have hlog : Real.log ‖p.1 j‖ ≤ -6 * (S₀ + 1) := by
        have := Real.log_le_log (norm_pos_iff.mpr ha) hsmall.le; rwa [Real.log_exp] at this
      dsimp only [length]; linarith
    have hy_hi : y 1 ≤ 6 * length (p.1 j) := hval.2.resolve_left ha
    by_cases hmid : y 1 ≤ 3 * length (p.1 j)
    · have hfl : flatPlane g p j true y = g.blend.χ (length (p.1 j) - y 1) • oldPlane g j true y :=
        flat_window ha true (show (y 1, y 0).1 ≤ 5 * length (p.1 j) by linarith)
      rw [hfl]
      by_cases hyS : y 1 ≤ S₀
      · rw [g.blend.one_of_one_le _ (by linarith), one_smul]; exact hold_in_K true y hval.1
      · push_neg at hyS
        refine Or.inr (Metric.mem_closedBall.mpr ?_)
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (g.blend.nonneg _)]
        exact ((mul_le_of_le_one_left (norm_nonneg _) (g.blend.le_one _)).trans
          ((hdec₁ y hval.1).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))).trans
          ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC_old0).trans hS₀_exp)
    · push_neg at hmid
      have hs := flat_seam (g := g) ha hS true (y 1, y 0)
      have hq : bubbleSeamPoint (length (p.1 j)) (twist (p.1 j)) (y 1, y 0) =
          ((seam (p.1 j) y) 1, (seam (p.1 j) y) 0) := by
        rw [seam_apply_one_pf, seam_apply_zero_pf]; rfl
      have hfl : flatPlane g p j true y =
          g.blend.χ (length (p.1 j) - (seam (p.1 j) y) 1) • oldPlane g j false (seam (p.1 j) y) := by
        change g.flat p j true (y 1, y 0) = _
        have h5' : (seam (p.1 j) y) 1 ≤ 5 * length (p.1 j) := by rw [seam_apply_one_pf]; linarith
        rw [← hs, hq, flat_window ha (!true) h5']; rfl
      rw [hfl]
      have hsy0 : 0 ≤ (seam (p.1 j) y) 1 := by rw [seam_apply_one_pf]; linarith
      by_cases hyS : (seam (p.1 j) y) 1 ≤ S₀
      · rw [g.blend.one_of_one_le _ (by linarith), one_smul]
        exact hold_in_K false (seam (p.1 j) y) hsy0
      · push_neg at hyS
        refine Or.inr (Metric.mem_closedBall.mpr ?_)
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (g.blend.nonneg _)]
        exact ((mul_le_of_le_one_left (norm_nonneg _) (g.blend.le_one _)).trans
          ((hdec₂ (seam (p.1 j) y) hsy0).1.trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))).trans
          ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC_old0).trans hS₀_exp)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Lip
