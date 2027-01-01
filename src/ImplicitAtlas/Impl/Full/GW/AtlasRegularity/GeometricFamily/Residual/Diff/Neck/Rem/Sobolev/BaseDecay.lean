import Mathlib
import ImplicitAtlas.Specs.Full.GW.AtlasFamilyNeck
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist.FlatAndField
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.HalfNeckPrep

/-!
# Uniform-in-`p` Base Map Decay and Neck Collar Geometry (`BaseDecay`)

Provides:
1. `neckKind_strip_eq_interior` and `flatPlane_contDiffOn_strip`.
2. `flatPlane_uniform_decay`: a single uniform constant `C > 0` (independent of `p ∈ g.D.Ω`)
   such that `‖partialWord w (flatPlane g p j b) y‖ ≤ C * exp (-(neckKind g p j).region.distance y)`
   for all `y ∈ (neckKind g p j).region.strip` and `w.length ≤ g.D.k`.
3. `exp_neg_two_one_sub_delta_bound`: uniform integrability and integral bound for
   `exp (-2 * (1 - g.D.δ) * r.distance y)` over `r.period`.
4. `collar_set_measure_le`: uniform measure and unit-integral bound `≤ 2 * S₀` for the collar
   `{y ∈ r.period | r.distance y ≤ S₀}`.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Neck
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.NeckGeom
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
open Set MeasureTheory Filter
open scoped Topology ContDiff Classical

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Sobolev

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4000

variable {I : Context}

lemma neckKind_strip_eq_interior (g : G I) (p : g.D.P) (j : Fin g.D.N) :
    (neckKind g p j).region.strip = AtlasFamilyNeck.interior (p.1 j) := by
  by_cases ha : p.1 j = 0
  · ext y; simp [neckKind, ha, PieceKind.region, CylinderRegion.strip, AtlasFamilyNeck.interior]
  · ext y; simp [neckKind, ha, PieceKind.region, CylinderRegion.strip, AtlasFamilyNeck.interior]

lemma flatPlane_contDiffOn_strip {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (b : Bool) (hb : p.1 j = 0 ∨ b = true) :
    ContDiffOn ℝ ∞ (flatPlane g p j b) (neckKind g p j).region.strip := by
  obtain ⟨ε, hε0, _, hsm, _⟩ := flatPlane_smooth_and_decay hg hp j b hb
  refine hsm.mono fun y hy => ?_
  by_cases ha : p.1 j = 0
  · have hy1 : 0 < y 1 := by simpa [neckKind, ha, PieceKind.region, CylinderRegion.strip] using hy
    exact ⟨by linarith, Or.inl ha⟩
  · have hy1 : 0 < y 1 ∧ y 1 < 6 * length (p.1 j) := by
      simpa [neckKind, ha, PieceKind.region, CylinderRegion.strip] using hy
    exact ⟨by linarith [hy1.1], Or.inr (by linarith [hy1.2])⟩

/-- Composition with `seam a` negates each derivative step (`‖partialWord w (f ∘ seam a)‖ = ‖partialWord w f (seam a)‖`). -/
private lemma partialWord_comp_seam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℂ) {U : Set PlaneCoord} (hU : IsOpen U) {f : PlaneCoord → E}
    (hf : ContDiffOn ℝ ∞ f U) :
    ∀ (w : List (Fin 2)) (y : PlaneCoord), seam a y ∈ U →
      partialWord w (fun z => f (seam a z)) y =
        ((-1 : ℝ) ^ w.length) • partialWord w f (seam a y)
  | [], y, _ => by simp [partialWord]
  | d :: w, y, hy => by
    have hseam_eq : seam a = fun z => (!₂[twist a, 6 * length a] : PlaneCoord) - z :=
      funext (Fibres.Insert.seam_eq_sub a)
    have hseam_cont : Continuous (seam a) := by
      rw [hseam_eq]; exact continuous_const.sub continuous_id
    have hpre_open : IsOpen (seam a ⁻¹' U) := hU.preimage hseam_cont
    have hev : partialWord w (fun z => f (seam a z)) =ᶠ[𝓝 y]
        fun z => ((-1 : ℝ) ^ w.length) • partialWord w f (seam a z) := by
      filter_upwards [hpre_open.mem_nhds hy] with z hz
      exact partialWord_comp_seam a hU hf w z hz
    have hd_f : DifferentiableAt ℝ (partialWord w f) (seam a y) :=
      ((partialWord_contDiffOn_open hU hf w).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    have hseam_deriv : HasFDerivAt (seam a) (-ContinuousLinearMap.id ℝ PlaneCoord) y := by
      rw [hseam_eq]
      simpa using (hasFDerivAt_const (𝕜 := ℝ) (!₂[twist a, 6 * length a] : PlaneCoord) y).sub
        (hasFDerivAt_id (𝕜 := ℝ) y)
    have hcomp : HasFDerivAt (fun z => ((-1 : ℝ) ^ w.length) • partialWord w f (seam a z))
        (((-1 : ℝ) ^ w.length) • ((fderiv ℝ (partialWord w f) (seam a y)).comp
          (-ContinuousLinearMap.id ℝ PlaneCoord))) y :=
      (hd_f.hasFDerivAt.comp y hseam_deriv).const_smul ((-1 : ℝ) ^ w.length)
    change fderiv ℝ (partialWord w (fun z => f (seam a z))) y (planeDir d) = _
    rw [hev.fderiv_eq, hcomp.fderiv]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.neg_apply, ContinuousLinearMap.id_apply, map_neg, smul_neg,
      List.length_cons, pow_succ, mul_neg, mul_one, neg_smul, partialWord]

/-- Uniform-in-`p` exponential decay of `flatPlane g p j b` and its derivatives up to order `g.D.k`. -/
theorem flatPlane_uniform_decay (g : G I) (hg : g.Good) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ g.D.Ω, ∀ j : Fin g.D.N, ∀ b : Bool,
      (p.1 j = 0 ∨ b = true) →
      ∀ y ∈ (neckKind g p j).region.strip, ∀ w : List (Fin 2), w.length ≤ g.D.k →
        ‖partialWord w (flatPlane g p j b) y‖ ≤
          C * Real.exp (-(neckKind g p j).region.distance y) := by
  obtain ⟨Cχ, hCχ_nn, hCχ_bdd⟩ := pregluingCutoff_iteratedDeriv_bound g.blend g.D.k
  have hold_all : ∀ j : Fin g.D.N, ∀ b : Bool,
      ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧
        ContDiffOn ℝ ∞ (oldPlane g j b) {y : PlaneCoord | -ε < y 1} ∧
        ∀ y : PlaneCoord, 0 ≤ y 1 →
          ‖oldPlane g j b y‖ ≤ C * Real.exp (-y 1) ∧
          ∀ w : List (Fin 2), 1 ≤ w.length → w.length ≤ g.D.k →
            ‖partialWord w (oldPlane g j b) y‖ ≤ C * Real.exp (-y 1) := by
    intro j b
    obtain ⟨ε, hε0, _, hsm, _, C, hC0, hdec⟩ := oldPlane_smooth_and_decay g hg j b
    exact ⟨ε, C, hε0, hC0, hsm, hdec⟩
  choose εold Cold hεold_pos hCold_nn hold_sm hold_dec using hold_all
  let Cmax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun b : Bool =>
    ∑ j : Fin g.D.N, Cold j b
  have hCold_le : ∀ j b, Cold j b ≤ Cmax := fun j b =>
    (Finset.single_le_sum (fun j' _ => hCold_nn j' b) (Finset.mem_univ j)).trans
      (Finset.le_sup' (f := fun b' : Bool => ∑ j' : Fin g.D.N, Cold j' b') (Finset.mem_univ b))
  have hCmax_nn : 0 ≤ Cmax := by
    calc (0 : ℝ) ≤ ∑ j : Fin g.D.N, Cold j true := Finset.sum_nonneg fun j _ => hCold_nn j true
      _ ≤ Cmax := Finset.le_sup' (f := fun b' : Bool => ∑ j' : Fin g.D.N, Cold j' b')
          (Finset.mem_univ true)
  let C : ℝ := max 1 (max Cmax ((2 : ℝ) ^ g.D.k * Cχ * Cmax))
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hflatLeft_bd : ∀ j b (S : ℝ), 4 < S → ∀ y : PlaneCoord, 0 < y 1 → y 1 < 5 * S →
      ∀ w : List (Fin 2), w.length ≤ g.D.k →
        ‖partialWord w (flatLeft g j b S) y‖ ≤ C * Real.exp (-y 1) := by
    intro j b S hS y hy0 hy5 w hw
    let U₁ : Set PlaneCoord := {z | -εold j b < z 1 ∧ z 1 < 5 * S}
    have hU₁_open : IsOpen U₁ :=
      (isOpen_lt continuous_const coord1_cont).inter (isOpen_lt coord1_cont continuous_const)
    have hyU₁ : y ∈ U₁ := ⟨by linarith [hεold_pos j b], hy5⟩
    have hχ_cd : ContDiffOn ℝ ∞ (fun z : PlaneCoord => g.blend.χ (S - z 1)) U₁ :=
      (g.blend.smooth.comp (contDiff_const.sub
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff)).contDiffOn
    have hsm := norm_partialWord_smul_le hU₁_open hχ_cd
      ((hold_sm j b).mono fun z hz => hz.1) (w := w) hyU₁ hCχ_nn
      (mul_nonneg (hCold_nn j b) (Real.exp_pos _).le)
      (fun u hu => by
        have := partialWord_comp_coord1_bound g.blend.smooth hCχ_nn hCχ_bdd S (-1)
          (by norm_num) (hu.trans hw) y
        simpa [sub_eq_add_neg] using this)
      (fun u hu => by
        cases u with
        | nil => exact (hold_dec j b y hy0.le).1
        | cons d u' => exact (hold_dec j b y hy0.le).2 (d :: u') (by simp) (hu.trans hw))
    have hlen : ((leibnizTerms w).length : ℝ) ≤ (2 : ℝ) ^ g.D.k := by
      rw [leibnizTerms_length, Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) hw
    calc ‖partialWord w (flatLeft g j b S) y‖
        ≤ ((leibnizTerms w).length : ℝ) * Cχ * (Cold j b * Real.exp (-y 1)) := hsm
      _ ≤ (2 : ℝ) ^ g.D.k * Cχ * (Cmax * Real.exp (-y 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hlen hCχ_nn)
            (mul_le_mul_of_nonneg_right (hCold_le j b) (Real.exp_pos _).le)
            (mul_nonneg (hCold_nn j b) (Real.exp_pos _).le) (by positivity)
      _ = ((2 : ℝ) ^ g.D.k * Cχ * Cmax) * Real.exp (-y 1) := by ring
      _ ≤ C * Real.exp (-y 1) :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le
  refine ⟨C, hC_pos, fun p hp j b hb y hy w hw => ?_⟩
  by_cases ha : p.1 j = 0
  · have hy1 : 0 < y 1 := by simpa [neckKind, ha, PieceKind.region, CylinderRegion.strip] using hy
    have hd : (neckKind g p j).region.distance y = y 1 := by
      simp [neckKind, ha, PieceKind.region, CylinderRegion.distance]
    have hfeq : flatPlane g p j b = oldPlane g j b := by
      funext z; simp [flatPlane, G.flat, ha, oldPlane]
    rw [hd, hfeq]
    have h1 : ‖partialWord w (oldPlane g j b) y‖ ≤ Cold j b * Real.exp (-y 1) := by
      cases w with
      | nil => exact (hold_dec j b y hy1.le).1
      | cons d w' => exact (hold_dec j b y hy1.le).2 (d :: w') (by simp) hw
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((hCold_le j b).trans ((le_max_left _ _).trans (le_max_right _ _))) (Real.exp_pos _).le)
  · have hbt : b = true := hb.resolve_left ha
    subst hbt
    have hS : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
    have hy_strip : 0 < y 1 ∧ y 1 < 6 * length (p.1 j) := by
      simpa [neckKind, ha, PieceKind.region, CylinderRegion.strip] using hy
    have hd : (neckKind g p j).region.distance y = min (y 1) (6 * length (p.1 j) - y 1) := by
      simp [neckKind, ha, PieceKind.region, CylinderRegion.distance]
    rw [hd]
    by_cases hmid : y 1 ≤ 3 * length (p.1 j)
    · have hmin : min (y 1) (6 * length (p.1 j) - y 1) = y 1 := min_eq_left (by linarith)
      rw [hmin]
      have hU_open : IsOpen {z : PlaneCoord | 0 < z 1 ∧ z 1 < 5 * length (p.1 j)} :=
        (isOpen_lt continuous_const coord1_cont).inter (isOpen_lt coord1_cont continuous_const)
      have hev : flatPlane g p j true =ᶠ[𝓝 y] flatLeft g j true (length (p.1 j)) := by
        filter_upwards [hU_open.mem_nhds ⟨hy_strip.1, by linarith⟩] with z hz
        exact flat_window ha true (show (z 1, z 0).1 ≤ 5 * length (p.1 j) from hz.2.le)
      rw [(Small.partialWord_eventuallyEq hev w).eq_of_nhds]
      exact hflatLeft_bd j true (length (p.1 j)) hS y hy_strip.1 (by linarith) w hw
    · push_neg at hmid
      have hmin : min (y 1) (6 * length (p.1 j) - y 1) = 6 * length (p.1 j) - y 1 :=
        min_eq_right (by linarith)
      rw [hmin]
      have hU_open : IsOpen {z : PlaneCoord | length (p.1 j) < z 1 ∧ z 1 < 6 * length (p.1 j)} :=
        (isOpen_lt continuous_const coord1_cont).inter (isOpen_lt coord1_cont continuous_const)
      have hev : flatPlane g p j true =ᶠ[𝓝 y]
          fun z => flatLeft g j false (length (p.1 j)) (seam (p.1 j) z) := by
        filter_upwards [hU_open.mem_nhds ⟨by linarith, hy_strip.2⟩] with z hz
        have hs := Fibres.Insert.flat_seam (g := g) ha hS true (z 1, z 0)
        have hq : bubbleSeamPoint (length (p.1 j)) (twist (p.1 j)) (z 1, z 0) =
            ((seam (p.1 j) z) 1, (seam (p.1 j) z) 0) := by
          rw [seam_apply_one_pf, seam_apply_zero_pf]; rfl
        have h5' : (seam (p.1 j) z) 1 ≤ 5 * length (p.1 j) := by
          rw [seam_apply_one_pf]; linarith [hz.1]
        change g.flat p j true (z 1, z 0) = _
        rw [← hs, hq, flat_window ha (!true) h5']; rfl
      rw [(Small.partialWord_eventuallyEq hev w).eq_of_nhds]
      let U₂ : Set PlaneCoord := {z | -εold j false < z 1 ∧ z 1 < 5 * length (p.1 j)}
      have hU₂_open : IsOpen U₂ :=
        (isOpen_lt continuous_const coord1_cont).inter (isOpen_lt coord1_cont continuous_const)
      have hsm_fl : ContDiffOn ℝ ∞ (flatLeft g j false (length (p.1 j))) U₂ :=
        (g.blend.smooth.comp (contDiff_const.sub
          (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff)).contDiffOn.smul
          ((hold_sm j false).mono fun z hz => hz.1)
      have hsy_1 : (seam (p.1 j) y) 1 = 6 * length (p.1 j) - y 1 := seam_apply_one_pf (p.1 j) y
      have hsy_mem : seam (p.1 j) y ∈ U₂ := ⟨by linarith [hεold_pos j false, hy_strip.2], by linarith⟩
      rw [partialWord_comp_seam (p.1 j) hU₂_open hsm_fl w y hsy_mem, norm_smul, Real.norm_eq_abs,
        abs_pow, abs_neg, abs_one, one_pow, one_mul, ← hsy_1]
      exact hflatLeft_bd j false (length (p.1 j)) hS (seam (p.1 j) y)
        (by linarith [hy_strip.2]) (by linarith) w hw

/-- Explicit `SFinite` instance for Lebesgue measure on `ℝ` (avoids slow typeclass search). -/
private theorem realVolume_sFinite : SFinite (volume : Measure ℝ) := by
  have hsf : SigmaFinite (volume : Measure ℝ) :=
    ⟨⟨{ set := fun n : ℕ => Icc (-(n : ℝ)) (n : ℝ)
        set_mem := fun _ => trivial
        finite := fun n => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
        spanning := iUnion_eq_univ_iff.mpr fun x =>
          ⟨⌈|x|⌉₊, by
            have h := Nat.le_ceil |x|
            exact ⟨by linarith [neg_abs_le x], (le_abs_self x).trans h⟩⟩ }⟩⟩
  exact @MeasureTheory.instSFiniteOfSigmaFinite ℝ _ volume hsf

/-- Measure bound on the horizontal strip `[0, 1) × [a, b]` in `PlaneCoord`. -/
lemma volume_period_finite_eq {a b : ℝ} (_hab : a ≤ b) :
    volume (CylinderRegion.finite a b).period = ENNReal.ofReal (b - a) := by
  haveI : SFinite (volume : Measure ℝ) := realVolume_sFinite
  have hpre : (CylinderRegion.finite a b).period = planeProdEquiv ⁻¹' (Ico (0 : ℝ) 1 ×ˢ Icc a b) := by
    ext y; simp only [CylinderRegion.period, mem_preimage, mem_prod, mem_Ico, mem_Icc,
      mem_setOf_eq, planeProdEquiv_apply]; tauto
  have hprod : (volume : Measure (ℝ × ℝ)) (Ico (0 : ℝ) 1 ×ˢ Icc a b) =
      (volume : Measure ℝ) (Ico (0 : ℝ) 1) * (volume : Measure ℝ) (Icc a b) := by
    rw [Measure.volume_eq_prod]
    exact @Measure.prod_prod ℝ ℝ _ _ (volume : Measure ℝ) (volume : Measure ℝ)
      realVolume_sFinite (Ico (0 : ℝ) 1) (Icc a b)
  rw [hpre, planeProdEquiv_mp.measure_preimage
    (measurableSet_Ico.prod measurableSet_Icc).nullMeasurableSet, hprod,
    Real.volume_Ico, Real.volume_Icc]
  simp

/-- Uniform integrability and integral bound for `exp (-2 * (1 - δ) * r.distance y)` on `r.period`. -/
theorem exp_neg_two_one_sub_delta_bound (g : G I) (hg : g.Good) :
    ∃ I₀ : ℝ, 0 < I₀ ∧ ∀ p ∈ g.D.Ω, ∀ j : Fin g.D.N,
      IntegrableOn (fun y : PlaneCoord =>
          Real.exp (-2 * (1 - g.D.δ) * (neckKind g p j).region.distance y))
        (neckKind g p j).region.period volume ∧
      (∫ y in (neckKind g p j).region.period,
          Real.exp (-2 * (1 - g.D.δ) * (neckKind g p j).region.distance y)) ≤ I₀ := by
  have hδ1 : g.D.δ < 1 := hg.1.2.2.2.2.2.2.2.2.2.2.1
  let P0 := (CylinderRegion.positive 0).period
  have hint0 : IntegrableOn (fun y : PlaneCoord => Real.exp (-2 * (1 - g.D.δ) * y 1)) P0 volume :=
    integrableOn_exp_period hδ1
  let Ibase : ℝ := ∫ y in P0, Real.exp (-2 * (1 - g.D.δ) * y 1)
  have hIbase_nn : 0 ≤ Ibase := integral_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨2 * Ibase + 1, by linarith, fun p hp j => ?_⟩
  by_cases ha : p.1 j = 0
  · simp only [neckKind, ha, ↓reduceIte, PieceKind.region, CylinderRegion.distance, sub_zero]
    exact ⟨hint0, by dsimp only [Ibase]; linarith⟩
  · have hS : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
    let S := length (p.1 j)
    let r := (neckKind g p j).region
    have hr_eq : r = CylinderRegion.finite 0 (6 * S) := by simp [r, neckKind, ha, PieceKind.region, S]
    have hcont : Continuous (fun y : PlaneCoord => Real.exp (-2 * (1 - g.D.δ) * r.distance y)) :=
      Real.continuous_exp.comp (continuous_const.mul r.continuous_distance)
    have hK_cpt : IsCompact (planeProdEquiv ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc 0 (6 * S))) := by
      have hcont_symm : Continuous planeProdEquiv.symm :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
          (continuous_pi fun i => by fin_cases i; exact continuous_fst; exact continuous_snd)
      have h := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := 6 * S))).image hcont_symm
      convert h using 1; ext y; constructor
      · intro hy; exact ⟨planeProdEquiv y, hy, planeProdEquiv.symm_apply_apply y⟩
      · rintro ⟨q, hq, rfl⟩; simp only [mem_preimage, planeProdEquiv.apply_symm_apply]; exact hq
    have hper_sub : r.period ⊆ planeProdEquiv ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc 0 (6 * S)) := by
      rw [hr_eq]; intro y hy; exact ⟨⟨hy.1, hy.2.1.le⟩, hy.2.2⟩
    have hint : IntegrableOn (fun y : PlaneCoord => Real.exp (-2 * (1 - g.D.δ) * r.distance y))
        r.period volume := by
      haveI : T2Space PlaneCoord := ⟨fun x y hxy => by
        refine ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
          Metric.isOpen_ball, Metric.isOpen_ball,
          Metric.mem_ball_self (half_pos (dist_pos.mpr hxy)),
          Metric.mem_ball_self (half_pos (dist_pos.mpr hxy)),
          Set.disjoint_left.mpr fun z hzx hzy => ?_⟩
        rw [Metric.mem_ball] at hzx hzy
        linarith [dist_triangle x z y, dist_comm z x]⟩
      exact (hcont.continuousOn.integrableOn_compact hK_cpt).mono_set hper_sub
    refine ⟨hint, ?_⟩
    let PL := (CylinderRegion.finite 0 (3 * S)).period
    let PR := (CylinderRegion.finite (3 * S) (6 * S)).period
    let PR' : Set PlaneCoord := {y ∈ r.period | 3 * S < y 1}
    have hPL_sub : PL ⊆ r.period := by
      rw [hr_eq]; intro y hy; exact ⟨hy.1, hy.2.1, hy.2.2.1, by linarith [hy.2.2.2]⟩
    have hPR'_sub_PR : PR' ⊆ PR := fun y hy => by
      have h1 : y ∈ (CylinderRegion.finite 0 (6 * S)).period := hr_eq ▸ hy.1
      exact ⟨h1.1, h1.2.1, le_of_lt hy.2, h1.2.2.2⟩
    have hPR_sub : PR ⊆ r.period := by
      rw [hr_eq]; intro y hy; exact ⟨hy.1, hy.2.1, by linarith [hy.2.2.1], hy.2.2.2⟩
    have hunion : r.period = PL ∪ PR' := by
      rw [hr_eq]; ext y; simp only [CylinderRegion.period, PL, PR', mem_union, mem_setOf_eq, hr_eq]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        by_cases h : y 1 ≤ 3 * S
        · exact Or.inl ⟨h1, h2, h3, h⟩
        · exact Or.inr ⟨⟨h1, h2, h3, h4⟩, lt_of_not_ge h⟩
      · rintro (⟨h1, h2, h3, h4⟩ | ⟨⟨h1, h2, h3, h4⟩, _⟩) <;> exact ⟨h1, h2, by linarith, by linarith⟩
    have hdisj : Disjoint PL PR' := Set.disjoint_left.mpr fun y hL hR => not_lt_of_ge hL.2.2.2 hR.2
    have hPR'_meas : MeasurableSet PR' :=
      (hr_eq ▸ measurableSet_period_finite 0 (6 * S)).inter
        (isOpen_lt continuous_const coord1_cont).measurableSet
    have hint_union : (∫ y in r.period, Real.exp (-2 * (1 - g.D.δ) * r.distance y)) ≤
        (∫ y in PL, Real.exp (-2 * (1 - g.D.δ) * r.distance y)) +
        (∫ y in PR, Real.exp (-2 * (1 - g.D.δ) * r.distance y)) := by
      rw [hunion, setIntegral_union hdisj hPR'_meas
        (hint.mono_set hPL_sub) (hint.mono_set (hPR'_sub_PR.trans hPR_sub))]
      refine add_le_add_left ?_ _
      exact setIntegral_mono_set (hint.mono_set hPR_sub)
        (Eventually.of_forall fun _ => (Real.exp_pos _).le)
        (Eventually.of_forall hPR'_sub_PR)
    have hL_le : (∫ y in PL, Real.exp (-2 * (1 - g.D.δ) * r.distance y)) ≤ Ibase := by
      have hPL_P0 : PL ⊆ P0 := fun y hy => ⟨hy.1, hy.2.1, hy.2.2.1⟩
      have heqL : ∫ y in PL, Real.exp (-2 * (1 - g.D.δ) * r.distance y) =
          ∫ y in PL, Real.exp (-2 * (1 - g.D.δ) * y 1) := by
        refine setIntegral_congr_fun (measurableSet_period_finite 0 (3 * S)) fun y hy => ?_
        have hd : r.distance y = y 1 := by
          rw [hr_eq]; simp [CylinderRegion.distance]; linarith [hy.2.2.2]
        rw [hd]
      rw [heqL]
      exact setIntegral_mono_set hint0 (Eventually.of_forall fun _ => (Real.exp_pos _).le)
        (Eventually.of_forall hPL_P0)
    have hR_le : (∫ y in PR, Real.exp (-2 * (1 - g.D.δ) * r.distance y)) ≤ Ibase := by
      have heqR : ∫ y in PR, Real.exp (-2 * (1 - g.D.δ) * r.distance y) =
          ∫ y in PR, Real.exp (-2 * (1 - g.D.δ) * (6 * S - y 1)) := by
        refine setIntegral_congr_fun (measurableSet_period_finite (3 * S) (6 * S)) fun y hy => ?_
        have hd : r.distance y = 6 * S - y 1 := by
          rw [hr_eq]; simp [CylinderRegion.distance]; linarith [hy.2.2.1]
        rw [hd]
      rw [heqR]
      have hper : ∀ y : PlaneCoord,
          Real.exp (-2 * (1 - g.D.δ) * (y + planeDir 0) 1) = Real.exp (-2 * (1 - g.D.δ) * y 1) := by
        intro y; simp [planeDir, EuclideanSpace.single_apply]
      have href := integrableOn_and_integral_reflect (g := fun y : PlaneCoord =>
        Real.exp (-2 * (1 - g.D.δ) * y 1)) (S := S) (θ := 0) hper
        (hint0.mono_set fun y hy => ⟨hy.1, hy.2.1, hy.2.2.1⟩)
      have harg : ∀ y : PlaneCoord, (plane (6 * S) 0 - y) 1 = 6 * S - y 1 := fun y => by
        simp [plane]
      have heq_ref : (∫ y in PR, Real.exp (-2 * (1 - g.D.δ) * (6 * S - y 1))) =
          ∫ y in PL, Real.exp (-2 * (1 - g.D.δ) * y 1) := by
        simpa [PR, PL, harg] using href.2
      rw [heq_ref]
      exact setIntegral_mono_set hint0 (Eventually.of_forall fun _ => (Real.exp_pos _).le)
        (Eventually.of_forall fun y hy => ⟨hy.1, hy.2.1, hy.2.2.1⟩)
    linarith

/-- Uniform measure and unit-integral bound on the collar `{y ∈ r.period | r.distance y ≤ S₀}`. -/
theorem collar_set_measure_le (g : G I) (p : g.D.P) (j : Fin g.D.N) {S₀ : ℝ} (hS₀ : 0 ≤ S₀) :
    let r := (neckKind g p j).region
    let E₁ : Set PlaneCoord := {y ∈ r.period | r.distance y ≤ S₀}
    MeasurableSet E₁ ∧
    IntegrableOn (fun _ : PlaneCoord => (1 : ℝ)) E₁ volume ∧
    (∫ _ in E₁, (1 : ℝ)) ≤ 2 * S₀ := by
  dsimp only
  let r := (neckKind g p j).region
  let E₁ : Set PlaneCoord := {y ∈ r.period | r.distance y ≤ S₀}
  have hper_meas : MeasurableSet r.period := by
    by_cases ha : p.1 j = 0
    · simpa [r, neckKind, ha, PieceKind.region] using measurableSet_period_pos 0
    · simpa [r, neckKind, ha, PieceKind.region] using measurableSet_period_finite 0 (6 * length (p.1 j))
  have hE₁_meas : MeasurableSet E₁ :=
    hper_meas.inter (isClosed_le r.continuous_distance continuous_const).measurableSet
  have hvol_le : volume E₁ ≤ ENNReal.ofReal (2 * S₀) := by
    by_cases ha : p.1 j = 0
    · have hsub : E₁ ⊆ (CylinderRegion.finite 0 S₀).period := by
        intro y hy
        have h1 : y ∈ (CylinderRegion.positive 0).period := by
          simpa [r, neckKind, ha, PieceKind.region] using hy.1
        have h2 : y 1 ≤ S₀ := by
          simpa [r, neckKind, ha, PieceKind.region, CylinderRegion.distance] using hy.2
        exact ⟨h1.1, h1.2.1, h1.2.2, h2⟩
      calc volume E₁ ≤ volume (CylinderRegion.finite 0 S₀).period := measure_mono hsub
        _ = ENNReal.ofReal (S₀ - 0) := volume_period_finite_eq hS₀
        _ ≤ ENNReal.ofReal (2 * S₀) := ENNReal.ofReal_le_ofReal (by linarith)
    · let S := length (p.1 j)
      have hsub : E₁ ⊆ (CylinderRegion.finite 0 S₀).period ∪
          (CylinderRegion.finite (6 * S - S₀) (6 * S)).period := by
        intro y hy
        have h1 : y ∈ (CylinderRegion.finite 0 (6 * S)).period := by
          simpa [r, neckKind, ha, PieceKind.region, S] using hy.1
        have h2 : min (y 1) (6 * S - y 1) ≤ S₀ := by
          simpa [r, neckKind, ha, PieceKind.region, CylinderRegion.distance, S] using hy.2
        rcases min_le_iff.mp h2 with hL | hR
        · exact Or.inl ⟨h1.1, h1.2.1, h1.2.2.1, hL⟩
        · exact Or.inr ⟨h1.1, h1.2.1, by linarith, h1.2.2.2⟩
      calc volume E₁
          ≤ volume ((CylinderRegion.finite 0 S₀).period ∪
              (CylinderRegion.finite (6 * S - S₀) (6 * S)).period) := measure_mono hsub
        _ ≤ volume (CylinderRegion.finite 0 S₀).period +
            volume (CylinderRegion.finite (6 * S - S₀) (6 * S)).period := measure_union_le _ _
        _ = ENNReal.ofReal (S₀ - 0) + ENNReal.ofReal (6 * S - (6 * S - S₀)) := by
            rw [volume_period_finite_eq hS₀, volume_period_finite_eq (by linarith)]
        _ = ENNReal.ofReal (2 * S₀) := by
            rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
  have hfin : volume E₁ < ⊤ := hvol_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hE₁_meas, integrableOn_const.mpr (Or.inr hfin), ?_⟩
  rw [setIntegral_const, smul_eq_mul, mul_one]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le).trans_eq
    (ENNReal.toReal_ofReal (by linarith))

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Sobolev
