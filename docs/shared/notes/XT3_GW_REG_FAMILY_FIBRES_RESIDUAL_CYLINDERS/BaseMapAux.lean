import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders.NodeModel
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders.SobolevComp
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover.Covers
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.Geometry
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.WeightedSplit

/-!
# Auxiliary Lemmas for Base Preglued Map Data

Provides common helpers used for both infinite ends and finite necks:
- Compact boxes and weighted exponential integrability on `CylinderRegion.period`,
- Collar identity `g.u p (g.c.endPt p j b y) = g.tube.exp (g.node j) (oldPlane g j b y)` on `(-ε₀, 0]`,
- Conversion of smooth uniform bounds and weighted `L²` bounds to `GoodReg` and `GoodDecay`,
- Periodicity and CLM composition for `partialWord`.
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

/-- Base preglued map `g.flat p j b` read in the fixed node frame `g.nodeFrame j`. -/
def flatPlane {I : Context} (g : G I) (p : g.D.P) (j : Fin g.D.N) (b : Bool)
    (y : PlaneCoord) : I.R :=
  g.nodeFrame j (g.flat p j b (y 1, y 0))

def nodeFrameCLM' {I : Context} (g : G I) (j : Fin g.D.N) : I.V →L[ℝ] I.R := by
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  exact LinearMap.toContinuousLinearMap (g.nodeFrame j).toLinearMap

lemma isCompact_planeBox (a b : ℝ) :
    IsCompact {y : PlaneCoord | y 0 ∈ Icc (0 : ℝ) 1 ∧ y 1 ∈ Icc a b} := by
  have hcont_inv : Continuous (fun q : ℝ × ℝ => plane q.2 q.1) := by
    have h : (fun q : ℝ × ℝ => plane q.2 q.1) =
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘
          (fun q : ℝ × ℝ => fun i : Fin 2 => if i = 0 then q.1 else q.2) := by
      funext q; ext i; fin_cases i <;> simp [plane]
    rw [h]
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i => by fin_cases i; exact continuous_fst; exact continuous_snd)
  let e : PlaneCoord ≃ₜ ℝ × ℝ :=
    { toFun := fun y => (y 0, y 1)
      invFun := fun q => plane q.2 q.1
      left_inv := fun y => by ext i; fin_cases i <;> simp [plane]
      right_inv := fun q => by ext <;> simp [plane]
      continuous_toFun :=
        (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.prod_mk
          (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
      continuous_invFun := hcont_inv }
  have heq : {y : PlaneCoord | y 0 ∈ Icc (0 : ℝ) 1 ∧ y 1 ∈ Icc a b} =
      e ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc a b) := by
    ext y; simp only [e, mem_setOf_eq, mem_preimage, mem_prod, mem_Icc]; tauto
  rw [heq]
  exact e.isClosedEmbedding.isCompact_preimage (isCompact_Icc.prod isCompact_Icc)

lemma exp_neg_weighted_integrable {δ : ℝ} (hδ1 : δ < 1) :
    Integrable (fun y : PlaneCoord => Real.exp (-2 * (1 - δ) * y 1))
      (volume.restrict (CylinderRegion.positive 0).period) :=
  integrableOn_exp_period hδ1

lemma finite_period_exp_integrable (S δ : ℝ) :
    Integrable (fun y : PlaneCoord => Real.exp (2 * δ * (CylinderRegion.finite 0 (6 * S)).distance y))
      (volume.restrict (CylinderRegion.finite 0 (6 * S)).period) := by
  have hsub : (CylinderRegion.finite 0 (6 * S)).period ⊆
      {y : PlaneCoord | y 0 ∈ Icc (0 : ℝ) 1 ∧ y 1 ∈ Icc 0 (6 * S)} := fun y hy =>
    ⟨⟨hy.1, hy.2.1.le⟩, hy.2.2⟩
  have hcont : Continuous (fun y : PlaneCoord =>
      Real.exp (2 * δ * (CylinderRegion.finite 0 (6 * S)).distance y)) :=
    Real.continuous_exp.comp
      (continuous_const.mul (CylinderRegion.finite 0 (6 * S)).continuous_distance)
  exact (hcont.continuousOn.integrableOn_compact (isCompact_planeBox 0 (6 * S))).mono_set hsub

/-- On a small collar `(-ε₀, 0]`, `g.u p (g.c.endPt p j b y) = g.tube.exp (g.node j) (oldPlane g j b y)`
and `(⟨g.node j, oldPlane g j b y⟩ : I.TX) ∈ g.tube.source`. -/
lemma collar_u_eq_exp_oldPlane {I : Context} {g : G I} (hg : g.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (j : Fin g.D.N) (b : Bool) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 / 4 ∧
      ∀ y : PlaneCoord, -ε₀ < y 1 → y 1 ≤ 0 →
        g.u p (g.c.endPt p j b y) = g.tube.exp (g.node j) (oldPlane g j b y) ∧
        (⟨g.node j, oldPlane g j b y⟩ : I.TX) ∈ g.tube.source := by
  letI := I.J.ac.manifold
  have hp0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htube := hg.2.2.2.1
  have hpre0 := hg.2.2.2.2.1.2.2 0 hp0
  have hprep := hg.2.2.2.2.1.2.2 p hp
  have hcore0 := hg.2.1.2 0 hp0
  have hcorep := hg.2.1.2 p hp
  have hnode0 := hg.2.2.1.2 0 hp0
  obtain ⟨ε₁, hε₁_pos, _, _, _, _⟩ := oldPlane_smooth_and_decay g hg j b
  have hFX_cont : ContinuousOn (fun y => g.u 0 (g.c.endPt 0 j b y)) (wide (0 : ℂ)) :=
    (hpre0.1.comp_contMDiffOn (((hnode0.2.2 j).2.2.2 b).1)).continuousOn
  let S_open : Set PlaneCoord :=
    {y ∈ wide (0 : ℂ) | -ε₁ < y 1 ∧ (g.node j, g.u 0 (g.c.endPt 0 j b y)) ∈ g.tube.target}
  have hS_open : IsOpen S_open := by
    have h1 : IsOpen {y : PlaneCoord | -ε₁ < y 1} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
    have h2 : IsOpen (wide (0 : ℂ) ∩ {y : PlaneCoord | -ε₁ < y 1}) := (wide_isOpen 0).inter h1
    have h3 : ContinuousOn (fun y => (g.node j, g.u 0 (g.c.endPt 0 j b y)))
        (wide (0 : ℂ) ∩ {y : PlaneCoord | -ε₁ < y 1}) :=
      continuousOn_const.prod (hFX_cont.mono inter_subset_left)
    convert h3.isOpen_inter_preimage h2 htube.2.1 using 1
    ext y; simp only [S_open, mem_inter_iff, mem_preimage, mem_setOf_eq]; tauto
  let K₀ : Set PlaneCoord := {y : PlaneCoord | y 0 ∈ Icc (0 : ℝ) 1 ∧ y 1 ∈ Icc (0 : ℝ) 0}
  have hK₀_cpt : IsCompact K₀ := isCompact_planeBox 0 0
  have hK₀_sub : K₀ ⊆ S_open := by
    intro y hy
    have hy1 : y 1 = 0 := le_antisymm hy.2.2 hy.2.1
    have hval0 : valid ((0 : g.D.P).1 j) (y 1) := ⟨by linarith, Or.inl rfl⟩
    obtain ⟨hx_eq, hsrc, _⟩ := (hpre0.2.2.2 j).2 b y hval0
    refine ⟨⟨by linarith, Or.inl rfl⟩, by linarith, ?_⟩
    have ht := (htube.2.2.2.2.2.2.1 _ hsrc).1
    rwa [← hx_eq] at ht
  obtain ⟨δ₀, hδ₀_pos, hthick⟩ := hK₀_cpt.exists_thickening_subset_open hS_open hK₀_sub
  let ε₀ : ℝ := min (δ₀ / 2) (min ε₁ (1 / 8))
  have hε₀_pos : 0 < ε₀ := lt_min (half_pos hδ₀_pos) (lt_min hε₁_pos (by norm_num))
  have hε₀_lt : ε₀ < 1 / 4 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by norm_num)
  refine ⟨ε₀, hε₀_pos, hε₀_lt, fun y hy_lo hy_hi => ?_⟩
  have hy_in_ioo : y 1 ∈ Ioo (-(1 : ℝ) / 4) 1 := ⟨by linarith, by linarith⟩
  have hy_wide0 : y ∈ wide (0 : ℂ) := ⟨by linarith, Or.inl rfl⟩
  have hnot_mid : g.c.endPt 0 j b y ∉ g.c.middle 0 (Real.exp (-1 / 4)) := by
    intro hmem
    have hle2 : Real.exp (-1 / 4 : ℝ) ≤ 2 := by
      linarith [Real.exp_lt_one_iff.mpr (show (-1 / 4 : ℝ) < 0 by norm_num)]
    rw [endPt_mem_middle_iff hg hp0 j b hy_wide0 hle2] at hmem
    have hnorm : ‖disc y‖ = Real.exp (-y 1) := Insert.norm_disc y
    have hge : Real.exp (-1 / 4 : ℝ) ≤ Real.exp (-y 1) := Real.exp_le_exp.mpr (by linarith)
    rcases b with _ | _
    · have : ‖disc y‖ < Real.exp (-1 / 4) := hmem.2.2; linarith
    · have : ‖disc y‖ < Real.exp (-1 / 4) := hmem.2.1; linarith
  obtain ⟨i, z, hz1, hz_eq⟩ := hcore0.2.1 hnot_mid
  have hz2 : z ∈ disk 2 := Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) hz1
  have hz_eq_p : g.c.pos p i z = g.c.endPt p j b y :=
    (hcorep.2.2.2.2.2.1 i z hz2 j b y hy_in_ioo).mpr hz_eq
  have hu_eq : g.u p (g.c.endPt p j b y) = g.u 0 (g.c.endPt 0 j b y) := by
    rw [← hz_eq_p, ← hz_eq]; exact hprep.2.1 i z hz2
  let m : ℤ := ⌊y 0⌋
  let y' : PlaneCoord := y + ((-m : ℤ) : ℝ) • planeDir 0
  have hy'0 : y' 0 ∈ Icc 0 1 := by
    have h : y' 0 = Int.fract (y 0) := by
      rw [Int.fract]; change (y + ((-m : ℤ) : ℝ) • planeDir 0) 0 = y 0 - (⌊y 0⌋ : ℝ)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planeDir,
        EuclideanSpace.single_apply, ↓reduceIte, mul_one, Int.cast_neg, m]; ring
    rw [h]; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hy'1 : y' 1 = y 1 := by simp [y', planeDir, EuclideanSpace.single_apply]
  have hy'_thick : y' ∈ Metric.thickening δ₀ K₀ := by
    rw [Metric.mem_thickening_iff]
    refine ⟨plane 0 (y' 0), ⟨by simpa [plane] using hy'0, by simp [plane]⟩, ?_⟩
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have h0 : (y' - plane 0 (y' 0)) 0 = 0 := by simp [plane]
    have h1 : (y' - plane 0 (y' 0)) 1 = y 1 := by simp [plane, hy'1]
    rw [Fin.sum_univ_two, h0, h1]
    simp only [Real.norm_eq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add, sq_abs, Real.sqrt_sq_eq_abs]
    have : ε₀ ≤ δ₀ / 2 := min_le_left _ _
    rw [abs_of_nonpos hy_hi]; linarith
  have hy'_tgt : (g.node j, g.u 0 (g.c.endPt 0 j b y')) ∈ g.tube.target := (hthick hy'_thick).2.2
  rw [endPt_add_int hg hp0 j b hy_wide0 (-m)] at hy'_tgt
  have hlog_prop := htube.2.2.2.2.2.2.2 _ _ hy'_tgt
  have hold_eq : oldPlane g j b y = g.tube.log (g.node j) (g.u 0 (g.c.endPt 0 j b y)) := by
    simp [oldPlane, G.old, plane_apply_coord]
  rw [hu_eq, hold_eq]
  exact ⟨hlog_prop.2.2.1.symm, hlog_prop.2.1⟩

lemma smooth_to_goodReg_and_deriv {r : CylinderRegion} {k : ℕ} (hk : 6 ≤ k) {δ M L : ℝ}
    (hM : 0 ≤ M) (hL : 0 ≤ L) {f : PlaneCoord → ℝ}
    (hsm : ContDiffOn ℝ ∞ f r.strip)
    (hbd : ∀ w : List (Fin 2), w.length ≤ k → ∀ y ∈ r.strip, |partialWord w f y| ≤ M)
    (hL2 : ∀ w : List (Fin 2), 1 ≤ w.length → w.length ≤ k → WeightedL2 r δ (partialWord w f) L) :
    GoodReg r k δ (k - 1) f M L ∧
    ∀ d : Fin 2, GoodDecay r k δ (k - 1) (fun y => fderiv ℝ f y (planeDir d)) M L := by
  have hjet : ∀ n : ℕ, HasScalarJet r.strip n f (fun w => partialWord w f) := fun n =>
    hasScalarJet_of_step EventuallyEq.rfl fun d w _ =>
      chartWeakDeriv_of_contDiffOn r.isOpen_strip
        ((partialWord_contDiffOn r.isOpen_strip hsm w).of_le (WithTop.coe_le_coe.mpr le_top)) d
  refine ⟨⟨hM, hL, hsm.of_le (WithTop.coe_le_coe.mpr le_top), fun w hw y hy => hbd w (by omega) y hy,
    fun w => partialWord w f, hjet (k - 1), fun _ _ => EventuallyEq.rfl,
    fun w hw1 hwn => hL2 w hw1 (by omega)⟩, fun d => ?_⟩
  have hsm_d : ContDiffOn ℝ ∞ (fun y => fderiv ℝ f y (planeDir d)) r.strip :=
    partialWord_contDiffOn r.isOpen_strip hsm [d]
  have hpw_d : ∀ w : List (Fin 2), partialWord w (fun y => fderiv ℝ f y (planeDir d)) =
      partialWord (w ++ [d]) f := fun w => (partialWord_append_scalar (u := w) (v := [d]) f).symm
  refine ⟨⟨hM, hL, hsm_d.of_le (WithTop.coe_le_coe.mpr le_top), ?_, fun w => partialWord (w ++ [d]) f,
    ?_, ?_, ?_⟩, hL2 [d] (by simp) (by simp; omega)⟩
  · intro w hw y hy
    rw [hpw_d w]
    exact hbd (w ++ [d]) (by simp only [List.length_append, List.length_singleton]; omega) y hy
  · refine hasScalarJet_of_step EventuallyEq.rfl fun e w _ => ?_
    rw [← hpw_d w, ← hpw_d (e :: w)]
    exact chartWeakDeriv_of_contDiffOn r.isOpen_strip
      ((partialWord_contDiffOn r.isOpen_strip hsm_d w).of_le (WithTop.coe_le_coe.mpr le_top)) e
  · intro w _; rw [hpw_d w]
  · intro w hw1 hwn
    exact hL2 (w ++ [d]) (by simp only [List.length_append, List.length_singleton]; omega)
      (by simp only [List.length_append, List.length_singleton]; omega)

lemma periodic_int_shift {U : Set PlaneCoord} {E : Type*} {f : PlaneCoord → E}
    (hU : ∀ (m : ℤ) (y : PlaneCoord), y ∈ U → y + (m : ℝ) • planeDir 0 ∈ U)
    (hper : ∀ y ∈ U, f (y + planeDir 0) = f y) :
    ∀ (m : ℤ) (y : PlaneCoord), y ∈ U → f (y + (m : ℝ) • planeDir 0) = f y := by
  intro m
  induction m using Int.induction_on with
  | hz => intro y _; simp
  | hp n ih =>
    intro y hy
    have h1 : y + (((n : ℤ) + 1 : ℤ) : ℝ) • planeDir 0 =
        (y + ((n : ℤ) : ℝ) • planeDir 0) + planeDir 0 := by
      push_cast; rw [add_smul, one_smul, add_assoc]
    rw [h1, hper _ (hU n y hy), ih y hy]
  | hn n ih =>
    intro y hy
    have h1 : (y + ((-(n : ℤ) - 1 : ℤ) : ℝ) • planeDir 0) + planeDir 0 =
        y + ((-(n : ℤ) : ℤ) : ℝ) • planeDir 0 := by
      push_cast; rw [sub_smul, one_smul, add_assoc, sub_add_cancel]
    rw [← hper _ (hU (-(n : ℤ) - 1) y hy), h1, ih y hy]

lemma partialWord_periodic {U : Set PlaneCoord} (hU : IsOpen U)
    (hU_sh : ∀ y ∈ U, y + planeDir 0 ∈ U) {f : PlaneCoord → ℝ}
    (hper : ∀ y ∈ U, f (y + planeDir 0) = f y) :
    ∀ w : List (Fin 2), ∀ y ∈ U, partialWord w f (y + planeDir 0) = partialWord w f y
  | [], y, hy => hper y hy
  | d :: w, y, hy => by
    have ih := partialWord_periodic hU hU_sh hper w
    have hev : (fun z => partialWord w f (z + planeDir 0)) =ᶠ[𝓝 y] partialWord w f :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hy, ih⟩
    have hcomp : fderiv ℝ (fun z => partialWord w f (z + planeDir 0)) y =
        fderiv ℝ (partialWord w f) (y + planeDir 0) :=
      fderiv_comp_add_right (planeDir 0)
    simp only [partialWord, ← hcomp, hev.fderiv_eq]

lemma partialWord_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set PlaneCoord} (hU : IsOpen U)
    (T : E →L[ℝ] F) {f : PlaneCoord → E} (hf : ContDiffOn ℝ ∞ f U) :
    ∀ w : List (Fin 2), ∀ y ∈ U, partialWord w (fun z => T (f z)) y = T (partialWord w f y)
  | [], _, _ => rfl
  | d :: w, y, hy => by
    have ih := partialWord_comp_clm hU T hf w
    have hcd := partialWord_contDiffOn hU hf w
    have hd : DifferentiableAt ℝ (partialWord w f) y :=
      (hcd.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    have hev : partialWord w (fun z => T (f z)) =ᶠ[𝓝 y] (T ∘ partialWord w f) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hy, ih⟩
    simp only [partialWord, hev.fderiv_eq, (T.hasFDerivAt.comp y hd.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders
