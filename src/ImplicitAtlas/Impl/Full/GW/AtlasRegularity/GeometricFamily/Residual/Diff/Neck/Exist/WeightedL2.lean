import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist.RemDecay
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.WeightedSplit

/-!
# Weighted `L²_δ` Integrability for `compJet`, `mulJet`, and `HasPieceNormSq` (`WeightedL2`)

Provides `InWeightedL2 r δ f` (a.e.-strongly measurable + `f^2 · exp(2δ · r.distance)` integrable
on `r.period`), its closure under addition/sums/bounded multipliers/exponential decay,
`inWeightedL2_compJet_top`, `inWeightedL2_mulJet`, and `hasPieceNormSq_exists_of_inWeightedL2`.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open Set MeasureTheory Filter
open scoped Topology ContDiff Classical

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

/-! ### 1. `InWeightedL2` definition and basic closure -/

def InWeightedL2 (r : CylinderRegion) (δ : ℝ) (f : PlaneCoord → ℝ) : Prop :=
  AEStronglyMeasurable f (volume.restrict r.period) ∧
  IntegrableOn (fun y => (f y) ^ 2 * Real.exp (2 * δ * r.distance y)) r.period volume

lemma cylinderRegion_distance_nonneg_of_mem_strip (r : CylinderRegion) {y : PlaneCoord}
    (hy : y ∈ r.strip) : 0 ≤ r.distance y := by
  cases r with
  | positive a => exact sub_nonneg.mpr hy.le
  | negative b => exact sub_nonneg.mpr hy.le
  | finite a b => exact le_min (sub_nonneg.mpr hy.1.le) (sub_nonneg.mpr hy.2.le)

lemma inWeightedL2_congr_ae {r : CylinderRegion} {δ : ℝ} {f g : PlaneCoord → ℝ}
    (hfg : f =ᵐ[volume.restrict r.period] g) (hf : InWeightedL2 r δ f) :
    InWeightedL2 r δ g := by
  refine ⟨hf.1.congr hfg, hf.2.congr ?_⟩
  filter_upwards [hfg] with y hy
  rw [hy]

lemma inWeightedL2_zero (r : CylinderRegion) (δ : ℝ) : InWeightedL2 r δ (fun _ => 0) :=
  ⟨aestronglyMeasurable_const, by simp⟩

lemma inWeightedL2_add {r : CylinderRegion} {δ : ℝ} {f g : PlaneCoord → ℝ}
    (hf : InWeightedL2 r δ f) (hg : InWeightedL2 r δ g) :
    InWeightedL2 r δ (fun y => f y + g y) := by
  have hmeas : AEStronglyMeasurable (fun y => f y + g y) (volume.restrict r.period) := hf.1.add hg.1
  have hdom : IntegrableOn (fun y =>
      2 * ((f y) ^ 2 * Real.exp (2 * δ * r.distance y)) +
      2 * ((g y) ^ 2 * Real.exp (2 * δ * r.distance y))) r.period volume :=
    (hf.2.const_mul 2).add (hg.2.const_mul 2)
  refine ⟨hmeas, hdom.mono' ((hmeas.pow 2).mul
    (Real.continuous_exp.comp (continuous_const.mul r.continuous_distance)).aestronglyMeasurable)
    (Eventually.of_forall fun y => ?_)⟩
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  have hsq : (f y + g y) ^ 2 ≤ 2 * (f y) ^ 2 + 2 * (g y) ^ 2 := by nlinarith [sq_nonneg (f y - g y)]
  calc (f y + g y) ^ 2 * Real.exp (2 * δ * r.distance y)
      ≤ (2 * (f y) ^ 2 + 2 * (g y) ^ 2) * Real.exp (2 * δ * r.distance y) :=
        mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
    _ = 2 * ((f y) ^ 2 * Real.exp (2 * δ * r.distance y)) +
        2 * ((g y) ^ 2 * Real.exp (2 * δ * r.distance y)) := by ring

lemma inWeightedL2_finset_sum {α : Type*} {r : CylinderRegion} {δ : ℝ}
    (s : Finset α) (f : α → PlaneCoord → ℝ) (h : ∀ a ∈ s, InWeightedL2 r δ (f a)) :
    InWeightedL2 r δ (fun y => ∑ a ∈ s, f a y) := by
  induction s using Finset.induction_on with
  | empty => simpa using inWeightedL2_zero r δ
  | @insert a s ha ih =>
    simpa [Finset.sum_insert ha] using inWeightedL2_add
      (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma inWeightedL2_list_sum {r : CylinderRegion} {δ : ℝ}
    (L : List (PlaneCoord → ℝ)) (h : ∀ f ∈ L, InWeightedL2 r δ f) :
    InWeightedL2 r δ (fun y => (L.map fun f => f y).sum) := by
  induction L with
  | nil => simpa using inWeightedL2_zero r δ
  | cons f fs ih =>
    simpa using inWeightedL2_add (h f (List.mem_cons_self f fs))
      (ih fun g hg => h g (List.mem_cons_of_mem f hg))

lemma inWeightedL2_mul_bdd_left {r : CylinderRegion} {δ : ℝ} {a g : PlaneCoord → ℝ} {C : ℝ}
    (ha_m : AEStronglyMeasurable a (volume.restrict r.period))
    (ha_b : ∀ᵐ y ∂(volume.restrict r.period), ‖a y‖ ≤ C)
    (hg : InWeightedL2 r δ g) :
    InWeightedL2 r δ (fun y => a y * g y) := by
  have hmeas := ha_m.mul hg.1
  refine ⟨hmeas, (hg.2.const_mul (C ^ 2)).mono' ((hmeas.pow 2).mul
    (Real.continuous_exp.comp (continuous_const.mul r.continuous_distance)).aestronglyMeasurable) ?_⟩
  filter_upwards [ha_b] with y hy
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  have ha2 : (a y) ^ 2 ≤ C ^ 2 := by
    rw [← sq_abs, ← Real.norm_eq_abs]; exact sq_le_sq' (by linarith [norm_nonneg (a y)]) hy
  calc (a y * g y) ^ 2 * Real.exp (2 * δ * r.distance y)
      = (a y) ^ 2 * ((g y) ^ 2 * Real.exp (2 * δ * r.distance y)) := by ring
    _ ≤ C ^ 2 * ((g y) ^ 2 * Real.exp (2 * δ * r.distance y)) :=
        mul_le_mul_of_nonneg_right ha2 (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)

lemma inWeightedL2_of_ae_bound_exp {r : CylinderRegion} {δ : ℝ} {f : PlaneCoord → ℝ} {C : ℝ}
    (hexp : IntegrableOn (fun y => Real.exp (-2 * δ * r.distance y)) r.period volume)
    (hf_m : AEStronglyMeasurable f (volume.restrict r.period))
    (hf_b : ∀ᵐ y ∂(volume.restrict r.period), ‖f y‖ ≤ C * (Real.exp (-δ * r.distance y)) ^ 2) :
    InWeightedL2 r δ f := by
  refine ⟨hf_m, (hexp.const_mul (C ^ 2)).mono' ((hf_m.pow 2).mul
    (Real.continuous_exp.comp (continuous_const.mul r.continuous_distance)).aestronglyMeasurable) ?_⟩
  filter_upwards [hf_b] with y hy
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  have hf2 : (f y) ^ 2 ≤ (C * (Real.exp (-δ * r.distance y)) ^ 2) ^ 2 := by
    rw [← sq_abs, ← Real.norm_eq_abs]
    exact sq_le_sq' (by linarith [norm_nonneg (f y)]) hy
  calc (f y) ^ 2 * Real.exp (2 * δ * r.distance y)
      ≤ (C * (Real.exp (-δ * r.distance y)) ^ 2) ^ 2 * Real.exp (2 * δ * r.distance y) :=
        mul_le_mul_of_nonneg_right hf2 (Real.exp_pos _).le
    _ = C ^ 2 * Real.exp (-2 * δ * r.distance y) := by
        have h1 : ((Real.exp (-δ * r.distance y)) ^ 2) ^ 2 * Real.exp (2 * δ * r.distance y) =
            Real.exp (-2 * δ * r.distance y) := by
          simp only [sq, ← Real.exp_add]; congr 1; ring
        calc (C * (Real.exp (-δ * r.distance y)) ^ 2) ^ 2 * Real.exp (2 * δ * r.distance y)
            = C ^ 2 * (((Real.exp (-δ * r.distance y)) ^ 2) ^ 2 * Real.exp (2 * δ * r.distance y)) := by ring
          _ = C ^ 2 * Real.exp (-2 * δ * r.distance y) := by rw [h1]

/-! ### 2. Integrability of `exp (-2 * δ * r.distance)` and `aestronglyMeasurable` on `r.period` -/

lemma integrableOn_exp_neg_two_delta_distance_pos {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun y : PlaneCoord => Real.exp (-2 * δ * (CylinderRegion.positive 0).distance y))
      (CylinderRegion.positive 0).period volume := by
  have h := integrableOn_exp_period (δ := 1 - δ) (by linarith)
  refine h.congr_fun (fun y _ => ?_) (measurableSet_period_pos 0)
  have hd : (CylinderRegion.positive 0).distance y = y 1 := by simp [CylinderRegion.distance]
  rw [hd]; congr 1; ring

lemma integrableOn_exp_neg_two_delta_distance_finite (S δ : ℝ) :
    IntegrableOn (fun y : PlaneCoord => Real.exp (-2 * δ * (CylinderRegion.finite 0 (6 * S)).distance y))
      (CylinderRegion.finite 0 (6 * S)).period volume := by
  let K : Set PlaneCoord := planeProdEquiv ⁻¹' (Icc 0 1 ×ˢ Icc 0 (6 * S))
  have hK : IsCompact K := by
    have hcont : Continuous planeProdEquiv.symm :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun i => by fin_cases i; exact continuous_fst; exact continuous_snd)
    have h := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 6 * S))).image hcont
    convert h using 1; ext y; constructor
    · intro hy; exact ⟨planeProdEquiv y, hy, planeProdEquiv.symm_apply_apply y⟩
    · rintro ⟨p, hp, rfl⟩; simp only [K, mem_preimage, planeProdEquiv.apply_symm_apply]; exact hp
  have hsub : (CylinderRegion.finite 0 (6 * S)).period ⊆ K := fun y hy =>
    ⟨⟨hy.1, hy.2.1.le⟩, hy.2.2⟩
  exact ((Real.continuous_exp.comp (continuous_const.mul
    (CylinderRegion.finite 0 (6 * S)).continuous_distance)).continuousOn.integrableOn_compact
    hK).mono_set hsub

lemma aestronglyMeasurable_on_period_of_continuousOn_strip {r : CylinderRegion}
    (hae : ∀ᵐ y ∂(volume.restrict r.period), y ∈ r.strip)
    {f : PlaneCoord → ℝ} (hf : ContinuousOn f r.strip) :
    AEStronglyMeasurable f (volume.restrict r.period) := by
  have hm_strip : AEStronglyMeasurable (r.strip.indicator f) volume :=
    (aestronglyMeasurable_indicator_iff r.isOpen_strip.measurableSet).mpr
      (hf.aestronglyMeasurable r.isOpen_strip.measurableSet)
  refine (hm_strip.mono_measure Measure.restrict_le_self).congr ?_
  filter_upwards [hae] with y hy
  exact Set.indicator_of_mem hy f

lemma aestronglyMeasurable_on_period_of_locallyIntegrableOn_strip {r : CylinderRegion}
    (hae : ∀ᵐ y ∂(volume.restrict r.period), y ∈ r.strip)
    {f : PlaneCoord → ℝ} (hf : LocallyIntegrableOn f r.strip volume) :
    AEStronglyMeasurable f (volume.restrict r.period) := by
  have hm_strip : AEStronglyMeasurable (r.strip.indicator f) volume :=
    (aestronglyMeasurable_indicator_iff r.isOpen_strip.measurableSet).mpr hf.aestronglyMeasurable
  refine (hm_strip.mono_measure Measure.restrict_le_self).congr ?_
  filter_upwards [hae] with y hy
  exact Set.indicator_of_mem hy f

/-! ### 3. `InWeightedL2` for `compJet`, `mulJet`, and `HasPieceNormSq` assembly -/

lemma inWeightedL2_compJet_top {κ : Type} [Fintype κ] {r : CylinderRegion} {δ : ℝ} (hδ : 0 < δ)
    (hae : ∀ᵐ y ∂(volume.restrict r.period), y ∈ r.strip)
    (hexp : IntegrableOn (fun y => Real.exp (-2 * δ * r.distance y)) r.period volume)
    {Ω K : Set (κ → ℝ)} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {F : (κ → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F Ω)
    {m : ℕ} (hm1 : 1 ≤ m)
    {z : PlaneCoord → κ → ℝ} {Jz : List (Fin 2) → PlaneCoord → κ → ℝ}
    (hz : ContDiffOn ℝ (m : WithTop ℕ∞) z r.strip)
    (hzK : ∀ y ∈ r.strip, z y ∈ K)
    (hz_dec : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ m →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ r.strip, ‖partialWord u z y‖ ≤ M * Real.exp (-δ * r.distance y))
    {d : Fin 2} {w' : List (Fin 2)} (hw' : w'.length = m)
    (hJz_l2 : ∀ a : κ, InWeightedL2 r δ (fun y => Jz (d :: w') y a)) :
    InWeightedL2 r δ (fun y => compJet F z Jz m (d :: w') y 0) := by
  have hnotle : ¬ (d :: w').length ≤ m := by simp [hw']
  have hfun : (fun y => compJet F z Jz m (d :: w') y 0) = fun y =>
      (∑ a : κ, fderiv ℝ (fun y' => fderiv ℝ F (z y') (Pi.single a 1)) y (planeDir d) *
          partialWord w' (fun y' => z y' a) y) +
      (∑ a : κ, fderiv ℝ F (z y) (Pi.single a 1) * Jz (d :: w') y a) +
      fderiv ℝ (remComp F z w') y (planeDir d) := by
    funext y; simp only [compJet, hnotle, ↓reduceIte]
  rw [hfun]
  have hB0 : ∀ y ∈ r.strip, 0 ≤ Real.exp (-δ * r.distance y) := fun y _ => (Real.exp_pos _).le
  have hB1 : ∀ y ∈ r.strip, Real.exp (-δ * r.distance y) ≤ 1 := fun y hy =>
    Real.exp_le_one_iff.mpr (by nlinarith [cylinderRegion_distance_nonneg_of_mem_strip r hy])
  have hDF : ContDiffOn ℝ ∞ (fun x => fderiv ℝ F x) Ω := hF.fderiv_of_isOpen hΩ (by simp)
  have hpart1 : InWeightedL2 r δ (fun y => ∑ a : κ,
      fderiv ℝ (fun y' => fderiv ℝ F (z y') (Pi.single a 1)) y (planeDir d) *
        partialWord w' (fun y' => z y' a) y) := by
    refine inWeightedL2_finset_sum Finset.univ _ fun a _ => ?_
    have hFa_cd : ContDiffOn ℝ 1 (fun y' => fderiv ℝ F (z y') (Pi.single a 1)) r.strip :=
      (((hDF.clm_apply contDiffOn_const).of_le (WithTop.coe_le_coe.mpr le_top)).comp
        (hz.of_le (by exact_mod_cast hm1)) (fun y hy => hKΩ (hzK y hy)))
    have h1_cont : ContinuousOn
        (fun y => fderiv ℝ (fun y' => fderiv ℝ F (z y') (Pi.single a 1)) y (planeDir d)) r.strip :=
      (hFa_cd.continuousOn_fderiv_of_isOpen r.isOpen_strip le_rfl).clm_apply continuousOn_const
    have h2_cont : ContinuousOn (partialWord w' (fun y' => z y' a)) r.strip :=
      (partialWord_contDiffOn_nat r.isOpen_strip
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) a).contDiff.comp_contDiffOn hz)
        w' (le_of_eq hw')).continuousOn
    obtain ⟨M2, hM2⟩ := hK.exists_bound_of_continuousOn
      ((((hDF.clm_apply (contDiffOn_const (c := (Pi.single a (1 : ℝ) : κ → ℝ)))).fderiv_of_isOpen hΩ
        (m := 0) (by simp)).continuousOn).mono hKΩ)
    obtain ⟨Md, hMd0, hMd⟩ := hz_dec [d] (by simp) hm1
    obtain ⟨Mw, hMw0, hMw⟩ := hz_dec w' (by omega) (le_of_eq hw')
    refine inWeightedL2_of_ae_bound_exp (C := max M2 0 * Md * Mw) hexp
      (aestronglyMeasurable_on_period_of_continuousOn_strip hae (h1_cont.mul h2_cont)) ?_
    filter_upwards [hae] with y hy
    have hchain : fderiv ℝ (fun y' => fderiv ℝ F (z y') (Pi.single a 1)) y (planeDir d) =
        fderiv ℝ (fun x => fderiv ℝ F x (Pi.single a 1)) (z y) (partialWord [d] z y) := by
      have h1 : DifferentiableAt ℝ (fun x => fderiv ℝ F x (Pi.single a 1)) (z y) :=
        ((hDF.clm_apply (contDiffOn_const (c := Pi.single a 1))).contDiffAt
          (hΩ.mem_nhds (hKΩ (hzK y hy)))).differentiableAt (by simp)
      have h2 := (hz.contDiffAt (r.isOpen_strip.mem_nhds hy)).differentiableAt (by exact_mod_cast hm1)
      change fderiv ℝ ((fun x => fderiv ℝ F x (Pi.single a 1)) ∘ z) y (planeDir d) = _
      rw [(h1.hasFDerivAt.comp y h2.hasFDerivAt).fderiv]; rfl
    have h1_le : ‖fderiv ℝ (fun y' => fderiv ℝ F (z y') (Pi.single a 1)) y (planeDir d)‖ ≤
        max M2 0 * Md * Real.exp (-δ * r.distance y) := by
      rw [hchain]
      calc ‖fderiv ℝ (fun x => fderiv ℝ F x (Pi.single a 1)) (z y) (partialWord [d] z y)‖
          ≤ ‖fderiv ℝ (fun x => fderiv ℝ F x (Pi.single a 1)) (z y)‖ * ‖partialWord [d] z y‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ max M2 0 * (Md * Real.exp (-δ * r.distance y)) :=
            mul_le_mul ((hM2 (z y) (hzK y hy)).trans (le_max_left _ _)) (hMd y hy)
              (norm_nonneg _) (le_max_right _ _)
        _ = max M2 0 * Md * Real.exp (-δ * r.distance y) := by ring
    have h2_le : ‖partialWord w' (fun y' => z y' a) y‖ ≤ Mw * Real.exp (-δ * r.distance y) := by
      rw [← partialWord_pi_apply r.isOpen_strip hz w' (le_of_eq hw') y hy a]
      exact (norm_le_pi_norm _ a).trans (hMw y hy)
    rw [norm_mul]
    calc ‖fderiv ℝ (fun y' => fderiv ℝ F (z y') (Pi.single a 1)) y (planeDir d)‖ *
          ‖partialWord w' (fun y' => z y' a) y‖
        ≤ (max M2 0 * Md * Real.exp (-δ * r.distance y)) * (Mw * Real.exp (-δ * r.distance y)) :=
          mul_le_mul h1_le h2_le (norm_nonneg _) (by positivity)
      _ = (max M2 0 * Md * Mw) * (Real.exp (-δ * r.distance y)) ^ 2 := by ring
  have hpart2 : InWeightedL2 r δ (fun y => ∑ a : κ,
      fderiv ℝ F (z y) (Pi.single a 1) * Jz (d :: w') y a) := by
    refine inWeightedL2_finset_sum Finset.univ _ fun a _ => ?_
    obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn
      ((hDF.clm_apply (contDiffOn_const (c := (Pi.single a (1 : ℝ) : κ → ℝ)))).continuousOn.mono hKΩ)
    have hcont : ContinuousOn (fun y => fderiv ℝ F (z y) (Pi.single a 1)) r.strip :=
      ((hDF.clm_apply contDiffOn_const).continuousOn.comp hz.continuousOn
        (fun y hy => hKΩ (hzK y hy)))
    refine inWeightedL2_mul_bdd_left (C := max M1 0)
      (aestronglyMeasurable_on_period_of_continuousOn_strip hae hcont) ?_ (hJz_l2 a)
    filter_upwards [hae] with y hy
    exact (hM1 (z y) (hzK y hy)).trans (le_max_left _ _)
  have hpart3 : InWeightedL2 r δ (fun y => fderiv ℝ (remComp F z w') y (planeDir d)) := by
    obtain ⟨C3, hC30, hC3⟩ := partialWord_remComp_decay r.isOpen_strip hΩ hK hKΩ hF hz hzK
      hB0 hB1 hz_dec w' (by omega) (le_of_eq hw') [d] (by simp [hw'])
    have hrc := (partialWord_comp_decomp_and_rem r.isOpen_strip hΩ hF hz
      (fun y hy => hKΩ (hzK y hy)) w' (by omega) (le_of_eq hw')).2
    have hcont : ContinuousOn (fun y => fderiv ℝ (remComp F z w') y (planeDir d)) r.strip :=
      ((hrc.of_le (by exact_mod_cast (show 1 ≤ m - w'.length + 1 by omega))).continuousOn_fderiv_of_isOpen
        r.isOpen_strip le_rfl).clm_apply continuousOn_const
    refine inWeightedL2_of_ae_bound_exp (C := C3) hexp
      (aestronglyMeasurable_on_period_of_continuousOn_strip hae hcont) ?_
    filter_upwards [hae] with y hy
    exact hC3 y hy
  exact inWeightedL2_add (inWeightedL2_add hpart1 hpart2) hpart3

lemma inWeightedL2_mulJet {r : CylinderRegion} {δ : ℝ} {m : ℕ}
    (hae : ∀ᵐ y ∂(volume.restrict r.period), y ∈ r.strip)
    {JA Jg : List (Fin 2) → PlaneCoord → Fin 1 → ℝ}
    (hJA_bdd : ∀ u : List (Fin 2), u.length ≤ m →
      AEStronglyMeasurable (fun y => JA u y 0) (volume.restrict r.period) ∧
      ∃ C : ℝ, ∀ y ∈ r.strip, ‖JA u y 0‖ ≤ C)
    (hJA_top : ∀ u : List (Fin 2), u.length = m + 1 → InWeightedL2 r δ (fun y => JA u y 0))
    (hJg_bdd : ∃ Cg : ℝ, ∀ y ∈ r.strip, ‖Jg [] y 0‖ ≤ Cg)
    (hJg_l2 : ∀ v : List (Fin 2), v.length ≤ m + 1 → InWeightedL2 r δ (fun y => Jg v y 0))
    {w : List (Fin 2)} (hw : w.length ≤ m + 1) :
    InWeightedL2 r δ (fun y => mulJet JA Jg w y 0) := by
  have hlist : (fun y => mulJet JA Jg w y 0) =
      fun y => (((leibnizTerms w).map fun p => (fun y' => JA p.1 y' 0 * Jg p.2 y' 0)).map
        fun f => f y).sum := by
    funext y; simp only [mulJet, List.map_map]; rfl
  rw [hlist]
  refine inWeightedL2_list_sum _ fun f hf => ?_
  rcases List.mem_map.mp hf with ⟨p, hp, rfl⟩
  have hpl := leibnizTerms_lengths w p hp
  by_cases hpu : p.1.length ≤ m
  · obtain ⟨hm, C, hC⟩ := hJA_bdd p.1 hpu
    refine inWeightedL2_mul_bdd_left (C := C) hm ?_ (hJg_l2 p.2 (by omega))
    filter_upwards [hae] with y hy using hC y hy
  · have hp1 : p.1.length = m + 1 := by omega
    have hp2 : p.2 = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hp2]
    obtain ⟨Cg, hCg⟩ := hJg_bdd
    have hcomm : (fun y' => JA p.1 y' 0 * Jg [] y' 0) = fun y' => Jg [] y' 0 * JA p.1 y' 0 := by
      funext y'; ring
    rw [hcomm]
    refine inWeightedL2_mul_bdd_left (C := Cg) (hJg_l2 [] (Nat.zero_le _)).1 ?_ (hJA_top p.1 hp1)
    filter_upwards [hae] with y hy using hCg y hy

lemma hasPieceNormSq_exists_of_inWeightedL2 {ι : Type} [Fintype ι]
    {r : CylinderRegion} {k : ℕ} {δ : ℝ}
    {f : PlaneCoord → ι → ℝ} {J : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hJ : HasCovJet r.strip 0 k f J)
    (hae : ∀ᵐ y ∂(volume.restrict r.period), y ∈ r.strip)
    (hl2 : ∀ w : List (Fin 2), w.length ≤ k → ∀ i : ι, InWeightedL2 r δ (fun y => J w y i)) :
    ∃ s : ℝ, HasPieceNormSq r 0 k δ 0 f s := by
  have hf_ae : f =ᵐ[volume.restrict r.period] J [] := by
    have h0 : ∀ᵐ y ∂(volume.restrict r.strip), f y = J [] y := hJ [] (Nat.zero_le k)
    rw [ae_restrict_iff' r.isOpen_strip.measurableSet] at h0
    have h0' := ae_restrict_of_ae (μ := volume) (s := r.period) h0
    filter_upwards [hae, h0'] with y hy hpy using hpy hy
  have hint_j : ∀ j ∈ Finset.range (k + 1),
      IntegrableOn (fun y => (pieceJets (0 : ι → ℝ) f J y j) ^ 2 *
        Real.exp (2 * δ * r.distance y)) r.period volume := by
    intro j hj
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    cases j with
    | zero =>
      have hsq : ∀ y : PlaneCoord, (pieceJets (0 : ι → ℝ) f J y 0) ^ 2 *
          Real.exp (2 * δ * r.distance y) =
          ∑ i : ι, (f y i) ^ 2 * Real.exp (2 * δ * r.distance y) := by
        intro y
        simp only [pieceJets, Pi.zero_apply, sub_zero, frameNormSq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.sum_mul]
      simp_rw [hsq]
      refine MeasureTheory.integrable_finset_sum Finset.univ fun i _ => ?_
      exact (inWeightedL2_congr_ae (hf_ae.symm.mono fun y hy => congrFun hy i)
        (hl2 [] (Nat.zero_le k) i)).2
    | succ m =>
      have hsq : ∀ y : PlaneCoord, (pieceJets (0 : ι → ℝ) f J y (m + 1)) ^ 2 *
          Real.exp (2 * δ * r.distance y) =
          ∑ w : Fin (m + 1) → Fin 2, ∑ i : ι,
            (J (List.ofFn w) y i) ^ 2 * Real.exp (2 * δ * r.distance y) := by
        intro y
        simp only [pieceJets, covTensorNormSq, frameNormSq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Finset.sum_mul]
      simp_rw [hsq]
      refine MeasureTheory.integrable_finset_sum Finset.univ fun w _ =>
        MeasureTheory.integrable_finset_sum Finset.univ fun i _ => ?_
      exact (hl2 (List.ofFn w) (by rw [List.length_ofFn]; exact hjle) i).2
  have htot : IntegrableOn (fun y => (∑ j ∈ Finset.range (k + 1),
      (pieceJets (0 : ι → ℝ) f J y j) ^ 2) * Real.exp (2 * δ * r.distance y)) r.period volume := by
    simp_rw [Finset.sum_mul]
    exact MeasureTheory.integrable_finset_sum _ hint_j
  exact ⟨weightedIntegral (volume.restrict r.period) k δ r.distance (pieceJets 0 f J),
    J, hJ, htot, by simp [frameNormSq]⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
