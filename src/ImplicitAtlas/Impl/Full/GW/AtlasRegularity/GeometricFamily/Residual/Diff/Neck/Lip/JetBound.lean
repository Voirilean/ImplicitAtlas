import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Lip.RemUnif
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Lip.WeightedL2Bound

/-!
# Quantitative Weighted `L²_δ` Bounds for `compJet` and `mulJet` (`JetBound`)

Provides parameter-uniform `weightedL2Sq` bounds for:
1. `compJet_unif_l2_bound` (plain `F ∘ z`, top order `m + 1`),
2. `compJet_vanish_unif_l2_bound` (vanishing-on-`Sum.inr=0` `F ∘ z`, gaining `R_v ^ 2`),
3. `mulJet_unif_l2_bound` (Leibniz product `mulJet JA Jg` up to order `m + 1`).
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
open Set MeasureTheory Filter
open scoped Topology ContDiff BigOperators Classical

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Lip

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

lemma aestronglyMeasurable_of_continuousOn_strip {r : CylinderRegion} {f : PlaneCoord → ℝ}
    (hf : ContinuousOn f r.strip) (hae : ∀ᵐ y ∂(volume.restrict r.period), y ∈ r.strip) :
    AEStronglyMeasurable f (volume.restrict r.period) := by
  have hm_strip : AEStronglyMeasurable f (volume.restrict r.strip) :=
    hf.aestronglyMeasurable r.isOpen_strip.measurableSet
  have hm_ind : AEStronglyMeasurable (r.strip.indicator f) volume :=
    (aestronglyMeasurable_indicator_iff r.isOpen_strip.measurableSet).mpr hm_strip
  refine (hm_ind.mono_measure Measure.restrict_le_self).congr ?_
  filter_upwards [hae] with y hy
  exact Set.indicator_of_mem hy f

private lemma exp_neg_delta_le_one {r : CylinderRegion} {δ : ℝ} (hδ : 0 < δ) {y : PlaneCoord}
    (hy : y ∈ r.strip) :
    Real.exp (-δ * r.distance y) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  have hd : 0 ≤ r.distance y := by
    cases r with
    | positive s₀ =>
      simp only [CylinderRegion.strip, Set.mem_setOf_eq] at hy
      simp only [CylinderRegion.distance]; linarith
    | negative s₀ =>
      simp only [CylinderRegion.strip, Set.mem_setOf_eq] at hy
      simp only [CylinderRegion.distance]; linarith
    | finite s₀ s₁ =>
      simp only [CylinderRegion.strip, Set.mem_setOf_eq] at hy
      simp only [CylinderRegion.distance]
      exact le_min (by linarith) (by linarith)
  nlinarith

/-- Parameter-uniform top-order `weightedL2Sq` bound for `compJet F z Jz m` (plain `F`). -/
theorem compJet_unif_l2_bound {κ : Type} [Fintype κ]
    {Ω K : Set (κ → ℝ)} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {F : (κ → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F Ω)
    {M_z : ℝ} (hMz : 0 ≤ M_z) {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {r : CylinderRegion} {δ E_exp S_z : ℝ} (_hδ : 0 < δ)
        (_hE : IntegrableOn (fun y => Real.exp (-2 * δ * r.distance y)) r.period volume)
        (_hE_le : (∫ y in r.period, Real.exp (-2 * δ * r.distance y)) ≤ E_exp)
        (_hE0 : 0 ≤ E_exp) (_hSz0 : 0 ≤ S_z)
        (_hae : ∀ᵐ y ∂(volume.restrict r.period), y ∈ r.strip)
        {z : PlaneCoord → κ → ℝ} (_hz : ContDiffOn ℝ (m : WithTop ℕ∞) z r.strip)
        (_hzK : ∀ y ∈ r.strip, z y ∈ K)
        (_hz_dec : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ m →
          ∀ y ∈ r.strip, ‖partialWord u z y‖ ≤ M_z * Real.exp (-δ * r.distance y))
        {Jz : List (Fin 2) → PlaneCoord → κ → ℝ}
        (_hJz_l2 : ∀ u : List (Fin 2), u.length = m + 1 → ∀ a : κ,
          InWeightedL2 r δ (fun y => Jz u y a) ∧ weightedL2Sq r δ (fun y => Jz u y a) ≤ S_z),
        ∀ u : List (Fin 2), u.length = m + 1 →
          InWeightedL2 r δ (fun y => compJet F z Jz m u y 0) ∧
          weightedL2Sq r δ (fun y => compJet F z Jz m u y 0) ≤ C * (E_exp + S_z) := by
  have hDF : ContDiffOn ℝ ∞ (fderiv ℝ F) Ω := hF.fderiv_of_isOpen hΩ (by simp)
  have hFa : ∀ a : κ, ContDiffOn ℝ ∞ (fun q => fderiv ℝ F q (Pi.single a 1)) Ω :=
    fun a => hDF.clm_apply contDiffOn_const
  choose Ma hMa using fun a : κ => hK.exists_bound_of_continuousOn ((hFa a).continuousOn.mono hKΩ)
  let M1 : ℝ := ∑ a : κ, max (Ma a) 0
  have hM10 : 0 ≤ M1 := Finset.sum_nonneg fun a _ => le_max_right _ _
  choose Ca hCa0 hCa using fun a : κ => partialWord_comp_unif_bdd hΩ hK hKΩ hMz 1 (hFa a)
  choose Crem hCrem0 hCrem using fun dw : Fin 2 × (Fin m → Fin 2) =>
    remComp_unif_bdd hΩ hK hKΩ hF hMz (List.ofFn dw.2) (by rw [List.length_ofFn]; exact hm) [dw.1]
  let C_rem_all : ℝ := ∑ dw : Fin 2 × (Fin m → Fin 2), Crem dw
  have hCrem_all0 : 0 ≤ C_rem_all := Finset.sum_nonneg fun dw _ => hCrem0 dw
  let C_t1 : ℝ := (Fintype.card κ : ℝ) * ∑ a : κ, (Ca a * M_z) ^ 2
  let C_t2 : ℝ := (Fintype.card κ : ℝ) * ∑ a : κ, (max (Ma a) 0) ^ 2
  let C : ℝ := max (4 * C_t1 + 2 * C_rem_all ^ 2) (4 * C_t2)
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, fun {r} {δ E_exp S_z} hδ hE hE_le hE0 hSz0 hae {z} hz hzK hz_dec {Jz} hJz_l2 u hu => ?_⟩
  cases u with
  | nil => simp at hu
  | cons d w' =>
    have hw'm : w'.length = m := by simp only [List.length_cons] at hu; omega
    have hnot : ¬ (d :: w').length ≤ m := by omega
    have hcomp_eq : (fun y => compJet F z Jz m (d :: w') y 0) =
        fun y =>
          ((∑ a : κ, fderiv ℝ (fun y' => fderiv ℝ F (z y') (Pi.single a 1)) y (planeDir d) *
              partialWord w' (fun y' => z y' a) y) +
            (∑ a : κ, fderiv ℝ F (z y) (Pi.single a 1) * Jz (d :: w') y a)) +
          fderiv ℝ (remComp F z w') y (planeDir d) := by
      funext y; simp [compJet, hw'm]
    rw [hcomp_eq]
    have hB0 : ∀ y ∈ r.strip, 0 ≤ Real.exp (-δ * r.distance y) := fun _ _ => (Real.exp_pos _).le
    have hB1 : ∀ y ∈ r.strip, Real.exp (-δ * r.distance y) ≤ 1 := fun y hy => exp_neg_delta_le_one hδ hy
    have hz_coord : ∀ a : κ, ContDiffOn ℝ (m : WithTop ℕ∞) (fun y => z y a) r.strip := fun a =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) a).contDiff.comp_contDiffOn hz
    -- Term 1
    have ht1_a : ∀ a : κ, InWeightedL2 r δ (fun y =>
        fderiv ℝ (fun y' => fderiv ℝ F (z y') (Pi.single a 1)) y (planeDir d) *
          partialWord w' (fun y' => z y' a) y) ∧
        weightedL2Sq r δ (fun y =>
          fderiv ℝ (fun y' => fderiv ℝ F (z y') (Pi.single a 1)) y (planeDir d) *
            partialWord w' (fun y' => z y' a) y) ≤ (Ca a * M_z) ^ 2 * E_exp := fun a => by
      have hcd1 : ContinuousOn (fun y =>
          fderiv ℝ (fun y' => fderiv ℝ F (z y') (Pi.single a 1)) y (planeDir d)) r.strip := by
        have hcomp_cd : ContDiffOn ℝ (m : WithTop ℕ∞) (fun y => fderiv ℝ F (z y) (Pi.single a 1)) r.strip :=
          ((hFa a).of_le (WithTop.coe_le_coe.mpr le_top)).comp hz (fun y hy => hKΩ (hzK y hy))
        exact ((hcomp_cd.fderiv_of_isOpen r.isOpen_strip (m := 0) (by simpa using (Nat.cast_le (α := WithTop ℕ∞)).mpr hm)).clm_apply
          contDiffOn_const).continuousOn
      have hcd2 : ContinuousOn (partialWord w' (fun y => z y a)) r.strip :=
        (partialWord_contDiffOn_nat r.isOpen_strip (hz_coord a) w' hw'm.le).continuousOn
      have hmeas := aestronglyMeasurable_of_continuousOn_strip (hcd1.mul hcd2) hae
      have hbd : ∀ᵐ y ∂(volume.restrict r.period),
          ‖fderiv ℝ (fun y' => fderiv ℝ F (z y') (Pi.single a 1)) y (planeDir d) *
              partialWord w' (fun y' => z y' a) y‖ ≤
            (Ca a * M_z) * (Real.exp (-δ * r.distance y)) ^ 2 := by
        filter_upwards [hae] with y hy
        have h1 : ‖partialWord [d] ((fun q => fderiv ℝ F q (Pi.single a 1)) ∘ z) y‖ ≤
            Ca a * Real.exp (-δ * r.distance y) := by
          simpa using hCa a r.isOpen_strip hm hz hzK hB0 hB1 hz_dec [d] le_rfl y hy
        have h2 : ‖partialWord w' (fun y' => z y' a) y‖ ≤ M_z * Real.exp (-δ * r.distance y) := by
          rw [← partialWord_pi_apply r.isOpen_strip hz w' hw'm.le y hy a]
          exact (norm_le_pi_norm _ a).trans (hz_dec w' (by omega) hw'm.le y hy)
        rw [norm_mul]
        calc ‖fderiv ℝ (fun y' => fderiv ℝ F (z y') (Pi.single a 1)) y (planeDir d)‖ *
              ‖partialWord w' (fun y' => z y' a) y‖
            ≤ (Ca a * Real.exp (-δ * r.distance y)) * (M_z * Real.exp (-δ * r.distance y)) :=
              mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (hCa0 a) (Real.exp_pos _).le)
          _ = (Ca a * M_z) * (Real.exp (-δ * r.distance y)) ^ 2 := by ring
      refine ⟨inWeightedL2_of_ae_bound_exp hE hmeas hbd, ?_⟩
      exact (weightedL2Sq_of_ae_bound_exp_le hE hmeas hbd).trans
        (mul_le_mul_of_nonneg_left hE_le (sq_nonneg _))
    have ht1_l2 : InWeightedL2 r δ (fun y =>
        ∑ a : κ, fderiv ℝ (fun y' => fderiv ℝ F (z y') (Pi.single a 1)) y (planeDir d) *
          partialWord w' (fun y' => z y' a) y) :=
      inWeightedL2_finset_sum Finset.univ _ fun a _ => (ht1_a a).1
    have ht1_sq : weightedL2Sq r δ (fun y =>
        ∑ a : κ, fderiv ℝ (fun y' => fderiv ℝ F (z y') (Pi.single a 1)) y (planeDir d) *
          partialWord w' (fun y' => z y' a) y) ≤ C_t1 * E_exp := by
      have h1 := weightedL2Sq_finset_sum_le Finset.univ
        (fun a y => fderiv ℝ (fun y' => fderiv ℝ F (z y') (Pi.single a 1)) y (planeDir d) *
          partialWord w' (fun y' => z y' a) y) (fun a _ => (ht1_a a).1)
      have h2 : ∑ a : κ, weightedL2Sq r δ (fun y =>
          fderiv ℝ (fun y' => fderiv ℝ F (z y') (Pi.single a 1)) y (planeDir d) *
            partialWord w' (fun y' => z y' a) y) ≤
          (∑ a : κ, (Ca a * M_z) ^ 2) * E_exp := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun a _ => (ht1_a a).2
      simpa [C_t1, mul_assoc] using h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
    -- Term 2
    have ht2_a : ∀ a : κ, InWeightedL2 r δ (fun y => fderiv ℝ F (z y) (Pi.single a 1) * Jz (d :: w') y a) ∧
        weightedL2Sq r δ (fun y => fderiv ℝ F (z y) (Pi.single a 1) * Jz (d :: w') y a) ≤
          (max (Ma a) 0) ^ 2 * S_z := fun a => by
      have hmeas := aestronglyMeasurable_of_continuousOn_strip
        ((hFa a).continuousOn.comp hz.continuousOn (fun y hy => hKΩ (hzK y hy))) hae
      have hbd : ∀ᵐ y ∂(volume.restrict r.period), ‖fderiv ℝ F (z y) (Pi.single a 1)‖ ≤ max (Ma a) 0 := by
        filter_upwards [hae] with y hy
        exact (hMa a (z y) (hzK y hy)).trans (le_max_left _ _)
      refine ⟨inWeightedL2_mul_bdd_left hmeas hbd (hJz_l2 (d :: w') hu a).1, ?_⟩
      exact (weightedL2Sq_mul_bdd_left_le hmeas hbd (hJz_l2 (d :: w') hu a).1).trans
        (mul_le_mul_of_nonneg_left (hJz_l2 (d :: w') hu a).2 (sq_nonneg _))
    have ht2_l2 : InWeightedL2 r δ (fun y => ∑ a : κ, fderiv ℝ F (z y) (Pi.single a 1) * Jz (d :: w') y a) :=
      inWeightedL2_finset_sum Finset.univ _ fun a _ => (ht2_a a).1
    have ht2_sq : weightedL2Sq r δ (fun y => ∑ a : κ, fderiv ℝ F (z y) (Pi.single a 1) * Jz (d :: w') y a) ≤
        C_t2 * S_z := by
      have h1 := weightedL2Sq_finset_sum_le Finset.univ
        (fun a y => fderiv ℝ F (z y) (Pi.single a 1) * Jz (d :: w') y a) (fun a _ => (ht2_a a).1)
      have h2 : ∑ a : κ, weightedL2Sq r δ (fun y => fderiv ℝ F (z y) (Pi.single a 1) * Jz (d :: w') y a) ≤
          (∑ a : κ, (max (Ma a) 0) ^ 2) * S_z := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun a _ => (ht2_a a).2
      simpa [C_t2, mul_assoc] using h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
    -- Term 3
    have ht3_l2 : InWeightedL2 r δ (fun y => fderiv ℝ (remComp F z w') y (planeDir d)) ∧
        weightedL2Sq r δ (fun y => fderiv ℝ (remComp F z w') y (planeDir d)) ≤ C_rem_all ^ 2 * E_exp := by
      have hrc := (partialWord_comp_decomp_and_rem r.isOpen_strip hΩ hF hz
        (fun y hy => hKΩ (hzK y hy)) w' (by omega) hw'm.le).2
      have hcd3 : ContinuousOn (fun y => fderiv ℝ (remComp F z w') y (planeDir d)) r.strip :=
        ((hrc.fderiv_of_isOpen r.isOpen_strip (m := 0) (by simp [hw'm])).clm_apply contDiffOn_const).continuousOn
      have hmeas := aestronglyMeasurable_of_continuousOn_strip hcd3 hae
      let wf : Fin m → Fin 2 := fun i => w'.get (i.cast hw'm.symm)
      have hwf : List.ofFn wf = w' := by
        refine List.ext_get (by rw [List.length_ofFn, hw'm]) fun n h1 h2 => by rw [List.get_ofFn]; rfl
      have hCrem_le : Crem (d, wf) ≤ C_rem_all :=
        Finset.single_le_sum (f := Crem) (fun dw _ => hCrem0 dw) (Finset.mem_univ (d, wf))
      have hbd : ∀ᵐ y ∂(volume.restrict r.period),
          ‖fderiv ℝ (remComp F z w') y (planeDir d)‖ ≤ C_rem_all * (Real.exp (-δ * r.distance y)) ^ 2 := by
        filter_upwards [hae] with y hy
        have h1 := hCrem (d, wf) r.isOpen_strip (by rw [List.length_ofFn])
          (by rw [List.length_singleton, List.length_ofFn]; exact (Nat.add_comm 1 m).le)
          hz hzK hB0 hB1 hz_dec y hy
        rw [hwf] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hCrem_le (sq_nonneg _))
      refine ⟨inWeightedL2_of_ae_bound_exp hE hmeas hbd, ?_⟩
      exact (weightedL2Sq_of_ae_bound_exp_le hE hmeas hbd).trans
        (mul_le_mul_of_nonneg_left hE_le (sq_nonneg _))
    refine ⟨inWeightedL2_add (inWeightedL2_add ht1_l2 ht2_l2) ht3_l2.1, ?_⟩
    have hadd1 := weightedL2Sq_add_le (inWeightedL2_add ht1_l2 ht2_l2) ht3_l2.1
    have hadd2 := weightedL2Sq_add_le ht1_l2 ht2_l2
    have hle1 : (4 * C_t1 + 2 * C_rem_all ^ 2) * E_exp ≤ C * E_exp :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hE0
    have hle2 : (4 * C_t2) * S_z ≤ C * S_z :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hSz0
    linarith [ht1_sq, ht2_sq, ht3_l2.2]

/-- Parameter-uniform top-order `weightedL2Sq` bound for `compJet F z Jz m` when `F` vanishes
on `{q | ∀ b, q (Sum.inr b) = 0}`, gaining an explicit factor of `R_v ^ 2`. -/
theorem compJet_vanish_unif_l2_bound {κ₁ κ₂ : Type} [Fintype κ₁] [Fintype κ₂]
    {Ω K : Set (κ₁ ⊕ κ₂ → ℝ)} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hK_seg : ∀ q ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, projInl q + t • (q - projInl q) ∈ K)
    {F : (κ₁ ⊕ κ₂ → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F Ω)
    (hF0 : ∀ q ∈ Ω, (∀ b : κ₂, q (Sum.inr b) = 0) → F q = 0)
    {M_x M_v R_max : ℝ} (hMx : 0 ≤ M_x) (hMv : 0 ≤ M_v) (hRmax : 0 ≤ R_max)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {r : CylinderRegion} {δ E_exp S_x S_v R_v : ℝ} (_hδ : 0 < δ)
        (_hE : IntegrableOn (fun y => Real.exp (-2 * δ * r.distance y)) r.period volume)
        (_hE_le : (∫ y in r.period, Real.exp (-2 * δ * r.distance y)) ≤ E_exp)
        (_hE0 : 0 ≤ E_exp) (_hSx0 : 0 ≤ S_x) (_hSv0 : 0 ≤ S_v)
        (_hRv0 : 0 ≤ R_v) (_hRv_le : R_v ≤ R_max)
        (_hae : ∀ᵐ y ∂(volume.restrict r.period), y ∈ r.strip)
        {z : PlaneCoord → κ₁ ⊕ κ₂ → ℝ} (_hz : ContDiffOn ℝ (m : WithTop ℕ∞) z r.strip)
        (_hzK : ∀ y ∈ r.strip, z y ∈ K)
        (_hz_inr0 : ∀ y ∈ r.strip, ∀ b : κ₂, ‖z y (Sum.inr b)‖ ≤ R_v)
        (_hz_inl : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ m →
          ∀ y ∈ r.strip, ∀ a : κ₁, ‖partialWord u (fun y' => z y' (Sum.inl a)) y‖ ≤ M_x * Real.exp (-δ * r.distance y))
        (_hz_inr : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ m →
          ∀ y ∈ r.strip, ∀ b : κ₂, ‖partialWord u (fun y' => z y' (Sum.inr b)) y‖ ≤ M_v * R_v * Real.exp (-δ * r.distance y))
        {Jz : List (Fin 2) → PlaneCoord → κ₁ ⊕ κ₂ → ℝ}
        (_hJz_inl : ∀ u : List (Fin 2), u.length = m + 1 → ∀ a : κ₁,
          InWeightedL2 r δ (fun y => Jz u y (Sum.inl a)) ∧ weightedL2Sq r δ (fun y => Jz u y (Sum.inl a)) ≤ S_x)
        (_hJz_inr : ∀ u : List (Fin 2), u.length = m + 1 → ∀ b : κ₂,
          InWeightedL2 r δ (fun y => Jz u y (Sum.inr b)) ∧ weightedL2Sq r δ (fun y => Jz u y (Sum.inr b)) ≤ S_v * R_v ^ 2),
        ∀ u : List (Fin 2), u.length = m + 1 →
          InWeightedL2 r δ (fun y => compJet F z Jz m u y 0) ∧
          weightedL2Sq r δ (fun y => compJet F z Jz m u y 0) ≤ C * R_v ^ 2 * (E_exp + S_x + S_v) := by
  let M_z : ℝ := max M_x (M_v * R_max)
  have hMz0 : 0 ≤ M_z := le_trans hMx (le_max_left _ _)
  have hDF : ContDiffOn ℝ ∞ (fderiv ℝ F) Ω := hF.fderiv_of_isOpen hΩ (by simp)
  have hFc : ∀ c : κ₁ ⊕ κ₂, ContDiffOn ℝ ∞ (fun q => fderiv ℝ F q (Pi.single c 1)) Ω :=
    fun c => hDF.clm_apply contDiffOn_const
  choose Ma hMa0 hMa using fun a : κ₁ =>
    norm_le_mul_norm_sub_projInl hΩ hK hKΩ hK_seg (hFc (Sum.inl a)) (fderiv_inl_vanish_of_vanish hΩ hF hF0 a)
  choose Mb hMb using fun b : κ₂ => hK.exists_bound_of_continuousOn ((hFc (Sum.inr b)).continuousOn.mono hKΩ)
  choose Ca hCa0 hCa using fun a : κ₁ =>
    partialWord_comp_vanish_unif_bdd hΩ hK hKΩ hK_seg hMx hMv hRmax 1 (hFc (Sum.inl a))
      (fderiv_inl_vanish_of_vanish hΩ hF hF0 a)
  choose Cb hCb0 hCb using fun b : κ₂ =>
    partialWord_comp_unif_bdd hΩ hK hKΩ hMz0 1 (hFc (Sum.inr b))
  choose Crem hCrem0 hCrem using fun dw : Fin 2 × (Fin m → Fin 2) =>
    remComp_vanish_unif_bdd hΩ hK hKΩ hK_seg hF hF0 hMx hMv hRmax
      (List.ofFn dw.2) (by rw [List.length_ofFn]; exact hm) [dw.1]
  let C_rem_all : ℝ := ∑ dw : Fin 2 × (Fin m → Fin 2), Crem dw
  have hCrem_all0 : 0 ≤ C_rem_all := Finset.sum_nonneg fun dw _ => hCrem0 dw
  let Nκ : ℝ := Fintype.card (κ₁ ⊕ κ₂)
  let C_t1 : ℝ := Nκ * ((∑ a : κ₁, (Ca a * M_x) ^ 2) + (∑ b : κ₂, (Cb b * M_v) ^ 2))
  let C_t2x : ℝ := Nκ * ∑ a : κ₁, (Ma a) ^ 2
  let C_t2v : ℝ := Nκ * ∑ b : κ₂, (max (Mb b) 0) ^ 2
  let C : ℝ := max (4 * C_t1 + 2 * C_rem_all ^ 2) (max (4 * C_t2x) (4 * C_t2v))
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, fun {r} {δ E_exp S_x S_v R_v} hδ hE hE_le hE0 hSx0 hSv0 hRv0 hRv_le hae
    {z} hz hzK hz_inr0 hz_inl hz_inr {Jz} hJz_inl hJz_inr u hu => ?_⟩
  cases u with
  | nil => simp at hu
  | cons d w' =>
    have hw'm : w'.length = m := by simp only [List.length_cons] at hu; omega
    have hnot : ¬ (d :: w').length ≤ m := by omega
    have hcomp_eq : (fun y => compJet F z Jz m (d :: w') y 0) =
        fun y =>
          ((∑ c : κ₁ ⊕ κ₂, fderiv ℝ (fun y' => fderiv ℝ F (z y') (Pi.single c 1)) y (planeDir d) *
              partialWord w' (fun y' => z y' c) y) +
            (∑ c : κ₁ ⊕ κ₂, fderiv ℝ F (z y) (Pi.single c 1) * Jz (d :: w') y c)) +
          fderiv ℝ (remComp F z w') y (planeDir d) := by
      funext y; simp [compJet, hw'm]; congr!
    rw [hcomp_eq]
    have hB0 : ∀ y ∈ r.strip, 0 ≤ Real.exp (-δ * r.distance y) := fun _ _ => (Real.exp_pos _).le
    have hB1 : ∀ y ∈ r.strip, Real.exp (-δ * r.distance y) ≤ 1 := fun y hy => exp_neg_delta_le_one hδ hy
    have hz_dec : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ m →
        ∀ y ∈ r.strip, ‖partialWord u z y‖ ≤ M_z * Real.exp (-δ * r.distance y) := fun u hu1 hum y hy => by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg hMz0 (hB0 y hy))]
      rintro (a | b)
      · rw [partialWord_pi_apply r.isOpen_strip hz u hum y hy (Sum.inl a)]
        exact (hz_inl u hu1 hum y hy a).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hB0 y hy))
      · rw [partialWord_pi_apply r.isOpen_strip hz u hum y hy (Sum.inr b)]
        exact (hz_inr u hu1 hum y hy b).trans
          (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hRv_le hMv).trans (le_max_right _ _)) (hB0 y hy))
    have hz_coord : ∀ c : κ₁ ⊕ κ₂, ContDiffOn ℝ (m : WithTop ℕ∞) (fun y => z y c) r.strip := fun c =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ₁ ⊕ κ₂ => ℝ) c).contDiff.comp_contDiffOn hz
    -- Term 1
    let K1 : κ₁ ⊕ κ₂ → ℝ := Sum.elim (fun a => (Ca a * M_x) ^ 2) (fun b => (Cb b * M_v) ^ 2)
    have ht1_c : ∀ c : κ₁ ⊕ κ₂, InWeightedL2 r δ (fun y =>
        fderiv ℝ (fun y' => fderiv ℝ F (z y') (Pi.single c 1)) y (planeDir d) *
          partialWord w' (fun y' => z y' c) y) ∧
        weightedL2Sq r δ (fun y =>
          fderiv ℝ (fun y' => fderiv ℝ F (z y') (Pi.single c 1)) y (planeDir d) *
            partialWord w' (fun y' => z y' c) y) ≤ K1 c * R_v ^ 2 * E_exp := fun c => by
      have hcd1 : ContinuousOn (fun y =>
          fderiv ℝ (fun y' => fderiv ℝ F (z y') (Pi.single c 1)) y (planeDir d)) r.strip := by
        have hcomp_cd : ContDiffOn ℝ (m : WithTop ℕ∞) (fun y => fderiv ℝ F (z y) (Pi.single c 1)) r.strip :=
          ((hFc c).of_le (WithTop.coe_le_coe.mpr le_top)).comp hz (fun y hy => hKΩ (hzK y hy))
        exact ((hcomp_cd.fderiv_of_isOpen r.isOpen_strip (m := 0) (by simpa using (Nat.cast_le (α := WithTop ℕ∞)).mpr hm)).clm_apply
          contDiffOn_const).continuousOn
      have hcd2 : ContinuousOn (partialWord w' (fun y => z y c)) r.strip :=
        (partialWord_contDiffOn_nat r.isOpen_strip (hz_coord c) w' hw'm.le).continuousOn
      have hmeas := aestronglyMeasurable_of_continuousOn_strip (hcd1.mul hcd2) hae
      cases c with
      | inl a =>
        have hbd : ∀ᵐ y ∂(volume.restrict r.period),
            ‖fderiv ℝ (fun y' => fderiv ℝ F (z y') (Pi.single (Sum.inl a) 1)) y (planeDir d) *
                partialWord w' (fun y' => z y' (Sum.inl a)) y‖ ≤
              (Ca a * M_x * R_v) * (Real.exp (-δ * r.distance y)) ^ 2 := by
          filter_upwards [hae] with y hy
          have h1 : ‖partialWord [d] ((fun q => fderiv ℝ F q (Pi.single (Sum.inl a) 1)) ∘ z) y‖ ≤
              Ca a * R_v * Real.exp (-δ * r.distance y) := by
            simpa using hCa a r.isOpen_strip hm hz hzK hB0 hB1 hRv0 hRv_le hz_inr0 hz_inl hz_inr [d] le_rfl y hy
          have h2 := hz_inl w' (by omega) hw'm.le y hy a
          rw [norm_mul]
          calc _ ≤ (Ca a * R_v * Real.exp (-δ * r.distance y)) * (M_x * Real.exp (-δ * r.distance y)) :=
                mul_le_mul h1 h2 (norm_nonneg _) (by have := hCa0 a; positivity)
            _ = (Ca a * M_x * R_v) * (Real.exp (-δ * r.distance y)) ^ 2 := by ring
        refine ⟨inWeightedL2_of_ae_bound_exp hE hmeas hbd, ?_⟩
        simpa [K1, mul_pow, mul_assoc] using (weightedL2Sq_of_ae_bound_exp_le hE hmeas hbd).trans
          (mul_le_mul_of_nonneg_left hE_le (sq_nonneg _))
      | inr b =>
        have hbd : ∀ᵐ y ∂(volume.restrict r.period),
            ‖fderiv ℝ (fun y' => fderiv ℝ F (z y') (Pi.single (Sum.inr b) 1)) y (planeDir d) *
                partialWord w' (fun y' => z y' (Sum.inr b)) y‖ ≤
              (Cb b * M_v * R_v) * (Real.exp (-δ * r.distance y)) ^ 2 := by
          filter_upwards [hae] with y hy
          have h1 : ‖partialWord [d] ((fun q => fderiv ℝ F q (Pi.single (Sum.inr b) 1)) ∘ z) y‖ ≤
              Cb b * Real.exp (-δ * r.distance y) := by
            simpa using hCb b r.isOpen_strip hm hz hzK hB0 hB1 hz_dec [d] le_rfl y hy
          have h2 := hz_inr w' (by omega) hw'm.le y hy b
          rw [norm_mul]
          calc _ ≤ (Cb b * Real.exp (-δ * r.distance y)) * (M_v * R_v * Real.exp (-δ * r.distance y)) :=
                mul_le_mul h1 h2 (norm_nonneg _) (by have := hCb0 b; positivity)
            _ = (Cb b * M_v * R_v) * (Real.exp (-δ * r.distance y)) ^ 2 := by ring
        refine ⟨inWeightedL2_of_ae_bound_exp hE hmeas hbd, ?_⟩
        simpa [K1, mul_pow, mul_assoc] using (weightedL2Sq_of_ae_bound_exp_le hE hmeas hbd).trans
          (mul_le_mul_of_nonneg_left hE_le (sq_nonneg _))
    have ht1_l2 : InWeightedL2 r δ (fun y =>
        ∑ c : κ₁ ⊕ κ₂, fderiv ℝ (fun y' => fderiv ℝ F (z y') (Pi.single c 1)) y (planeDir d) *
          partialWord w' (fun y' => z y' c) y) :=
      inWeightedL2_finset_sum Finset.univ _ fun c _ => (ht1_c c).1
    have ht1_sq : weightedL2Sq r δ (fun y =>
        ∑ c : κ₁ ⊕ κ₂, fderiv ℝ (fun y' => fderiv ℝ F (z y') (Pi.single c 1)) y (planeDir d) *
          partialWord w' (fun y' => z y' c) y) ≤ C_t1 * R_v ^ 2 * E_exp := by
      have h1 := weightedL2Sq_finset_sum_le Finset.univ
        (fun c y => fderiv ℝ (fun y' => fderiv ℝ F (z y') (Pi.single c 1)) y (planeDir d) *
          partialWord w' (fun y' => z y' c) y) (fun c _ => (ht1_c c).1)
      have h2 : ∑ c : κ₁ ⊕ κ₂, K1 c = (∑ a : κ₁, (Ca a * M_x) ^ 2) + (∑ b : κ₂, (Cb b * M_v) ^ 2) := by
        rw [Fintype.sum_sum_type]; rfl
      have h3 : ∑ c : κ₁ ⊕ κ₂, weightedL2Sq r δ (fun y =>
          fderiv ℝ (fun y' => fderiv ℝ F (z y') (Pi.single c 1)) y (planeDir d) *
            partialWord w' (fun y' => z y' c) y) ≤
          ((∑ a : κ₁, (Ca a * M_x) ^ 2) + (∑ b : κ₂, (Cb b * M_v) ^ 2)) * R_v ^ 2 * E_exp := by
        rw [← h2, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_le_sum fun c _ => (ht1_c c).2
      simpa [C_t1, Nκ, mul_assoc] using h1.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    -- Term 2
    let K2 : κ₁ ⊕ κ₂ → ℝ := Sum.elim (fun a => (Ma a) ^ 2 * R_v ^ 2 * S_x)
      (fun b => (max (Mb b) 0) ^ 2 * R_v ^ 2 * S_v)
    have ht2_c : ∀ c : κ₁ ⊕ κ₂, InWeightedL2 r δ (fun y => fderiv ℝ F (z y) (Pi.single c 1) * Jz (d :: w') y c) ∧
        weightedL2Sq r δ (fun y => fderiv ℝ F (z y) (Pi.single c 1) * Jz (d :: w') y c) ≤ K2 c := fun c => by
      have hmeas := aestronglyMeasurable_of_continuousOn_strip
        ((hFc c).continuousOn.comp hz.continuousOn (fun y hy => hKΩ (hzK y hy))) hae
      cases c with
      | inl a =>
        have hbd : ∀ᵐ y ∂(volume.restrict r.period), ‖fderiv ℝ F (z y) (Pi.single (Sum.inl a) 1)‖ ≤ Ma a * R_v := by
          filter_upwards [hae] with y hy
          exact (hMa a (z y) (hzK y hy)).trans
            (mul_le_mul_of_nonneg_left (norm_sub_projInl_le hRv0 (hz_inr0 y hy)) (hMa0 a))
        refine ⟨inWeightedL2_mul_bdd_left hmeas hbd (hJz_inl (d :: w') hu a).1, ?_⟩
        simpa [K2, mul_pow, mul_assoc] using (weightedL2Sq_mul_bdd_left_le hmeas hbd (hJz_inl (d :: w') hu a).1).trans
          (mul_le_mul_of_nonneg_left (hJz_inl (d :: w') hu a).2 (sq_nonneg _))
      | inr b =>
        have hbd : ∀ᵐ y ∂(volume.restrict r.period), ‖fderiv ℝ F (z y) (Pi.single (Sum.inr b) 1)‖ ≤ max (Mb b) 0 := by
          filter_upwards [hae] with y hy
          exact (hMb b (z y) (hzK y hy)).trans (le_max_left _ _)
        refine ⟨inWeightedL2_mul_bdd_left hmeas hbd (hJz_inr (d :: w') hu b).1, ?_⟩
        have h1 := (weightedL2Sq_mul_bdd_left_le hmeas hbd (hJz_inr (d :: w') hu b).1).trans
          (mul_le_mul_of_nonneg_left (hJz_inr (d :: w') hu b).2 (sq_nonneg _))
        dsimp only [K2, Sum.elim]
        exact h1.trans_eq (by ring)
    have ht2_l2 : InWeightedL2 r δ (fun y => ∑ c : κ₁ ⊕ κ₂, fderiv ℝ F (z y) (Pi.single c 1) * Jz (d :: w') y c) :=
      inWeightedL2_finset_sum Finset.univ _ fun c _ => (ht2_c c).1
    have ht2_sq : weightedL2Sq r δ (fun y => ∑ c : κ₁ ⊕ κ₂, fderiv ℝ F (z y) (Pi.single c 1) * Jz (d :: w') y c) ≤
        C_t2x * R_v ^ 2 * S_x + C_t2v * R_v ^ 2 * S_v := by
      have h1 := weightedL2Sq_finset_sum_le Finset.univ
        (fun c y => fderiv ℝ F (z y) (Pi.single c 1) * Jz (d :: w') y c) (fun c _ => (ht2_c c).1)
      have h2 : ∑ c : κ₁ ⊕ κ₂, weightedL2Sq r δ (fun y => fderiv ℝ F (z y) (Pi.single c 1) * Jz (d :: w') y c) ≤
          ∑ c : κ₁ ⊕ κ₂, K2 c := Finset.sum_le_sum fun c _ => (ht2_c c).2
      have h3 : ∑ c : κ₁ ⊕ κ₂, K2 c =
          (∑ a : κ₁, (Ma a) ^ 2) * R_v ^ 2 * S_x + (∑ b : κ₂, (max (Mb b) 0) ^ 2) * R_v ^ 2 * S_v := by
        rw [Fintype.sum_sum_type]; simp [K2, Finset.sum_mul]
      calc _ ≤ Nκ * ∑ c : κ₁ ⊕ κ₂, K2 c := by
            simpa [Nκ] using h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
        _ = C_t2x * R_v ^ 2 * S_x + C_t2v * R_v ^ 2 * S_v := by rw [h3]; dsimp only [C_t2x, C_t2v]; ring
    -- Term 3
    have ht3_l2 : InWeightedL2 r δ (fun y => fderiv ℝ (remComp F z w') y (planeDir d)) ∧
        weightedL2Sq r δ (fun y => fderiv ℝ (remComp F z w') y (planeDir d)) ≤
          C_rem_all ^ 2 * R_v ^ 2 * E_exp := by
      have hrc := (partialWord_comp_decomp_and_rem r.isOpen_strip hΩ hF hz
        (fun y hy => hKΩ (hzK y hy)) w' (by omega) hw'm.le).2
      have hcd3 : ContinuousOn (fun y => fderiv ℝ (remComp F z w') y (planeDir d)) r.strip :=
        ((hrc.fderiv_of_isOpen r.isOpen_strip (m := 0) (by simp [hw'm])).clm_apply contDiffOn_const).continuousOn
      have hmeas := aestronglyMeasurable_of_continuousOn_strip hcd3 hae
      let wf : Fin m → Fin 2 := fun i => w'.get (i.cast hw'm.symm)
      have hwf : List.ofFn wf = w' := by
        refine List.ext_get (by rw [List.length_ofFn, hw'm]) fun n h1 h2 => by rw [List.get_ofFn]; rfl
      have hCrem_le : Crem (d, wf) ≤ C_rem_all :=
        Finset.single_le_sum (f := Crem) (fun dw _ => hCrem0 dw) (Finset.mem_univ (d, wf))
      have hbd : ∀ᵐ y ∂(volume.restrict r.period),
          ‖fderiv ℝ (remComp F z w') y (planeDir d)‖ ≤
            (C_rem_all * R_v) * (Real.exp (-δ * r.distance y)) ^ 2 := by
        filter_upwards [hae] with y hy
        have h1 := hCrem (d, wf) r.isOpen_strip (by rw [List.length_ofFn])
          (by rw [List.length_singleton, List.length_ofFn]; exact (Nat.add_comm 1 m).le)
          hz hzK hB0 hB1 hRv0 hRv_le hz_inr0 hz_inl hz_inr y hy
        rw [hwf] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCrem_le hRv0) (sq_nonneg _))
      refine ⟨inWeightedL2_of_ae_bound_exp hE hmeas hbd, ?_⟩
      simpa [mul_pow, mul_assoc] using (weightedL2Sq_of_ae_bound_exp_le hE hmeas hbd).trans
        (mul_le_mul_of_nonneg_left hE_le (sq_nonneg _))
    refine ⟨inWeightedL2_add (inWeightedL2_add ht1_l2 ht2_l2) ht3_l2.1, ?_⟩
    have hadd1 := weightedL2Sq_add_le (inWeightedL2_add ht1_l2 ht2_l2) ht3_l2.1
    have hadd2 := weightedL2Sq_add_le ht1_l2 ht2_l2
    have hE_term : (4 * C_t1 + 2 * C_rem_all ^ 2) * (R_v ^ 2 * E_exp) ≤ C * (R_v ^ 2 * E_exp) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (sq_nonneg _) hE0)
    have hSx_term : (4 * C_t2x) * (R_v ^ 2 * S_x) ≤ C * (R_v ^ 2 * S_x) :=
      mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (mul_nonneg (sq_nonneg _) hSx0)
    have hSv_term : (4 * C_t2v) * (R_v ^ 2 * S_v) ≤ C * (R_v ^ 2 * S_v) :=
      mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (mul_nonneg (sq_nonneg _) hSv0)
    linarith [ht1_sq, ht2_sq, ht3_l2.2]

/-- Quantitative `weightedL2Sq` bound for `mulJet JA Jg w` (`w.length ≤ m + 1`). -/
theorem mulJet_unif_l2_bound {r : CylinderRegion} {δ : ℝ} {m : ℕ}
    {JA Jg : List (Fin 2) → PlaneCoord → Fin 1 → ℝ}
    {C_A S_A C_g S_g : ℝ} (hSA : 0 ≤ S_A) (hSg : 0 ≤ S_g)
    (hA_bdd : ∀ u : List (Fin 2), u.length ≤ m →
      AEStronglyMeasurable (fun y => JA u y 0) (volume.restrict r.period) ∧
      ∀ᵐ y ∂(volume.restrict r.period), ‖JA u y 0‖ ≤ C_A)
    (hA_top : ∀ u : List (Fin 2), u.length = m + 1 →
      InWeightedL2 r δ (fun y => JA u y 0) ∧ weightedL2Sq r δ (fun y => JA u y 0) ≤ S_A)
    (hg_bdd : AEStronglyMeasurable (fun y => Jg [] y 0) (volume.restrict r.period) ∧
      ∀ᵐ y ∂(volume.restrict r.period), ‖Jg [] y 0‖ ≤ C_g)
    (hg_l2 : ∀ v : List (Fin 2), v.length ≤ m + 1 →
      InWeightedL2 r δ (fun y => Jg v y 0) ∧ weightedL2Sq r δ (fun y => Jg v y 0) ≤ S_g)
    {w : List (Fin 2)} (hw : w.length ≤ m + 1) :
    InWeightedL2 r δ (fun y => mulJet JA Jg w y 0) ∧
    weightedL2Sq r δ (fun y => mulJet JA Jg w y 0) ≤
      ((2 : ℝ) ^ (m + 1)) ^ 2 * (C_A ^ 2 * S_g + C_g ^ 2 * S_A) := by
  let L : List (PlaneCoord → ℝ) := (leibnizTerms w).map fun p y => JA p.1 y 0 * Jg p.2 y 0
  have hmul_eq : (fun y => mulJet JA Jg w y 0) = fun y => (L.map fun f => f y).sum := by
    funext y; simp [mulJet, L, List.map_map, Function.comp_def]
  rw [hmul_eq]
  have hterm : ∀ f ∈ L, InWeightedL2 r δ f ∧ weightedL2Sq r δ f ≤ C_A ^ 2 * S_g + C_g ^ 2 * S_A := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨p, hp, rfl⟩
    have hpl := leibnizTerms_lengths w p hp
    by_cases hpm : p.1.length ≤ m
    · have h1 := hA_bdd p.1 hpm
      have h2 := hg_l2 p.2 (by omega)
      refine ⟨inWeightedL2_mul_bdd_left h1.1 h1.2 h2.1, ?_⟩
      have hle := (weightedL2Sq_mul_bdd_left_le h1.1 h1.2 h2.1).trans
        (mul_le_mul_of_nonneg_left h2.2 (sq_nonneg _))
      have hpos : 0 ≤ C_g ^ 2 * S_A := mul_nonneg (sq_nonneg _) hSA
      linarith
    · have hp1 : p.1.length = m + 1 := by omega
      have hp2 : p.2 = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hp2]
      have h1 := hA_top p.1 hp1
      have hcomm : (fun y => JA p.1 y 0 * Jg [] y 0) = (fun y => Jg [] y 0 * JA p.1 y 0) := by
        funext y; ring
      rw [hcomm]
      refine ⟨inWeightedL2_mul_bdd_left hg_bdd.1 hg_bdd.2 h1.1, ?_⟩
      have hle := (weightedL2Sq_mul_bdd_left_le hg_bdd.1 hg_bdd.2 h1.1).trans
        (mul_le_mul_of_nonneg_left h1.2 (sq_nonneg _))
      have hpos : 0 ≤ C_A ^ 2 * S_g := mul_nonneg (sq_nonneg _) hSg
      linarith
  refine ⟨inWeightedL2_list_sum L (fun f hf => (hterm f hf).1), ?_⟩
  have h1 := weightedL2Sq_list_sum_le L (fun f hf => (hterm f hf).1)
  have hsum_le : (L.map (weightedL2Sq r δ)).sum ≤ (L.length : ℝ) * (C_A ^ 2 * S_g + C_g ^ 2 * S_A) := by
    have haux : ∀ M : List (PlaneCoord → ℝ),
        (∀ f ∈ M, weightedL2Sq r δ f ≤ C_A ^ 2 * S_g + C_g ^ 2 * S_A) →
        (M.map (weightedL2Sq r δ)).sum ≤ (M.length : ℝ) * (C_A ^ 2 * S_g + C_g ^ 2 * S_A) := by
      intro M; induction M with
      | nil => intro _; simp
      | cons f fs ih =>
        intro hM
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        linarith [hM f (List.mem_cons_self f fs), ih fun g hg => hM g (List.mem_cons_of_mem f hg)]
    exact haux L fun f hf => (hterm f hf).2
  have hLlen : (L.length : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
    have hlen : ∀ l : List (Fin 2), (leibnizTerms l).length = 2 ^ l.length := by
      intro l; induction l with
      | nil => rfl
      | cons _ _ ih => simp only [leibnizTerms, List.length_append, List.length_map, List.length_cons, ih, pow_succ]; ring
    simp only [L, List.length_map, hlen, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) hw
  have hB0 : 0 ≤ C_A ^ 2 * S_g + C_g ^ 2 * S_A := add_nonneg (mul_nonneg (sq_nonneg _) hSg) (mul_nonneg (sq_nonneg _) hSA)
  calc weightedL2Sq r δ (fun y => (L.map fun f => f y).sum)
      ≤ (L.length : ℝ) * ((L.length : ℝ) * (C_A ^ 2 * S_g + C_g ^ 2 * S_A)) :=
        h1.trans (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _))
    _ = (L.length : ℝ) ^ 2 * (C_A ^ 2 * S_g + C_g ^ 2 * S_A) := by ring
    _ ≤ ((2 : ℝ) ^ (m + 1)) ^ 2 * (C_A ^ 2 * S_g + C_g ^ 2 * S_A) :=
        mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) L.length]) hLlen) hB0

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Lip
