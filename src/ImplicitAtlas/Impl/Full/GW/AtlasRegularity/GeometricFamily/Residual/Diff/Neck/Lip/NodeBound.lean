import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Lip.JetBound

/-!
# Parameter-Uniform Term Combinators for Neck Lip Bounds (`NodeBound`)

Packages the `HasCovJet` + quantitative `weightedL2Sq` bounds for:
1. `unif_comp_mul_term`: `F (z y) * g y` for plain smooth `F`,
2. `unif_comp_vanish_mul_term`: `F (z y) * g y` for smooth `F` vanishing on `Sum.inr = 0`,
3. `unif_prod_factor`: product factor `u y * h y` with `C^m` / `C^{m-1}` regularity,
4. `sum_jet_bound` & `add_jet_bound`: combining finite sums and additions of bounded jets.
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

private lemma exp_neg_delta_le_one_nb {r : CylinderRegion} {δ : ℝ} (hδ : 0 < δ) {y : PlaneCoord}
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

/-- Parameter-uniform `HasCovJet` + `weightedL2Sq` bound for `F (z y) * g y` (plain smooth `F`). -/
theorem unif_comp_mul_term {κ : Type} [Fintype κ]
    {Ω K : Set (κ → ℝ)} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {F : (κ → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F Ω)
    {M_z : ℝ} (hMz : 0 ≤ M_z) {m : ℕ} (hm2 : 2 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {r : CylinderRegion} {δ E_exp S_z C_g S_g : ℝ} (_hδ : 0 < δ)
        (_hE : IntegrableOn (fun y => Real.exp (-2 * δ * r.distance y)) r.period volume)
        (_hE_le : (∫ y in r.period, Real.exp (-2 * δ * r.distance y)) ≤ E_exp)
        (_hE0 : 0 ≤ E_exp) (_hSz0 : 0 ≤ S_z) (_hCg0 : 0 ≤ C_g) (_hSg0 : 0 ≤ S_g)
        (_hae : ∀ᵐ y ∂(volume.restrict r.period), y ∈ r.strip)
        {z : PlaneCoord → κ → ℝ} {Jz : List (Fin 2) → PlaneCoord → κ → ℝ}
        (_hz : ContDiffOn ℝ (m : WithTop ℕ∞) z r.strip)
        (_hzK : ∀ y ∈ r.strip, z y ∈ K)
        (_hz_dec : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ m →
          ∀ y ∈ r.strip, ‖partialWord u z y‖ ≤ M_z * Real.exp (-δ * r.distance y))
        (_hJz : HasCovJet r.strip 0 (m + 1) z Jz)
        (_hJz_top : ∀ u : List (Fin 2), u.length = m + 1 → ∀ a : κ,
          InWeightedL2 r δ (fun y => Jz u y a) ∧ weightedL2Sq r δ (fun y => Jz u y a) ≤ S_z)
        {g : PlaneCoord → ℝ} {Jg : List (Fin 2) → PlaneCoord → Fin 1 → ℝ}
        (_hg_cd : ContDiffOn ℝ ((m - 1 : ℕ) : WithTop ℕ∞) g r.strip)
        (_hJg : HasCovJet r.strip 0 (m + 1) (fun y _ => g y) Jg)
        (_hJg_bdd : AEStronglyMeasurable (fun y => Jg [] y 0) (volume.restrict r.period) ∧
          ∀ᵐ y ∂(volume.restrict r.period), ‖Jg [] y 0‖ ≤ C_g)
        (_hJg_l2 : ∀ v : List (Fin 2), v.length ≤ m + 1 →
          InWeightedL2 r δ (fun y => Jg v y 0) ∧ weightedL2Sq r δ (fun y => Jg v y 0) ≤ S_g),
        ∃ J : List (Fin 2) → PlaneCoord → Fin 1 → ℝ,
          HasCovJet r.strip 0 (m + 1) (fun y _ => F (z y) * g y) J ∧
          ∀ w : List (Fin 2), w.length ≤ m + 1 →
            InWeightedL2 r δ (fun y => J w y 0) ∧
            weightedL2Sq r δ (fun y => J w y 0) ≤ C * (S_g + C_g ^ 2 * (E_exp + S_z)) := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨C_A, hCA0, hCA⟩ := partialWord_comp_unif_bdd hΩ hK hKΩ hMz m hF
  obtain ⟨C_top, hCtop0, hCtop⟩ := compJet_unif_l2_bound hΩ hK hKΩ hF hMz hm1
  let C : ℝ := ((2 : ℝ) ^ (m + 1)) ^ 2 * max (C_A ^ 2) C_top
  refine ⟨C, by positivity, fun {r} {δ E_exp S_z C_g S_g} hδ hE hE_le hE0 hSz0 hCg0 hSg0 hae
    {z} {Jz} hz hzK hz_dec hJz hJz_top {g} {Jg} hg_cd hJg hJg_bdd hJg_l2 => ?_⟩
  have hJA := hasCovJet_comp_top r.isOpen_strip hΩ hF hm1 hz (fun y hy => hKΩ (hzK y hy)) hJz
  have hA_cd : ContDiffOn ℝ (m : WithTop ℕ∞) (fun y => F (z y)) r.strip :=
    (hF.of_le (WithTop.coe_le_coe.mpr le_top)).comp hz (fun y hy => hKΩ (hzK y hy))
  have hmul_jet : HasCovJet r.strip 0 (m + 1) (fun y _ => F (z y) * g y)
      (mulJet (compJet F z Jz m) Jg) :=
    hasCovJet_mul_c1 r.isOpen_strip (k := m + 1) (by omega)
      (A := fun y _ => F (z y)) (g := fun y _ => g y)
      (by simpa using hA_cd) (by simpa [show m + 1 - 2 = m - 1 by omega] using hg_cd) hJA hJg
  have hB0 : ∀ y ∈ r.strip, 0 ≤ Real.exp (-δ * r.distance y) := fun _ _ => (Real.exp_pos _).le
  have hB1 : ∀ y ∈ r.strip, Real.exp (-δ * r.distance y) ≤ 1 := fun y hy => exp_neg_delta_le_one_nb hδ hy
  have hJA_bdd : ∀ u : List (Fin 2), u.length ≤ m →
      AEStronglyMeasurable (fun y => compJet F z Jz m u y 0) (volume.restrict r.period) ∧
      ∀ᵐ y ∂(volume.restrict r.period), ‖compJet F z Jz m u y 0‖ ≤ C_A := fun u hu => by
    have heq : (fun y => compJet F z Jz m u y 0) = partialWord u (F ∘ z) := funext fun y => by
      simp [compJet, hu]
    refine ⟨heq ▸ aestronglyMeasurable_of_continuousOn_strip
      (partialWord_contDiffOn_nat r.isOpen_strip hA_cd u hu).continuousOn hae, ?_⟩
    filter_upwards [hae] with y hy
    rw [congrFun heq y]
    have h1 := hCA r.isOpen_strip le_rfl hz hzK hB0 hB1 hz_dec u hu y hy
    by_cases hu0 : u = []
    · simpa [hu0] using h1
    · rw [if_neg hu0] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left (hB1 y hy) hCA0).trans_eq (mul_one _))
  have hJA_top := hCtop hδ hE hE_le hE0 hSz0 hae hz hzK hz_dec hJz_top
  refine ⟨mulJet (compJet F z Jz m) Jg, hmul_jet, fun w hw => ?_⟩
  obtain ⟨hl2, hsq⟩ := mulJet_unif_l2_bound (C_A := C_A) (S_A := C_top * (E_exp + S_z))
    (C_g := C_g) (S_g := S_g) (mul_nonneg hCtop0 (add_nonneg hE0 hSz0)) hSg0
    hJA_bdd hJA_top hJg_bdd hJg_l2 hw
  refine ⟨hl2, hsq.trans ?_⟩
  have h1 : C_A ^ 2 * S_g + C_g ^ 2 * (C_top * (E_exp + S_z)) ≤
      max (C_A ^ 2) C_top * (S_g + C_g ^ 2 * (E_exp + S_z)) := by
    have ha : C_A ^ 2 * S_g ≤ max (C_A ^ 2) C_top * S_g :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hSg0
    have hb : C_top * (C_g ^ 2 * (E_exp + S_z)) ≤ max (C_A ^ 2) C_top * (C_g ^ 2 * (E_exp + S_z)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (sq_nonneg _) (add_nonneg hE0 hSz0))
    linarith
  dsimp only [C]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)

/-- Parameter-uniform `HasCovJet` + `weightedL2Sq` bound for `F (z y) * g y` when `F` vanishes
on `{q | ∀ b, q (Sum.inr b) = 0}`, gaining an explicit factor of `R_v ^ 2`. -/
theorem unif_comp_vanish_mul_term {κ₁ κ₂ : Type} [Fintype κ₁] [Fintype κ₂]
    {Ω K : Set (κ₁ ⊕ κ₂ → ℝ)} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hK_seg : ∀ q ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, projInl q + t • (q - projInl q) ∈ K)
    {F : (κ₁ ⊕ κ₂ → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F Ω)
    (hF0 : ∀ q ∈ Ω, (∀ b : κ₂, q (Sum.inr b) = 0) → F q = 0)
    {M_x M_v R_max : ℝ} (hMx : 0 ≤ M_x) (hMv : 0 ≤ M_v) (hRmax : 0 ≤ R_max)
    {m : ℕ} (hm2 : 2 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {r : CylinderRegion} {δ E_exp S_x S_v R_v C_g S_g : ℝ} (_hδ : 0 < δ)
        (_hE : IntegrableOn (fun y => Real.exp (-2 * δ * r.distance y)) r.period volume)
        (_hE_le : (∫ y in r.period, Real.exp (-2 * δ * r.distance y)) ≤ E_exp)
        (_hE0 : 0 ≤ E_exp) (_hSx0 : 0 ≤ S_x) (_hSv0 : 0 ≤ S_v)
        (_hRv0 : 0 ≤ R_v) (_hRv_le : R_v ≤ R_max) (_hCg0 : 0 ≤ C_g) (_hSg0 : 0 ≤ S_g)
        (_hae : ∀ᵐ y ∂(volume.restrict r.period), y ∈ r.strip)
        {z : PlaneCoord → κ₁ ⊕ κ₂ → ℝ} {Jz : List (Fin 2) → PlaneCoord → κ₁ ⊕ κ₂ → ℝ}
        (_hz : ContDiffOn ℝ (m : WithTop ℕ∞) z r.strip)
        (_hzK : ∀ y ∈ r.strip, z y ∈ K)
        (_hz_inr0 : ∀ y ∈ r.strip, ∀ b : κ₂, ‖z y (Sum.inr b)‖ ≤ R_v)
        (_hz_inl : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ m →
          ∀ y ∈ r.strip, ∀ a : κ₁, ‖partialWord u (fun y' => z y' (Sum.inl a)) y‖ ≤ M_x * Real.exp (-δ * r.distance y))
        (_hz_inr : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ m →
          ∀ y ∈ r.strip, ∀ b : κ₂, ‖partialWord u (fun y' => z y' (Sum.inr b)) y‖ ≤ M_v * R_v * Real.exp (-δ * r.distance y))
        (_hJz : HasCovJet r.strip 0 (m + 1) z Jz)
        (_hJz_inl : ∀ u : List (Fin 2), u.length = m + 1 → ∀ a : κ₁,
          InWeightedL2 r δ (fun y => Jz u y (Sum.inl a)) ∧ weightedL2Sq r δ (fun y => Jz u y (Sum.inl a)) ≤ S_x)
        (_hJz_inr : ∀ u : List (Fin 2), u.length = m + 1 → ∀ b : κ₂,
          InWeightedL2 r δ (fun y => Jz u y (Sum.inr b)) ∧ weightedL2Sq r δ (fun y => Jz u y (Sum.inr b)) ≤ S_v * R_v ^ 2)
        {g : PlaneCoord → ℝ} {Jg : List (Fin 2) → PlaneCoord → Fin 1 → ℝ}
        (_hg_cd : ContDiffOn ℝ ((m - 1 : ℕ) : WithTop ℕ∞) g r.strip)
        (_hJg : HasCovJet r.strip 0 (m + 1) (fun y _ => g y) Jg)
        (_hJg_bdd : AEStronglyMeasurable (fun y => Jg [] y 0) (volume.restrict r.period) ∧
          ∀ᵐ y ∂(volume.restrict r.period), ‖Jg [] y 0‖ ≤ C_g)
        (_hJg_l2 : ∀ v : List (Fin 2), v.length ≤ m + 1 →
          InWeightedL2 r δ (fun y => Jg v y 0) ∧ weightedL2Sq r δ (fun y => Jg v y 0) ≤ S_g),
        ∃ J : List (Fin 2) → PlaneCoord → Fin 1 → ℝ,
          HasCovJet r.strip 0 (m + 1) (fun y _ => F (z y) * g y) J ∧
          ∀ w : List (Fin 2), w.length ≤ m + 1 →
            InWeightedL2 r δ (fun y => J w y 0) ∧
            weightedL2Sq r δ (fun y => J w y 0) ≤ C * R_v ^ 2 * (S_g + C_g ^ 2 * (E_exp + S_x + S_v)) := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨C_A, hCA0, hCA⟩ := partialWord_comp_vanish_unif_bdd hΩ hK hKΩ hK_seg hMx hMv hRmax m hF hF0
  obtain ⟨C_top, hCtop0, hCtop⟩ := compJet_vanish_unif_l2_bound hΩ hK hKΩ hK_seg hF hF0 hMx hMv hRmax hm1
  let C : ℝ := ((2 : ℝ) ^ (m + 1)) ^ 2 * max (C_A ^ 2) C_top
  refine ⟨C, by positivity, fun {r} {δ E_exp S_x S_v R_v C_g S_g} hδ hE hE_le hE0 hSx0 hSv0
    hRv0 hRv_le hCg0 hSg0 hae {z} {Jz} hz hzK hz_inr0 hz_inl hz_inr hJz hJz_inl hJz_inr
    {g} {Jg} hg_cd hJg hJg_bdd hJg_l2 => ?_⟩
  have hJA := hasCovJet_comp_top r.isOpen_strip hΩ hF hm1 hz (fun y hy => hKΩ (hzK y hy)) hJz
  have hA_cd : ContDiffOn ℝ (m : WithTop ℕ∞) (fun y => F (z y)) r.strip :=
    (hF.of_le (WithTop.coe_le_coe.mpr le_top)).comp hz (fun y hy => hKΩ (hzK y hy))
  have hmul_jet : HasCovJet r.strip 0 (m + 1) (fun y _ => F (z y) * g y)
      (mulJet (compJet F z Jz m) Jg) :=
    hasCovJet_mul_c1 r.isOpen_strip (k := m + 1) (by omega)
      (A := fun y _ => F (z y)) (g := fun y _ => g y)
      (by simpa using hA_cd) (by simpa [show m + 1 - 2 = m - 1 by omega] using hg_cd) hJA hJg
  have hB0 : ∀ y ∈ r.strip, 0 ≤ Real.exp (-δ * r.distance y) := fun _ _ => (Real.exp_pos _).le
  have hB1 : ∀ y ∈ r.strip, Real.exp (-δ * r.distance y) ≤ 1 := fun y hy => exp_neg_delta_le_one_nb hδ hy
  have hJA_bdd : ∀ u : List (Fin 2), u.length ≤ m →
      AEStronglyMeasurable (fun y => compJet F z Jz m u y 0) (volume.restrict r.period) ∧
      ∀ᵐ y ∂(volume.restrict r.period), ‖compJet F z Jz m u y 0‖ ≤ C_A * R_v := fun u hu => by
    have heq : (fun y => compJet F z Jz m u y 0) = partialWord u (F ∘ z) := funext fun y => by
      simp [compJet, hu]
    refine ⟨heq ▸ aestronglyMeasurable_of_continuousOn_strip
      (partialWord_contDiffOn_nat r.isOpen_strip hA_cd u hu).continuousOn hae, ?_⟩
    filter_upwards [hae] with y hy
    rw [congrFun heq y]
    have h1 := hCA r.isOpen_strip le_rfl hz hzK hB0 hB1 hRv0 hRv_le hz_inr0 hz_inl hz_inr u hu y hy
    by_cases hu0 : u = []
    · simpa [hu0] using h1
    · rw [if_neg hu0] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left (hB1 y hy) (mul_nonneg hCA0 hRv0)).trans_eq (mul_one _))
  have hJA_top := hCtop hδ hE hE_le hE0 hSx0 hSv0 hRv0 hRv_le hae hz hzK hz_inr0 hz_inl hz_inr hJz_inl hJz_inr
  refine ⟨mulJet (compJet F z Jz m) Jg, hmul_jet, fun w hw => ?_⟩
  obtain ⟨hl2, hsq⟩ := mulJet_unif_l2_bound (C_A := C_A * R_v)
    (S_A := C_top * R_v ^ 2 * (E_exp + S_x + S_v)) (C_g := C_g) (S_g := S_g)
    (mul_nonneg (mul_nonneg hCtop0 (sq_nonneg _)) (by linarith)) hSg0
    hJA_bdd hJA_top hJg_bdd hJg_l2 hw
  refine ⟨hl2, hsq.trans ?_⟩
  have h1 : (C_A * R_v) ^ 2 * S_g + C_g ^ 2 * (C_top * R_v ^ 2 * (E_exp + S_x + S_v)) ≤
      max (C_A ^ 2) C_top * R_v ^ 2 * (S_g + C_g ^ 2 * (E_exp + S_x + S_v)) := by
    have ha : C_A ^ 2 * (R_v ^ 2 * S_g) ≤ max (C_A ^ 2) C_top * (R_v ^ 2 * S_g) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (sq_nonneg _) hSg0)
    have hb : C_top * (R_v ^ 2 * (C_g ^ 2 * (E_exp + S_x + S_v))) ≤
        max (C_A ^ 2) C_top * (R_v ^ 2 * (C_g ^ 2 * (E_exp + S_x + S_v))) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _)
        (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (by linarith)))
    linarith [show (C_A * R_v) ^ 2 * S_g = C_A ^ 2 * (R_v ^ 2 * S_g) by ring]
  have h2 : ((2 : ℝ) ^ (m + 1)) ^ 2 *
      (max (C_A ^ 2) C_top * R_v ^ 2 * (S_g + C_g ^ 2 * (E_exp + S_x + S_v))) =
      C * R_v ^ 2 * (S_g + C_g ^ 2 * (E_exp + S_x + S_v)) := by
    dsimp only [C]; ring
  rw [← h2]
  exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)

/-- Product factor combinator: combines a `C^m` factor `u` with a `C^{m-1}` factor `h`. -/
theorem unif_prod_factor {r : CylinderRegion} {δ : ℝ} {m : ℕ} (hm2 : 2 ≤ m)
    {u h : PlaneCoord → ℝ} {Ju Jh : List (Fin 2) → PlaneCoord → Fin 1 → ℝ}
    {C_u S_u C_h S_h : ℝ} (hCu0 : 0 ≤ C_u) (hSu0 : 0 ≤ S_u) (hCh0 : 0 ≤ C_h) (hSh0 : 0 ≤ S_h)
    (hu_cd : ContDiffOn ℝ (m : WithTop ℕ∞) u r.strip)
    (hh_cd : ContDiffOn ℝ ((m - 1 : ℕ) : WithTop ℕ∞) h r.strip)
    (hJu : HasCovJet r.strip 0 (m + 1) (fun y _ => u y) Ju)
    (hJh : HasCovJet r.strip 0 (m + 1) (fun y _ => h y) Jh)
    (hJu_bdd : ∀ w : List (Fin 2), w.length ≤ m →
      AEStronglyMeasurable (fun y => Ju w y 0) (volume.restrict r.period) ∧
      ∀ᵐ y ∂(volume.restrict r.period), ‖Ju w y 0‖ ≤ C_u)
    (hJu_top : ∀ w : List (Fin 2), w.length = m + 1 →
      InWeightedL2 r δ (fun y => Ju w y 0) ∧ weightedL2Sq r δ (fun y => Ju w y 0) ≤ S_u)
    (hJh_bdd : AEStronglyMeasurable (fun y => Jh [] y 0) (volume.restrict r.period) ∧
      ∀ᵐ y ∂(volume.restrict r.period), ‖Jh [] y 0‖ ≤ C_h)
    (hJh_l2 : ∀ v : List (Fin 2), v.length ≤ m + 1 →
      InWeightedL2 r δ (fun y => Jh v y 0) ∧ weightedL2Sq r δ (fun y => Jh v y 0) ≤ S_h) :
    ContDiffOn ℝ ((m - 1 : ℕ) : WithTop ℕ∞) (fun y => u y * h y) r.strip ∧
    HasCovJet r.strip 0 (m + 1) (fun y _ => u y * h y) (mulJet Ju Jh) ∧
    (AEStronglyMeasurable (fun y => mulJet Ju Jh [] y 0) (volume.restrict r.period) ∧
      ∀ᵐ y ∂(volume.restrict r.period), ‖mulJet Ju Jh [] y 0‖ ≤ C_u * C_h) ∧
    ∀ w : List (Fin 2), w.length ≤ m + 1 →
      InWeightedL2 r δ (fun y => mulJet Ju Jh w y 0) ∧
      weightedL2Sq r δ (fun y => mulJet Ju Jh w y 0) ≤
        ((2 : ℝ) ^ (m + 1)) ^ 2 * (C_u ^ 2 * S_h + C_h ^ 2 * S_u) := by
  refine ⟨(hu_cd.of_le (by exact_mod_cast Nat.sub_le m 1)).mul hh_cd,
    hasCovJet_mul_c1 r.isOpen_strip (k := m + 1) (by omega)
      (A := fun y _ => u y) (g := fun y _ => h y)
      (by simpa using hu_cd) (by simpa [show m + 1 - 2 = m - 1 by omega] using hh_cd) hJu hJh,
    ?_, fun w hw => mulJet_unif_l2_bound hSu0 hSh0 hJu_bdd hJu_top hJh_bdd hJh_l2 hw⟩
  have hnil : (fun y => mulJet Ju Jh [] y 0) = fun y => Ju [] y 0 * Jh [] y 0 := by
    funext y; simp [mulJet, leibnizTerms]
  rw [hnil]
  refine ⟨(hJu_bdd [] (by simp)).1.mul hJh_bdd.1, ?_⟩
  filter_upwards [(hJu_bdd [] (by simp)).2, hJh_bdd.2] with y hu_y hh_y
  rw [congrFun hnil y, norm_mul]
  exact mul_le_mul hu_y hh_y (norm_nonneg _) hCu0

/-- Finite sum combinator for bounded jets. -/
lemma sum_jet_bound {α : Type} [Fintype α] {r : CylinderRegion} {δ : ℝ} {k : ℕ}
    {f : α → PlaneCoord → ℝ} {B : α → ℝ}
    (h : ∀ x : α, ∃ J : List (Fin 2) → PlaneCoord → Fin 1 → ℝ,
      HasCovJet r.strip 0 k (fun y _ => f x y) J ∧
      ∀ w : List (Fin 2), w.length ≤ k →
        InWeightedL2 r δ (fun y => J w y 0) ∧ weightedL2Sq r δ (fun y => J w y 0) ≤ B x) :
    ∃ J : List (Fin 2) → PlaneCoord → Fin 1 → ℝ,
      HasCovJet r.strip 0 k (fun y _ => ∑ x : α, f x y) J ∧
      ∀ w : List (Fin 2), w.length ≤ k →
        InWeightedL2 r δ (fun y => J w y 0) ∧
        weightedL2Sq r δ (fun y => J w y 0) ≤ (Fintype.card α : ℝ) * ∑ x : α, B x := by
  choose J hJ hJl2 using h
  refine ⟨fun w y i => ∑ x : α, J x w y i,
    hasCovJet_finset_sum r.isOpen_strip Finset.univ (fun x y _ => f x y) J (fun x _ => hJ x),
    fun w hw => ⟨inWeightedL2_finset_sum Finset.univ _ (fun x _ => (hJl2 x w hw).1), ?_⟩⟩
  have h1 := weightedL2Sq_finset_sum_le Finset.univ (fun x y => J x w y 0) (fun x _ => (hJl2 x w hw).1)
  exact h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => (hJl2 x w hw).2) (Nat.cast_nonneg _))

/-- Binary addition combinator for bounded jets. -/
lemma add_jet_bound {r : CylinderRegion} {δ B₁ B₂ : ℝ} {k : ℕ} {f₁ f₂ : PlaneCoord → ℝ}
    (h₁ : ∃ J₁ : List (Fin 2) → PlaneCoord → Fin 1 → ℝ,
      HasCovJet r.strip 0 k (fun y _ => f₁ y) J₁ ∧
      ∀ w : List (Fin 2), w.length ≤ k →
        InWeightedL2 r δ (fun y => J₁ w y 0) ∧ weightedL2Sq r δ (fun y => J₁ w y 0) ≤ B₁)
    (h₂ : ∃ J₂ : List (Fin 2) → PlaneCoord → Fin 1 → ℝ,
      HasCovJet r.strip 0 k (fun y _ => f₂ y) J₂ ∧
      ∀ w : List (Fin 2), w.length ≤ k →
        InWeightedL2 r δ (fun y => J₂ w y 0) ∧ weightedL2Sq r δ (fun y => J₂ w y 0) ≤ B₂) :
    ∃ J : List (Fin 2) → PlaneCoord → Fin 1 → ℝ,
      HasCovJet r.strip 0 k (fun y _ => f₁ y + f₂ y) J ∧
      ∀ w : List (Fin 2), w.length ≤ k →
        InWeightedL2 r δ (fun y => J w y 0) ∧ weightedL2Sq r δ (fun y => J w y 0) ≤ 2 * (B₁ + B₂) := by
  rcases h₁ with ⟨J₁, hJ₁, hl₁⟩
  rcases h₂ with ⟨J₂, hJ₂, hl₂⟩
  refine ⟨fun w y i => J₁ w y i + J₂ w y i, hasCovJet_add r.isOpen_strip hJ₁ hJ₂, fun w hw => ?_⟩
  refine ⟨inWeightedL2_add (hl₁ w hw).1 (hl₂ w hw).1, ?_⟩
  linarith [weightedL2Sq_add_le (hl₁ w hw).1 (hl₂ w hw).1, (hl₁ w hw).2, (hl₂ w hw).2]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Lip
