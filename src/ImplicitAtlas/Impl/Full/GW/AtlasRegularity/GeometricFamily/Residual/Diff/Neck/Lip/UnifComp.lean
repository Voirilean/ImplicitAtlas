import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist.RemDecay

/-!
# Parameter-Uniform Composition & Vanishing-on-Zero Bounds (`UnifComp`)

Provides parameter-uniform (`z`-independent) bounds for `partialWord l (F ∘ z)` and
`partialWord l (remComp F z w)` on an open set `U ⊆ PlaneCoord` when `z y ∈ K ⊆ Ω`:
1. `partialWord_comp_unif_bdd`: `‖partialWord l (F ∘ z) y‖ ≤ C * (if l = [] then 1 else B y)`.
2. `partialWord_comp_vanish_unif_bdd`: when `F` vanishes on `{q | ∀ b, q (Sum.inr b) = 0}` and
   `‖z y (Sum.inr b)‖ ≤ R_v`, `‖partialWord u (z · (Sum.inr b)) y‖ ≤ M_v * R_v * B y`,
   we gain an explicit factor of `R_v`: `‖partialWord l (F ∘ z) y‖ ≤ C * R_v * (if l = [] then 1 else B y)`.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
open Set Filter
open scoped Topology ContDiff Classical

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Lip

set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

/-- Zero out the `Sum.inr` block of a vector in `(κ₁ ⊕ κ₂) → ℝ`. -/
def projInl {κ₁ κ₂ : Type} (q : κ₁ ⊕ κ₂ → ℝ) : κ₁ ⊕ κ₂ → ℝ
  | Sum.inl a => q (Sum.inl a)
  | Sum.inr _ => 0

lemma norm_sub_projInl_le {κ₁ κ₂ : Type} [Fintype κ₁] [Fintype κ₂]
    {q : κ₁ ⊕ κ₂ → ℝ} {R_v : ℝ} (hRv : 0 ≤ R_v)
    (hq : ∀ b : κ₂, ‖q (Sum.inr b)‖ ≤ R_v) :
    ‖q - projInl q‖ ≤ R_v := by
  rw [pi_norm_le_iff_of_nonneg hRv]
  rintro (a | b)
  · simp [projInl, hRv]
  · simpa [projInl] using hq b

/-- Mean Value Theorem bound on a segment-closed compact set `K ⊆ Ω` for a smooth function
vanishing on `{q | ∀ b, q (Sum.inr b) = 0}`. -/
lemma norm_le_mul_norm_sub_projInl {κ₁ κ₂ : Type} [Fintype κ₁] [Fintype κ₂]
    {Ω K : Set (κ₁ ⊕ κ₂ → ℝ)} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hK_seg : ∀ q ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, projInl q + t • (q - projInl q) ∈ K)
    {F : (κ₁ ⊕ κ₂ → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F Ω)
    (hF0 : ∀ q ∈ Ω, (∀ b : κ₂, q (Sum.inr b) = 0) → F q = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q ∈ K, ‖F q‖ ≤ M * ‖q - projInl q‖ := by
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn
    ((hF.continuousOn_fderiv_of_isOpen hΩ (by simp)).mono hKΩ)
  refine ⟨max M₀ 0, le_max_right _ _, fun q hq => ?_⟩
  let γ : ℝ → (κ₁ ⊕ κ₂ → ℝ) := fun t => projInl q + t • (q - projInl q)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (F ∘ γ) (fderiv ℝ F (γ t) (q - projInl q)) (Icc (0 : ℝ) 1) t := by
    intro t ht
    have hγt : γ t ∈ Ω := hKΩ (hK_seg q hq t ht)
    have hFdiff : DifferentiableAt ℝ F (γ t) :=
      (hF.contDiffAt (hΩ.mem_nhds hγt)).differentiableAt (by simp)
    have hγd : HasDerivAt γ (q - projInl q) t := by
      simpa using ((hasDerivAt_id t).smul_const (q - projInl q)).const_add (projInl q)
    exact (hFdiff.hasFDerivAt.comp_hasDerivAt t hγd).hasDerivWithinAt
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ F (γ t) (q - projInl q)‖ ≤ max M₀ 0 * ‖q - projInl q‖ := fun t ht =>
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ((hM₀ _ (hK_seg q hq t ht)).trans (le_max_left _ _))
        (norm_nonneg _))
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd
    (convex_Icc (0 : ℝ) 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have h0 : (F ∘ γ) 0 = 0 := by
    change F (projInl q + (0 : ℝ) • (q - projInl q)) = 0
    rw [zero_smul, add_zero]
    exact hF0 (projInl q) (hKΩ (by simpa using hK_seg q hq 0 (left_mem_Icc.mpr zero_le_one)))
      (fun _ => rfl)
  have h1 : (F ∘ γ) 1 = F q := by
    change F (projInl q + (1 : ℝ) • (q - projInl q)) = F q
    rw [one_smul, add_sub_cancel]
  rw [h0, h1, sub_zero] at hmvt
  simpa using hmvt

/-- Differentiating in a `Sum.inl a` direction preserves vanishing on `{q | ∀ b, q (Sum.inr b) = 0}`. -/
lemma fderiv_inl_vanish_of_vanish {κ₁ κ₂ : Type} [Fintype κ₁] [Fintype κ₂]
    {Ω : Set (κ₁ ⊕ κ₂ → ℝ)} (hΩ : IsOpen Ω)
    {F : (κ₁ ⊕ κ₂ → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F Ω)
    (hF0 : ∀ q ∈ Ω, (∀ b : κ₂, q (Sum.inr b) = 0) → F q = 0) (a : κ₁) :
    ∀ q ∈ Ω, (∀ b : κ₂, q (Sum.inr b) = 0) → fderiv ℝ F q (Pi.single (Sum.inl a) 1) = 0 := by
  intro q hq hq0
  let e : κ₁ ⊕ κ₂ → ℝ := Pi.single (Sum.inl a) 1
  have hγ_cont : Continuous (fun t : ℝ => q + t • e) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hev : (fun t : ℝ => F (q + t • e)) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
    filter_upwards [(hΩ.preimage hγ_cont).mem_nhds (by simpa using hq)] with t ht
    refine hF0 (q + t • e) ht fun b => ?_
    simp [e, hq0 b]
  have hFdiff : DifferentiableAt ℝ F q := (hF.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp)
  have hγd : HasDerivAt (fun t : ℝ => q + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add q
  have hFdiff0 : HasFDerivAt F (fderiv ℝ F q) (q + (0 : ℝ) • e) := by
    simpa using hFdiff.hasFDerivAt
  have hd : HasDerivAt (fun t : ℝ => F (q + t • e)) (fderiv ℝ F q e) 0 :=
    hFdiff0.comp_hasDerivAt 0 hγd
  rw [← hd.deriv, hev.deriv_eq, deriv_const]

private lemma list_norm_sum_le_u (L : List ℝ) : ‖L.sum‖ ≤ (L.map norm).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => exact (norm_add_le x xs.sum).trans (add_le_add_left ih _)

private lemma leibnizTerms_len (l : List (Fin 2)) : (leibnizTerms l).length = 2 ^ l.length := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    simp only [leibnizTerms, List.length_append, List.length_map, List.length_cons, ih, pow_succ]
    ring

private lemma partialWord_mul_unif_le {U : Set PlaneCoord} (hU : IsOpen U) {n : ℕ}
    {f g : PlaneCoord → ℝ} (hf : ContDiffOn ℝ (n : WithTop ℕ∞) f U)
    (hg : ContDiffOn ℝ (n : WithTop ℕ∞) g U)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (_hC₂ : 0 ≤ C₂) {B₁ B₂ : PlaneCoord → ℝ}
    (hB₁ : ∀ y ∈ U, 0 ≤ B₁ y) (_hB₂ : ∀ y ∈ U, 0 ≤ B₂ y)
    (hfb : ∀ p : List (Fin 2), p.length ≤ n → ∀ y ∈ U, ‖partialWord p f y‖ ≤ C₁ * B₁ y)
    (hgb : ∀ q : List (Fin 2), q.length ≤ n → ∀ y ∈ U, ‖partialWord q g y‖ ≤ C₂ * B₂ y)
    {l : List (Fin 2)} (hl : l.length ≤ n) {y : PlaneCoord} (hy : y ∈ U) :
    ‖partialWord l (fun y' => f y' * g y') y‖ ≤
      ((2 : ℝ) ^ l.length * C₁ * C₂) * (B₁ y * B₂ y) := by
  rw [partialWord_mul_eq hU hf hg l hl y hy]
  have hle : ((leibnizTerms l).map fun p => ‖partialWord p.1 f y * partialWord p.2 g y‖).sum ≤
      ((leibnizTerms l).length : ℝ) * (C₁ * C₂ * (B₁ y * B₂ y)) := by
    have haux : ∀ L : List (List (Fin 2) × List (Fin 2)),
        (∀ p ∈ L, ‖partialWord p.1 f y * partialWord p.2 g y‖ ≤ C₁ * C₂ * (B₁ y * B₂ y)) →
        (L.map fun p => ‖partialWord p.1 f y * partialWord p.2 g y‖).sum ≤
          (L.length : ℝ) * (C₁ * C₂ * (B₁ y * B₂ y)) := by
      intro L; induction L with
      | nil => intro _; simp
      | cons p ps ih =>
        intro hL
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        linarith [hL p (List.mem_cons_self p ps), ih fun q hq => hL q (List.mem_cons_of_mem p hq)]
    refine haux (leibnizTerms l) fun p hp => ?_
    have hpl := leibnizTerms_lengths l p hp
    rw [norm_mul]
    calc ‖partialWord p.1 f y‖ * ‖partialWord p.2 g y‖
        ≤ (C₁ * B₁ y) * (C₂ * B₂ y) :=
          mul_le_mul (hfb p.1 (by omega) y hy) (hgb p.2 (by omega) y hy) (norm_nonneg _)
            (mul_nonneg hC₁ (hB₁ y hy))
      _ = C₁ * C₂ * (B₁ y * B₂ y) := by ring
  refine (list_norm_sum_le_u _).trans ?_
  rw [List.map_map]
  simpa [Function.comp_def, leibnizTerms_len, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using hle

private lemma partialWord_single_comp {κ : Type} [Fintype κ]
    {Ω : Set (κ → ℝ)} (hΩ : IsOpen Ω) {F : (κ → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F Ω)
    {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ} (hm : 1 ≤ m)
    {z : PlaneCoord → κ → ℝ} (hz : ContDiffOn ℝ (m : WithTop ℕ∞) z U)
    (hzΩ : ∀ y ∈ U, z y ∈ Ω) (d : Fin 2) {y : PlaneCoord} (hy : y ∈ U) :
    partialWord [d] (F ∘ z) y =
      ∑ a : κ, fderiv ℝ F (z y) (Pi.single a 1) * partialWord [d] (fun y' => z y' a) y := by
  have hFdiff : DifferentiableAt ℝ F (z y) := (hF.contDiffAt (hΩ.mem_nhds (hzΩ y hy))).differentiableAt (by simp)
  have hzdiff : DifferentiableAt ℝ z y := (hz.contDiffAt (hU.mem_nhds hy)).differentiableAt (by exact_mod_cast hm)
  change fderiv ℝ (F ∘ z) y (planeDir d) = _
  rw [(hFdiff.hasFDerivAt.comp y hzdiff.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
  have hpi : fderiv ℝ z y (planeDir d) =
      ∑ a : κ, partialWord [d] (fun y' => z y' a) y • (Pi.single a (1 : ℝ) : κ → ℝ) := by
    ext c
    have h1 := partialWord_pi_apply hU hz [d] hm y hy c
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← h1]; rfl
  rw [hpi, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- Parameter-uniform bound on `‖partialWord l (F ∘ z) y‖` for all `l.length ≤ n`,
with constant independent of `U, m, z, B`. -/
theorem partialWord_comp_unif_bdd {κ : Type} [Fintype κ]
    {Ω K : Set (κ → ℝ)} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {M_z : ℝ} (hMz : 0 ≤ M_z) (n : ℕ) :
    ∀ {F : (κ → ℝ) → ℝ}, ContDiffOn ℝ ∞ F Ω →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ {U : Set PlaneCoord} (_hU : IsOpen U) {m : ℕ} (_hnm : n ≤ m)
          {z : PlaneCoord → κ → ℝ} (_hz : ContDiffOn ℝ (m : WithTop ℕ∞) z U)
          (_hzK : ∀ y ∈ U, z y ∈ K) {B : PlaneCoord → ℝ}
          (_hB0 : ∀ y ∈ U, 0 ≤ B y) (_hB1 : ∀ y ∈ U, B y ≤ 1)
          (_hz_dec : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ m →
            ∀ y ∈ U, ‖partialWord u z y‖ ≤ M_z * B y),
          ∀ (l : List (Fin 2)), l.length ≤ n → ∀ y ∈ U,
            ‖partialWord l (F ∘ z) y‖ ≤ C * (if l = [] then 1 else B y) := by
  induction n with
  | zero =>
    intro F hF
    obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn (hF.continuousOn.mono hKΩ)
    refine ⟨max M₀ 0, le_max_right _ _, fun {U} _ {m} _ {z} _ hzK {B} _ _ _ l hl y hy => ?_⟩
    cases l with
    | nil =>
      change ‖F (z y)‖ ≤ max M₀ 0 * 1
      rw [mul_one]
      exact (hM₀ _ (hzK y hy)).trans (le_max_left _ _)
    | cons _ _ => simp at hl
  | succ n ih =>
    intro F hF
    obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn (hF.continuousOn.mono hKΩ)
    have hDF : ContDiffOn ℝ ∞ (fderiv ℝ F) Ω := hF.fderiv_of_isOpen hΩ (by simp)
    have hFa : ∀ a : κ, ContDiffOn ℝ ∞ (fun q => fderiv ℝ F q (Pi.single a 1)) Ω :=
      fun a => hDF.clm_apply contDiffOn_const
    choose Ca hCa0 hCa using fun a : κ => ih (hFa a)
    let C_top : ℝ := ∑ a : κ, (2 : ℝ) ^ n * Ca a * M_z
    let C : ℝ := max (max M₀ 0) C_top
    have hC0 : 0 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
    refine ⟨C, hC0, fun {U} hU {m} hnm {z} hz hzK {B} hB0 hB1 hz_dec l hl y hy => ?_⟩
    cases l using List.reverseRecOn with
    | nil =>
      change ‖F (z y)‖ ≤ C * 1
      rw [mul_one]
      exact ((hM₀ _ (hzK y hy)).trans (le_max_left M₀ 0)).trans (le_max_left (max M₀ 0) C_top)
    | append_singleton l' d =>
      have hl'n : l'.length ≤ n := by simp only [List.length_append, List.length_singleton] at hl; omega
      have hne : l' ++ [d] ≠ [] := by simp
      rw [if_neg hne, partialWord_append]
      have hm1 : 1 ≤ m := by omega
      have hev : partialWord [d] (F ∘ z) =ᶠ[𝓝 y] fun y' =>
          ∑ a : κ, fderiv ℝ F (z y') (Pi.single a 1) * partialWord [d] (fun y'' => z y'' a) y' := by
        filter_upwards [hU.mem_nhds hy] with y' hy'
        exact partialWord_single_comp hΩ hF hU hm1 hz (fun z' hz' => hKΩ (hzK z' hz')) d hy'
      rw [(Exist.partialWord_eventuallyEq hev l').eq_of_nhds]
      have hFa_cd : ∀ a : κ, ContDiffOn ℝ (n : WithTop ℕ∞)
          (fun y' => fderiv ℝ F (z y') (Pi.single a 1)) U := fun a =>
        ((hFa a).of_le (WithTop.coe_le_coe.mpr le_top)).comp
          (hz.of_le (by exact_mod_cast (show n ≤ m by omega))) (fun y' hy' => hKΩ (hzK y' hy'))
      have hz_coord : ∀ a : κ, ContDiffOn ℝ (m : WithTop ℕ∞) (fun y' => z y' a) U := fun a =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) a).contDiff.comp_contDiffOn hz
      have hdz_cd : ∀ a : κ, ContDiffOn ℝ (n : WithTop ℕ∞)
          (partialWord [d] (fun y' => z y' a)) U := fun a =>
        (partialWord_contDiffOn_nat hU (hz_coord a) [d] hm1).of_le
          (by exact_mod_cast (show n ≤ m - 1 by omega))
      rw [partialWord_finset_sum hU Finset.univ _
        (fun a _ => (hFa_cd a).mul (hdz_cd a)) l' hl'n y hy]
      have hterm : ∀ a : κ, ‖partialWord l' (fun y' =>
          fderiv ℝ F (z y') (Pi.single a 1) * partialWord [d] (fun y'' => z y'' a) y') y‖ ≤
          ((2 : ℝ) ^ n * Ca a * M_z) * B y := fun a => by
        have hmul := partialWord_mul_unif_le hU (hFa_cd a) (hdz_cd a) (hCa0 a) hMz
          (B₁ := fun _ => 1) (B₂ := B) (fun _ _ => zero_le_one) hB0
          (fun p hp y' hy' => by
            have h1 := hCa a hU (show n ≤ m by omega) hz hzK hB0 hB1 hz_dec p hp y' hy'
            by_cases hp0 : p = []
            · simpa [hp0] using h1
            · rw [if_neg hp0] at h1
              calc ‖partialWord p ((fun q => fderiv ℝ F q (Pi.single a 1)) ∘ z) y'‖
                  ≤ Ca a * B y' := h1
                _ ≤ Ca a * 1 := mul_le_mul_of_nonneg_left (hB1 y' hy') (hCa0 a))
          (fun q hq y' hy' => by
            have hqm : (q ++ [d]).length ≤ m := by simp; omega
            rw [← partialWord_append, ← partialWord_pi_apply hU hz (q ++ [d]) hqm y' hy' a]
            exact (norm_le_pi_norm _ a).trans (hz_dec (q ++ [d]) (by simp) hqm y' hy'))
          hl'n hy
        have hpow : (2 : ℝ) ^ l'.length ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hl'n
        have h1 : (2 : ℝ) ^ l'.length * Ca a * M_z ≤ (2 : ℝ) ^ n * Ca a * M_z :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (hCa0 a)) hMz
        simp only [one_mul] at hmul
        exact hmul.trans (mul_le_mul_of_nonneg_right h1 (hB0 y hy))
      calc ‖∑ a : κ, partialWord l' (fun y' =>
              fderiv ℝ F (z y') (Pi.single a 1) * partialWord [d] (fun y'' => z y'' a) y') y‖
          ≤ ∑ a : κ, ‖partialWord l' (fun y' =>
              fderiv ℝ F (z y') (Pi.single a 1) * partialWord [d] (fun y'' => z y'' a) y') y‖ :=
            norm_sum_le _ _
        _ ≤ ∑ a : κ, ((2 : ℝ) ^ n * Ca a * M_z) * B y := Finset.sum_le_sum fun a _ => hterm a
        _ = C_top * B y := by rw [← Finset.sum_mul]
        _ ≤ C * B y := mul_le_mul_of_nonneg_right (le_max_right _ _) (hB0 y hy)

/-- Parameter-uniform vanishing-on-zero bound: when `F` vanishes on `{q | ∀ b, q (Sum.inr b) = 0}`,
every `partialWord l (F ∘ z)` (`l.length ≤ n`) gains an explicit factor of `R_v`. -/
theorem partialWord_comp_vanish_unif_bdd {κ₁ κ₂ : Type} [Fintype κ₁] [Fintype κ₂]
    {Ω K : Set (κ₁ ⊕ κ₂ → ℝ)} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hK_seg : ∀ q ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, projInl q + t • (q - projInl q) ∈ K)
    {M_x M_v R_max : ℝ} (hMx : 0 ≤ M_x) (hMv : 0 ≤ M_v) (_hRmax : 0 ≤ R_max) (n : ℕ) :
    ∀ {F : (κ₁ ⊕ κ₂ → ℝ) → ℝ}, ContDiffOn ℝ ∞ F Ω →
      (∀ q ∈ Ω, (∀ b : κ₂, q (Sum.inr b) = 0) → F q = 0) →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ {U : Set PlaneCoord} (_hU : IsOpen U) {m : ℕ} (_hnm : n ≤ m)
          {z : PlaneCoord → κ₁ ⊕ κ₂ → ℝ} (_hz : ContDiffOn ℝ (m : WithTop ℕ∞) z U)
          (_hzK : ∀ y ∈ U, z y ∈ K) {B : PlaneCoord → ℝ}
          (_hB0 : ∀ y ∈ U, 0 ≤ B y) (_hB1 : ∀ y ∈ U, B y ≤ 1)
          {R_v : ℝ} (_hRv0 : 0 ≤ R_v) (_hRv_le : R_v ≤ R_max)
          (_hz_inr0 : ∀ y ∈ U, ∀ b : κ₂, ‖z y (Sum.inr b)‖ ≤ R_v)
          (_hz_inl : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ m →
            ∀ y ∈ U, ∀ a : κ₁, ‖partialWord u (fun y' => z y' (Sum.inl a)) y‖ ≤ M_x * B y)
          (_hz_inr : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ m →
            ∀ y ∈ U, ∀ b : κ₂, ‖partialWord u (fun y' => z y' (Sum.inr b)) y‖ ≤ M_v * R_v * B y),
          ∀ (l : List (Fin 2)), l.length ≤ n → ∀ y ∈ U,
            ‖partialWord l (F ∘ z) y‖ ≤ C * R_v * (if l = [] then 1 else B y) := by
  let M_z : ℝ := max M_x (M_v * R_max)
  have hMz0 : 0 ≤ M_z := le_trans hMx (le_max_left _ _)
  induction n with
  | zero =>
    intro F hF hF0
    obtain ⟨M₀, hM₀0, hM₀⟩ := norm_le_mul_norm_sub_projInl hΩ hK hKΩ hK_seg hF hF0
    refine ⟨M₀, hM₀0, fun {U} _ {m} _ {z} _ hzK {B} _ _ {R_v} hRv0 _ hz_inr0 _ _ l hl y hy => ?_⟩
    cases l with
    | nil =>
      simpa [partialWord] using (hM₀ _ (hzK y hy)).trans
        (mul_le_mul_of_nonneg_left (norm_sub_projInl_le hRv0 (hz_inr0 y hy)) hM₀0)
    | cons _ _ => simp at hl
  | succ n ih =>
    intro F hF hF0
    obtain ⟨M₀, hM₀0, hM₀⟩ := norm_le_mul_norm_sub_projInl hΩ hK hKΩ hK_seg hF hF0
    have hDF : ContDiffOn ℝ ∞ (fderiv ℝ F) Ω := hF.fderiv_of_isOpen hΩ (by simp)
    have hFa : ∀ a : κ₁, ContDiffOn ℝ ∞ (fun q => fderiv ℝ F q (Pi.single (Sum.inl a) 1)) Ω :=
      fun a => hDF.clm_apply contDiffOn_const
    have hFb : ∀ b : κ₂, ContDiffOn ℝ ∞ (fun q => fderiv ℝ F q (Pi.single (Sum.inr b) 1)) Ω :=
      fun b => hDF.clm_apply contDiffOn_const
    choose Ca hCa0 hCa using fun a : κ₁ =>
      ih (hFa a) (fderiv_inl_vanish_of_vanish hΩ hF hF0 a)
    choose Cb hCb0 hCb using fun b : κ₂ =>
      partialWord_comp_unif_bdd hΩ hK hKΩ hMz0 n (hFb b)
    let C_top : ℝ := (∑ a : κ₁, (2 : ℝ) ^ n * Ca a * M_x) + (∑ b : κ₂, (2 : ℝ) ^ n * Cb b * M_v)
    let C : ℝ := max M₀ C_top
    refine ⟨C, le_trans hM₀0 (le_max_left _ _),
      fun {U} hU {m} hnm {z} hz hzK {B} hB0 hB1 {R_v} hRv0 hRv_le hz_inr0 hz_inl hz_inr l hl y hy => ?_⟩
    cases l using List.reverseRecOn with
    | nil =>
      have h1 : ‖F (z y)‖ ≤ M₀ * R_v := (hM₀ _ (hzK y hy)).trans
        (mul_le_mul_of_nonneg_left (norm_sub_projInl_le hRv0 (hz_inr0 y hy)) hM₀0)
      simpa [partialWord] using h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hRv0)
    | append_singleton l' d =>
      have hl'n : l'.length ≤ n := by simp only [List.length_append, List.length_singleton] at hl; omega
      have hne : l' ++ [d] ≠ [] := by simp
      rw [if_neg hne, partialWord_append]
      have hm1 : 1 ≤ m := by omega
      have hz_dec : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ m →
          ∀ y' ∈ U, ‖partialWord u z y'‖ ≤ M_z * B y' := fun u hu1 hum y' hy' => by
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg hMz0 (hB0 y' hy'))]
        rintro (a | b)
        · rw [partialWord_pi_apply hU hz u hum y' hy' (Sum.inl a)]
          exact (hz_inl u hu1 hum y' hy' a).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hB0 y' hy'))
        · rw [partialWord_pi_apply hU hz u hum y' hy' (Sum.inr b)]
          have h1 : M_v * R_v ≤ M_z :=
            (mul_le_mul_of_nonneg_left hRv_le hMv).trans (le_max_right _ _)
          exact (hz_inr u hu1 hum y' hy' b).trans (mul_le_mul_of_nonneg_right h1 (hB0 y' hy'))
      have hev : partialWord [d] (F ∘ z) =ᶠ[𝓝 y] fun y' =>
          ∑ c : κ₁ ⊕ κ₂, fderiv ℝ F (z y') (Pi.single c 1) * partialWord [d] (fun y'' => z y'' c) y' := by
        filter_upwards [hU.mem_nhds hy] with y' hy'
        convert partialWord_single_comp hΩ hF hU hm1 hz (fun z' hz' => hKΩ (hzK z' hz')) d hy'
      rw [(Exist.partialWord_eventuallyEq hev l').eq_of_nhds]
      have hFc_cd : ∀ c : κ₁ ⊕ κ₂, ContDiffOn ℝ (n : WithTop ℕ∞)
          (fun y' => fderiv ℝ F (z y') (Pi.single c 1)) U := fun c =>
        ((hDF.clm_apply contDiffOn_const).of_le (WithTop.coe_le_coe.mpr le_top)).comp
          (hz.of_le (by exact_mod_cast (show n ≤ m by omega))) (fun y' hy' => hKΩ (hzK y' hy'))
      have hz_coord : ∀ c : κ₁ ⊕ κ₂, ContDiffOn ℝ (m : WithTop ℕ∞) (fun y' => z y' c) U := fun c =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ₁ ⊕ κ₂ => ℝ) c).contDiff.comp_contDiffOn hz
      have hdz_cd : ∀ c : κ₁ ⊕ κ₂, ContDiffOn ℝ (n : WithTop ℕ∞)
          (partialWord [d] (fun y' => z y' c)) U := fun c =>
        (partialWord_contDiffOn_nat hU (hz_coord c) [d] hm1).of_le
          (by exact_mod_cast (show n ≤ m - 1 by omega))
      rw [partialWord_finset_sum hU Finset.univ _
        (fun c _ => (hFc_cd c).mul (hdz_cd c)) l' hl'n y hy, Fintype.sum_sum_type]
      have hpow : (2 : ℝ) ^ l'.length ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hl'n
      have hterm_inl : ∀ a : κ₁, ‖partialWord l' (fun y' =>
          fderiv ℝ F (z y') (Pi.single (Sum.inl a) 1) *
            partialWord [d] (fun y'' => z y'' (Sum.inl a)) y') y‖ ≤
          ((2 : ℝ) ^ n * Ca a * M_x) * R_v * B y := fun a => by
        have hmul := partialWord_mul_unif_le hU (hFc_cd (Sum.inl a)) (hdz_cd (Sum.inl a))
          (mul_nonneg (hCa0 a) hRv0) hMx (B₁ := fun _ => 1) (B₂ := B) (fun _ _ => zero_le_one) hB0
          (fun p hp y' hy' => by
            have h1 := hCa a hU (show n ≤ m by omega) hz hzK hB0 hB1 hRv0 hRv_le hz_inr0 hz_inl hz_inr p hp y' hy'
            by_cases hp0 : p = []
            · simpa [hp0] using h1
            · rw [if_neg hp0] at h1
              calc ‖partialWord p ((fun q => fderiv ℝ F q (Pi.single (Sum.inl a) 1)) ∘ z) y'‖
                  ≤ Ca a * R_v * B y' := h1
                _ ≤ Ca a * R_v * 1 := mul_le_mul_of_nonneg_left (hB1 y' hy') (mul_nonneg (hCa0 a) hRv0))
          (fun q hq y' hy' => by
            have hqm : (q ++ [d]).length ≤ m := by simp; omega
            rw [← partialWord_append]
            exact hz_inl (q ++ [d]) (by simp) hqm y' hy' a)
          hl'n hy
        have h1 : (2 : ℝ) ^ l'.length * (Ca a * R_v) * M_x ≤ (2 : ℝ) ^ n * Ca a * M_x * R_v := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (mul_nonneg (hCa0 a) hRv0)) hMx
          linarith
        simp only [one_mul] at hmul
        linarith [hmul, mul_le_mul_of_nonneg_right h1 (hB0 y hy)]
      have hterm_inr : ∀ b : κ₂, ‖partialWord l' (fun y' =>
          fderiv ℝ F (z y') (Pi.single (Sum.inr b) 1) *
            partialWord [d] (fun y'' => z y'' (Sum.inr b)) y') y‖ ≤
          ((2 : ℝ) ^ n * Cb b * M_v) * R_v * B y := fun b => by
        have hmul := partialWord_mul_unif_le hU (hFc_cd (Sum.inr b)) (hdz_cd (Sum.inr b))
          (hCb0 b) (mul_nonneg hMv hRv0) (B₁ := fun _ => 1) (B₂ := B) (fun _ _ => zero_le_one) hB0
          (fun p hp y' hy' => by
            have h1 := hCb b hU (show n ≤ m by omega) hz hzK hB0 hB1 hz_dec p hp y' hy'
            by_cases hp0 : p = []
            · simpa [hp0] using h1
            · rw [if_neg hp0] at h1
              calc ‖partialWord p ((fun q => fderiv ℝ F q (Pi.single (Sum.inr b) 1)) ∘ z) y'‖
                  ≤ Cb b * B y' := h1
                _ ≤ Cb b * 1 := mul_le_mul_of_nonneg_left (hB1 y' hy') (hCb0 b))
          (fun q hq y' hy' => by
            have hqm : (q ++ [d]).length ≤ m := by simp; omega
            rw [← partialWord_append]
            exact hz_inr (q ++ [d]) (by simp) hqm y' hy' b)
          hl'n hy
        have h1 : (2 : ℝ) ^ l'.length * Cb b * (M_v * R_v) ≤ (2 : ℝ) ^ n * Cb b * M_v * R_v := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (hCb0 b)) (mul_nonneg hMv hRv0)
          linarith
        simp only [one_mul] at hmul
        linarith [hmul, mul_le_mul_of_nonneg_right h1 (hB0 y hy)]
      calc ‖(∑ a : κ₁, partialWord l' (fun y' =>
              fderiv ℝ F (z y') (Pi.single (Sum.inl a) 1) *
                partialWord [d] (fun y'' => z y'' (Sum.inl a)) y') y) +
            (∑ b : κ₂, partialWord l' (fun y' =>
              fderiv ℝ F (z y') (Pi.single (Sum.inr b) 1) *
                partialWord [d] (fun y'' => z y'' (Sum.inr b)) y') y)‖
          ≤ (∑ a : κ₁, ((2 : ℝ) ^ n * Ca a * M_x) * R_v * B y) +
            (∑ b : κ₂, ((2 : ℝ) ^ n * Cb b * M_v) * R_v * B y) :=
            (norm_add_le _ _).trans (add_le_add
              ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => hterm_inl a))
              ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => hterm_inr b)))
        _ = C_top * R_v * B y := by
            dsimp only [C_top]
            rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        _ ≤ C * R_v * B y :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hRv0) (hB0 y hy)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Lip
