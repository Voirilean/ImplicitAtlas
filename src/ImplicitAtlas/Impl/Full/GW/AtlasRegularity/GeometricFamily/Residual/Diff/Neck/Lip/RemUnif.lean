import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Lip.UnifComp

/-!
# Parameter-Uniform Remainder Bounds (`RemUnif`)

Proves `remComp_unif_bdd` and `remComp_vanish_unif_bdd`: parameter-uniform `(B y) ^ 2` and
`R_v * (B y) ^ 2` bounds on `‖partialWord l (remComp F z w₀) y‖` whenever `1 ≤ w₀.length`
and `l.length + w₀.length ≤ m + 1`.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
open Set MeasureTheory Filter
open scoped Topology ContDiff Classical

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Lip

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

private lemma list_norm_sum_le_r (L : List ℝ) : ‖L.sum‖ ≤ (L.map norm).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (norm_add_le x xs.sum).trans (add_le_add_left ih _)

private lemma leibnizTerms_len_r (l : List (Fin 2)) : (leibnizTerms l).length = 2 ^ l.length := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    simp only [leibnizTerms, List.length_append, List.length_map, List.length_cons, ih, pow_succ]
    ring

private lemma pw_mul_unif_le {U : Set PlaneCoord} (hU : IsOpen U) {n : ℕ}
    {f g : PlaneCoord → ℝ} (hf : ContDiffOn ℝ (n : WithTop ℕ∞) f U)
    (hg : ContDiffOn ℝ (n : WithTop ℕ∞) g U)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) {B₁ B₂ : PlaneCoord → ℝ}
    (hB₁ : ∀ y ∈ U, 0 ≤ B₁ y)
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
  refine (list_norm_sum_le_r _).trans ?_
  rw [List.map_map]
  simpa [Function.comp_def, leibnizTerms_len_r, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using hle

private lemma remComp_term1_eq {κ : Type} [Fintype κ]
    {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ}
    {z : PlaneCoord → κ → ℝ} (hz : ContDiffOn ℝ (m : WithTop ℕ∞) z U)
    (F : (κ → ℝ) → ℝ) (d : Fin 2) (w' : List (Fin 2)) (h1m : 1 ≤ m) (hwm' : w'.length ≤ m)
    {y : PlaneCoord} (hy : y ∈ U) :
    fderiv ℝ (fun x' => fderiv ℝ F x') (z y) (partialWord [d] z y) (partialWord w' z y) =
      ∑ ab : κ × κ,
        (fderiv ℝ (fun x' => fderiv ℝ F x') (z y) (Pi.single ab.1 1) (Pi.single ab.2 1) *
          partialWord [d] (fun y' => z y' ab.1) y) *
        partialWord w' (fun y' => z y' ab.2) y := by
  have hpi1 : partialWord [d] z y =
      ∑ a : κ, partialWord [d] (fun y' => z y' a) y • (Pi.single a (1 : ℝ) : κ → ℝ) := by
    ext c; rw [partialWord_pi_apply hU hz [d] h1m y hy c]; simp [Finset.sum_apply, Pi.single_apply]
  have hpi2 : partialWord w' z y =
      ∑ b : κ, partialWord w' (fun y' => z y' b) y • (Pi.single b (1 : ℝ) : κ → ℝ) := by
    ext c; rw [partialWord_pi_apply hU hz w' hwm' y hy c]; simp [Finset.sum_apply, Pi.single_apply]
  rw [hpi1, clm_map_sum, ContinuousLinearMap.sum_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a _
  rw [_root_.map_smul, ContinuousLinearMap.smul_apply, hpi2, clm_map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro b _
  rw [_root_.map_smul, smul_eq_mul, smul_eq_mul]; ring

private lemma pw_add_eq {U : Set PlaneCoord} (hU : IsOpen U) {n : ℕ}
    {f₁ f₂ : PlaneCoord → ℝ} (hf₁ : ContDiffOn ℝ (n : WithTop ℕ∞) f₁ U)
    (hf₂ : ContDiffOn ℝ (n : WithTop ℕ∞) f₂ U) (l : List (Fin 2)) (hl : l.length ≤ n)
    {y : PlaneCoord} (hy : y ∈ U) :
    partialWord l (fun y' => f₁ y' + f₂ y') y = partialWord l f₁ y + partialWord l f₂ y := by
  have := partialWord_finset_sum hU (Finset.univ : Finset Bool)
    (fun b => if b then f₁ else f₂) (fun b _ => by cases b <;> simpa using ‹_›) l hl y hy
  simpa [Fintype.sum_bool] using this

/-- Parameter-uniform bound on `‖partialWord l (remComp F z w₀) y‖ ≤ C * (B y) ^ 2`
for all `1 ≤ w₀.length` and `l.length + w₀.length ≤ m + 1`. -/
theorem remComp_unif_bdd {κ : Type} [Fintype κ]
    {Ω K : Set (κ → ℝ)} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {F : (κ → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F Ω)
    {M_z : ℝ} (hMz : 0 ≤ M_z) (w₀ : List (Fin 2)) (hw1 : 1 ≤ w₀.length) (l : List (Fin 2)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {U : Set PlaneCoord} (_hU : IsOpen U) {m : ℕ}
        (_hwm : w₀.length ≤ m) (_hlm : l.length + w₀.length ≤ m + 1)
        {z : PlaneCoord → κ → ℝ} (_hz : ContDiffOn ℝ (m : WithTop ℕ∞) z U)
        (_hzK : ∀ y ∈ U, z y ∈ K) {B : PlaneCoord → ℝ}
        (_hB0 : ∀ y ∈ U, 0 ≤ B y) (_hB1 : ∀ y ∈ U, B y ≤ 1)
        (_hz_dec : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ m →
          ∀ y ∈ U, ‖partialWord u z y‖ ≤ M_z * B y),
        ∀ y ∈ U, ‖partialWord l (remComp F z w₀) y‖ ≤ C * (B y) ^ 2 := by
  have hDF : ContDiffOn ℝ ∞ (fderiv ℝ F) Ω := hF.fderiv_of_isOpen hΩ (by simp)
  have hD2F : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ F)) Ω := hDF.fderiv_of_isOpen hΩ (by simp)
  let Fab : κ × κ → (κ → ℝ) → ℝ := fun ab x =>
    fderiv ℝ (fderiv ℝ F) x (Pi.single ab.1 1) (Pi.single ab.2 1)
  have hFab_sm : ∀ ab : κ × κ, ContDiffOn ℝ ∞ (Fab ab) Ω := fun ab =>
    (hD2F.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  induction w₀ generalizing l with
  | nil => exact absurd hw1 (by simp)
  | cons d w' ih =>
    cases w' with
    | nil =>
      refine ⟨0, le_rfl, fun {U} _ {m} _ _ {z} _ _ {B} _ _ _ y _ => ?_⟩
      have h0 : ∀ L : List (Fin 2), partialWord L (fun _ : PlaneCoord => (0 : ℝ)) = fun _ => 0 := by
        intro L; induction L with
        | nil => rfl
        | cons _ _ ihl => funext y'; simp [partialWord, ihl, fderiv_const]
      change ‖partialWord l (fun _ : PlaneCoord => (0 : ℝ)) y‖ ≤ 0 * (B y) ^ 2
      rw [h0 l]; simp
    | cons d' w =>
      obtain ⟨C₂, hC₂0, hC₂⟩ := ih (by simp) (l ++ [d])
      choose Cab hCab0 hCab using fun ab : κ × κ =>
        partialWord_comp_unif_bdd hΩ hK hKΩ hMz l.length (hFab_sm ab)
      let C_sum : ℝ := ∑ ab : κ × κ, (2 : ℝ) ^ l.length * ((2 : ℝ) ^ l.length * Cab ab * M_z) * M_z
      refine ⟨C_sum + C₂, add_nonneg (Finset.sum_nonneg fun ab _ => by have := hCab0 ab; positivity) hC₂0,
        fun {U} hU {m} hwm hlm {z} hz hzK {B} hB0 hB1 hz_dec y hy => ?_⟩
      have hwm' : (d' :: w).length ≤ m := Nat.le_of_succ_le hwm
      have hlen_l : l.length + (d' :: w).length ≤ m := by
        simp only [List.length_cons] at hlm ⊢; omega
      have h1m : 1 ≤ m := by simp only [List.length_cons] at hwm; omega
      have hz_coord : ∀ a : κ, ContDiffOn ℝ (m : WithTop ℕ∞) (fun y' => z y' a) U := fun a =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) a).contDiff.comp_contDiffOn hz
      have hA_cd : ∀ ab : κ × κ, ContDiffOn ℝ (l.length : WithTop ℕ∞) (fun y' => Fab ab (z y')) U :=
        fun ab => ((hFab_sm ab).of_le (WithTop.coe_le_coe.mpr le_top)).comp
          (hz.of_le (by exact_mod_cast (show l.length ≤ m by omega))) (fun y' hy' => hKΩ (hzK y' hy'))
      have hu_cd : ∀ a : κ, ContDiffOn ℝ (l.length : WithTop ℕ∞)
          (partialWord [d] (fun y'' => z y'' a)) U := fun a =>
        (partialWord_contDiffOn_nat hU (hz_coord a) [d] h1m).of_le
          (by exact_mod_cast (show l.length ≤ m - 1 by simp only [List.length_cons] at hlen_l; omega))
      have hv_cd : ∀ b : κ, ContDiffOn ℝ (l.length : WithTop ℕ∞)
          (partialWord (d' :: w) (fun y'' => z y'' b)) U := fun b =>
        (partialWord_contDiffOn_nat hU (hz_coord b) (d' :: w) hwm').of_le
          (by exact_mod_cast (show l.length ≤ m - (d' :: w).length by omega))
      have hterm1_cd : ∀ ab : κ × κ, ContDiffOn ℝ (l.length : WithTop ℕ∞)
          (fun y' => (Fab ab (z y') * partialWord [d] (fun y'' => z y'' ab.1) y') *
            partialWord (d' :: w) (fun y'' => z y'' ab.2) y') U :=
        fun ab => ((hA_cd ab).mul (hu_cd ab.1)).mul (hv_cd ab.2)
      have hrem_cd : ContDiffOn ℝ (l.length : WithTop ℕ∞)
          (partialWord [d] (remComp F z (d' :: w))) U := by
        have hrc := (partialWord_comp_decomp_and_rem hU hΩ hF hz
          (fun y' hy' => hKΩ (hzK y' hy')) (d' :: w) (by simp) hwm').2
        exact (hrc.fderiv_of_isOpen hU
          (by exact_mod_cast (show l.length + 1 ≤ m - (d' :: w).length + 1 by omega))).clm_apply
          contDiffOn_const
      have hev : remComp F z (d :: d' :: w) =ᶠ[𝓝 y]
          fun y' => (∑ ab : κ × κ, (Fab ab (z y') * partialWord [d] (fun y'' => z y'' ab.1) y') *
            partialWord (d' :: w) (fun y'' => z y'' ab.2) y') +
            partialWord [d] (remComp F z (d' :: w)) y' := by
        filter_upwards [hU.mem_nhds hy] with y' hy'
        change fderiv ℝ (fderiv ℝ F) (z y') (partialWord [d] z y')
            (partialWord (d' :: w) z y') + partialWord [d] (remComp F z (d' :: w)) y' = _
        rw [remComp_term1_eq hU hz F d (d' :: w) h1m hwm' hy']
      rw [(Exist.partialWord_eventuallyEq hev l).eq_of_nhds,
        pw_add_eq hU (ContDiffOn.sum fun ab _ => hterm1_cd ab) hrem_cd l le_rfl hy,
        partialWord_finset_sum hU Finset.univ _ (fun ab _ => hterm1_cd ab) l le_rfl y hy,
        ← partialWord_append]
      have hterm_ab : ∀ ab : κ × κ,
          ‖partialWord l (fun y' => (Fab ab (z y') * partialWord [d] (fun y'' => z y'' ab.1) y') *
              partialWord (d' :: w) (fun y'' => z y'' ab.2) y') y‖ ≤
            ((2 : ℝ) ^ l.length * ((2 : ℝ) ^ l.length * Cab ab * M_z) * M_z) * (B y) ^ 2 := fun ab => by
        have hmul := pw_mul_unif_le hU ((hA_cd ab).mul (hu_cd ab.1)) (hv_cd ab.2)
          (C₁ := (2 : ℝ) ^ l.length * Cab ab * M_z)
          (by have := hCab0 ab; positivity) hB0
          (fun p hp y' hy' => by
            have hm1 := pw_mul_unif_le hU (hA_cd ab) (hu_cd ab.1) (hCab0 ab)
              (B₁ := fun _ => 1) (B₂ := B) (fun _ _ => zero_le_one)
              (fun q hq y'' hy'' => by
                have h1 := hCab ab hU (show l.length ≤ m by omega) hz hzK hB0 hB1 hz_dec q hq y'' hy''
                by_cases hq0 : q = []
                · simpa [hq0] using h1
                · rw [if_neg hq0] at h1
                  exact h1.trans (mul_le_mul_of_nonneg_left (hB1 y'' hy'') (hCab0 ab)))
              (fun q hq y'' hy'' => by
                have hqm : (q ++ [d]).length ≤ m := by
                  simp only [List.length_append, List.length_cons, List.length_nil] at hlen_l ⊢; omega
                rw [← partialWord_append, ← partialWord_pi_apply hU hz (q ++ [d]) hqm y'' hy'' ab.1]
                exact (norm_le_pi_norm _ ab.1).trans (hz_dec (q ++ [d]) (by simp) hqm y'' hy''))
              hp hy'
            have hpow : (2 : ℝ) ^ p.length ≤ (2 : ℝ) ^ l.length := pow_le_pow_right₀ (by norm_num) hp
            simp only [one_mul] at hm1
            exact hm1.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (hCab0 ab)) hMz) (hB0 y' hy')))
          (fun q hq y' hy' => by
            have hqm : (q ++ d' :: w).length ≤ m := by
              simp only [List.length_append, List.length_cons] at hlen_l ⊢; omega
            rw [← partialWord_append, ← partialWord_pi_apply hU hz (q ++ d' :: w) hqm y' hy' ab.2]
            exact (norm_le_pi_norm _ ab.2).trans (hz_dec (q ++ d' :: w) (by simp; omega) hqm y' hy'))
          le_rfl hy
        simpa [sq] using hmul
      have hC₂_app := hC₂ hU hwm' (by simp only [List.length_append, List.length_singleton]; omega)
        hz hzK hB0 hB1 hz_dec y hy
      calc ‖(∑ ab : κ × κ, partialWord l (fun y' => (Fab ab (z y') *
              partialWord [d] (fun y'' => z y'' ab.1) y') *
              partialWord (d' :: w) (fun y'' => z y'' ab.2) y') y) +
            partialWord (l ++ [d]) (remComp F z (d' :: w)) y‖
          ≤ (∑ ab : κ × κ, ((2 : ℝ) ^ l.length * ((2 : ℝ) ^ l.length * Cab ab * M_z) * M_z) * (B y) ^ 2) +
            C₂ * (B y) ^ 2 :=
            (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
              (Finset.sum_le_sum fun ab _ => hterm_ab ab)) hC₂_app)
        _ = (C_sum + C₂) * (B y) ^ 2 := by dsimp only [C_sum]; rw [← Finset.sum_mul, add_mul]

/-- Parameter-uniform vanishing-on-zero bound for `remComp`: when `F` vanishes on
`{q | ∀ b, q (Sum.inr b) = 0}`, every `partialWord l (remComp F z w₀)` gains a factor of `R_v`. -/
theorem remComp_vanish_unif_bdd {κ₁ κ₂ : Type} [Fintype κ₁] [Fintype κ₂]
    {Ω K : Set (κ₁ ⊕ κ₂ → ℝ)} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hK_seg : ∀ q ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, projInl q + t • (q - projInl q) ∈ K)
    {F : (κ₁ ⊕ κ₂ → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F Ω)
    (hF0 : ∀ q ∈ Ω, (∀ b : κ₂, q (Sum.inr b) = 0) → F q = 0)
    {M_x M_v R_max : ℝ} (hMx : 0 ≤ M_x) (hMv : 0 ≤ M_v) (hRmax : 0 ≤ R_max)
    (w₀ : List (Fin 2)) (hw1 : 1 ≤ w₀.length) (l : List (Fin 2)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {U : Set PlaneCoord} (_hU : IsOpen U) {m : ℕ}
        (_hwm : w₀.length ≤ m) (_hlm : l.length + w₀.length ≤ m + 1)
        {z : PlaneCoord → κ₁ ⊕ κ₂ → ℝ} (_hz : ContDiffOn ℝ (m : WithTop ℕ∞) z U)
        (_hzK : ∀ y ∈ U, z y ∈ K) {B : PlaneCoord → ℝ}
        (_hB0 : ∀ y ∈ U, 0 ≤ B y) (_hB1 : ∀ y ∈ U, B y ≤ 1)
        {R_v : ℝ} (_hRv0 : 0 ≤ R_v) (_hRv_le : R_v ≤ R_max)
        (_hz_inr0 : ∀ y ∈ U, ∀ b : κ₂, ‖z y (Sum.inr b)‖ ≤ R_v)
        (_hz_inl : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ m →
          ∀ y ∈ U, ∀ a : κ₁, ‖partialWord u (fun y' => z y' (Sum.inl a)) y‖ ≤ M_x * B y)
        (_hz_inr : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ m →
          ∀ y ∈ U, ∀ b : κ₂, ‖partialWord u (fun y' => z y' (Sum.inr b)) y‖ ≤ M_v * R_v * B y),
        ∀ y ∈ U, ‖partialWord l (remComp F z w₀) y‖ ≤ C * R_v * (B y) ^ 2 := by
  let M_z : ℝ := max M_x (M_v * R_max)
  have hMz0 : 0 ≤ M_z := le_trans hMx (le_max_left _ _)
  have hDF : ContDiffOn ℝ ∞ (fderiv ℝ F) Ω := hF.fderiv_of_isOpen hΩ (by simp)
  have hD2F : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ F)) Ω := hDF.fderiv_of_isOpen hΩ (by simp)
  let Fab : (κ₁ ⊕ κ₂) × (κ₁ ⊕ κ₂) → (κ₁ ⊕ κ₂ → ℝ) → ℝ := fun ab x =>
    fderiv ℝ (fderiv ℝ F) x (Pi.single ab.1 1) (Pi.single ab.2 1)
  have hFab_sm : ∀ ab, ContDiffOn ℝ ∞ (Fab ab) Ω := fun ab =>
    (hD2F.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hFab_vanish : ∀ a₁ a₂ : κ₁, ∀ q ∈ Ω, (∀ b : κ₂, q (Sum.inr b) = 0) →
      Fab (Sum.inl a₁, Sum.inl a₂) q = 0 := fun a₁ a₂ q hq hq0 => by
    have hFa : ContDiffOn ℝ ∞ (fun x => fderiv ℝ F x (Pi.single (Sum.inl a₂) 1)) Ω :=
      hDF.clm_apply contDiffOn_const
    have hFa0 : ∀ x ∈ Ω, (∀ b : κ₂, x (Sum.inr b) = 0) → fderiv ℝ F x (Pi.single (Sum.inl a₂) 1) = 0 :=
      fderiv_inl_vanish_of_vanish hΩ hF hF0 a₂
    have h1 := fderiv_inl_vanish_of_vanish hΩ hFa hFa0 a₁ q hq hq0
    have hfd_eq : fderiv ℝ (fun x => fderiv ℝ F x (Pi.single (Sum.inl a₂) 1)) q (Pi.single (Sum.inl a₁) 1) =
        Fab (Sum.inl a₁, Sum.inl a₂) q := by
      have hdiff : DifferentiableAt ℝ (fderiv ℝ F) q :=
        (hDF.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp)
      have hev := (hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single (Sum.inl a₂) (1 : ℝ)) q)).fderiv
      rw [hev]
      simp [Fab, ContinuousLinearMap.comp_apply]
    rwa [← hfd_eq]
  induction w₀ generalizing l with
  | nil => exact absurd hw1 (by simp)
  | cons d w' ih =>
    cases w' with
    | nil =>
      refine ⟨0, le_rfl, fun {U} _ {m} _ _ {z} _ _ {B} _ _ {R_v} _ _ _ _ _ y _ => ?_⟩
      have h0 : ∀ L : List (Fin 2), partialWord L (fun _ : PlaneCoord => (0 : ℝ)) = fun _ => 0 := by
        intro L; induction L with
        | nil => rfl
        | cons _ _ ihl => funext y'; simp [partialWord, ihl, fderiv_const]
      change ‖partialWord l (fun _ : PlaneCoord => (0 : ℝ)) y‖ ≤ 0 * R_v * (B y) ^ 2
      rw [h0 l]; simp
    | cons d' w =>
      obtain ⟨C₂, hC₂0, hC₂⟩ := ih (by simp) (l ++ [d])
      choose C_ll hC_ll0 hC_ll using fun p : κ₁ × κ₁ =>
        partialWord_comp_vanish_unif_bdd hΩ hK hKΩ hK_seg hMx hMv hRmax l.length
          (hFab_sm (Sum.inl p.1, Sum.inl p.2)) (hFab_vanish p.1 p.2)
      choose Cab hCab0 hCab using fun ab : (κ₁ ⊕ κ₂) × (κ₁ ⊕ κ₂) =>
        partialWord_comp_unif_bdd hΩ hK hKΩ hMz0 l.length (hFab_sm ab)
      let K_ab : (κ₁ ⊕ κ₂) × (κ₁ ⊕ κ₂) → ℝ := fun ab => match ab with
        | (Sum.inl a₁, Sum.inl a₂) => (2 : ℝ) ^ l.length * ((2 : ℝ) ^ l.length * C_ll (a₁, a₂) * M_x) * M_x
        | (Sum.inl _, Sum.inr _) => (2 : ℝ) ^ l.length * ((2 : ℝ) ^ l.length * Cab ab * M_x) * M_v
        | (Sum.inr _, Sum.inl _) => (2 : ℝ) ^ l.length * ((2 : ℝ) ^ l.length * Cab ab * M_v) * M_x
        | (Sum.inr _, Sum.inr _) => (2 : ℝ) ^ l.length * ((2 : ℝ) ^ l.length * Cab ab * (M_v * R_max)) * M_v
      have hKab0 : ∀ ab, 0 ≤ K_ab ab := fun ab => by
        rcases ab with ⟨a₁ | b₁, a₂ | b₂⟩
        · have := hC_ll0 (a₁, a₂); dsimp only [K_ab]; positivity
        · have := hCab0 (Sum.inl a₁, Sum.inr b₂); dsimp only [K_ab]; positivity
        · have := hCab0 (Sum.inr b₁, Sum.inl a₂); dsimp only [K_ab]; positivity
        · have := hCab0 (Sum.inr b₁, Sum.inr b₂); dsimp only [K_ab]; positivity
      let C_sum : ℝ := ∑ ab, K_ab ab
      refine ⟨C_sum + C₂, add_nonneg (Finset.sum_nonneg fun ab _ => hKab0 ab) hC₂0,
        fun {U} hU {m} hwm hlm {z} hz hzK {B} hB0 hB1 {R_v} hRv0 hRv_le hz_inr0 hz_inl hz_inr y hy => ?_⟩
      have hwm' : (d' :: w).length ≤ m := Nat.le_of_succ_le hwm
      have hlen_l : l.length + (d' :: w).length ≤ m := by
        simp only [List.length_cons] at hlm ⊢; omega
      have h1m : 1 ≤ m := by simp only [List.length_cons] at hwm; omega
      have hz_dec : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ m →
          ∀ y' ∈ U, ‖partialWord u z y'‖ ≤ M_z * B y' := fun u hu1 hum y' hy' => by
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg hMz0 (hB0 y' hy'))]
        rintro (a | b)
        · rw [partialWord_pi_apply hU hz u hum y' hy' (Sum.inl a)]
          exact (hz_inl u hu1 hum y' hy' a).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hB0 y' hy'))
        · rw [partialWord_pi_apply hU hz u hum y' hy' (Sum.inr b)]
          exact (hz_inr u hu1 hum y' hy' b).trans
            (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hRv_le hMv).trans (le_max_right _ _)) (hB0 y' hy'))
      have hz_coord : ∀ c, ContDiffOn ℝ (m : WithTop ℕ∞) (fun y' => z y' c) U := fun c =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ₁ ⊕ κ₂ => ℝ) c).contDiff.comp_contDiffOn hz
      have hA_cd : ∀ ab, ContDiffOn ℝ (l.length : WithTop ℕ∞) (fun y' => Fab ab (z y')) U :=
        fun ab => ((hFab_sm ab).of_le (WithTop.coe_le_coe.mpr le_top)).comp
          (hz.of_le (by exact_mod_cast (show l.length ≤ m by omega))) (fun y' hy' => hKΩ (hzK y' hy'))
      have hu_cd : ∀ c, ContDiffOn ℝ (l.length : WithTop ℕ∞)
          (partialWord [d] (fun y'' => z y'' c)) U := fun c =>
        (partialWord_contDiffOn_nat hU (hz_coord c) [d] h1m).of_le
          (by exact_mod_cast (show l.length ≤ m - 1 by simp only [List.length_cons] at hlen_l; omega))
      have hv_cd : ∀ c, ContDiffOn ℝ (l.length : WithTop ℕ∞)
          (partialWord (d' :: w) (fun y'' => z y'' c)) U := fun c =>
        (partialWord_contDiffOn_nat hU (hz_coord c) (d' :: w) hwm').of_le
          (by exact_mod_cast (show l.length ≤ m - (d' :: w).length by omega))
      have hterm1_cd : ∀ ab, ContDiffOn ℝ (l.length : WithTop ℕ∞)
          (fun y' => (Fab ab (z y') * partialWord [d] (fun y'' => z y'' ab.1) y') *
            partialWord (d' :: w) (fun y'' => z y'' ab.2) y') U :=
        fun ab => ((hA_cd ab).mul (hu_cd ab.1)).mul (hv_cd ab.2)
      have hrem_cd : ContDiffOn ℝ (l.length : WithTop ℕ∞)
          (partialWord [d] (remComp F z (d' :: w))) U := by
        have hrc := (partialWord_comp_decomp_and_rem hU hΩ hF hz
          (fun y' hy' => hKΩ (hzK y' hy')) (d' :: w) (by simp) hwm').2
        exact (hrc.fderiv_of_isOpen hU
          (by exact_mod_cast (show l.length + 1 ≤ m - (d' :: w).length + 1 by omega))).clm_apply
          contDiffOn_const
      have hev : remComp F z (d :: d' :: w) =ᶠ[𝓝 y]
          fun y' => (∑ ab, (Fab ab (z y') * partialWord [d] (fun y'' => z y'' ab.1) y') *
            partialWord (d' :: w) (fun y'' => z y'' ab.2) y') +
            partialWord [d] (remComp F z (d' :: w)) y' := by
        filter_upwards [hU.mem_nhds hy] with y' hy'
        change fderiv ℝ (fderiv ℝ F) (z y') (partialWord [d] z y')
            (partialWord (d' :: w) z y') + partialWord [d] (remComp F z (d' :: w)) y' = _
        rw [remComp_term1_eq hU hz F d (d' :: w) h1m hwm' hy']
        congr 1; refine Finset.sum_congr rfl fun ab _ => by simp only [Fab]; convert rfl
      rw [(Exist.partialWord_eventuallyEq hev l).eq_of_nhds,
        pw_add_eq hU (ContDiffOn.sum fun ab _ => hterm1_cd ab) hrem_cd l le_rfl hy,
        partialWord_finset_sum hU Finset.univ _ (fun ab _ => hterm1_cd ab) l le_rfl y hy,
        ← partialWord_append]
      have hterm_ab : ∀ ab,
          ‖partialWord l (fun y' => (Fab ab (z y') * partialWord [d] (fun y'' => z y'' ab.1) y') *
              partialWord (d' :: w) (fun y'' => z y'' ab.2) y') y‖ ≤
            K_ab ab * R_v * (B y) ^ 2 := by
        intro ab
        have hplain : ∀ q : List (Fin 2), q.length ≤ l.length → ∀ y' ∈ U,
            ‖partialWord q (fun y'' => Fab ab (z y'')) y'‖ ≤ Cab ab * 1 := fun q hq y' hy' => by
          have h1 := hCab ab hU (show l.length ≤ m by omega) hz hzK hB0 hB1 hz_dec q hq y' hy'
          by_cases hq0 : q = []
          · simpa [hq0] using h1
          · rw [if_neg hq0] at h1
            exact h1.trans (mul_le_mul_of_nonneg_left (hB1 y' hy') (hCab0 ab))
        rcases ab with ⟨a₁ | b₁, a₂ | b₂⟩
        · have hmul := pw_mul_unif_le hU ((hA_cd _).mul (hu_cd _)) (hv_cd _)
            (C₁ := ((2 : ℝ) ^ l.length * C_ll (a₁, a₂) * M_x) * R_v)
            (by have := hC_ll0 (a₁, a₂); positivity) hB0
            (fun p hp y' hy' => by
              have hm1 := pw_mul_unif_le hU (hA_cd _) (hu_cd _)
                (mul_nonneg (hC_ll0 (a₁, a₂)) hRv0) (B₁ := fun _ => 1) (B₂ := B) (fun _ _ => zero_le_one)
                (fun q hq y'' hy'' => by
                  have h1 := hC_ll (a₁, a₂) hU (show l.length ≤ m by omega) hz hzK hB0 hB1 hRv0 hRv_le
                    hz_inr0 hz_inl hz_inr q hq y'' hy''
                  by_cases hq0 : q = []
                  · simpa [hq0] using h1
                  · rw [if_neg hq0] at h1
                    exact h1.trans (mul_le_mul_of_nonneg_left (hB1 y'' hy'') (mul_nonneg (hC_ll0 (a₁, a₂)) hRv0)))
                (fun q hq y'' hy'' => by
                  rw [← partialWord_append]
                  exact hz_inl (q ++ [d]) (by simp)
                    (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen_l ⊢; omega)
                    y'' hy'' a₁)
                hp hy'
              have hpow : (2 : ℝ) ^ p.length ≤ (2 : ℝ) ^ l.length := pow_le_pow_right₀ (by norm_num) hp
              simp only [one_mul] at hm1
              have hle : (2 : ℝ) ^ p.length * (C_ll (a₁, a₂) * R_v) * M_x ≤
                  ((2 : ℝ) ^ l.length * C_ll (a₁, a₂) * M_x) * R_v := by
                have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (mul_nonneg (hC_ll0 (a₁, a₂)) hRv0)) hMx
                linarith
              exact hm1.trans (mul_le_mul_of_nonneg_right hle (hB0 y' hy')))
            (fun q hq y' hy' => by
              rw [← partialWord_append]
              exact hz_inl (q ++ d' :: w) (by simp; omega)
                (by simp only [List.length_append, List.length_cons] at hlen_l ⊢; omega) y' hy' a₂)
            le_rfl hy
          dsimp only [K_ab]; linarith [show ((2 : ℝ) ^ l.length * (((2 : ℝ) ^ l.length * C_ll (a₁, a₂) * M_x) * R_v) * M_x) * (B y * B y) =
            (2 : ℝ) ^ l.length * ((2 : ℝ) ^ l.length * C_ll (a₁, a₂) * M_x) * M_x * R_v * (B y) ^ 2 by ring]
        · have hmul := pw_mul_unif_le hU ((hA_cd _).mul (hu_cd _)) (hv_cd _)
            (C₁ := (2 : ℝ) ^ l.length * Cab (Sum.inl a₁, Sum.inr b₂) * M_x)
            (by have := hCab0 (Sum.inl a₁, Sum.inr b₂); positivity) hB0
            (fun p hp y' hy' => by
              have hm1 := pw_mul_unif_le hU (hA_cd _) (hu_cd _) (hCab0 _)
                (B₁ := fun _ => 1) (B₂ := B) (fun _ _ => zero_le_one) hplain
                (fun q hq y'' hy'' => by
                  rw [← partialWord_append]
                  exact hz_inl (q ++ [d]) (by simp)
                    (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen_l ⊢; omega)
                    y'' hy'' a₁)
                hp hy'
              have hpow : (2 : ℝ) ^ p.length ≤ (2 : ℝ) ^ l.length := pow_le_pow_right₀ (by norm_num) hp
              simp only [one_mul] at hm1
              exact hm1.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (hCab0 _)) hMx) (hB0 y' hy')))
            (fun q hq y' hy' => by
              rw [← partialWord_append]
              exact hz_inr (q ++ d' :: w) (by simp; omega)
                (by simp only [List.length_append, List.length_cons] at hlen_l ⊢; omega) y' hy' b₂)
            le_rfl hy
          dsimp only [K_ab]; linarith [show ((2 : ℝ) ^ l.length * ((2 : ℝ) ^ l.length * Cab (Sum.inl a₁, Sum.inr b₂) * M_x) * (M_v * R_v)) * (B y * B y) =
            (2 : ℝ) ^ l.length * ((2 : ℝ) ^ l.length * Cab (Sum.inl a₁, Sum.inr b₂) * M_x) * M_v * R_v * (B y) ^ 2 by ring]
        · have hmul := pw_mul_unif_le hU ((hA_cd _).mul (hu_cd _)) (hv_cd _)
            (C₁ := (2 : ℝ) ^ l.length * Cab (Sum.inr b₁, Sum.inl a₂) * (M_v * R_v))
            (by have := hCab0 (Sum.inr b₁, Sum.inl a₂); positivity) hB0
            (fun p hp y' hy' => by
              have hm1 := pw_mul_unif_le hU (hA_cd _) (hu_cd _) (hCab0 _)
                (B₁ := fun _ => 1) (B₂ := B) (fun _ _ => zero_le_one) hplain
                (fun q hq y'' hy'' => by
                  rw [← partialWord_append]
                  exact hz_inr (q ++ [d]) (by simp)
                    (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen_l ⊢; omega)
                    y'' hy'' b₁)
                hp hy'
              have hpow : (2 : ℝ) ^ p.length ≤ (2 : ℝ) ^ l.length := pow_le_pow_right₀ (by norm_num) hp
              simp only [one_mul] at hm1
              exact hm1.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (hCab0 _)) (mul_nonneg hMv hRv0)) (hB0 y' hy')))
            (fun q hq y' hy' => by
              rw [← partialWord_append]
              exact hz_inl (q ++ d' :: w) (by simp; omega)
                (by simp only [List.length_append, List.length_cons] at hlen_l ⊢; omega) y' hy' a₂)
            le_rfl hy
          dsimp only [K_ab]; linarith [show ((2 : ℝ) ^ l.length * ((2 : ℝ) ^ l.length * Cab (Sum.inr b₁, Sum.inl a₂) * (M_v * R_v)) * M_x) * (B y * B y) =
            (2 : ℝ) ^ l.length * ((2 : ℝ) ^ l.length * Cab (Sum.inr b₁, Sum.inl a₂) * M_v) * M_x * R_v * (B y) ^ 2 by ring]
        · have hmul := pw_mul_unif_le hU ((hA_cd _).mul (hu_cd _)) (hv_cd _)
            (C₁ := (2 : ℝ) ^ l.length * Cab (Sum.inr b₁, Sum.inr b₂) * (M_v * R_max))
            (by have := hCab0 (Sum.inr b₁, Sum.inr b₂); positivity) hB0
            (fun p hp y' hy' => by
              have hm1 := pw_mul_unif_le hU (hA_cd _) (hu_cd _) (hCab0 _)
                (B₁ := fun _ => 1) (B₂ := B) (fun _ _ => zero_le_one) hplain
                (fun q hq y'' hy'' => by
                  rw [← partialWord_append]
                  exact (hz_inr (q ++ [d]) (by simp)
                    (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen_l ⊢; omega)
                    y'' hy'' b₁).trans
                    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRv_le hMv) (hB0 y'' hy'')))
                hp hy'
              have hpow : (2 : ℝ) ^ p.length ≤ (2 : ℝ) ^ l.length := pow_le_pow_right₀ (by norm_num) hp
              simp only [one_mul] at hm1
              exact hm1.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (hCab0 _)) (mul_nonneg hMv hRmax)) (hB0 y' hy')))
            (fun q hq y' hy' => by
              rw [← partialWord_append]
              exact hz_inr (q ++ d' :: w) (by simp; omega)
                (by simp only [List.length_append, List.length_cons] at hlen_l ⊢; omega) y' hy' b₂)
            le_rfl hy
          dsimp only [K_ab]; linarith [show ((2 : ℝ) ^ l.length * ((2 : ℝ) ^ l.length * Cab (Sum.inr b₁, Sum.inr b₂) * (M_v * R_max)) * (M_v * R_v)) * (B y * B y) =
            (2 : ℝ) ^ l.length * ((2 : ℝ) ^ l.length * Cab (Sum.inr b₁, Sum.inr b₂) * (M_v * R_max)) * M_v * R_v * (B y) ^ 2 by ring]
      have hC₂_app := hC₂ hU hwm' (by simp only [List.length_append, List.length_singleton]; omega)
        hz hzK hB0 hB1 hRv0 hRv_le hz_inr0 hz_inl hz_inr y hy
      calc ‖(∑ ab, partialWord l (fun y' => (Fab ab (z y') *
              partialWord [d] (fun y'' => z y'' ab.1) y') *
              partialWord (d' :: w) (fun y'' => z y'' ab.2) y') y) +
            partialWord (l ++ [d]) (remComp F z (d' :: w)) y‖
          ≤ (∑ ab, K_ab ab * R_v * (B y) ^ 2) + C₂ * R_v * (B y) ^ 2 :=
            (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
              (Finset.sum_le_sum fun ab _ => hterm_ab ab)) hC₂_app)
        _ = (C_sum + C₂) * R_v * (B y) ^ 2 := by
            dsimp only [C_sum]; rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Lip
