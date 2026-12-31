import Mathlib

/-!
# Interpolation between a small sup bound and bounded higher derivatives

If a smooth map on a ball has all derivatives bounded and is small in sup norm, say `≤ Kℓ`
with `ℓ ≤ 1`, then every derivative at the centre is `O(ℓ ^ θ)` for every `θ < 1`.
The constant only depends on the radius, `K`, `θ` and the derivative bounds.
-/

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails

open Set Metric Filter
open scoped ContDiff Topology Nat

noncomputable section

/-- Finite-difference weights which pick out the first derivative. -/
lemma exists_diff_weights (N : ℕ) (hN : 2 ≤ N) :
    ∃ c : Fin N → ℝ, ∀ k < N, ∑ j, c j * ((j : ℕ) : ℝ) ^ k = if k = 1 then 1 else 0 := by
  obtain ⟨M, hMdef⟩ : ∃ M : Matrix (Fin N) (Fin N) ℝ,
      M = Matrix.vandermonde fun j : Fin N => ((j : ℕ) : ℝ) := ⟨_, rfl⟩
  have hM : IsUnit M.det := by
    rw [hMdef]
    refine isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2 ?_)
    intro a b hab
    have h : ((a : ℕ) : ℝ) = ((b : ℕ) : ℝ) := hab
    exact Fin.ext (by exact_mod_cast h)
  obtain ⟨e, he⟩ : ∃ e : Fin N → ℝ, e = Pi.single (⟨1, hN⟩ : Fin N) 1 := ⟨_, rfl⟩
  refine ⟨Matrix.vecMul e M⁻¹, fun k hk => ?_⟩
  have h : Matrix.vecMul (Matrix.vecMul e M⁻¹) M = e := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul M hM, Matrix.vecMul_one]
  have h' := congrFun h ⟨k, hk⟩
  have h1 : Matrix.vecMul (Matrix.vecMul e M⁻¹) M ⟨k, hk⟩ =
      ∑ j, Matrix.vecMul e M⁻¹ j * ((j : ℕ) : ℝ) ^ k := by
    show (∑ j, Matrix.vecMul e M⁻¹ j * M j ⟨k, hk⟩) = _
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : M j ⟨k, hk⟩ = ((j : ℕ) : ℝ) ^ k := by
      rw [hMdef]
      rfl
    exact congrArg _ h2
  rw [h1] at h'
  rw [h', he, Pi.single_apply]
  by_cases h1k : k = 1
  · rw [if_pos h1k, if_pos (Fin.ext h1k)]
  · rw [if_neg h1k, if_neg]
    intro hc
    exact h1k (congrArg Fin.val hc)

section Chain

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Taylor's estimate with a uniform bound, for a chain of derivatives. -/
lemma taylor_chain (B : ℝ) : ∀ (N : ℕ) (ψ : ℕ → ℝ → F) (T : ℝ),
    (∀ k < N, ∀ t ∈ Icc 0 T, HasDerivAt (ψ k) (ψ (k + 1) t) t) →
    (∀ t ∈ Icc 0 T, ‖ψ N t‖ ≤ B) →
    ∀ t ∈ Icc 0 T, ‖ψ 0 t - ∑ k ∈ Finset.range N, (t ^ k / (k ! : ℝ)) • ψ k 0‖ ≤ B * t ^ N := by
  intro N
  induction N with
  | zero =>
    intro ψ T _ hB t ht
    simpa using hB t ht
  | succ N ih =>
    intro ψ T hd hB t ht
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB t ht)
    have ih' := ih (fun k => ψ (k + 1)) T (fun k hk s hs => hd (k + 1) (by omega) s hs) hB
    obtain ⟨g, hgdef⟩ : ∃ g : ℝ → F, g = fun s => ψ 0 s -
        ((∑ k ∈ Finset.range N, (s ^ (k + 1) / ((k + 1) ! : ℝ)) • ψ (k + 1) 0) +
          ψ 0 0) := ⟨_, rfl⟩
    have hsum : ∀ s : ℝ, ψ 0 s - ∑ k ∈ Finset.range (N + 1), (s ^ k / (k ! : ℝ)) • ψ k 0 =
        g s := by
      intro s
      rw [hgdef, Finset.sum_range_succ']
      simp
    have hg : ∀ s ∈ Icc 0 T, HasDerivAt g
        (ψ 1 s - ∑ k ∈ Finset.range N, (s ^ k / (k ! : ℝ)) • ψ (k + 1) 0) s := by
      intro s hs
      rw [hgdef]
      refine (hd 0 (Nat.succ_pos _) s hs).sub ?_
      refine HasDerivAt.add_const ?_ (ψ 0 0)
      refine HasDerivAt.sum fun k _ => ?_
      have h := ((hasDerivAt_pow (k + 1) s).div_const ((k + 1) ! : ℝ)).smul_const (ψ (k + 1) 0)
      have e : ((k + 1 : ℕ) : ℝ) * s ^ (k + 1 - 1) / ((k + 1) ! : ℝ) = s ^ k / (k ! : ℝ) := by
        have h1 : (k ! : ℝ) ≠ 0 := by positivity
        have h2 : ((k : ℝ) + 1) ≠ 0 := by positivity
        rw [Nat.add_sub_cancel, Nat.factorial_succ]
        push_cast
        field_simp
        ring
      rw [e] at h
      exact h
    have hg0 : g 0 = 0 := by
      rw [hgdef]
      simp
    have ht0 : 0 ≤ t := ht.1
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := g)
      (f' := fun s => ψ 1 s - ∑ k ∈ Finset.range N, (s ^ k / (k ! : ℝ)) • ψ (k + 1) 0)
      (a := 0) (b := t) (C := B * t ^ N)
      (fun s hs => (hg s (hsub hs)).hasDerivWithinAt)
      (fun s hs => (ih' s (hsub (Ico_subset_Icc_self hs))).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2.le N) hB0))
      t (right_mem_Icc.2 ht0)
    rw [hg0, sub_zero, sub_zero] at h
    rw [hsum t, pow_succ, ← mul_assoc]
    exact h

end Chain

/-- One derivative: `‖Df(x)‖ = O(ℓ ^ θ)`. -/
lemma fderiv_interp {θ : ℝ} (hθ1 : θ < 1) {r : ℝ} (hr : 0 < r) (B : ℕ → ℝ) {K : ℝ}
    (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) (ℓ : ℝ), 0 ≤ ℓ → ℓ ≤ 1 →
      ContDiffOn ℝ ∞ f (ball x r) →
      (∀ j, ∀ y ∈ ball x r, ‖iteratedFDeriv ℝ j f y‖ ≤ B j) →
      (∀ y ∈ ball x r, ‖f y‖ ≤ K * ℓ) → ‖fderiv ℝ f x‖ ≤ C * ℓ ^ θ := by
  have h1θ : 0 < 1 - θ := by linarith
  obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / (1 - θ))
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = N0 + 2 := ⟨_, rfl⟩
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0:ℝ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hNθ : θ ≤ 1 - (N : ℝ)⁻¹ := by
    have h1 : 1 / (1 - θ) < (N : ℝ) := by
      refine hN0.trans ?_
      rw [hNdef]
      push_cast
      linarith
    have h2 : (N : ℝ)⁻¹ ≤ 1 - θ := by
      rw [inv_le_comm₀ hNpos h1θ, ← one_div]
      exact h1.le
    linarith
  obtain ⟨c, hc⟩ := exists_diff_weights N hN2
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ j, |c j| := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = K + |B N| * (r / 2) ^ N := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact add_nonneg hK (mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith) _))
  have hC0 : 0 ≤ S * A * (2 * N / r) :=
    mul_nonneg (mul_nonneg hS0 hA0) (div_nonneg (by positivity) hr.le)
  refine ⟨S * A * (2 * N / r), hC0, ?_⟩
  intro E F _ _ _ _ f x ℓ hℓ0 hℓ1 hf hB hsmall
  rcases eq_or_lt_of_le hℓ0 with hℓz | hℓpos
  · have h0 : f =ᶠ[𝓝 x] fun _ => (0:F) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with y hy
      have h := hsmall y hy
      rw [← hℓz, mul_zero] at h
      exact norm_le_zero_iff.1 h
    rw [h0.fderiv_eq, fderiv_const_apply, norm_zero]
    exact mul_nonneg hC0 (Real.rpow_nonneg hℓ0 _)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm
    (mul_nonneg hC0 (Real.rpow_nonneg hℓ0 _)) fun v hv => ?_
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = ℓ ^ ((N : ℝ)⁻¹) := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ Real.rpow_pos_of_pos hℓpos _
  have hu1 : u ≤ 1 := hu ▸ Real.rpow_le_one hℓ0 hℓ1 (inv_nonneg.2 hNpos.le)
  have huN : u ^ N = ℓ := by
    rw [hu]
    exact Real.rpow_inv_natCast_pow hℓ0 (by omega)
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = r / (2 * N) * u := ⟨_, rfl⟩
  have h0 : 0 < h := hh ▸ mul_pos (div_pos hr (by positivity)) hu0
  have hNh : (N : ℝ) * h = r / 2 * u := by
    rw [hh]
    field_simp
    ring
  have hNhr : (N : ℝ) * h < r := by
    rw [hNh]
    have : r / 2 * u ≤ r / 2 * 1 := mul_le_mul_of_nonneg_left hu1 (by linarith)
    linarith
  have hmem : ∀ t ∈ Icc (0:ℝ) (N * h), x + t • v ∈ ball x r := by
    intro t ht
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one,
      Real.norm_of_nonneg ht.1]
    exact ht.2.trans_lt hNhr
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℕ → ℝ → F,
      ψ = fun k t => iteratedFDeriv ℝ k f (x + t • v) (fun _ => v) := ⟨_, rfl⟩
  have hdiff : ∀ k : ℕ, ∀ y ∈ ball x r, DifferentiableAt ℝ (iteratedFDeriv ℝ k f) y := by
    intro k y hy
    have h1 := hf.differentiableOn_iteratedFDerivWithin (m := k)
      (by exact_mod_cast ENat.coe_lt_top k) isOpen_ball.uniqueDiffOn
    have h2 := (h1 y hy).differentiableAt (isOpen_ball.mem_nhds hy)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    exact (iteratedFDerivWithin_of_isOpen k isOpen_ball hz).symm
  have hder : ∀ k < N, ∀ t ∈ Icc (0:ℝ) (N * h), HasDerivAt (ψ k) (ψ (k + 1) t) t := by
    intro k _ t ht
    have h1 : HasDerivAt (fun t : ℝ => x + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have h2 := (hdiff k _ (hmem t ht)).hasFDerivAt.comp_hasDerivAt t h1
    have h3 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) F
      (fun _ => v)).hasFDerivAt.comp_hasDerivAt t h2
    rw [hψ]
    exact h3
  have hbound : ∀ t ∈ Icc (0:ℝ) (N * h), ‖ψ N t‖ ≤ |B N| := by
    intro t ht
    rw [hψ]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    rw [Finset.prod_const, hv, one_pow, mul_one]
    exact (hB N _ (hmem t ht)).trans (le_abs_self _)
  have htay := taylor_chain |B N| N ψ (N * h) hder hbound
  have htj : ∀ j : Fin N, ((j : ℕ) : ℝ) * h ∈ Icc (0:ℝ) (N * h) := by
    intro j
    refine ⟨mul_nonneg (Nat.cast_nonneg _) h0.le, mul_le_mul_of_nonneg_right ?_ h0.le⟩
    exact_mod_cast j.2.le
  obtain ⟨P, hP⟩ : ∃ P : Fin N → F, P = fun j : Fin N =>
      ∑ k ∈ Finset.range N, ((((j : ℕ) : ℝ) * h) ^ k / (k ! : ℝ)) • ψ k 0 := ⟨_, rfl⟩
  have hPj : ∀ j, ‖P j‖ ≤ A * ℓ := by
    intro j
    have h1 := htay _ (htj j)
    rw [hP]
    have h2 : ‖ψ 0 (((j : ℕ) : ℝ) * h)‖ ≤ K * ℓ := by
      rw [hψ]
      simp only [iteratedFDeriv_zero_apply]
      exact hsmall _ (hmem _ (htj j))
    have h3 : |B N| * (((j : ℕ) : ℝ) * h) ^ N ≤ |B N| * (r / 2) ^ N * ℓ := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [← huN, ← mul_pow]
      refine pow_le_pow_left₀ (htj j).1 ?_ N
      rw [← hNh]
      exact (htj j).2
    have h4 := norm_le_insert (ψ 0 (((j : ℕ) : ℝ) * h))
      (∑ k ∈ Finset.range N, ((((j : ℕ) : ℝ) * h) ^ k / (k ! : ℝ)) • ψ k 0)
    rw [hA, add_mul]
    exact h4.trans (add_le_add h2 (h1.trans h3))
  have hsum : ∑ j, c j • P j = h • ψ 1 0 := by
    have e1 : ∑ j, c j • P j = ∑ k ∈ Finset.range N,
        (h ^ k / (k ! : ℝ) * ∑ j, c j * ((j : ℕ) : ℝ) ^ k) • ψ k 0 := by
      rw [hP]
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [mul_pow]
      ring
    rw [e1, Finset.sum_eq_single 1]
    · rw [hc 1 (by omega), if_pos rfl, mul_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    · intro k hk hk1
      rw [hc k (Finset.mem_range.1 hk), if_neg hk1, mul_zero, zero_smul]
    · intro h1
      exact absurd (Finset.mem_range.2 (by omega)) h1
  have hmain : h * ‖ψ 1 0‖ ≤ S * (A * ℓ) := by
    have h1 : ‖∑ j, c j • P j‖ ≤ S * (A * ℓ) := by
      rw [hS, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hPj j) (abs_nonneg _)
    rwa [hsum, norm_smul, Real.norm_of_nonneg h0.le] at h1
  have hψ1 : ψ 1 0 = fderiv ℝ f x v := by
    rw [hψ]
    simp only [iteratedFDeriv_one_apply, zero_smul, add_zero]
  rw [← hψ1]
  have h2 : ‖ψ 1 0‖ ≤ S * A * (2 * N / r) * (ℓ / u) := by
    have e : S * A * (2 * N / r) * (ℓ / u) = S * (A * ℓ) / h := by
      rw [hh]
      field_simp
      ring
    rw [e, le_div_iff₀ h0, mul_comm]
    exact hmain
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ hC0)
  have e : ℓ / u = ℓ ^ (1 - (N : ℝ)⁻¹) := by
    rw [hu, Real.rpow_sub hℓpos, Real.rpow_one]
  rw [e]
  exact Real.rpow_le_rpow_of_exponent_ge hℓpos hℓ1 hNθ

/-- All derivatives: `‖D^m f(x)‖ = O(ℓ ^ θ)` for every `θ < 1`. -/
theorem iteratedFDeriv_interp (m : ℕ) : ∀ {θ : ℝ}, 0 ≤ θ → θ < 1 → ∀ {r : ℝ}, 0 < r →
    ∀ (B : ℕ → ℝ) {K : ℝ}, 0 ≤ K →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) (ℓ : ℝ), 0 ≤ ℓ → ℓ ≤ 1 →
      ContDiffOn ℝ ∞ f (ball x r) →
      (∀ j, ∀ y ∈ ball x r, ‖iteratedFDeriv ℝ j f y‖ ≤ B j) →
      (∀ y ∈ ball x r, ‖f y‖ ≤ K * ℓ) → ‖iteratedFDeriv ℝ m f x‖ ≤ C * ℓ ^ θ := by
  induction m with
  | zero =>
    intro θ hθ0 hθ1 r hr B K hK
    refine ⟨K, hK, ?_⟩
    intro E F _ _ _ _ f x ℓ hℓ0 hℓ1 _ _ hsmall
    rw [norm_iteratedFDeriv_zero]
    refine (hsmall x (mem_ball_self hr)).trans (mul_le_mul_of_nonneg_left ?_ hK)
    rcases eq_or_lt_of_le hℓ0 with hℓz | hℓpos
    · rw [← hℓz]
      exact Real.rpow_nonneg le_rfl _
    · have h := Real.rpow_le_rpow_of_exponent_ge hℓpos hℓ1 hθ1.le
      rwa [Real.rpow_one] at h
  | succ m ih =>
    intro θ hθ0 hθ1 r hr B K hK
    have hσ0 : 0 ≤ Real.sqrt θ := Real.sqrt_nonneg _
    have hσ1 : Real.sqrt θ < 1 := by
      have h := Real.sqrt_lt_sqrt hθ0 hθ1
      rwa [Real.sqrt_one] at h
    have hr2 : (0:ℝ) < r / 2 := by linarith
    obtain ⟨C1, hC1, h1⟩ := fderiv_interp hσ1 hr2 B hK
    obtain ⟨C2, hC2, h2⟩ := ih hσ0 hσ1 hr2 (fun j => B (j + 1)) hC1
    refine ⟨C2, hC2, ?_⟩
    intro E F _ _ _ _ f x ℓ hℓ0 hℓ1 hf hB hsmall
    have hsub : ∀ y ∈ ball x (r / 2), ball y (r / 2) ⊆ ball x r := by
      intro y hy
      refine ball_subset_ball' ?_
      have := mem_ball.1 hy
      linarith
    have hsub2 : ball x (r / 2) ⊆ ball x r := ball_subset_ball (by linarith)
    have hg : ∀ y ∈ ball x (r / 2), ‖fderiv ℝ f y‖ ≤ C1 * ℓ ^ Real.sqrt θ := fun y hy =>
      h1 E F f y ℓ hℓ0 hℓ1 (hf.mono (hsub y hy)) (fun j z hz => hB j z (hsub y hy hz))
        (fun z hz => hsmall z (hsub y hy hz))
    have hgs : ContDiffOn ℝ ∞ (fderiv ℝ f) (ball x (r / 2)) :=
      (hf.mono hsub2).fderiv_of_isOpen isOpen_ball (by exact_mod_cast le_rfl)
    have h := h2 E (E →L[ℝ] F) (fderiv ℝ f) x (ℓ ^ Real.sqrt θ) (Real.rpow_nonneg hℓ0 _)
      (Real.rpow_le_one hℓ0 hℓ1 hσ0) hgs
      (fun j y hy => by
        rw [norm_iteratedFDeriv_fderiv]
        exact hB (j + 1) y (hsub2 hy)) hg
    rw [norm_iteratedFDeriv_fderiv, ← Real.rpow_mul hℓ0, Real.mul_self_sqrt hθ0] at h
    exact h

end

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails
