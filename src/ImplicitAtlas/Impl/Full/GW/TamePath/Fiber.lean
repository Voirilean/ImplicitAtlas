import Mathlib

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 800000

/-!
# The path of tame complex structures on a symplectic vector space

Pardon §9.1 and the proof of Lemma 9.3.2: for two `ω`-tame complex structures `A = J₀`, `B = J₁`
on a finite-dimensional space, `T = A + B` is invertible, `S := T⁻¹ (A − B)` anticommutes with `A`,
`1 + tS` is invertible for `t ∈ [0, 1]`, and `J_t := (1 + tS) A (1 + tS)⁻¹` is a tame complex
structure from `J₀ = A` to `J₁ = B`. Products in `E →L[ℝ] E` are compositions.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.GW.TamePath.Fiber

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `S = (J₁ + J₀)⁻¹ (J₀ − J₁)` (Pardon §9.1, proof of Lemma 9.3.2). Products are compositions. -/
def S (A B : E →L[ℝ] E) : E →L[ℝ] E := Ring.inverse (A + B) * (A - B)

/-- The path `J_t = (1 + tS) J₀ (1 + tS)⁻¹`. -/
def Jt (A B : E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E :=
  (1 + t • S A B) * A * Ring.inverse (1 + t • S A B)

theorem mul_app (f g : E →L[ℝ] E) (x : E) : (f * g) x = f (g x) := rfl

/-- Two-sided inverses are unique (no commutativity needed). -/
theorem inv_unique {R' Y Q : E →L[ℝ] E} (hR1 : R' * Y = 1) (hQ2 : Y * Q = 1) : R' = Q := by
  calc R' = R' * (Y * Q) := by rw [hQ2, mul_one]
    _ = R' * Y * Q := by rw [mul_assoc]
    _ = Q := by rw [hR1, one_mul]

/-- Conjugation by a two-sided invertible element is a monoid equivalence, so preserves units. -/
theorem conj_isUnit {c d : E →L[ℝ] E} (hcd : c * d = 1) (hdc : d * c = 1) {X : E →L[ℝ] E}
    (h : IsUnit (d * X * c)) : IsUnit X := by
  obtain ⟨u, hu⟩ := h
  have hX1 : c * d * X * c * d = X := by rw [hcd, one_mul, mul_assoc X c d, hcd, mul_one]
  have hX2 : c * d * X * c * d = c * (d * X * c) * d := by simp only [mul_assoc]
  have hX : X = c * ↑u * d := by rw [← hX1, hX2, ← hu]
  refine ⟨Units.mk (c * ↑u * d) (c * ↑(u⁻¹) * d) ?_ ?_, hX.symm⟩
  · calc c * ↑u * d * (c * ↑(u⁻¹) * d) = c * (↑u * (d * (c * (↑(u⁻¹) * d)))) := by
          simp only [mul_assoc]
    _ = c * (↑u * ((d * c) * (↑(u⁻¹) * d))) := by rw [← mul_assoc d c (↑(u⁻¹) * d)]
    _ = c * (↑u * (↑(u⁻¹) * d)) := by rw [hdc, one_mul]
    _ = c * (1 * d) := by rw [← mul_assoc ↑u ↑(u⁻¹) d, u.mul_inv]
    _ = 1 := by rw [one_mul, hcd]
  · calc c * ↑(u⁻¹) * d * (c * ↑u * d) = c * (↑(u⁻¹) * (d * (c * (↑u * d)))) := by
          simp only [mul_assoc]
    _ = c * (↑(u⁻¹) * ((d * c) * (↑u * d))) := by rw [← mul_assoc d c (↑u * d)]
    _ = c * (↑(u⁻¹) * (↑u * d)) := by rw [hdc, one_mul]
    _ = c * (1 * d) := by rw [← mul_assoc ↑(u⁻¹) ↑u d, u.inv_mul]
    _ = 1 := by rw [one_mul, hcd]

/-- Conjugation by a two-sided invertible element commutes with `Ring.inverse`. -/
theorem conj_inv {c d : E →L[ℝ] E} (hcd : c * d = 1) (hdc : d * c = 1) (X : E →L[ℝ] E) :
    Ring.inverse (d * X * c) = d * Ring.inverse X * c := by
  by_cases hX : IsUnit X
  · obtain ⟨v, hv⟩ := hX
    rw [← hv]
    have h1 : d * v * c * (d * ↑(v⁻¹) * c) = 1 := by
      simp only [mul_assoc]
      rw [← mul_assoc c d (↑(v⁻¹) * c), hcd, one_mul]
      rw [← mul_assoc ↑v ↑(v⁻¹) c]
      rw [v.mul_inv]
      rw [one_mul, hdc]
    have h1' : d * ↑(v⁻¹) * c * (d * v * c) = 1 := by
      simp only [mul_assoc]
      rw [← mul_assoc c d (↑v * c), hcd, one_mul]
      rw [← mul_assoc ↑(v⁻¹) ↑v c]
      rw [v.inv_mul]
      rw [one_mul, hdc]
    have hu : IsUnit (d * ↑v * c) := ⟨Units.mk _ _ h1 h1', rfl⟩
    have h2 : Ring.inverse (d * ↑v * c) = d * ↑(v⁻¹) * c :=
      inv_unique (Ring.inverse_mul_cancel _ hu) h1
    have h3 : Ring.inverse (v : E →L[ℝ] E) = ((v⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) :=
      inv_unique (Ring.inverse_mul_cancel (v : E →L[ℝ] E) (Units.isUnit v)) v.mul_inv
    rw [h2, h3]
  · have h1 : ¬ IsUnit (d * X * c) := fun hu => hX (conj_isUnit hcd hdc hu)
    rw [Ring.inverse_non_unit _ h1, Ring.inverse_non_unit _ hX, mul_zero, zero_mul]

variable [FiniteDimensional ℝ E]

theorem isUnit_of_injective (f : E →L[ℝ] E) (hinj : ∀ v, f v = 0 → v = 0) : IsUnit f := by
  have hfinj : Function.Injective f := fun a b h => by
    have h0 : f (a - b) = 0 := by rw [map_sub, h, sub_self]
    exact sub_eq_zero.mp (hinj _ h0)
  have h1 : Function.Injective (f : E →ₗ[ℝ] E) := fun a b h => hfinj h
  have hb : Function.Bijective (f : E →ₗ[ℝ] E) :=
    ⟨h1, LinearMap.injective_iff_surjective.mp h1⟩
  let e := LinearEquiv.ofBijective (f : E →ₗ[ℝ] E) hb
  refine ⟨Units.mk _ (e.symm.toContinuousLinearMap) ?_ ?_, rfl⟩
  · ext x
    exact LinearEquiv.apply_symm_apply e x
  · ext x
    exact LinearEquiv.symm_apply_apply e x

theorem isUnit_add (ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {A B : E →L[ℝ] E}
    (htA : ∀ v, v ≠ 0 → 0 < ω v (A v)) (htB : ∀ v, v ≠ 0 → 0 < ω v (B v)) : IsUnit (A + B) := by
  refine isUnit_of_injective _ ?_
  intro v hv
  by_contra hv0
  have h1 := htA v hv0
  have h2 := htB v hv0
  have h3 : ω v (A v) + ω v (B v) = ω v ((A + B) v) := by
    rw [show (A + B) v = A v + B v from rfl, ← map_add]
  rw [hv] at h3
  simp only [map_zero] at h3
  linarith

omit [FiniteDimensional ℝ E] in
theorem T_mul_S {A B : E →L[ℝ] E} (h : IsUnit (A + B)) : (A + B) * S A B = A - B := by
  rw [S, ← mul_assoc, Ring.mul_inverse_cancel _ h, one_mul]

omit [FiniteDimensional ℝ E] in
theorem S_anti {A B : E →L[ℝ] E} (hA2 : ∀ v, A (A v) = -v) (hB2 : ∀ v, B (B v) = -v)
    (h : IsUnit (A + B)) (v : E) : S A B (A v) = -A (S A B v) := by
  have hAA : A * A = -1 := by
    ext v; simp [hA2 v]
  have hBB : B * B = -1 := by
    ext v; simp [hB2 v]
  have hTA : (A + B) * A = B * (A + B) := by
    rw [add_mul, mul_add, hAA, hBB]
    abel
  have key : (A + B) * (S A B * A + A * S A B) = 0 := by
    rw [mul_add]
    calc (A + B) * (S A B * A) + (A + B) * (A * S A B)
        = ((A + B) * S A B) * A + ((A + B) * A) * S A B := by
          simp only [mul_assoc]
      _ = (A - B) * A + (B * (A + B)) * S A B := by rw [T_mul_S h, hTA]
      _ = (A - B) * A + B * ((A + B) * S A B) := by simp only [mul_assoc]
      _ = (A - B) * A + B * (A - B) := by rw [T_mul_S h]
      _ = 0 := by
          rw [sub_mul, mul_sub, hAA, hBB]
          abel
  have h2 : 1 * (S A B * A + A * S A B) = 0 := by
    calc 1 * (S A B * A + A * S A B)
        = Ring.inverse (A + B) * (A + B) * (S A B * A + A * S A B) := by
          rw [Ring.inverse_mul_cancel _ h]
      _ = Ring.inverse (A + B) * ((A + B) * (S A B * A + A * S A B)) := by rw [← mul_assoc]
      _ = 0 := by rw [key, mul_zero]
  simp only [one_mul] at h2
  have h3 : (S A B * A + A * S A B) v = (0 : E →L[ℝ] E) v := by rw [h2]
  simp only [ContinuousLinearMap.add_apply, mul_app, Pi.zero_apply] at h3
  rw [eq_neg_iff_add_eq_zero]
  exact h3

/-- The key positivity estimate (Pardon §9.1, proof of Lemma 9.3.2):
`ω (P_t w) (P_t A w) = (1−t) ω(w, Aw) + t ω(P₁ w, B P₁ w) + t(1−t) ω(Sw, A Sw) > 0`. -/
theorem key_pos (ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {A B : E →L[ℝ] E}
    (hA2 : ∀ v, A (A v) = -v) (hB2 : ∀ v, B (B v) = -v)
    (htA : ∀ v, v ≠ 0 → 0 < ω v (A v)) (htB : ∀ v, v ≠ 0 → 0 < ω v (B v))
    (h : IsUnit (A + B)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {w : E} (hw : w ≠ 0) :
    0 < ω ((1 + t • S A B) w) ((1 + t • S A B) (A w)) := by
  set X : ℝ := ω ((1 + t • S A B) w) ((1 + t • S A B) (A w)) with hX
  have hAA : A * A = -1 := by
    ext v; simp [hA2 v]
  have hBB : B * B = -1 := by
    ext v; simp [hB2 v]
  have hTA : (A + B) * A = B * (A + B) := by
    rw [add_mul, mul_add, hAA, hBB]
    abel
  have hAT : A * (A + B) = (A + B) * B := by
    rw [add_mul, mul_add, hAA, hBB]
    abel
  have hRT : Ring.inverse (A + B) * (A + B) = 1 := Ring.inverse_mul_cancel _ h
  have hTR : (A + B) * Ring.inverse (A + B) = 1 := Ring.mul_inverse_cancel _ h
  -- `R A = B R`
  have hRA : Ring.inverse (A + B) * A = B * Ring.inverse (A + B) := by
    have h1 : Ring.inverse (A + B) * (A * (A + B))
        = Ring.inverse (A + B) * ((A + B) * B) := by rw [hAT]
    rw [← mul_assoc (Ring.inverse (A + B)) (A + B) B, hRT, one_mul] at h1
    have h2 := congrArg (fun X : E →L[ℝ] E => X * Ring.inverse (A + B)) h1
    dsimp only at h2
    rw [mul_assoc (Ring.inverse (A + B)) (A * (A + B)) (Ring.inverse (A + B)),
      mul_assoc A (A + B) (Ring.inverse (A + B)), hTR, mul_one] at h2
    exact h2
  -- `1 + S = R A + R A` (i.e. `2 R A`)
  have hP1 : 1 + (1 : ℝ) • S A B = Ring.inverse (A + B) * A + Ring.inverse (A + B) * A := by
    rw [one_smul, S, ← hRT, ← mul_add]
    rw [show (A + B) + (A - B) = A + A by abel, mul_add]
  -- `B P₁ = P₁ A` (both equal `-(R + R)`)
  have hBPeq : B * (1 + (1 : ℝ) • S A B) = (1 + (1 : ℝ) • S A B) * A := by
    rw [hP1, mul_add, add_mul]
    have hstep : B * (Ring.inverse (A + B) * A) = B * Ring.inverse (A + B) * A :=
      (mul_assoc _ _ _).symm
    rw [hstep, ← hRA]
  have hBP : ∀ z, B ((1 + (1 : ℝ) • S A B) z) = (1 + (1 : ℝ) • S A B) (A z) := by
    intro z
    rw [← mul_app, ← mul_app, hBPeq]
  -- `P₁` is injective
  have hP1inj : ∀ z, (1 + (1 : ℝ) • S A B) z = 0 → z = 0 := by
    intro z hz
    rw [hP1] at hz
    simp only [ContinuousLinearMap.add_apply, mul_app] at hz
    have h1 : Ring.inverse (A + B) (A z) = 0 := by
      have hsm : Ring.inverse (A + B) (A z) + Ring.inverse (A + B) (A z)
          = (2 : ℝ) • Ring.inverse (A + B) (A z) := by rw [two_smul]
      rw [hsm] at hz
      exact (smul_eq_zero.mp hz).resolve_left two_ne_zero
    have h2 : A z = 0 := by
      have h3 : (A + B) (Ring.inverse (A + B) (A z)) = A z := by
        rw [← mul_app, hTR, ContinuousLinearMap.one_apply]
      rw [h1, map_zero] at h3
      exact h3.symm
    have h4 : z = -A (A z) := by rw [hA2 z, neg_neg]
    rw [h2] at h4
    simpa using h4
  -- expansion
  have hSAv := S_anti hA2 hB2 h
  have e1 : (1 + t • S A B) (A w) = A w - t • A (S A B w) := by
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, hSAv, smul_neg, sub_eq_add_neg]
  have he : 0 ≤ ω (S A B w) (A (S A B w)) := by
    by_cases hu : S A B w = 0
    · simp [hu]
    · exact le_of_lt (htA _ hu)
  have hb : 0 < ω ((1 + (1 : ℝ) • S A B) w) ((1 + (1 : ℝ) • S A B) (A w)) := by
    rw [← hBP]
    exact htB _ (fun h0 => hw (hP1inj w h0))
  have ha : 0 < ω w (A w) := htA w hw
  have hval : X = ω w (A w) - t * ω w (A (S A B w)) + t * ω (S A B w) (A w)
        - t * t * ω (S A B w) (A (S A B w)) := by
    rw [hX]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, e1, map_add, map_sub, map_smul, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hval1 : ω ((1 + (1 : ℝ) • S A B) w) ((1 + (1 : ℝ) • S A B) (A w))
      = ω w (A w) - ω w (A (S A B w)) + ω (S A B w) (A w)
        - ω (S A B w) (A (S A B w)) := by
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, hSAv, smul_neg, sub_eq_add_neg, map_add, map_neg, map_smul,
      LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul, one_mul]
    ring
  rw [hval]
  have h6 : ω w (A w) - t * ω w (A (S A B w)) + t * ω (S A B w) (A w)
        - t * t * ω (S A B w) (A (S A B w))
      = (1 - t) * ω w (A w) + t * ω ((1 + (1 : ℝ) • S A B) w) ((1 + (1 : ℝ) • S A B) (A w))
        + t * (1 - t) * ω (S A B w) (A (S A B w)) := by
    rw [hval1]
    ring
  rw [h6]
  have ht1 : t ≤ 1 := ht.2
  have ht0 : 0 ≤ t := ht.1
  have h4 : 0 < (1 - t) * ω w (A w) + t * ω ((1 + (1 : ℝ) • S A B) w)
      ((1 + (1 : ℝ) • S A B) (A w)) := by
    by_cases ht' : t = 1
    · rw [ht']
      simp only [sub_self, zero_mul, zero_add, one_mul]
      exact hb
    · have h5 : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 ht')
      exact add_pos_of_pos_of_nonneg (mul_pos h5 ha) (mul_nonneg ht0 (le_of_lt hb))
  have h5 : 0 ≤ t * (1 - t) * ω (S A B w) (A (S A B w)) :=
    mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) he
  linarith

theorem isUnit_one_add (ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {A B : E →L[ℝ] E}
    (hA2 : ∀ v, A (A v) = -v) (hB2 : ∀ v, B (B v) = -v)
    (htA : ∀ v, v ≠ 0 → 0 < ω v (A v)) (htB : ∀ v, v ≠ 0 → 0 < ω v (B v))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : IsUnit (1 + t • S A B) := by
  have h := isUnit_add ω htA htB
  refine isUnit_of_injective _ (fun v hv => ?_)
  by_contra hv0
  have h1 := key_pos ω hA2 hB2 htA htB h ht hv0
  rw [hv] at h1
  simp only [map_zero, LinearMap.zero_apply] at h1
  linarith

theorem Jt_sq (A B : E →L[ℝ] E) (hA2 : ∀ v, A (A v) = -v) (t : ℝ)
    (h : IsUnit (1 + t • S A B)) (v : E) : Jt A B t (Jt A B t v) = -v := by
  have hAA : A * A = -1 := by
    ext v; simp [hA2 v]
  have h1 : Jt A B t * Jt A B t = -1 := by
    rw [Jt]
    calc (1 + t • S A B) * A * Ring.inverse (1 + t • S A B) *
          ((1 + t • S A B) * A * Ring.inverse (1 + t • S A B))
        = (1 + t • S A B) * A * (Ring.inverse (1 + t • S A B) * (1 + t • S A B))
          * A * Ring.inverse (1 + t • S A B) := by
            simp only [mul_assoc]
      _ = (1 + t • S A B) * A * A * Ring.inverse (1 + t • S A B) := by
          rw [Ring.inverse_mul_cancel _ h, mul_one]
      _ = (1 + t • S A B) * (A * A) * Ring.inverse (1 + t • S A B) := by
          rw [← mul_assoc]
      _ = (1 + t • S A B) * (-1) * Ring.inverse (1 + t • S A B) := by rw [hAA]
      _ = -(1 + t • S A B) * Ring.inverse (1 + t • S A B) := by rw [mul_neg, mul_one]
      _ = -1 := by rw [neg_mul, Ring.mul_inverse_cancel _ h]
  have h2 : (Jt A B t * Jt A B t) v = (-1 : E →L[ℝ] E) v := by rw [h1]
  simp only [mul_app, Pi.neg_apply, ContinuousLinearMap.one_apply] at h2
  simpa using h2

theorem Jt_tame (ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {A B : E →L[ℝ] E}
    (hA2 : ∀ v, A (A v) = -v) (hB2 : ∀ v, B (B v) = -v)
    (htA : ∀ v, v ≠ 0 → 0 < ω v (A v)) (htB : ∀ v, v ≠ 0 → 0 < ω v (B v))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {v : E} (hv : v ≠ 0) : 0 < ω v (Jt A B t v) := by
  have h := isUnit_add ω htA htB
  have hP := isUnit_one_add ω hA2 hB2 htA htB ht
  have hRP : ∀ x, Ring.inverse (1 + t • S A B) ((1 + t • S A B) x) = x := by
    intro x
    rw [← mul_app, Ring.inverse_mul_cancel _ hP, ContinuousLinearMap.one_apply]
  have hw1 : (1 + t • S A B) (Ring.inverse (1 + t • S A B) v) = v := by
    rw [← mul_app, Ring.mul_inverse_cancel _ hP, ContinuousLinearMap.one_apply]
  have hw : Ring.inverse (1 + t • S A B) v ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hw1
    exact hv hw1.symm
  have h1 : Jt A B t ((1 + t • S A B) (Ring.inverse (1 + t • S A B) v))
      = (1 + t • S A B) (A (Ring.inverse (1 + t • S A B) v)) := by
    rw [Jt]
    simp only [mul_app, hRP]
  rw [← hw1, h1]
  exact key_pos ω hA2 hB2 htA htB h ht hw

theorem Jt_zero (A B : E →L[ℝ] E) (v : E) : Jt A B 0 v = A v := by
  simp [Jt]

theorem Jt_one (A B : E →L[ℝ] E) (hA2 : ∀ v, A (A v) = -v) (hB2 : ∀ v, B (B v) = -v)
    (h : IsUnit (A + B)) : Jt A B 1 = B := by
  have hAA : A * A = -1 := by
    ext v; simp [hA2 v]
  have hBB : B * B = -1 := by
    ext v; simp [hB2 v]
  have hAT : A * (A + B) = (A + B) * B := by
    rw [add_mul, mul_add, hAA, hBB]
    abel
  have hRT : Ring.inverse (A + B) * (A + B) = 1 := Ring.inverse_mul_cancel _ h
  have hTR : (A + B) * Ring.inverse (A + B) = 1 := Ring.mul_inverse_cancel _ h
  have hRA : Ring.inverse (A + B) * A = B * Ring.inverse (A + B) := by
    have h1 : Ring.inverse (A + B) * (A * (A + B))
        = Ring.inverse (A + B) * ((A + B) * B) := by rw [hAT]
    rw [← mul_assoc (Ring.inverse (A + B)) (A + B) B, hRT, one_mul] at h1
    have h2 := congrArg (fun X : E →L[ℝ] E => X * Ring.inverse (A + B)) h1
    dsimp only at h2
    rw [mul_assoc (Ring.inverse (A + B)) (A * (A + B)) (Ring.inverse (A + B)),
      mul_assoc A (A + B) (Ring.inverse (A + B)), hTR, mul_one] at h2
    exact h2
  have hP1 : 1 + (1 : ℝ) • S A B = Ring.inverse (A + B) * A + Ring.inverse (A + B) * A := by
    rw [one_smul, S, ← hRT, ← mul_add]
    rw [show (A + B) + (A - B) = A + A by abel, mul_add]
  -- explicit inverse `Q` of `P₁`
  have hsmul : ∀ X Y : E →L[ℝ] E, X * ((-2⁻¹ : ℝ) • Y) = (-2⁻¹ : ℝ) • (X * Y) :=
    fun X Y => mul_smul_comm _ X Y
  have hq : (-2⁻¹ : ℝ) + (-2⁻¹ : ℝ) = -1 := by ring
  have htail' : ∀ Y : E →L[ℝ] E, (-2⁻¹ : ℝ) • (Y + Y) = -Y := by
    intro Y
    rw [show (Y + Y : E →L[ℝ] E) = (2 : ℝ) • Y from by simp [two_smul], smul_smul,
      show (-2⁻¹ : ℝ) * 2 = -1 by ring, neg_one_smul]
  have htail : ∀ Y : E →L[ℝ] E, (-2⁻¹ : ℝ) • Y + (-2⁻¹ : ℝ) • Y = -Y := by
    intro Y
    rw [← smul_add]
    exact htail' Y
  have hQP : ((-2⁻¹ : ℝ) • (A * (A + B))) * (1 + (1 : ℝ) • S A B) = 1 := by
    rw [hP1, smul_mul_assoc, mul_add]
    have hX : A * (A + B) * (Ring.inverse (A + B) * A) = -1 := by
      rw [← mul_assoc (A * (A + B)) (Ring.inverse (A + B)) A,
        mul_assoc A (A + B) (Ring.inverse (A + B)), hTR, mul_one, hAA]
    rw [hX, htail', neg_neg]
  have hPQ : (1 + (1 : ℝ) • S A B) * ((-2⁻¹ : ℝ) • (A * (A + B))) = 1 := by
    rw [hP1, add_mul, hsmul]
    have hX : (Ring.inverse (A + B) * A) * (A * (A + B)) = -1 := by
      rw [mul_assoc (Ring.inverse (A + B)) A (A * (A + B)), ← mul_assoc A A (A + B), hAA]
      rw [neg_one_mul, mul_neg, hRT]
    rw [hX, htail, neg_neg]
  have hP1u : IsUnit (1 + (1 : ℝ) • S A B) := ⟨Units.mk (1 + (1 : ℝ) • S A B) ((-2⁻¹ : ℝ) • (A * (A + B))) hPQ hQP, rfl⟩
  have hinv : Ring.inverse (1 + (1 : ℝ) • S A B) = (-2⁻¹ : ℝ) • (A * (A + B)) :=
    inv_unique (Ring.inverse_mul_cancel _ hP1u) hPQ
  rw [Jt, hinv, hP1, add_mul, add_mul, hsmul]
  have hY : Ring.inverse (A + B) * A * A * (A * (A + B)) = -B := by
    calc Ring.inverse (A + B) * A * A * (A * (A + B))
        = B * (Ring.inverse (A + B) * (A * (A * (A + B)))) := by
          rw [hRA]; simp only [mul_assoc]
      _ = B * (Ring.inverse (A + B) * ((A * A) * (A + B))) := by
          rw [← mul_assoc A A (A + B)]
      _ = B * (Ring.inverse (A + B) * ((-1) * (A + B))) := by rw [hAA]
      _ = B * (Ring.inverse (A + B) * (-(A + B))) := by rw [neg_one_mul]
      _ = B * (-(Ring.inverse (A + B) * (A + B))) := by rw [mul_neg]
      _ = B * (-(1 : E →L[ℝ] E)) := by rw [hRT]
      _ = -B := by rw [mul_neg_one]
  rw [hY, htail, neg_neg]

omit [FiniteDimensional ℝ E] in
theorem S_conj (C : E ≃L[ℝ] E) (A B : E →L[ℝ] E) :
    S ((C.symm : E →L[ℝ] E) ∘L A ∘L (C : E →L[ℝ] E))
      ((C.symm : E →L[ℝ] E) ∘L B ∘L (C : E →L[ℝ] E)) =
    (C.symm : E →L[ℝ] E) ∘L S A B ∘L (C : E →L[ℝ] E) := by
  have hcd : (C : E →L[ℝ] E) * (C.symm : E →L[ℝ] E) = 1 := by
    ext x; simp
  have hdc : (C.symm : E →L[ℝ] E) * (C : E →L[ℝ] E) = 1 := by
    ext x; simp
  have hcancel : ∀ X : E →L[ℝ] E,
      (C : E →L[ℝ] E) * ((C.symm : E →L[ℝ] E) * X) = X := by
    intro X
    rw [← mul_assoc, hcd, one_mul]
  have hsum : (C.symm : E →L[ℝ] E) * (A * (C : E →L[ℝ] E))
      + (C.symm : E →L[ℝ] E) * (B * (C : E →L[ℝ] E))
      = (C.symm : E →L[ℝ] E) * (A + B) * (C : E →L[ℝ] E) := by
    rw [← mul_add, ← add_mul, ← mul_assoc]
  have hdiff : (C.symm : E →L[ℝ] E) * (A * (C : E →L[ℝ] E))
      - (C.symm : E →L[ℝ] E) * (B * (C : E →L[ℝ] E))
      = (C.symm : E →L[ℝ] E) * (A - B) * (C : E →L[ℝ] E) := by
    rw [← mul_sub, ← sub_mul, ← mul_assoc]
  simp only [S, ← ContinuousLinearMap.mul_def]
  rw [hsum, hdiff, conj_inv hcd hdc]
  simp only [S, mul_assoc, hcancel]

omit [FiniteDimensional ℝ E] in
theorem Jt_conj (C : E ≃L[ℝ] E) (A B : E →L[ℝ] E) (t : ℝ) :
    Jt ((C.symm : E →L[ℝ] E) ∘L A ∘L (C : E →L[ℝ] E))
      ((C.symm : E →L[ℝ] E) ∘L B ∘L (C : E →L[ℝ] E)) t =
    (C.symm : E →L[ℝ] E) ∘L Jt A B t ∘L (C : E →L[ℝ] E) := by
  have hcd : (C : E →L[ℝ] E) * (C.symm : E →L[ℝ] E) = 1 := by
    ext x; simp
  have hdc : (C.symm : E →L[ℝ] E) * (C : E →L[ℝ] E) = 1 := by
    ext x; simp
  have hcancel : ∀ X : E →L[ℝ] E,
      (C : E →L[ℝ] E) * ((C.symm : E →L[ℝ] E) * X) = X := by
    intro X
    rw [← mul_assoc, hcd, one_mul]
  have hS : S ((C.symm : E →L[ℝ] E) ∘L A ∘L (C : E →L[ℝ] E))
      ((C.symm : E →L[ℝ] E) ∘L B ∘L (C : E →L[ℝ] E)) =
      (C.symm : E →L[ℝ] E) ∘L S A B ∘L (C : E →L[ℝ] E) := S_conj C A B
  rw [Jt, hS]
  simp only [← ContinuousLinearMap.mul_def]
  have h1 : 1 + t • ((C.symm : E →L[ℝ] E) * (S A B * (C : E →L[ℝ] E)))
      = (C.symm : E →L[ℝ] E) * (1 + t • S A B) * (C : E →L[ℝ] E) := by
    calc 1 + t • ((C.symm : E →L[ℝ] E) * (S A B * (C : E →L[ℝ] E)))
        = (C.symm : E →L[ℝ] E) * (C : E →L[ℝ] E)
            + t • ((C.symm : E →L[ℝ] E) * (S A B * C)) := by
          rw [show (1 : E →L[ℝ] E)
            = (C.symm : E →L[ℝ] E) * (C : E →L[ℝ] E) from hdc.symm]
      _ = (C.symm : E →L[ℝ] E) * C + C.symm * (t • (S A B * C)) := by
          rw [← mul_smul_comm t (C.symm : E →L[ℝ] E) (S A B * (C : E →L[ℝ] E))]
      _ = (C.symm : E →L[ℝ] E) * (C + t • (S A B * C)) := by rw [← mul_add]
      _ = (C.symm : E →L[ℝ] E) * (C + (t • S A B) * C) := by rw [smul_mul_assoc]
      _ = (C.symm : E →L[ℝ] E) * ((1 + t • S A B) * C) := by
          rw [show (1 + t • S A B) * (C : E →L[ℝ] E) = 1 * C + (t • S A B) * C from
            add_mul _ _ _, one_mul]
      _ = (C.symm : E →L[ℝ] E) * (1 + t • S A B) * (C : E →L[ℝ] E) := by
          rw [mul_assoc]
  rw [h1, conj_inv hcd hdc]
  simp only [Jt, mul_assoc, hcancel]

end ImplicitAtlas.Impl.Full.GW.TamePath.Fiber
end
