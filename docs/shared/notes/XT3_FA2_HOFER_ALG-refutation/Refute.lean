import ImplicitAtlas.Specs.Full.EL.FloerHoferOrientation

/-! Counterexample to `FloerComparisonCriteria.1`: in the plane, the identity and the
shear `(x, y) ↦ (x + y, y)` are joined by a path of bijections but act differently on
`integralOrientation (ℝ × ℝ)` (the lattice of odd, positively homogeneous functions). -/

noncomputable section
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet

private def N : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0

private theorem N_apply (v : ℝ × ℝ) : N v = (v.2, 0) := rfl

private def shear : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse (ContinuousLinearMap.id ℝ _ + N)
    (ContinuousLinearMap.id ℝ _ - N)
    (fun v => by simp [N_apply, Prod.ext_iff])
    (fun v => by simp [N_apply, Prod.ext_iff])

/-- An odd, positively homogeneous integer function on the plane. -/
private def φ (v : ℝ × ℝ) : ℤ :=
  if 0 < v.1 then 1 else if v.1 < 0 then -1 else
    if 0 < v.2 then 1 else if v.2 < 0 then -1 else 0

private theorem φ_mem : φ ∈ orientationLattice (ℝ × ℝ) := by
  constructor
  · intro v r hr
    have h1 : ∀ t : ℝ, (0 < r * t ↔ 0 < t) := fun t => mul_pos_iff_of_pos_left hr
    have h2 : ∀ t : ℝ, (r * t < 0 ↔ t < 0) := fun t => by
      simpa using (mul_lt_mul_left hr : r * t < r * 0 ↔ t < 0)
    simp only [φ, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, h1, h2]
  · intro v
    simp only [φ, Prod.fst_neg, Prod.snd_neg, neg_pos, neg_lt_zero]
    rcases lt_trichotomy v.1 0 with h | h | h
    · simp [h, not_lt_of_ge h.le]
    · rcases lt_trichotomy v.2 0 with g | g | g
      · simp [h, g, not_lt_of_ge g.le]
      · simp [h, g]
      · simp [h, g, not_lt_of_ge g.le]
    · simp [h, not_lt_of_ge h.le]

theorem refute_FloerComparisonCriteria : ¬ FloerComparisonCriteria := by
  intro h
  let γ : Interval → (ℝ × ℝ →L[ℝ] ℝ × ℝ) := fun t =>
    ContinuousLinearMap.id ℝ _ + (t.val : ℝ) • N
  have hγ : Continuous γ :=
    continuous_const.add (continuous_subtype_val.smul continuous_const)
  have hb : ∀ t, Function.Bijective (γ t) := by
    intro t
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun v => v - (t.val : ℝ) • N v, fun v => ?_, fun v => ?_⟩
    · simp [γ, N_apply, Prod.ext_iff]
    · simp [γ, N_apply, Prod.ext_iff]
  have h0 : γ ⟨0, by norm_num⟩
      = (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp [γ]
  have h1 : γ ⟨1, Set.right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)⟩
      = shear.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp [γ, shear]
  have key := h.1 (A := ℝ × ℝ) (B := ℝ × ℝ) (ContinuousLinearEquiv.refl ℝ _) shear γ hγ hb h0 h1
  have hv := congrArg
    (fun e : integralOrientation (ℝ × ℝ) ≃ₗ[ℤ] integralOrientation (ℝ × ℝ) =>
      (e ⟨φ, φ_mem⟩).val (0, 1)) key
  have hs : shear.toLinearEquiv.symm (0, 1) = ((-1 : ℝ), (1 : ℝ)) := by
    refine (LinearEquiv.symm_apply_eq _).mpr ?_
    change (0, 1) = ((-1 : ℝ), (1 : ℝ)) + N ((-1 : ℝ), (1 : ℝ))
    simp [N_apply, Prod.ext_iff]
  simp only [orientationTransport_apply] at hv
  rw [hs] at hv
  change φ (0, 1) = φ (-1, 1) at hv
  norm_num [φ] at hv

/-- Hence the locked target of XT3_FA2_HOFER_ALG (and `FloerHoferAnalysis`) is false. -/
theorem refute_XT3_FA2_HOFER_ALG :
    ¬ (FloerConjugationFrameIndependent ∧ FloerComparisonCriteria) :=
  fun h => refute_FloerComparisonCriteria h.2

theorem refute_FloerHoferAnalysis : ¬ FloerHoferAnalysis :=
  fun h => refute_FloerComparisonCriteria h.2.2.2.2.2
