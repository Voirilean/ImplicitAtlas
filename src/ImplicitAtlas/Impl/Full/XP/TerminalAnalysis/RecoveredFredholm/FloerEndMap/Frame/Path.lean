import Mathlib

/-! Smooth paths of invertible operators. An invertible operator which conjugates the two ends
of a smooth family of complex structures is joined to the identity. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

open Set Filter Polynomial
open scoped ContDiff Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A smooth path of invertible operators from the identity to `A`, constant near both ends. -/
def HasPath (A : V →L[ℝ] V) : Prop :=
  ∃ N : ℝ → V →L[ℝ] V, ContDiff ℝ ∞ N ∧ (∀ s, IsUnit (N s)) ∧ (∀ s ≤ (1 / 4 : ℝ), N s = 1) ∧
    ∀ s, (3 / 4 : ℝ) ≤ s → N s = A

/-- The time change used by all paths. -/
def ramp (s : ℝ) : ℝ := Real.smoothTransition (2 * s - 1 / 2)

theorem contDiff_ramp : ContDiff ℝ ∞ ramp :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem ramp_zero {s : ℝ} (h : s ≤ 1 / 4) : ramp s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem ramp_one {s : ℝ} (h : 3 / 4 ≤ s) : ramp s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem ramp_mem (s : ℝ) : ramp s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem HasPath.isUnit {A : V →L[ℝ] V} (h : HasPath A) : IsUnit A := by
  obtain ⟨N, _, hu, _, h1⟩ := h
  rw [← h1 1 (by norm_num)]
  exact hu 1

theorem hasPath_one : HasPath (1 : V →L[ℝ] V) :=
  ⟨fun _ => 1, contDiff_const, fun _ => isUnit_one, fun _ _ => rfl, fun _ _ => rfl⟩

theorem HasPath.mul {A B : V →L[ℝ] V} (hA : HasPath A) (hB : HasPath B) : HasPath (A * B) := by
  obtain ⟨M, hM, hMu, hM0, hM1⟩ := hA
  obtain ⟨N, hN, hNu, hN0, hN1⟩ := hB
  refine ⟨fun s => M s * N s, hM.mul hN, fun s => (hMu s).mul (hNu s), ?_, ?_⟩
  · intro s hs
    dsimp only
    rw [hM0 s hs, hN0 s hs, one_mul]
  · intro s hs
    dsimp only
    rw [hM1 s hs, hN1 s hs]

theorem HasPath.inverse {A : V →L[ℝ] V} (hA : HasPath A) : HasPath (Ring.inverse A) := by
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨N, hN, hu, h0, h1⟩ := hA
  refine ⟨fun s => Ring.inverse (N s), ?_, ?_, ?_, ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun s => ?_
    obtain ⟨u, hu'⟩ := hu s
    have h : ContDiffAt ℝ ∞ Ring.inverse (N s) := by
      rw [← hu']
      exact contDiffAt_ring_inverse ℝ u
    exact h.comp s hN.contDiffAt
  · intro s
    obtain ⟨u, hu'⟩ := hu s
    dsimp only
    rw [← hu', Ring.inverse_unit]
    exact u⁻¹.isUnit
  · intro s hs
    dsimp only
    rw [h0 s hs, Ring.inverse_one]
  · intro s hs
    dsimp only
    rw [h1 s hs]

theorem isUnit_of_injective (A : V →L[ℝ] V) (h : Function.Injective A) : IsUnit A := by
  set e : V ≃L[ℝ] V :=
    (LinearEquiv.ofInjectiveEndo (A : V →ₗ[ℝ] V) h).toContinuousLinearEquiv with he
  have h1 : (e : V →L[ℝ] V) = A := ContinuousLinearMap.ext fun v => rfl
  rw [← h1]
  exact ((ContinuousLinearEquiv.unitsEquiv ℝ V).symm e).isUnit

/-- A real curve from `0` to `1` in the complex plane avoiding a finite set. -/
theorem exists_offset (S : Finset ℂ) (h0 : (0 : ℂ) ∉ S) (h1 : (1 : ℂ) ∉ S) :
    ∃ c : ℝ, ∀ b ∈ Icc (0 : ℝ) 1,
      (b : ℂ) + (c * (b * (1 - b)) : ℝ) * Complex.I ∉ S := by
  obtain ⟨c, hc⟩ := Infinite.exists_not_mem_finset
    (S.image fun z => z.im / (z.re * (1 - z.re)))
  refine ⟨c, fun b hb hmem => ?_⟩
  set z := (b : ℂ) + (c * (b * (1 - b)) : ℝ) * Complex.I with hz
  have hre : z.re = b := by simp [hz]
  have him : z.im = c * (b * (1 - b)) := by simp [hz]
  rcases eq_or_lt_of_le hb.1 with hb0 | hb0
  · apply h0
    have h : z = 0 := by rw [hz, ← hb0]; simp
    rwa [h] at hmem
  rcases eq_or_lt_of_le hb.2 with hb1 | hb1
  · apply h1
    have h : z = 1 := by rw [hz, hb1]; simp
    rwa [h] at hmem
  apply hc
  refine Finset.mem_image.2 ⟨z, hmem, ?_⟩
  have hne : b * (1 - b) ≠ 0 := by
    have : 0 < b * (1 - b) := mul_pos hb0 (by linarith)
    positivity
  rw [hre, him, mul_div_assoc, div_self hne, mul_one]

/-- An invertible operator commuting with a complex structure is joined to the identity. -/
theorem hasPath_of_commute (C S : V →L[ℝ] V) (hC : C * C = -1) (hS : IsUnit S)
    (hcomm : S * C = C * S) : HasPath S := by
  set φ : ℂ →ₐ[ℝ] (V →L[ℝ] V) := Complex.lift ⟨C, hC⟩ with hφ
  have hφa : ∀ z : ℂ, φ z = z.re • (1 : V →L[ℝ] V) + z.im • C := by
    intro z
    rw [hφ]
    simp only [Complex.lift_apply, Complex.liftAux_apply, Algebra.algebraMap_eq_smul_one]
  set ρ : ℂ →+* Module.End ℝ V :=
    (ContinuousLinearMap.toLinearMapRingHom : (V →L[ℝ] V) →+* Module.End ℝ V).comp
      φ.toRingHom with hρ
  letI : Module ℂ V := Module.compHom V ρ
  have hsmul : ∀ (z : ℂ) (v : V), z • v = φ z v := fun z v => rfl
  haveI : IsScalarTower ℝ ℂ V := ⟨fun r z v => by
    rw [hsmul, hsmul, map_smul]
    rfl⟩
  haveI : Module.Finite ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  have hSφ : ∀ (z : ℂ) (v : V), S (φ z v) = φ z (S v) := by
    intro z v
    have h1 : S (C v) = C (S v) := DFunLike.congr_fun hcomm v
    rw [hφa]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, map_add, map_smul, h1]
  set Sc : V →ₗ[ℂ] V :=
    { toFun := S
      map_add' := fun u v => map_add S u v
      map_smul' := fun z v => by
        rw [hsmul, RingHom.id_apply, hsmul]
        exact hSφ z v } with hSc
  have hSinj : Function.Injective S := by
    obtain ⟨u, hu⟩ := hS
    intro a b h
    have h' : ∀ w, (↑u⁻¹ : V →L[ℝ] V) (S w) = w := by
      intro w
      have h2 := DFunLike.congr_fun u.inv_mul w
      rw [← hu]
      exact h2
    rw [← h' a, ← h' b, h]
  set b := Module.finBasis ℂ V with hb
  set M := LinearMap.toMatrix b b (Sc - 1) with hM
  set p : ℂ[X] := (1 + (X : ℂ[X]) • M.map Polynomial.C).det with hp
  have hpe : ∀ z : ℂ, p.eval z = (1 + z • M).det := by
    intro z
    rw [hp, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C, Matrix.one_apply]
    split <;> simp
  have hmat : ∀ z : ℂ, LinearMap.toMatrix b b (1 + z • (Sc - 1)) = 1 + z • M := by
    intro z
    rw [map_add, map_smul, LinearMap.toMatrix_one, ← hM]
  have hdetinj : ∀ z : ℂ, p.eval z ≠ 0 → Function.Injective (1 + z • (Sc - 1) : V →ₗ[ℂ] V) := by
    intro z hz
    have h : LinearMap.det (1 + z • (Sc - 1) : V →ₗ[ℂ] V) ≠ 0 := by
      rw [← LinearMap.det_toMatrix b, hmat, ← hpe]
      exact hz
    exact (LinearMap.equivOfDetNeZero _ h).injective
  have hp0 : p ≠ 0 := by
    intro h
    have h1 := hpe 0
    rw [h, Polynomial.eval_zero, zero_smul, add_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  have h1root : p.eval 1 ≠ 0 := by
    have h : (1 + (1 : ℂ) • (Sc - 1) : V →ₗ[ℂ] V) = Sc := by rw [one_smul, add_sub_cancel]
    rw [hpe, ← hmat, h, LinearMap.det_toMatrix]
    have hinj : Function.Injective Sc := hSinj
    exact (LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo Sc hinj)).ne_zero
  have h0root : p.eval 0 ≠ 0 := by
    rw [hpe, zero_smul, add_zero, Matrix.det_one]
    exact one_ne_zero
  obtain ⟨c, hc⟩ := exists_offset p.roots.toFinset
    (by rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0]; exact h0root)
    (by rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0]; exact h1root)
  set z : ℝ → ℂ := fun s => (ramp s : ℂ) + (c * (ramp s * (1 - ramp s)) : ℝ) * Complex.I with hz
  have hzre : ∀ s, (z s).re = ramp s := fun s => by simp [hz]
  have hzim : ∀ s, (z s).im = c * (ramp s * (1 - ramp s)) := fun s => by simp [hz]
  refine ⟨fun s => 1 + φ (z s) * (S - 1), ?_, ?_, ?_, ?_⟩
  · have h : (fun s => 1 + φ (z s) * (S - 1)) = fun s =>
        1 + (ramp s • (1 : V →L[ℝ] V) + (c * (ramp s * (1 - ramp s))) • C) * (S - 1) := by
      funext s
      rw [hφa, hzre, hzim]
    rw [h]
    exact contDiff_const.add (((contDiff_ramp.smul contDiff_const).add
      ((contDiff_const.mul (contDiff_ramp.mul (contDiff_const.sub contDiff_ramp))).smul
        contDiff_const)).mul contDiff_const)
  · intro s
    refine isUnit_of_injective _ ?_
    have hnr : p.eval (z s) ≠ 0 := by
      intro h
      apply hc (ramp s) (ramp_mem s)
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0]
      exact h
    have h := hdetinj (z s) hnr
    have heq : ((1 + φ (z s) * (S - 1) : V →L[ℝ] V) : V → V) =
        ((1 + z s • (Sc - 1) : V →ₗ[ℂ] V) : V → V) := by
      funext v
      rfl
    rw [heq]
    exact h
  · intro s hs
    have h : z s = 0 := by simp [hz, ramp_zero hs]
    dsimp only
    rw [h, map_zero, zero_mul, add_zero]
  · intro s hs
    have h : z s = 1 := by simp [hz, ramp_one hs]
    dsimp only
    rw [h, map_one, one_mul, add_sub_cancel]

/-- Parallel transport of complex structures along a smooth family. -/
theorem exists_intertwine (C : ℝ → V →L[ℝ] V) (hC : ContDiff ℝ ∞ C) (hsq : ∀ t, C t * C t = -1)
    (t1 : ℝ) : ∃ Q : V →L[ℝ] V, HasPath Q ∧ Q * C 0 = C t1 * Q := by
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  set P : ℝ → Prop := fun t => ∃ Q : V →L[ℝ] V, HasPath Q ∧ Q * C 0 = C t * Q with hP
  have h2 : ∀ t, (2 : ℝ)⁻¹ • (1 - C t * C t) = 1 := by
    intro t
    rw [hsq, sub_neg_eq_add, ← two_smul ℝ (1 : V →L[ℝ] V), smul_smul]
    norm_num
  have hloc : ∀ t0, ∀ᶠ t in 𝓝 t0, P t = P t0 := by
    intro t0
    set W : Set (ℝ × ℝ) := {x | IsUnit ((2 : ℝ)⁻¹ • (1 - C x.1 * C x.2))} with hW
    have hWo : IsOpen W := by
      have hc : Continuous fun x : ℝ × ℝ => (2 : ℝ)⁻¹ • (1 - C x.1 * C x.2) :=
        (continuous_const.sub ((hC.continuous.comp continuous_fst).mul
          (hC.continuous.comp continuous_snd))).const_smul _
      exact Units.isOpen.preimage hc
    have h0 : (t0, t0) ∈ W := by
      change IsUnit ((2 : ℝ)⁻¹ • (1 - C t0 * C t0))
      rw [h2]
      exact isUnit_one
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hWo _ h0
    have hunit : ∀ u ∈ Metric.ball t0 δ, ∀ v ∈ Metric.ball t0 δ,
        IsUnit ((2 : ℝ)⁻¹ • (1 - C u * C v)) := by
      intro u hu v hv
      apply hb (a := (u, v))
      rw [← ball_prod_same]
      exact ⟨hu, hv⟩
    have step : ∀ u ∈ Metric.ball t0 δ, ∀ v ∈ Metric.ball t0 δ, P u → P v := by
      rintro u hu v hv ⟨Q, hQ, hQC⟩
      set R := (2 : ℝ)⁻¹ • (1 - C v * C u) with hR
      have hRpath : HasPath R := by
        refine ⟨fun s => (2 : ℝ)⁻¹ • (1 - C (u + ramp s * (v - u)) * C u), ?_, ?_, ?_, ?_⟩
        · exact (contDiff_const.sub ((hC.comp (contDiff_const.add
            (contDiff_ramp.mul contDiff_const))).mul contDiff_const)).const_smul _
        · intro s
          refine hunit _ ?_ u hu
          have h := (convex_ball t0 δ).add_smul_sub_mem hu hv (ramp_mem s)
          rwa [smul_eq_mul] at h
        · intro s hs
          dsimp only
          rw [ramp_zero hs, zero_mul, add_zero, h2]
        · intro s hs
          dsimp only
          rw [ramp_one hs, one_mul, add_sub_cancel]
      have hRC : R * C u = C v * R := by
        have h1 : (1 - C v * C u) * C u = C u + C v := by
          rw [sub_mul, one_mul, mul_assoc, hsq, mul_neg, mul_one, sub_neg_eq_add]
        have h3 : C v * (1 - C v * C u) = C u + C v := by
          rw [mul_sub, mul_one, ← mul_assoc, hsq, neg_mul, one_mul, sub_neg_eq_add,
            add_comm]
        refine ContinuousLinearMap.ext fun x => ?_
        have h1' := DFunLike.congr_fun h1 x
        have h3' := DFunLike.congr_fun h3 x
        change (2 : ℝ)⁻¹ • ((1 - C v * C u) * C u) x =
          C v ((2 : ℝ)⁻¹ • (1 - C v * C u) x)
        rw [map_smul, h1']
        change _ = (2 : ℝ)⁻¹ • (C v * (1 - C v * C u)) x
        rw [h3']
      refine ⟨R * Q, hRpath.mul hQ, ?_⟩
      rw [mul_assoc, hQC, ← mul_assoc, hRC, mul_assoc]
    filter_upwards [Metric.ball_mem_nhds t0 hδ] with t ht
    exact propext ⟨step t ht t0 (Metric.mem_ball_self hδ),
      step t0 (Metric.mem_ball_self hδ) t ht⟩
  have hconst : IsLocallyConstant P := (IsLocallyConstant.iff_eventually_eq P).2 hloc
  have h0 : P 0 := ⟨1, hasPath_one, by rw [one_mul, mul_one]⟩
  have h := hconst.apply_eq_of_preconnectedSpace 0 t1
  exact h.mp h0

/-- An invertible operator conjugating the two ends of a smooth family of complex structures is
joined to the identity. -/
theorem hasPath_of_conj (C : ℝ → V →L[ℝ] V) (hC : ContDiff ℝ ∞ C) (hsq : ∀ t, C t * C t = -1)
    (R : V →L[ℝ] V) (hR : IsUnit R) (h : R * C 1 = C 0 * R) : HasPath R := by
  obtain ⟨Q, hQ, hQC⟩ := exists_intertwine C hC hsq 1
  have hS : HasPath (R * Q) := by
    refine hasPath_of_commute (C 0) (R * Q) (hsq 0) (hR.mul hQ.isUnit) ?_
    rw [mul_assoc, hQC, ← mul_assoc, h, mul_assoc]
  have h2 := hS.mul hQ.inverse
  rwa [mul_assoc, Ring.mul_inverse_cancel Q hQ.isUnit, mul_one] at h2

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
