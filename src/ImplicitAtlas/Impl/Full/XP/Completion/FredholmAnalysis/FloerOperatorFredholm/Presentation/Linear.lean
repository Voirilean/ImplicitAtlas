import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Frame.Periodic

/-! Linear algebra for the global frame of the pull back bundle: complex linear transport of
injective frames between nearby projections, paths in the commutant of a complex structure,
complex bases, and the pairing of the Gram-Schmidt orthonormalization. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation

open Set Filter
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped ContDiff Topology

section Transport

variable {C V : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- One transport step: the complex linear part of the projection onto the new fibre. -/
def step (J : C →L[ℝ] C) (P K : V →L[ℝ] V) (W : C →L[ℝ] V) : C →L[ℝ] V :=
  (1 / 2 : ℝ) • (P.comp W - (K.comp W).comp J)

theorem step_apply (J : C →L[ℝ] C) (P K : V →L[ℝ] V) (W : C →L[ℝ] V) (v : C) :
    step J P K W v = (1 / 2 : ℝ) • (P (W v) - K (W (J v))) := rfl

/-- A projection and a complex structure on its image. -/
structure Geo (P K : V →L[ℝ] V) : Prop where
  PP : ∀ v, P (P v) = P v
  PK : ∀ v, P (K v) = K v
  KP : ∀ v, K (P v) = K v
  KK : ∀ v, K (K v) = -P v

/-- An injective complex linear frame of the image. -/
structure Lin (J : C →L[ℝ] C) (P K : V →L[ℝ] V) (W : C →L[ℝ] V) : Prop where
  proj : ∀ v, P (W v) = W v
  cplx : ∀ v, K (W v) = W (J v)
  inj : Function.Injective W

theorem half_two (u : V) : (1 / 2 : ℝ) • (u + u) = u := by
  rw [← two_smul ℝ u, smul_smul]
  norm_num

theorem step_fixed {J : C →L[ℝ] C} (hJ : ∀ v, J (J v) = -v) {P K : V →L[ℝ] V}
    {W : C →L[ℝ] V} (h : Lin J P K W) : step J P K W = W := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [step_apply, h.proj, h.cplx, hJ, map_neg, sub_neg_eq_add, half_two]

theorem step_lin {J : C →L[ℝ] C} (hJ : ∀ v, J (J v) = -v) {P K P' K' : V →L[ℝ] V}
    {W : C →L[ℝ] V} (h : Lin J P K W) (g : Geo P' K')
    (hsmall : ‖P' - P‖ + ‖K' - K‖ * ‖K‖ < 1) : Lin J P' K' (step J P' K' W) := by
  refine ⟨fun v => ?_, fun v => ?_, ?_⟩
  · simp only [step_apply, map_smul, map_sub, g.PP, g.PK]
  · simp only [step_apply, map_smul, map_sub, g.KP, g.KK, hJ, map_neg, sub_neg_eq_add]
    rw [add_comm]
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hW : (1 / 2 : ℝ) • (P (W v) - K (W (J v))) = W v := by
      rw [h.proj, h.cplx, hJ, map_neg, sub_neg_eq_add, half_two]
    have e : W v = (1 / 2 : ℝ) • ((P - P') (W v) - (K - K') (W (J v))) := by
      calc W v = W v - step J P' K' W v := by rw [hv, sub_zero]
        _ = (1 / 2 : ℝ) • (P (W v) - K (W (J v))) -
              (1 / 2 : ℝ) • (P' (W v) - K' (W (J v))) := by rw [hW, step_apply]
        _ = _ := by
          rw [← smul_sub]
          simp only [ContinuousLinearMap.sub_apply]
          congr 1
          abel
    have hJv : ‖W (J v)‖ ≤ ‖K‖ * ‖W v‖ := by
      rw [← h.cplx]
      exact K.le_opNorm _
    have h2 : ‖(P - P') (W v) - (K - K') (W (J v))‖ ≤ ‖W v‖ := by
      calc ‖(P - P') (W v) - (K - K') (W (J v))‖
          ≤ ‖(P - P') (W v)‖ + ‖(K - K') (W (J v))‖ := norm_sub_le _ _
        _ ≤ ‖P - P'‖ * ‖W v‖ + ‖K - K'‖ * (‖K‖ * ‖W v‖) :=
          add_le_add ((P - P').le_opNorm _)
            (((K - K').le_opNorm _).trans (mul_le_mul_of_nonneg_left hJv (norm_nonneg _)))
        _ = (‖P' - P‖ + ‖K' - K‖ * ‖K‖) * ‖W v‖ := by
          rw [norm_sub_rev P, norm_sub_rev K]
          ring
        _ ≤ 1 * ‖W v‖ := mul_le_mul_of_nonneg_right hsmall.le (norm_nonneg _)
        _ = ‖W v‖ := one_mul _
    have h3 : ‖W v‖ ≤ (1 / 2 : ℝ) * ‖W v‖ := by
      calc ‖W v‖ = ‖(1 / 2 : ℝ) • ((P - P') (W v) - (K - K') (W (J v)))‖ := congrArg _ e
        _ = (1 / 2 : ℝ) * ‖(P - P') (W v) - (K - K') (W (J v))‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by norm_num)
    have h4 : ‖W v‖ = 0 := by
      have := norm_nonneg (W v)
      linarith
    have h5 : W v = 0 := norm_eq_zero.1 h4
    exact h.inj (by rw [h5, map_zero])

variable {D : Type*}

/-- Iterated transport. -/
def tr (J : C →L[ℝ] C) (P K : ℕ → D → V →L[ℝ] V) (W0 : D → C →L[ℝ] V) : ℕ → D → C →L[ℝ] V
  | 0 => W0
  | m + 1 => fun y => step J (P (m + 1) y) (K (m + 1) y) (tr J P K W0 m y)

theorem tr_lin {J : C →L[ℝ] C} (hJ : ∀ v, J (J v) = -v) {P K : ℕ → D → V →L[ℝ] V}
    {W0 : D → C →L[ℝ] V} (M : ℕ) (hgeo : ∀ m y, Geo (P m y) (K m y))
    (h0 : ∀ y, Lin J (P 0 y) (K 0 y) (W0 y))
    (hsmall : ∀ m < M, ∀ y, ‖P (m + 1) y - P m y‖ + ‖K (m + 1) y - K m y‖ * ‖K m y‖ < 1) :
    ∀ m ≤ M, ∀ y, Lin J (P m y) (K m y) (tr J P K W0 m y) := by
  intro m
  induction m with
  | zero => exact fun _ y => h0 y
  | succ m ih =>
    intro hm y
    exact step_lin hJ (ih (Nat.le_of_succ_le hm) y) (hgeo _ y) (hsmall m hm y)

theorem tr_const {J : C →L[ℝ] C} (hJ : ∀ v, J (J v) = -v) {P K : ℕ → D → V →L[ℝ] V}
    {W0 : D → C →L[ℝ] V} {y : D} (h0 : Lin J (P 0 y) (K 0 y) (W0 y)) (M : ℕ)
    (h : ∀ m ≤ M, P m y = P 0 y ∧ K m y = K 0 y) : ∀ m ≤ M, tr J P K W0 m y = W0 y := by
  intro m
  induction m with
  | zero => exact fun _ => rfl
  | succ m ih =>
    intro hm
    show step J (P (m + 1) y) (K (m + 1) y) (tr J P K W0 m y) = W0 y
    rw [ih (Nat.le_of_succ_le hm), (h _ hm).1, (h _ hm).2]
    exact step_fixed hJ h0

theorem tr_congr {J : C →L[ℝ] C} {D' : Type*} {P K : ℕ → D → V →L[ℝ] V} {W0 : D → C →L[ℝ] V}
    {P' K' : ℕ → D' → V →L[ℝ] V} {W0' : D' → C →L[ℝ] V} {y : D} {y' : D'}
    (h0 : W0 y = W0' y') (M : ℕ) (h : ∀ m ≤ M, P m y = P' m y' ∧ K m y = K' m y') :
    ∀ m ≤ M, tr J P K W0 m y = tr J P' K' W0' m y' := by
  intro m
  induction m with
  | zero => exact fun _ => h0
  | succ m ih =>
    intro hm
    show step J (P (m + 1) y) (K (m + 1) y) (tr J P K W0 m y) =
      step J (P' (m + 1) y') (K' (m + 1) y') (tr J P' K' W0' m y')
    rw [ih (Nat.le_of_succ_le hm), (h _ hm).1, (h _ hm).2]

theorem contDiff_tr [NormedAddCommGroup D] [NormedSpace ℝ D] {J : C →L[ℝ] C}
    {P K : ℕ → D → V →L[ℝ] V} {W0 : D → C →L[ℝ] V} (hP : ∀ m, ContDiff ℝ ∞ (P m))
    (hK : ∀ m, ContDiff ℝ ∞ (K m)) (h0 : ContDiff ℝ ∞ W0) :
    ∀ m, ContDiff ℝ ∞ (tr J P K W0 m) := by
  intro m
  induction m with
  | zero => exact h0
  | succ m ih =>
    exact (((hP _).clm_comp ih).sub (((hK _).clm_comp ih).clm_comp contDiff_const)).const_smul
      (1 / 2 : ℝ)

end Transport

section Path

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- An invertible operator commuting with a complex structure is joined to the identity inside
the commutant of the complex structure. -/
theorem commPath (C S : V →L[ℝ] V) (hC : C * C = -1) (hS : IsUnit S) (hcomm : S * C = C * S) :
    ∃ N : ℝ → V →L[ℝ] V, ContDiff ℝ ∞ N ∧ (∀ s, IsUnit (N s)) ∧ (∀ s ≤ (1 / 4 : ℝ), N s = 1) ∧
      (∀ s, (3 / 4 : ℝ) ≤ s → N s = S) ∧ ∀ s, N s * C = C * N s := by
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
  set p : Polynomial ℂ :=
    (1 + (Polynomial.X : Polynomial ℂ) • M.map Polynomial.C).det with hp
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
  have hdetinj : ∀ z : ℂ, p.eval z ≠ 0 →
      Function.Injective (1 + z • (Sc - 1) : V →ₗ[ℂ] V) := by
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
  have hcomm' : ∀ v, S (C v) = C (S v) := fun v => DFunLike.congr_fun hcomm v
  have hCC : ∀ v, C (C v) = -v := fun v => DFunLike.congr_fun hC v
  refine ⟨fun s => 1 + φ (z s) * (S - 1), ?_, ?_, ?_, ?_, ?_⟩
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
  · intro s
    refine ContinuousLinearMap.ext fun v => ?_
    show (1 + φ (z s) * (S - 1)) (C v) = C ((1 + φ (z s) * (S - 1)) v)
    simp only [hφa, ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply, hcomm', hCC, map_add, map_sub, map_smul, smul_neg]

end Path

section Complex

variable (d : ℕ)

/-- The standard complex structure of `ℝ^{2 d}`, as a matrix. -/
def J0m : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ :=
  Matrix.blockDiagonal fun _ => !![0, -1; 1, 0]

theorem J0m_sq : J0m d * J0m d = -1 := by
  unfold J0m
  rw [← Matrix.blockDiagonal_mul]
  have h : (fun _ : Fin d => (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, -1; 1, 0]) =
      -(1 : Fin d → Matrix (Fin 2) (Fin 2) ℝ) := by
    funext k
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [h, Matrix.blockDiagonal_neg, Matrix.blockDiagonal_one]

theorem J0m_mulVec_zero (v : Fin 2 × Fin d → ℝ) (k : Fin d) :
    (J0m d).mulVec v (0, k) = -v (1, k) := by
  simp [J0m, Matrix.mulVec, dotProduct, Matrix.blockDiagonal_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Finset.sum_ite_eq]

theorem J0m_mulVec_one (v : Fin 2 × Fin d → ℝ) (k : Fin d) :
    (J0m d).mulVec v (1, k) = v (0, k) := by
  simp [J0m, Matrix.mulVec, dotProduct, Matrix.blockDiagonal_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Finset.sum_ite_eq]

abbrev Cd := EuclideanSpace ℝ (Fin 2 × Fin d)

/-- The standard complex structure of `ℝ^{2 d}`. -/
def J0 : Cd d →L[ℝ] Cd d := Matrix.toEuclideanCLM (𝕜 := ℝ) (J0m d)

theorem J0_ofLp (v : Cd d) : WithLp.equiv 2 _ (J0 d v) = (J0m d).mulVec (WithLp.equiv 2 _ v) :=
  rfl

theorem J0_J0 (v : Cd d) : J0 d (J0 d v) = -v := by
  apply (WithLp.equiv 2 (Fin 2 × Fin d → ℝ)).injective
  rw [J0_ofLp, J0_ofLp, Matrix.mulVec_mulVec, J0m_sq, Matrix.neg_mulVec, Matrix.one_mulVec]
  rfl

theorem J0_sq : J0 d * J0 d = -1 :=
  ContinuousLinearMap.ext fun v => J0_J0 d v

/-- A finite dimensional space with a complex structure has a complex basis. -/
theorem exists_cbasis {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (S : V →L[ℝ] V) (hS : ∀ v, S (S v) = -v) :
    ∃ (d : ℕ) (B : Cd d ≃L[ℝ] V), ∀ v, S (B v) = B (J0 d v) := by
  have hS2 : S * S = -1 := ContinuousLinearMap.ext hS
  set φ : ℂ →ₐ[ℝ] (V →L[ℝ] V) := Complex.lift ⟨S, hS2⟩ with hφ
  have hφa : ∀ z : ℂ, φ z = z.re • (1 : V →L[ℝ] V) + z.im • S := by
    intro z
    rw [hφ]
    simp only [Complex.lift_apply, Complex.liftAux_apply, Algebra.algebraMap_eq_smul_one]
  set ρ : ℂ →+* Module.End ℝ V :=
    (ContinuousLinearMap.toLinearMapRingHom : (V →L[ℝ] V) →+* Module.End ℝ V).comp
      φ.toRingHom with hρ
  letI : Module ℂ V := Module.compHom V ρ
  have hsmul : ∀ (z : ℂ) (v : V), z • v = z.re • v + z.im • S v := by
    intro z v
    show φ z v = _
    rw [hφa]
    rfl
  haveI : IsScalarTower ℝ ℂ V := ⟨fun r z v => by
    show φ (r • z) v = r • φ z v
    rw [map_smul]
    rfl⟩
  haveI : Module.Finite ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  set d := Module.finrank ℂ V with hd
  set b := Module.finBasis ℂ V with hb
  -- the real linear map `v ↦ ∑ (v₀ₖ + i v₁ₖ) bₖ`
  set L : Cd d →ₗ[ℝ] V :=
    { toFun := fun v => ∑ k, (⟨v (0, k), v (1, k)⟩ : ℂ) • b k
      map_add' := fun u v => by
        dsimp only
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← add_smul]
        rfl
      map_smul' := fun r v => by
        dsimp only
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← smul_assoc]
        congr 1
        apply Complex.ext <;> simp } with hL
  have hLinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h := Fintype.linearIndependent_iff.1 b.linearIndependent _ hv
    apply (WithLp.equiv 2 (Fin 2 × Fin d → ℝ)).injective
    funext p
    obtain ⟨i, k⟩ := p
    have hk := h k
    have h0 : v (0, k) = 0 := congrArg Complex.re hk
    have h1 : v (1, k) = 0 := congrArg Complex.im hk
    fin_cases i
    · exact h0
    · exact h1
  have hLsur : Function.Surjective L := by
    intro w
    refine ⟨(WithLp.equiv 2 (Fin 2 × Fin d → ℝ)).symm
      (fun p => if p.1 = 0 then (b.repr w p.2).re else (b.repr w p.2).im), ?_⟩
    show ∑ k, (⟨(b.repr w k).re, (b.repr w k).im⟩ : ℂ) • b k = w
    simp only [Complex.eta]
    exact b.sum_repr w
  refine ⟨d, (LinearEquiv.ofBijective L ⟨hLinj, hLsur⟩).toContinuousLinearEquiv, fun v => ?_⟩
  show S (∑ k, (⟨v (0, k), v (1, k)⟩ : ℂ) • b k) =
    ∑ k, (⟨J0 d v (0, k), J0 d v (1, k)⟩ : ℂ) • b k
  have hI : ∀ w : V, S w = Complex.I • w := by
    intro w
    rw [hsmul]
    simp
  rw [hI, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul]
  congr 1
  have h0 : J0 d v (0, k) = -v (1, k) := J0m_mulVec_zero d _ k
  have h1 : J0 d v (1, k) = v (0, k) := J0m_mulVec_one d _ k
  apply Complex.ext
  · simp [h0]
  · simp [h1]

end Complex

section Gram

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Gram-Schmidt commutes with an isometric complex structure on a family of complex pairs. -/
theorem gs_pair (B : E →L[ℝ] E →L[ℝ] ℝ) (hsym : ∀ u w, B u w = B w u)
    (hpos : ∀ u, u ≠ 0 → 0 < B u u) (J : E →L[ℝ] E) (hJ : ∀ v, J (J v) = -v)
    (hinv : ∀ u w, B (J u) (J w) = B u w) (a : ℕ → E) (n : ℕ)
    (hli : LinearIndependent ℝ (fun i : Fin (2 * n) => a i))
    (ha : ∀ k < n, a (2 * k + 1) = J (a (2 * k))) :
    ∀ k < n, gsVec B a (2 * k + 1) = J (gsVec B a (2 * k)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hskew : ∀ u w, B u (J w) = -B (J u) w := by
      intro u w
      rw [← hinv u (J w), hJ, map_neg]
    have hself : ∀ u, B u (J u) = 0 := by
      intro u
      have h1 := hskew u u
      rw [hsym (J u) u] at h1
      linarith
    have hsum : ∀ v : E, ∑ j : Fin (2 * k), B (gsVec B a j) (J v) • gsVec B a j =
        J (∑ j : Fin (2 * k), B (gsVec B a j) v • gsVec B a j) := by
      intro v
      have hpairs : ∀ m ≤ k, ∑ j ∈ Finset.range (2 * m), B (gsVec B a j) (J v) • gsVec B a j =
          J (∑ j ∈ Finset.range (2 * m), B (gsVec B a j) v • gsVec B a j) := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ihm =>
          intro hm
          have hmk : m < k := hm
          have e : gsVec B a (2 * m + 1) = J (gsVec B a (2 * m)) := ih m hmk (hmk.trans hk)
          have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
          rw [h2]
          simp only [Finset.sum_range_succ, map_add, map_smul]
          rw [ihm hmk.le, e, hJ, hskew, hinv, smul_neg, neg_smul]
          abel
      have h := hpairs k le_rfl
      rw [Finset.sum_range (fun j => B (gsVec B a j) (J v) • gsVec B a j),
        Finset.sum_range (fun j => B (gsVec B a j) v • gsVec B a j)] at h
      exact h
    have h2n : 2 * k + 1 < 2 * n := by omega
    have hr0 : gsRem B a (2 * k) ≠ 0 :=
      (gs_ortho B hsym hpos a (2 * n) hli (2 * k) (by omega)).2.2
    have hrem : gsRem B a (2 * k + 1) = J (gsRem B a (2 * k)) := by
      have hsplit : gsRem B a (2 * k + 1) = a (2 * k + 1) -
          (∑ j : Fin (2 * k), B (gsVec B a j) (a (2 * k + 1)) • gsVec B a j) -
          B (gsVec B a (2 * k)) (a (2 * k + 1)) • gsVec B a (2 * k) := by
        unfold gsRem
        rw [Fin.sum_univ_castSucc, sub_sub]
        rfl
      have h0 : gsRem B a (2 * k) =
          a (2 * k) - ∑ j : Fin (2 * k), B (gsVec B a j) (a (2 * k)) • gsVec B a j := rfl
      have hz : B (gsVec B a (2 * k)) (J (a (2 * k))) = 0 := by
        set p := ∑ j : Fin (2 * k), B (gsVec B a j) (a (2 * k)) • gsVec B a j with hp
        have hak : a (2 * k) = gsRem B a (2 * k) + p := by rw [h0]; abel
        have horth : B (gsVec B a (2 * k)) (J p) = 0 := by
          have hJp : J p = ∑ j : Fin (2 * k), B (gsVec B a j) (J (a (2 * k))) • gsVec B a j :=
            (hsum _).symm
          rw [hJp, map_sum]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [map_smul]
          have h := (gs_ortho B hsym hpos a (2 * n) hli (2 * k) (by omega)).1 j j.isLt.le
          rw [hsym (gsVec B a (2 * k)), h, if_neg (ne_of_lt j.isLt), smul_zero]
        rw [hak, map_add, map_add, horth, add_zero]
        rw [gsVec_eq, map_smul, ContinuousLinearMap.smul_apply, hself, smul_zero]
      rw [hsplit, ha k hk, hsum, hz, zero_smul, sub_zero, h0, map_sub]
    rw [gsVec_eq, gsVec_eq B a (2 * k), hrem, hinv, map_smul]

/-- Gram-Schmidt with respect to a bilinear form depending smoothly on a parameter. -/
theorem contDiff_gs' {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (B : D → E →L[ℝ] E →L[ℝ] ℝ) (hB : ContDiff ℝ ∞ B)
    (hsym : ∀ t u w, B t u w = B t w u) (hpos : ∀ t u, u ≠ 0 → 0 < B t u u)
    (a : D → ℕ → E) (n : ℕ) (ha : ∀ k < n, ContDiff ℝ ∞ (fun t => a t k))
    (hli : ∀ t, LinearIndependent ℝ (fun i : Fin n => a t i)) (k : ℕ) (hk : k < n) :
    ContDiff ℝ ∞ (fun t => gsVec (B t) (a t) k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hrem : ContDiff ℝ ∞ (fun t => gsRem (B t) (a t) k) := by
      unfold gsRem
      refine (ha k hk).sub (ContDiff.sum fun j _ => ?_)
      have hj := ih j j.isLt (j.isLt.trans hk)
      exact ((hB.clm_apply hj).clm_apply (ha k hk)).smul hj
    have hp : ∀ t, 0 < B t (gsRem (B t) (a t) k) (gsRem (B t) (a t) k) := fun t =>
      hpos t _ (gs_ortho (B t) (hsym t) (hpos t) (a t) n (hli t) k hk).2.2
    have h : (fun t => gsVec (B t) (a t) k) = fun t =>
        (Real.sqrt (B t (gsRem (B t) (a t) k) (gsRem (B t) (a t) k)))⁻¹ • gsRem (B t) (a t) k :=
      funext fun t => gsVec_eq _ _ _
    rw [h]
    exact ((((hB.clm_apply hrem).clm_apply hrem).sqrt fun t => (hp t).ne').inv
      fun t => (Real.sqrt_pos.2 (hp t)).ne').smul hrem

end Gram

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation
