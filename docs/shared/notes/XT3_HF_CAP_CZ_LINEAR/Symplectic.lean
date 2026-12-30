import ImplicitAtlas.Specs.Full.HF.CappedOrbits

/-!
# Linear symplectic geometry on `CZ.V n = Fin n → ℂ`

Basic Hermitian/real inner product identities, matrix coordinates on `Idx n = Fin n ⊕ Fin n`,
unitary/symplectic group properties, continuity/smoothness bridges between pointwise and matrix
representations, and the local symplectic Cayley chart around the identity.
-/

noncomputable section

open scoped Topology ContDiff Matrix BigOperators
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZLinear

open ImplicitAtlas.Full.HF

/-- Real coordinate index set `Fin n ⊕ Fin n` for `CZ.V n = Fin n → ℂ`. -/
abbrev Idx (n : ℕ) := Fin n ⊕ Fin n

/-- Standard Hermitian inner product `∑ i, conj (v i) * w i` on `CZ.V n`. -/
def l2Inner {n : ℕ} (v w : CZ.V n) : ℂ :=
  ∑ i : Fin n, star (v i) * w i

/-- Real Euclidean inner product on `CZ.V n`. -/
def realInner {n : ℕ} (v w : CZ.V n) : ℝ :=
  (l2Inner v w).re

/-- Squared Euclidean norm on `CZ.V n`. -/
def l2NormSq {n : ℕ} (v : CZ.V n) : ℝ :=
  ∑ i : Fin n, Complex.normSq (v i)

/-- Standard complex multiplication `v ↦ i • v` as an `ℝ`-linear endomorphism of `CZ.V n`. -/
def stdJ (n : ℕ) : CZ.Mat n where
  toFun v := Complex.I • v
  map_add' v w := smul_add Complex.I v w
  map_smul' r v := by
    ext i
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul, RingHom.id_apply]
    ring

@[simp] theorem stdJ_apply {n : ℕ} (v : CZ.V n) : stdJ n v = Complex.I • v := rfl

theorem stdJ_comp_stdJ (n : ℕ) : (stdJ n).comp (stdJ n) = -LinearMap.id := by
  ext v i
  simp only [LinearMap.comp_apply, stdJ_apply, Pi.smul_apply, smul_eq_mul, LinearMap.neg_apply,
    LinearMap.id_apply, Pi.neg_apply]
  rw [← mul_assoc, Complex.I_mul_I]
  ring

theorem std_eq_im_l2Inner {n : ℕ} (v w : CZ.V n) :
    CZ.std v w = (l2Inner v w).im := by
  unfold CZ.std l2Inner
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem realInner_eq_sum {n : ℕ} (v w : CZ.V n) :
    realInner v w = ∑ i : Fin n, ((v i).re * (w i).re + (v i).im * (w i).im) := by
  unfold realInner l2Inner
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem realInner_self_eq_l2NormSq {n : ℕ} (v : CZ.V n) :
    realInner v v = l2NormSq v := by
  rw [realInner_eq_sum, l2NormSq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.normSq_apply]

theorem l2NormSq_nonneg {n : ℕ} (v : CZ.V n) : 0 ≤ l2NormSq v :=
  Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (v i)

theorem l2NormSq_eq_zero_iff {n : ℕ} {v : CZ.V n} : l2NormSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    ext i
    have hi : Complex.normSq (v i) = 0 := by
      have hle : Complex.normSq (v i) ≤ l2NormSq v :=
        Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (v j)) (Finset.mem_univ i)
      linarith [Complex.normSq_nonneg (v i)]
    exact Complex.normSq_eq_zero.mp hi
  · rintro rfl
    simp [l2NormSq]

theorem l2NormSq_pos {n : ℕ} {v : CZ.V n} (hv : v ≠ 0) : 0 < l2NormSq v :=
  lt_of_le_of_ne (l2NormSq_nonneg v) (fun h => hv (l2NormSq_eq_zero_iff.mp h.symm))

theorem std_skew {n : ℕ} (v w : CZ.V n) : CZ.std v w = -CZ.std w v := by
  unfold CZ.std
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem std_self {n : ℕ} (v : CZ.V n) : CZ.std v v = 0 := by
  have h := std_skew v v
  linarith

theorem std_add_left {n : ℕ} (u v w : CZ.V n) : CZ.std (u + v) w = CZ.std u w + CZ.std v w := by
  unfold CZ.std
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Complex.add_re, Complex.add_im]
  ring

theorem std_add_right {n : ℕ} (u v w : CZ.V n) : CZ.std u (v + w) = CZ.std u v + CZ.std u w := by
  rw [std_skew, std_add_left, std_skew v u, std_skew w u]
  ring

theorem std_sub_left {n : ℕ} (u v w : CZ.V n) : CZ.std (u - v) w = CZ.std u w - CZ.std v w := by
  unfold CZ.std
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply, Complex.sub_re, Complex.sub_im]
  ring

theorem std_sub_right {n : ℕ} (u v w : CZ.V n) : CZ.std u (v - w) = CZ.std u v - CZ.std u w := by
  rw [std_skew, std_sub_left, std_skew v u, std_skew w u]
  ring

theorem std_smul_left {n : ℕ} (r : ℝ) (v w : CZ.V n) : CZ.std (r • v) w = r * CZ.std v w := by
  unfold CZ.std
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem std_smul_right {n : ℕ} (r : ℝ) (v w : CZ.V n) : CZ.std v (r • w) = r * CZ.std v w := by
  rw [std_skew, std_smul_left, std_skew w v]
  ring

theorem realInner_symm {n : ℕ} (v w : CZ.V n) : realInner v w = realInner w v := by
  rw [realInner_eq_sum, realInner_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem realInner_eq_std_stdJ {n : ℕ} (v w : CZ.V n) :
    realInner v w = CZ.std v (stdJ n w) := by
  rw [realInner_eq_sum, CZ.std]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [stdJ_apply, Pi.smul_apply, smul_eq_mul, Complex.I_mul_re, Complex.I_mul_im]
  ring

theorem std_stdJ_left {n : ℕ} (v w : CZ.V n) :
    CZ.std (stdJ n v) w = -realInner v w := by
  rw [std_skew, ← realInner_eq_std_stdJ, realInner_symm]

theorem std_stdJ_stdJ {n : ℕ} (v w : CZ.V n) :
    CZ.std (stdJ n v) (stdJ n w) = CZ.std v w := by
  rw [← realInner_eq_std_stdJ, realInner_eq_sum, CZ.std]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [stdJ_apply, Pi.smul_apply, smul_eq_mul, Complex.I_mul_re, Complex.I_mul_im]
  ring

theorem std_nondeg {n : ℕ} {v : CZ.V n} (h : ∀ w, CZ.std v w = 0) : v = 0 := by
  have h0 : l2NormSq v = 0 := by
    rw [← realInner_self_eq_l2NormSq, realInner_eq_std_stdJ]
    exact h (stdJ n v)
  exact l2NormSq_eq_zero_iff.mp h0

theorem std_cauchy_schwarz {n : ℕ} (v w : CZ.V n) :
    (CZ.std v w) ^ 2 ≤ l2NormSq v * l2NormSq w := by
  have h1 : ∀ t : ℝ, 0 ≤ l2NormSq (t • v + stdJ n w) := fun t => l2NormSq_nonneg _
  have hexp : ∀ t : ℝ, l2NormSq (t • v + stdJ n w) =
      t ^ 2 * l2NormSq v - 2 * t * CZ.std v w + l2NormSq w := by
    intro t
    unfold l2NormSq CZ.std
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, stdJ_apply, Complex.real_smul, smul_eq_mul,
      Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  by_cases hv : l2NormSq v = 0
  · have hv0 : v = 0 := l2NormSq_eq_zero_iff.mp hv
    subst hv0
    simp [CZ.std, l2NormSq]
  · have hvpos : 0 < l2NormSq v := lt_of_le_of_ne (l2NormSq_nonneg v) (Ne.symm hv)
    have hq := h1 (CZ.std v w / l2NormSq v)
    rw [hexp] at hq
    have hsimp : (CZ.std v w / l2NormSq v) ^ 2 * l2NormSq v -
        2 * (CZ.std v w / l2NormSq v) * CZ.std v w + l2NormSq w =
        (l2NormSq v * l2NormSq w - (CZ.std v w) ^ 2) / l2NormSq v := by
      field_simp [hvpos.ne']
      ring
    rw [hsimp, div_nonneg_iff] at hq
    rcases hq with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-! ### Symplectic group and unitary subgroup -/

theorem symplectic_id (n : ℕ) : CZ.symplectic (LinearMap.id : CZ.Mat n) :=
  fun _ _ => rfl

theorem symplectic_comp {n : ℕ} {A B : CZ.Mat n}
    (hA : CZ.symplectic A) (hB : CZ.symplectic B) :
    CZ.symplectic (A.comp B) :=
  fun v w => (hA (B v) (B w)).trans (hB v w)

theorem symplectic_injective {n : ℕ} {A : CZ.Mat n} (hA : CZ.symplectic A) :
    Function.Injective A := by
  intro v w hvw
  apply sub_eq_zero.mp
  apply std_nondeg
  intro u
  have h1 : A (v - w) = 0 := by rw [map_sub, hvw, sub_self]
  rw [← hA (v - w) u, h1]
  simp [CZ.std]

/-- A symplectic endomorphism of `CZ.V n` as a real linear equivalence. -/
def symplecticEquiv {n : ℕ} {A : CZ.Mat n} (hA : CZ.symplectic A) : CZ.V n ≃ₗ[ℝ] CZ.V n :=
  LinearEquiv.ofInjectiveEndo A (symplectic_injective hA)

@[simp] theorem symplecticEquiv_apply {n : ℕ} {A : CZ.Mat n} (hA : CZ.symplectic A) (v : CZ.V n) :
    symplecticEquiv hA v = A v := rfl

theorem symplectic_symm {n : ℕ} {A : CZ.Mat n} (hA : CZ.symplectic A) :
    CZ.symplectic (symplecticEquiv hA).symm.toLinearMap := by
  intro v w
  have h := hA ((symplecticEquiv hA).symm v) ((symplecticEquiv hA).symm w)
  change CZ.std (symplecticEquiv hA ((symplecticEquiv hA).symm v))
    (symplecticEquiv hA ((symplecticEquiv hA).symm w)) = _ at h
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- Scalar rotation `v ↦ exp (i θ) • v` on `CZ.V n`. -/
def mulByExp (n : ℕ) (θ : ℝ) : CZ.Mat n where
  toFun v := Complex.exp ((θ : ℂ) * Complex.I) • v
  map_add' v w := smul_add _ v w
  map_smul' r v := by
    ext i
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul, RingHom.id_apply]
    ring

@[simp] theorem mulByExp_apply {n : ℕ} (θ : ℝ) (v : CZ.V n) :
    mulByExp n θ v = Complex.exp ((θ : ℂ) * Complex.I) • v := rfl

theorem mulByExp_zero (n : ℕ) : mulByExp n 0 = LinearMap.id := by
  ext v i
  simp [mulByExp]

theorem mulByExp_add (n : ℕ) (θ₁ θ₂ : ℝ) :
    mulByExp n (θ₁ + θ₂) = (mulByExp n θ₁).comp (mulByExp n θ₂) := by
  ext v i
  simp only [mulByExp_apply, LinearMap.comp_apply, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_add, add_mul, Complex.exp_add, mul_assoc]

theorem mulByExp_symplectic (n : ℕ) (θ : ℝ) : CZ.symplectic (mulByExp n θ) := by
  intro v w
  rw [std_eq_im_l2Inner, std_eq_im_l2Inner]
  congr 1
  unfold l2Inner
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mulByExp_apply, Pi.smul_apply, smul_eq_mul, star_mul']
  have h1 : star (Complex.exp ((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← Complex.exp_add,
      neg_add_cancel, Complex.exp_zero]
  calc star (Complex.exp ((θ : ℂ) * Complex.I)) * star (v i) *
        (Complex.exp ((θ : ℂ) * Complex.I) * w i)
      = star (v i) * (star (Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp ((θ : ℂ) * Complex.I)) * w i := by ring
    _ = star (v i) * w i := by rw [h1, mul_one]

theorem l2NormSq_mulByExp {n : ℕ} (θ : ℝ) (v : CZ.V n) :
    l2NormSq (mulByExp n θ v) = l2NormSq v := by
  unfold l2NormSq
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mulByExp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
  have h1 : Complex.normSq (Complex.exp ((θ : ℂ) * Complex.I)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [h1, one_mul]

/-- A `ℂ`-linear symplectic equivalence preserves the Hermitian inner product `l2Inner`. -/
theorem unitary_preserves_l2Inner {n : ℕ} (U : CZ.V n ≃ₗ[ℂ] CZ.V n)
    (hU : CZ.symplectic (U.toLinearMap.restrictScalars ℝ)) (v w : CZ.V n) :
    l2Inner (U v) (U w) = l2Inner v w := by
  apply Complex.ext
  · change realInner (U v) (U w) = realInner v w
    rw [realInner_eq_std_stdJ, realInner_eq_std_stdJ]
    have hJ : stdJ n (U w) = U (stdJ n w) := by
      simp only [stdJ_apply, map_smul]
    rw [hJ]
    exact hU v (stdJ n w)
  · rw [← std_eq_im_l2Inner, ← std_eq_im_l2Inner]
    exact hU v w

theorem unitary_preserves_realInner {n : ℕ} (U : CZ.V n ≃ₗ[ℂ] CZ.V n)
    (hU : CZ.symplectic (U.toLinearMap.restrictScalars ℝ)) (v w : CZ.V n) :
    realInner (U v) (U w) = realInner v w :=
  congrArg Complex.re (unitary_preserves_l2Inner U hU v w)

/-! ### Real coordinate basis on `CZ.V n` indexed by `Idx n = Fin n ⊕ Fin n` -/

/-- Real coordinate map `CZ.V n ≃ₗ[ℝ] (Idx n → ℝ)`. -/
def toRealVec (n : ℕ) : CZ.V n ≃ₗ[ℝ] (Idx n → ℝ) where
  toFun v := Sum.elim (fun i => (v i).re) (fun i => (v i).im)
  invFun r := fun i => ⟨r (Sum.inl i), r (Sum.inr i)⟩
  left_inv v := by ext i; rfl
  right_inv r := by ext α; cases α <;> rfl
  map_add' v w := by ext α; cases α <;> simp
  map_smul' c v := by ext α; cases α <;> simp

/-- Standard real basis vector `e_α ∈ CZ.V n` for `α ∈ Idx n`. -/
def stdBasisVec (n : ℕ) (α : Idx n) : CZ.V n :=
  (toRealVec n).symm (Pi.single α 1)

theorem stdBasisVec_inl (n : ℕ) (i : Fin n) :
    stdBasisVec n (Sum.inl i) = Pi.single i (1 : ℂ) := by
  ext j
  by_cases h : j = i
  · subst h
    apply Complex.ext <;> simp [stdBasisVec, toRealVec]
  · apply Complex.ext <;> simp [stdBasisVec, toRealVec, h]

theorem stdBasisVec_inr (n : ℕ) (i : Fin n) :
    stdBasisVec n (Sum.inr i) = Pi.single i Complex.I := by
  ext j
  by_cases h : j = i
  · subst h
    apply Complex.ext <;> simp [stdBasisVec, toRealVec]
  · apply Complex.ext <;> simp [stdBasisVec, toRealVec, h]

theorem sum_toRealVec_stdBasisVec {n : ℕ} (v : CZ.V n) :
    ∑ α : Idx n, (toRealVec n v α) • stdBasisVec n α = v := by
  apply (toRealVec n).injective
  rw [map_sum]
  ext β
  simp only [Finset.sum_apply, map_smul, stdBasisVec, LinearEquiv.apply_symm_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Real `(2n) × (2n)` matrix representation of `A : CZ.Mat n` in `stdBasisVec`. -/
def toRealMat {n : ℕ} (A : CZ.Mat n) : Matrix (Idx n) (Idx n) ℝ :=
  fun α β => toRealVec n (A (stdBasisVec n β)) α

/-- Inverse of `toRealMat`: recover `CZ.Mat n` from a real matrix on `Idx n`. -/
def ofRealMat {n : ℕ} (M : Matrix (Idx n) (Idx n) ℝ) : CZ.Mat n :=
  (toRealVec n).symm.toLinearMap.comp
    ((Matrix.toLin' M).comp (toRealVec n).toLinearMap)

theorem toRealMat_mulVec {n : ℕ} (A : CZ.Mat n) (v : CZ.V n) :
    (toRealMat A).mulVec (toRealVec n v) = toRealVec n (A v) := by
  ext α
  conv_rhs => rw [← sum_toRealVec_stdBasisVec v, map_sum, map_sum]
  simp only [Matrix.mulVec, dotProduct, toRealMat, Finset.sum_apply, map_smul,
    Pi.smul_apply, smul_eq_mul, mul_comm]

theorem ofRealMat_toRealMat {n : ℕ} (A : CZ.Mat n) : ofRealMat (toRealMat A) = A := by
  refine LinearMap.ext fun v => ?_
  have h := congrArg (toRealVec n).symm (toRealMat_mulVec A v)
  rw [LinearEquiv.symm_apply_apply] at h
  exact h

theorem toRealMat_ofRealMat {n : ℕ} (M : Matrix (Idx n) (Idx n) ℝ) :
    toRealMat (ofRealMat M) = M := by
  ext α β
  simp only [toRealMat, ofRealMat, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    stdBasisVec, LinearEquiv.apply_symm_apply, Matrix.toLin'_apply, Matrix.mulVec_single,
    MulOpposite.op_one, one_smul, Matrix.transpose_apply]

theorem toRealVec_ofRealMat {n : ℕ} (M : Matrix (Idx n) (Idx n) ℝ) (v : CZ.V n) :
    toRealVec n (ofRealMat M v) = M.mulVec (toRealVec n v) := by
  rw [← toRealMat_mulVec, toRealMat_ofRealMat]

theorem toRealMat_id (n : ℕ) : toRealMat (LinearMap.id : CZ.Mat n) = 1 := by
  ext α β
  simp only [toRealMat, LinearMap.id_apply, stdBasisVec, LinearEquiv.apply_symm_apply,
    Pi.single_apply, Matrix.one_apply]

theorem toRealMat_comp {n : ℕ} (A B : CZ.Mat n) :
    toRealMat (A.comp B) = toRealMat A * toRealMat B := by
  ext α β
  have h := congrFun (toRealMat_mulVec A (B (stdBasisVec n β))) α
  simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, toRealMat, LinearMap.comp_apply] using h.symm

theorem toRealMat_add {n : ℕ} (A B : CZ.Mat n) :
    toRealMat (A + B) = toRealMat A + toRealMat B := by
  ext α β
  simp [toRealMat]

theorem toRealMat_sub {n : ℕ} (A B : CZ.Mat n) :
    toRealMat (A - B) = toRealMat A - toRealMat B := by
  ext α β
  simp [toRealMat]

theorem toRealMat_smul {n : ℕ} (r : ℝ) (A : CZ.Mat n) :
    toRealMat (r • A) = r • toRealMat A := by
  ext α β
  simp [toRealMat]

theorem realInner_eq_dotProduct_toRealVec {n : ℕ} (v w : CZ.V n) :
    realInner v w = dotProduct (toRealVec n v) (toRealVec n w) := by
  rw [realInner_eq_sum, dotProduct, Fintype.sum_sum_type]
  simp only [toRealVec, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]

theorem toRealMat_transpose_iff_symm {n : ℕ} (T : CZ.Mat n) :
    (toRealMat T)ᵀ = toRealMat T ↔ ∀ v w, realInner (T v) w = realInner v (T w) := by
  constructor
  · intro hT v w
    rw [realInner_eq_dotProduct_toRealVec, realInner_eq_dotProduct_toRealVec,
      ← toRealMat_mulVec, ← toRealMat_mulVec, Matrix.dotProduct_mulVec]
    have hmul : Matrix.vecMul (toRealVec n v) (toRealMat T) =
        (toRealMat T).mulVec (toRealVec n v) := by
      rw [← Matrix.mulVec_transpose, hT]
    rw [hmul]
  · intro h
    ext α β
    have h1 := h (stdBasisVec n α) (stdBasisVec n β)
    rw [realInner_eq_dotProduct_toRealVec, realInner_eq_dotProduct_toRealVec] at h1
    simp only [stdBasisVec, LinearEquiv.apply_symm_apply, dotProduct_single, single_dotProduct,
      mul_one, one_mul] at h1
    exact h1

/-! ### Continuity and smoothness bridges for matrices -/

theorem continuous_matrix_det {κ : Type*} [Fintype κ] [DecidableEq κ]
    {𝕜 : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜] [TopologicalRing 𝕜] :
    Continuous (Matrix.det : Matrix κ κ 𝕜 → 𝕜) := by
  have h : (Matrix.det : Matrix κ κ 𝕜 → 𝕜) =
      fun M => ∑ σ : Equiv.Perm κ, ((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i : κ, M (σ i) i := by
    ext M
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [h]
  refine continuous_finset_sum _ fun σ _ => continuous_const.mul ?_
  refine continuous_finset_prod _ fun i _ => ?_
  exact (continuous_apply i).comp (continuous_apply (σ i))

theorem continuous_matrix_adjugate {κ : Type*} [Fintype κ] [DecidableEq κ]
    {𝕜 : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜] [TopologicalRing 𝕜] :
    Continuous (Matrix.adjugate : Matrix κ κ 𝕜 → Matrix κ κ 𝕜) := by
  rw [continuous_pi_iff]; intro α
  rw [continuous_pi_iff]; intro β
  have h : (fun M : Matrix κ κ 𝕜 => M.adjugate α β) =
      fun M => (M.updateRow β (Pi.single α 1)).det := by
    ext M; exact Matrix.adjugate_apply M α β
  rw [h]
  refine continuous_matrix_det.comp ?_
  rw [continuous_pi_iff]; intro i
  rw [continuous_pi_iff]; intro j
  by_cases hi : i = β
  · subst hi
    simp only [Matrix.updateRow_self]
    exact continuous_const
  · simp only [Matrix.updateRow_ne hi]
    exact (continuous_apply j).comp (continuous_apply i)

theorem continuousAt_matrix_inv {κ : Type*} [Fintype κ] [DecidableEq κ]
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (M : Matrix κ κ 𝕜) (hM : IsUnit M.det) :
    ContinuousAt (fun N : Matrix κ κ 𝕜 => N⁻¹) M := by
  have h : (fun N : Matrix κ κ 𝕜 => N⁻¹) = fun N => N.det⁻¹ • N.adjugate := by
    ext N α β
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [h]
  have hdet : ContinuousAt (fun N : Matrix κ κ 𝕜 => N.det⁻¹) M :=
    (continuousAt_inv₀ (isUnit_iff_ne_zero.mp hM)).comp continuous_matrix_det.continuousAt
  exact hdet.smul continuous_matrix_adjugate.continuousAt

theorem continuous_toRealVec (n : ℕ) : Continuous (toRealVec n) := by
  rw [continuous_pi_iff]
  intro α
  cases α with
  | inl i => exact Complex.continuous_re.comp (continuous_apply i)
  | inr i => exact Complex.continuous_im.comp (continuous_apply i)

theorem continuous_ofRealVec (n : ℕ) : Continuous (toRealVec n).symm := by
  rw [continuous_pi_iff]
  intro i
  have h : (fun r : Idx n → ℝ => (toRealVec n).symm r i) =
      fun r => ((r (Sum.inl i) : ℂ) + (r (Sum.inr i) : ℂ) * Complex.I) := by
    ext r
    apply Complex.ext <;> simp [toRealVec]
  rw [h]
  exact (Complex.continuous_ofReal.comp (continuous_apply (Sum.inl i))).add
    ((Complex.continuous_ofReal.comp (continuous_apply (Sum.inr i))).mul continuous_const)

theorem continuousOn_toRealMat_iff {X : Type*} [TopologicalSpace X] {n : ℕ}
    {A : X → CZ.Mat n} {s : Set X} :
    (∀ v, ContinuousOn (fun x => A x v) s) ↔
      ContinuousOn (fun x => toRealMat (A x)) s := by
  constructor
  · intro h
    rw [continuousOn_pi]
    intro α
    rw [continuousOn_pi]
    intro β
    exact ((continuous_apply α).comp (continuous_toRealVec n)).comp_continuousOn
      (h (stdBasisVec n β))
  · intro h v
    have hc : ContinuousOn (fun x => (toRealMat (A x)).mulVec (toRealVec n v)) s := by
      rw [continuousOn_pi]
      intro α
      simp only [Matrix.mulVec, dotProduct]
      refine continuousOn_finset_sum Finset.univ fun β _ => ?_
      have hαβ : ContinuousOn (fun x => toRealMat (A x) α β) s :=
        ((continuous_apply β).comp (continuous_apply (π := fun _ : Idx n => Idx n → ℝ) α)).comp_continuousOn h
      exact hαβ.mul continuousOn_const
    have hc2 := (continuous_ofRealVec n).comp_continuousOn hc
    refine hc2.congr fun x _ => ?_
    simp only [Function.comp_apply, toRealMat_mulVec, LinearEquiv.symm_apply_apply]

theorem contDiff_toRealMat_entries_iff {n : ℕ} {k : WithTop ℕ∞} {A : ℝ → CZ.Mat n} :
    (∀ v, ContDiff ℝ k (fun t => A t v)) ↔
      ∀ α β, ContDiff ℝ k (fun t => toRealMat (A t) α β) := by
  constructor
  · intro h α β
    cases α with
    | inl i =>
      exact Complex.reCLM.contDiff.comp ((contDiff_pi.mp (h (stdBasisVec n β))) i)
    | inr i =>
      exact Complex.imCLM.contDiff.comp ((contDiff_pi.mp (h (stdBasisVec n β))) i)
  · intro h v
    rw [contDiff_pi]
    intro i
    have hre : ContDiff ℝ k (fun t => (A t v i).re) := by
      have heq : (fun t => (A t v i).re) =
          fun t => ∑ β : Idx n, toRealMat (A t) (Sum.inl i) β * toRealVec n v β := by
        ext t
        have := congrFun (toRealMat_mulVec (A t) v) (Sum.inl i)
        simpa only [Matrix.mulVec, dotProduct] using this.symm
      rw [heq]
      refine ContDiff.sum fun β _ => (h (Sum.inl i) β).mul contDiff_const
    have him : ContDiff ℝ k (fun t => (A t v i).im) := by
      have heq : (fun t => (A t v i).im) =
          fun t => ∑ β : Idx n, toRealMat (A t) (Sum.inr i) β * toRealVec n v β := by
        ext t
        have := congrFun (toRealMat_mulVec (A t) v) (Sum.inr i)
        simpa only [Matrix.mulVec, dotProduct] using this.symm
      rw [heq]
      refine ContDiff.sum fun β _ => (h (Sum.inr i) β).mul contDiff_const
    have hsum : ContDiff ℝ k (fun t => ((A t v i).re : ℂ) + ((A t v i).im : ℂ) * Complex.I) :=
      (Complex.ofRealCLM.contDiff.comp hre).add
        ((Complex.ofRealCLM.contDiff.comp him).mul contDiff_const)
    have heq : (fun t => A t v i) =
        fun t => ((A t v i).re : ℂ) + ((A t v i).im : ℂ) * Complex.I := by
      ext t
      exact (Complex.re_add_im (A t v i)).symm
    rw [heq]
    exact hsum

theorem symplectic_det_isUnit {n : ℕ} {A : CZ.Mat n} (hA : CZ.symplectic A) :
    IsUnit (toRealMat A).det := by
  have hinv : toRealMat A * toRealMat (symplecticEquiv hA).symm.toLinearMap = 1 := by
    rw [← toRealMat_comp]
    convert toRealMat_id n
    refine LinearMap.ext fun v => ?_
    exact (symplecticEquiv hA).apply_symm_apply v
  exact isUnit_iff_ne_zero.mpr fun hdet => by
    have := congrArg Matrix.det hinv
    rw [Matrix.det_mul, Matrix.det_one, hdet, zero_mul] at this
    exact zero_ne_one this

theorem continuousOn_symplectic_inv {X : Type*} [TopologicalSpace X] {n : ℕ}
    {A : X → CZ.Mat n} {s : Set X}
    (hA : ∀ v, ContinuousOn (fun x => A x v) s)
    (hsymp : ∀ x ∈ s, CZ.symplectic (A x)) :
    ContinuousOn (fun x => (toRealMat (A x))⁻¹) s := by
  have hM : ContinuousOn (fun x => toRealMat (A x)) s := continuousOn_toRealMat_iff.mp hA
  intro x hx
  exact ContinuousAt.comp_continuousWithinAt (g := fun N : Matrix (Idx n) (Idx n) ℝ => N⁻¹)
    (continuousAt_matrix_inv (𝕜 := ℝ) (toRealMat (A x)) (symplectic_det_isUnit (hsymp x hx)))
    (hM x hx)

/-! ### Local symplectic Cayley chart around the identity -/

/-- Frobenius / Hilbert–Schmidt squared norm of a real matrix `M : Matrix (Idx n) (Idx n) ℝ`. -/
def frobSq {n : ℕ} (M : Matrix (Idx n) (Idx n) ℝ) : ℝ :=
  ∑ α : Idx n, ∑ β : Idx n, (M α β) ^ 2

theorem frobSq_nonneg {n : ℕ} (M : Matrix (Idx n) (Idx n) ℝ) : 0 ≤ frobSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem continuous_frobSq (n : ℕ) : Continuous (frobSq (n := n)) := by
  unfold frobSq
  refine continuous_finset_sum _ fun α _ => continuous_finset_sum _ fun β _ => ?_
  exact (((continuous_apply β).comp (continuous_apply α)).pow 2)

theorem l2NormSq_ofRealMat_le {n : ℕ} (M : Matrix (Idx n) (Idx n) ℝ) (v : CZ.V n) :
    l2NormSq (ofRealMat M v) ≤ frobSq M * l2NormSq v := by
  rw [← realInner_self_eq_l2NormSq, realInner_eq_dotProduct_toRealVec,
    ← realInner_self_eq_l2NormSq, realInner_eq_dotProduct_toRealVec]
  have hmv : toRealVec n (ofRealMat M v) = M.mulVec (toRealVec n v) := by
    rw [← toRealMat_mulVec, toRealMat_ofRealMat]
  rw [hmv]
  set r := toRealVec n v
  have hrow : ∀ α : Idx n, (M.mulVec r α) ^ 2 ≤ (∑ β, (M α β) ^ 2) * (∑ β, (r β) ^ 2) := by
    intro α
    simpa only [Matrix.mulVec, dotProduct] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun β => M α β) r
  calc dotProduct (M.mulVec r) (M.mulVec r)
      = ∑ α, (M.mulVec r α) ^ 2 := by
        simp only [dotProduct, sq]
    _ ≤ ∑ α, (∑ β, (M α β) ^ 2) * (∑ β, (r β) ^ 2) :=
        Finset.sum_le_sum fun α _ => hrow α
    _ = frobSq M * dotProduct r r := by
        rw [← Finset.sum_mul]
        simp only [frobSq, dotProduct, sq]

theorem frobSq_convex_lt_one {n : ℕ} {A B : Matrix (Idx n) (Idx n) ℝ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hA : frobSq A < 1) (hB : frobSq B < 1) :
    frobSq ((1 - t) • A + t • B) < 1 := by
  have hpt : ∀ a b : ℝ, ((1 - t) * a + t * b) ^ 2 ≤ (1 - t) * a ^ 2 + t * b ^ 2 := by
    intro a b
    have hdiff : (1 - t) * a ^ 2 + t * b ^ 2 - ((1 - t) * a + t * b) ^ 2 =
        t * (1 - t) * (a - b) ^ 2 := by ring
    have hnn : 0 ≤ t * (1 - t) * (a - b) ^ 2 :=
      mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sq_nonneg _)
    linarith
  have hle : frobSq ((1 - t) • A + t • B) ≤ (1 - t) * frobSq A + t * frobSq B := by
    unfold frobSq
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun β _ => ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact hpt (A α β) (B α β)
  have hlt : (1 - t) * frobSq A + t * frobSq B < 1 := by
    have h1 : (1 - t) * frobSq A + t * frobSq B < (1 - t) * 1 + t * 1 := by
      rcases eq_or_lt_of_le ht0 with rfl | ht0'
      · linarith
      · have h2 : (1 - t) * frobSq A ≤ (1 - t) * 1 :=
          mul_le_mul_of_nonneg_left hA.le (sub_nonneg.mpr ht1)
        have h3 : t * frobSq B < t * 1 := mul_lt_mul_of_pos_left hB ht0'
        linarith
    linarith
  exact lt_of_le_of_lt hle hlt

theorem frobSq_smul_lt_one {n : ℕ} {A : Matrix (Idx n) (Idx n) ℝ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hA : frobSq A < 1) :
    frobSq (t • A) < 1 := by
  have h : t • A = (1 - t) • (0 : Matrix (Idx n) (Idx n) ℝ) + t • A := by simp
  rw [h]
  exact frobSq_convex_lt_one ht0 ht1 (by simp [frobSq]) hA

/-- Symplectic Cayley transform `T(M) = J (M - I) (M + I)⁻¹` in real matrix coordinates. -/
def sympCayley {n : ℕ} (M : Matrix (Idx n) (Idx n) ℝ) : Matrix (Idx n) (Idx n) ℝ :=
  toRealMat (stdJ n) * (M - 1) * (M + 1)⁻¹

/-- Inverse symplectic Cayley transform `M(T) = (I + J T)⁻¹ (I - J T)` in real matrix coordinates. -/
def sympCayleyInv {n : ℕ} (T : Matrix (Idx n) (Idx n) ℝ) : Matrix (Idx n) (Idx n) ℝ :=
  (1 + toRealMat (stdJ n) * T)⁻¹ * (1 - toRealMat (stdJ n) * T)

theorem isUnit_one_add_J_mul_of_frobSq_lt_one {n : ℕ} {T : Matrix (Idx n) (Idx n) ℝ}
    (hT : frobSq T < 1) : IsUnit (1 + toRealMat (stdJ n) * T).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨r, hr0, hMr⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let v : CZ.V n := (toRealVec n).symm r
  have hv0 : v ≠ 0 := fun hv => hr0 (by
    have := congrArg (toRealVec n) hv
    rw [LinearEquiv.apply_symm_apply, map_zero] at this
    exact this)
  have heq : v + stdJ n (ofRealMat T v) = 0 := by
    apply (toRealVec n).injective
    rw [map_add, map_zero, ← toRealMat_mulVec, ← toRealMat_mulVec, toRealMat_ofRealMat]
    have h1 : (1 + toRealMat (stdJ n) * T).mulVec r = r + (toRealMat (stdJ n)).mulVec (T.mulVec r) := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    have hr : toRealVec n v = r := (toRealVec n).apply_symm_apply r
    rw [hr, ← h1, hMr]
  have hnorm : l2NormSq v = l2NormSq (ofRealMat T v) := by
    have hneg : v = -stdJ n (ofRealMat T v) := eq_neg_of_add_eq_zero_left heq
    have h1 : l2NormSq v = l2NormSq (stdJ n (ofRealMat T v)) := by
      conv_lhs => rw [hneg]
      unfold l2NormSq
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Complex.normSq_neg]
    rw [h1]
    unfold l2NormSq
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [stdJ_apply]
  have hle := l2NormSq_ofRealMat_le T v
  have hvpos : 0 < l2NormSq v := l2NormSq_pos hv0
  nlinarith

theorem sympCayley_symm {n : ℕ} {A : CZ.Mat n} (hA : CZ.symplectic A)
    (hunit : IsUnit (toRealMat A + 1).det) :
    (sympCayley (toRealMat A))ᵀ = sympCayley (toRealMat A) := by
  rw [← toRealMat_ofRealMat (sympCayley (toRealMat A)), toRealMat_transpose_iff_symm]
  intro x y
  let M := toRealMat A
  have hinv_r : (M + 1) * (M + 1)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
  let u : CZ.V n := ofRealMat (M + 1)⁻¹ x
  let v : CZ.V n := ofRealMat (M + 1)⁻¹ y
  have hu : toRealVec n u = (M + 1)⁻¹.mulVec (toRealVec n x) := by
    rw [← toRealMat_mulVec, toRealMat_ofRealMat]
  have hv : toRealVec n v = (M + 1)⁻¹.mulVec (toRealVec n y) := by
    rw [← toRealMat_mulVec, toRealMat_ofRealMat]
  have hx : A u + u = x := by
    apply (toRealVec n).injective
    rw [map_add, ← toRealMat_mulVec]
    change M.mulVec (toRealVec n u) + toRealVec n u = toRealVec n x
    have h1 : (M + 1).mulVec (toRealVec n u) = M.mulVec (toRealVec n u) + toRealVec n u := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec]
    rw [← h1, hu, Matrix.mulVec_mulVec, hinv_r, Matrix.one_mulVec]
  have hy : A v + v = y := by
    apply (toRealVec n).injective
    rw [map_add, ← toRealMat_mulVec]
    change M.mulVec (toRealVec n v) + toRealVec n v = toRealVec n y
    have h1 : (M + 1).mulVec (toRealVec n v) = M.mulVec (toRealVec n v) + toRealVec n v := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec]
    rw [← h1, hv, Matrix.mulVec_mulVec, hinv_r, Matrix.one_mulVec]
  have hTx : ofRealMat (sympCayley M) x = stdJ n (A u - u) := by
    apply (toRealVec n).injective
    rw [toRealVec_ofRealMat, sympCayley, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← hu, ← toRealMat_mulVec (stdJ n), map_sub, ← toRealMat_mulVec A,
      Matrix.sub_mulVec, Matrix.one_mulVec]
  have hTy : ofRealMat (sympCayley M) y = stdJ n (A v - v) := by
    apply (toRealVec n).injective
    rw [toRealVec_ofRealMat, sympCayley, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← hv, ← toRealMat_mulVec (stdJ n), map_sub, ← toRealMat_mulVec A,
      Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [hTx, hTy, realInner_symm x, realInner_eq_std_stdJ, realInner_eq_std_stdJ,
    std_stdJ_stdJ, std_stdJ_stdJ, ← hx, ← hy]
  rw [std_sub_left, std_add_right, std_add_right, std_sub_left, std_add_right, std_add_right,
    hA u v, hA v u, std_skew (A v) u, std_skew v (A u)]
  ring

theorem sympCayleyInv_symplectic {n : ℕ} {T : Matrix (Idx n) (Idx n) ℝ}
    (hTsym : Tᵀ = T) (hunit : IsUnit (1 + toRealMat (stdJ n) * T).det) :
    CZ.symplectic (ofRealMat (sympCayleyInv T)) := by
  have hsym : ∀ v w, realInner (ofRealMat T v) w = realInner v (ofRealMat T w) := by
    rw [← toRealMat_transpose_iff_symm, toRealMat_ofRealMat]
    exact hTsym
  have hinv_r : (1 + toRealMat (stdJ n) * T) * (1 + toRealMat (stdJ n) * T)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hunit
  have hcomm : (1 + toRealMat (stdJ n) * T)⁻¹ * (1 - toRealMat (stdJ n) * T) =
      (1 - toRealMat (stdJ n) * T) * (1 + toRealMat (stdJ n) * T)⁻¹ := by
    have h1 : (1 + toRealMat (stdJ n) * T) * (1 - toRealMat (stdJ n) * T) =
        (1 - toRealMat (stdJ n) * T) * (1 + toRealMat (stdJ n) * T) := by
      noncomm_ring
    calc (1 + toRealMat (stdJ n) * T)⁻¹ * (1 - toRealMat (stdJ n) * T)
        = (1 + toRealMat (stdJ n) * T)⁻¹ *
            ((1 - toRealMat (stdJ n) * T) * (1 + toRealMat (stdJ n) * T)) *
            (1 + toRealMat (stdJ n) * T)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hinv_r, Matrix.mul_one]
      _ = (1 + toRealMat (stdJ n) * T)⁻¹ *
            ((1 + toRealMat (stdJ n) * T) * (1 - toRealMat (stdJ n) * T)) *
            (1 + toRealMat (stdJ n) * T)⁻¹ := by rw [← h1]
      _ = (1 - toRealMat (stdJ n) * T) * (1 + toRealMat (stdJ n) * T)⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
  intro x y
  let u : CZ.V n := ofRealMat (1 + toRealMat (stdJ n) * T)⁻¹ x
  let v : CZ.V n := ofRealMat (1 + toRealMat (stdJ n) * T)⁻¹ y
  have hu : toRealVec n u = (1 + toRealMat (stdJ n) * T)⁻¹.mulVec (toRealVec n x) := by
    rw [← toRealMat_mulVec, toRealMat_ofRealMat]
  have hv : toRealVec n v = (1 + toRealMat (stdJ n) * T)⁻¹.mulVec (toRealVec n y) := by
    rw [← toRealMat_mulVec, toRealMat_ofRealMat]
  have hx : u + stdJ n (ofRealMat T u) = x := by
    apply (toRealVec n).injective
    rw [map_add, ← toRealMat_mulVec (stdJ n), toRealVec_ofRealMat T u]
    have h1 : (1 + toRealMat (stdJ n) * T).mulVec (toRealVec n u) =
        toRealVec n u + (toRealMat (stdJ n)).mulVec (T.mulVec (toRealVec n u)) := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    calc toRealVec n u + (toRealMat (stdJ n)).mulVec (T.mulVec (toRealVec n u))
        = (1 + toRealMat (stdJ n) * T).mulVec (toRealVec n u) := h1.symm
      _ = ((1 + toRealMat (stdJ n) * T) * (1 + toRealMat (stdJ n) * T)⁻¹).mulVec (toRealVec n x) := by
          rw [hu, Matrix.mulVec_mulVec]
      _ = toRealVec n x := by rw [hinv_r, Matrix.one_mulVec]
  have hy : v + stdJ n (ofRealMat T v) = y := by
    apply (toRealVec n).injective
    rw [map_add, ← toRealMat_mulVec (stdJ n), toRealVec_ofRealMat T v]
    have h1 : (1 + toRealMat (stdJ n) * T).mulVec (toRealVec n v) =
        toRealVec n v + (toRealMat (stdJ n)).mulVec (T.mulVec (toRealVec n v)) := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    calc toRealVec n v + (toRealMat (stdJ n)).mulVec (T.mulVec (toRealVec n v))
        = (1 + toRealMat (stdJ n) * T).mulVec (toRealVec n v) := h1.symm
      _ = ((1 + toRealMat (stdJ n) * T) * (1 + toRealMat (stdJ n) * T)⁻¹).mulVec (toRealVec n y) := by
          rw [hv, Matrix.mulVec_mulVec]
      _ = toRealVec n y := by rw [hinv_r, Matrix.one_mulVec]
  have hMx : ofRealMat (sympCayleyInv T) x = u - stdJ n (ofRealMat T u) := by
    apply (toRealVec n).injective
    rw [toRealVec_ofRealMat, sympCayleyInv, hcomm, ← Matrix.mulVec_mulVec, ← hu,
      Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      map_sub, ← toRealMat_mulVec (stdJ n), toRealVec_ofRealMat T u]
  have hMy : ofRealMat (sympCayleyInv T) y = v - stdJ n (ofRealMat T v) := by
    apply (toRealVec n).injective
    rw [toRealVec_ofRealMat, sympCayleyInv, hcomm, ← Matrix.mulVec_mulVec, ← hv,
      Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      map_sub, ← toRealMat_mulVec (stdJ n), toRealVec_ofRealMat T v]
  rw [hMx, hMy, ← hx, ← hy]
  rw [std_sub_left, std_sub_right, std_sub_right, std_add_left, std_add_right, std_add_right]
  have h1 : CZ.std u (stdJ n (ofRealMat T v)) = realInner u (ofRealMat T v) :=
    (realInner_eq_std_stdJ u _).symm
  have h2 : CZ.std (stdJ n (ofRealMat T u)) v = -realInner (ofRealMat T u) v :=
    std_stdJ_left _ v
  rw [h1, h2, hsym u v]
  ring

theorem sympCayleyInv_sympCayley {n : ℕ} (M : Matrix (Idx n) (Idx n) ℝ)
    (hunit : IsUnit (M + 1).det) :
    sympCayleyInv (sympCayley M) = M := by
  have hJ2 : toRealMat (stdJ n) * toRealMat (stdJ n) = -1 := by
    rw [← toRealMat_comp, stdJ_comp_stdJ, ← toRealMat_id]
    ext α β
    simp [toRealMat]
  have hJT : toRealMat (stdJ n) * sympCayley M = -(M - 1) * (M + 1)⁻¹ := by
    rw [sympCayley, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hJ2]
    simp
  have hinv_r : (M + 1) * (M + 1)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
  have hinv_l : (M + 1)⁻¹ * (M + 1) = 1 := Matrix.nonsing_inv_mul _ hunit
  have h1 : 1 + toRealMat (stdJ n) * sympCayley M = (2 : ℝ) • (M + 1)⁻¹ := by
    rw [hJT]
    calc 1 + -(M - 1) * (M + 1)⁻¹
        = (M + 1) * (M + 1)⁻¹ + -(M - 1) * (M + 1)⁻¹ := by rw [hinv_r]
      _ = ((M + 1) + -(M - 1)) * (M + 1)⁻¹ := by rw [← Matrix.add_mul]
      _ = ((2 : ℝ) • (1 : Matrix (Idx n) (Idx n) ℝ)) * (M + 1)⁻¹ := by
          congr 1; ext α β; simp; ring
      _ = (2 : ℝ) • (M + 1)⁻¹ := by rw [Matrix.smul_mul, Matrix.one_mul]
  have h2 : 1 - toRealMat (stdJ n) * sympCayley M = (2 : ℝ) • (M * (M + 1)⁻¹) := by
    rw [hJT]
    have hneg : -(M - 1) * (M + 1)⁻¹ = -((M - 1) * (M + 1)⁻¹) := Matrix.neg_mul _ _
    rw [hneg, sub_neg_eq_add]
    calc 1 + (M - 1) * (M + 1)⁻¹
        = (M + 1) * (M + 1)⁻¹ + (M - 1) * (M + 1)⁻¹ := by rw [hinv_r]
      _ = ((M + 1) + (M - 1)) * (M + 1)⁻¹ := by rw [← Matrix.add_mul]
      _ = ((2 : ℝ) • M) * (M + 1)⁻¹ := by
          congr 1; ext α β; simp; ring
      _ = (2 : ℝ) • (M * (M + 1)⁻¹) := by rw [Matrix.smul_mul]
  have h3 : ((2 : ℝ) • (M + 1)⁻¹)⁻¹ = (2⁻¹ : ℝ) • (M + 1) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
      one_smul, hinv_l]
  have hcomm : (M + 1) * M = M * (M + 1) := by noncomm_ring
  rw [sympCayleyInv, h1, h2, h3, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul, ← Matrix.mul_assoc, hcomm,
    Matrix.mul_assoc, hinv_r, Matrix.mul_one]

@[simp] theorem sympCayley_one (n : ℕ) : sympCayley (1 : Matrix (Idx n) (Idx n) ℝ) = 0 := by
  simp [sympCayley]

@[simp] theorem sympCayleyInv_zero (n : ℕ) : sympCayleyInv (0 : Matrix (Idx n) (Idx n) ℝ) = 1 := by
  simp [sympCayleyInv]

theorem exists_sympCayley_ball (n : ℕ) :
    ∃ r > (0 : ℝ), ∀ M : Matrix (Idx n) (Idx n) ℝ,
      frobSq (M - 1) < r → IsUnit (M + 1).det ∧ frobSq (sympCayley M) < 1 := by
  have hdet1 : IsUnit ((1 : Matrix (Idx n) (Idx n) ℝ) + 1).det := by
    have h2 : (1 : Matrix (Idx n) (Idx n) ℝ) + 1 = (2 : ℝ) • 1 := by
      ext α β; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [h2, Matrix.det_smul, Matrix.det_one, mul_one]
    exact (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)).isUnit
  have hopen1 : IsOpen {M : Matrix (Idx n) (Idx n) ℝ | IsUnit (M + 1).det} := by
    simp_rw [isUnit_iff_ne_zero]
    exact isOpen_ne.preimage (continuous_matrix_det.comp (continuous_id.add continuous_const))
  have hcont : ContinuousAt (fun M : Matrix (Idx n) (Idx n) ℝ => frobSq (sympCayley M)) 1 := by
    have hadd : ContinuousAt (fun M : Matrix (Idx n) (Idx n) ℝ => M + 1) 1 :=
      (continuous_id.add continuous_const).continuousAt
    have hinv : ContinuousAt (fun M : Matrix (Idx n) (Idx n) ℝ => (M + 1)⁻¹) 1 :=
      ContinuousAt.comp (g := fun N : Matrix (Idx n) (Idx n) ℝ => N⁻¹)
        (continuousAt_matrix_inv (𝕜 := ℝ) _ hdet1) hadd
    have hC : ContinuousAt (sympCayley (n := n)) 1 :=
      (continuousAt_const.mul (continuous_id.sub continuous_const).continuousAt).mul hinv
    exact (continuous_frobSq n).continuousAt.comp hC
  have hmem1 : {M : Matrix (Idx n) (Idx n) ℝ | IsUnit (M + 1).det} ∈ 𝓝 (1 : Matrix (Idx n) (Idx n) ℝ) :=
    hopen1.mem_nhds hdet1
  have hmem2 : {M : Matrix (Idx n) (Idx n) ℝ | frobSq (sympCayley M) < 1} ∈ 𝓝 (1 : Matrix (Idx n) (Idx n) ℝ) := by
    refine hcont.preimage_mem_nhds (Iio_mem_nhds ?_)
    simp [sympCayley_one, frobSq]
  have hinter : {M : Matrix (Idx n) (Idx n) ℝ | IsUnit (M + 1).det ∧ frobSq (sympCayley M) < 1} ∈
      𝓝 (1 : Matrix (Idx n) (Idx n) ℝ) := Filter.inter_mem hmem1 hmem2
  rw [nhds_pi, Filter.mem_pi'] at hinter
  obtain ⟨I, t, ht, htsub⟩ := hinter
  have hε : ∀ α : Idx n, ∃ ε > (0 : ℝ), ∀ row : Idx n → ℝ,
      (∀ β : Idx n, |row β - (1 : Matrix (Idx n) (Idx n) ℝ) α β| < ε) → row ∈ t α := by
    intro α
    have htα := ht α
    rw [nhds_pi, Filter.mem_pi'] at htα
    obtain ⟨J, u, hu, husub⟩ := htα
    have hδ : ∀ β : Idx n, ∃ δ > (0 : ℝ), Metric.ball ((1 : Matrix (Idx n) (Idx n) ℝ) α β) δ ⊆ u β :=
      fun β => Metric.mem_nhds_iff.mp (hu β)
    choose δ hδpos hδsub using hδ
    by_cases hne : Nonempty (Idx n)
    · have huniv : (Finset.univ : Finset (Idx n)).Nonempty := Finset.univ_nonempty
      let ε := Finset.univ.inf' huniv δ
      have hεpos : 0 < ε := (Finset.lt_inf'_iff huniv).mpr fun β _ => hδpos β
      refine ⟨ε, hεpos, fun row hrow => husub fun β _ => hδsub β ?_⟩
      rw [Metric.mem_ball, Real.dist_eq]
      exact lt_of_lt_of_le (hrow β) (Finset.inf'_le δ (Finset.mem_univ β))
    · refine ⟨1, zero_lt_one, fun row _ => husub fun β _ => (hne ⟨β⟩).elim⟩
  choose ε hεpos hεsub using hε
  by_cases hne : Nonempty (Idx n)
  · have huniv : (Finset.univ : Finset (Idx n)).Nonempty := Finset.univ_nonempty
    let δ := Finset.univ.inf' huniv ε
    have hδpos : 0 < δ := (Finset.lt_inf'_iff huniv).mpr fun α _ => hεpos α
    refine ⟨δ ^ 2, sq_pos_of_pos hδpos, fun M hM => htsub fun α _ => hεsub α (M α) fun β => ?_⟩
    have hle : ((M - 1) α β) ^ 2 ≤ frobSq (M - 1) := by
      unfold frobSq
      exact (Finset.single_le_sum (fun γ _ => sq_nonneg ((M - 1) α γ)) (Finset.mem_univ β)).trans
        (Finset.single_le_sum (fun γ _ => Finset.sum_nonneg fun η _ => sq_nonneg ((M - 1) γ η))
          (Finset.mem_univ α))
    have hsq : ((M - 1) α β) ^ 2 < δ ^ 2 := lt_of_le_of_lt hle hM
    have habs : |M α β - (1 : Matrix (Idx n) (Idx n) ℝ) α β| < δ := by
      change |(M - 1) α β| < δ
      nlinarith [sq_abs ((M - 1) α β)]
    exact lt_of_lt_of_le habs (Finset.inf'_le ε (Finset.mem_univ α))
  · refine ⟨1, zero_lt_one, fun M _ => htsub fun α _ => (hne ⟨α⟩).elim⟩

/-- Glue `ContinuousOn` across two closed sets. -/
theorem continuousOn_union_of_isClosed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {s t : Set X}
    (hs : ContinuousOn f s) (ht : ContinuousOn f t) (hsc : IsClosed s) (htc : IsClosed t) :
    ContinuousOn f (s ∪ t) := by
  intro x _
  rw [ContinuousWithinAt, nhdsWithin_union, Filter.tendsto_sup]
  constructor
  · by_cases hxs : x ∈ s
    · exact hs x hxs
    · have hmem : (∅ : Set X) ∈ 𝓝[s] x :=
        Filter.mem_of_superset
          (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (hsc.isOpen_compl.mem_nhds hxs))
            self_mem_nhdsWithin)
          fun _ ⟨hyn, hy⟩ => hyn hy
      rw [Filter.empty_mem_iff_bot.mp hmem]
      exact tendsto_bot
  · by_cases hxt : x ∈ t
    · exact ht x hxt
    · have hmem : (∅ : Set X) ∈ 𝓝[t] x :=
        Filter.mem_of_superset
          (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (htc.isOpen_compl.mem_nhds hxt))
            self_mem_nhdsWithin)
          fun _ ⟨hyn, hy⟩ => hyn hy
      rw [Filter.empty_mem_iff_bot.mp hmem]
      exact tendsto_bot

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZLinear
end
