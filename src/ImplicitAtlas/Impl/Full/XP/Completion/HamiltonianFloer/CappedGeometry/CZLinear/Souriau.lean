import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZLinear.Symplectic

/-!
# The Souriau / graph unitary map `W : Sp(2n) → U(2n)`

For each symplectic endomorphism `A : CZ.Mat n`, the Lagrangian graph `Γ(A) ⊂ (V n, -ω) ⊕ (V n, ω)`
corresponds under `Θ₀(x, y) = (conj x + y, i (conj x - y))` to a Lagrangian subspace of `ℂ^{2n}`
represented by the symmetric unitary matrix `souriauW A = souriauZ A * ((souriauZ A).map star)⁻¹`.
-/

noncomputable section

open scoped Topology ContDiff Matrix BigOperators
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZLinear

open ImplicitAtlas.Full.HF

/-- Graph-to-Lagrangian map `Θ₀(x, y) = (conj x + y, i (conj x - y))` into `Idx n → ℂ`. -/
def theta0 {n : ℕ} (x y : CZ.V n) : Idx n → ℂ :=
  Sum.elim (fun i => star (x i) + y i) (fun i => Complex.I * (star (x i) - y i))

@[simp] theorem theta0_inl {n : ℕ} (x y : CZ.V n) (i : Fin n) :
    theta0 x y (Sum.inl i) = star (x i) + y i := rfl

@[simp] theorem theta0_inr {n : ℕ} (x y : CZ.V n) (i : Fin n) :
    theta0 x y (Sum.inr i) = Complex.I * (star (x i) - y i) := rfl

theorem theta0_add {n : ℕ} (x₁ y₁ x₂ y₂ : CZ.V n) :
    theta0 (x₁ + x₂) (y₁ + y₂) = theta0 x₁ y₁ + theta0 x₂ y₂ := by
  ext α
  cases α with
  | inl i => simp only [theta0_inl, Pi.add_apply, star_add]; ring
  | inr i => simp only [theta0_inr, Pi.add_apply, star_add]; ring

theorem theta0_smul_real {n : ℕ} (r : ℝ) (x y : CZ.V n) :
    theta0 (r • x) (r • y) = (r : ℂ) • theta0 x y := by
  ext α
  cases α with
  | inl i =>
    simp only [theta0_inl, Pi.smul_apply, Complex.real_smul, smul_eq_mul, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    ring
  | inr i =>
    simp only [theta0_inr, Pi.smul_apply, Complex.real_smul, smul_eq_mul, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    ring

theorem theta0_diag {n : ℕ} (x : CZ.V n) (α : Idx n) :
    theta0 x x α = (2 * toRealVec n x α : ℝ) := by
  cases α with
  | inl i =>
    simp only [theta0_inl, toRealVec, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Sum.elim_inl, Complex.star_def]
    apply Complex.ext
    · simp; ring
    · simp
  | inr i =>
    simp only [theta0_inr, toRealVec, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Sum.elim_inr, Complex.star_def]
    apply Complex.ext
    · simp; ring
    · simp

theorem star_theta0_diag {n : ℕ} (x : CZ.V n) :
    star (theta0 x x) = theta0 x x := by
  ext α
  simp only [Pi.star_apply, theta0_diag, Complex.star_def, Complex.conj_ofReal]

theorem theta0_eq_real_iff {n : ℕ} (x y : CZ.V n) :
    star (theta0 x y) = theta0 x y ↔ y = x := by
  constructor
  · intro h
    ext i
    have h1 := congrFun h (Sum.inl i)
    have h2 := congrFun h (Sum.inr i)
    simp only [Pi.star_apply, theta0_inl, theta0_inr, Complex.star_def, map_add, map_sub,
      map_mul, Complex.conj_conj, Complex.conj_I] at h1 h2
    have h1i := congrArg Complex.im h1
    have h2i := congrArg Complex.im h2
    simp only [Complex.add_im, Complex.sub_im, Complex.conj_im, Complex.I_mul_im,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.sub_re] at h1i h2i
    apply Complex.ext <;> linarith
  · intro h
    subst h
    exact star_theta0_diag y

theorem dotProduct_star_theta0 {n : ℕ} (x₁ y₁ x₂ y₂ : CZ.V n) :
    dotProduct (star (theta0 x₁ y₁)) (theta0 x₂ y₂) =
      2 * (star (l2Inner x₁ x₂) + l2Inner y₁ y₂) := by
  unfold dotProduct l2Inner
  rw [Fintype.sum_sum_type, star_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.star_apply, theta0_inl, theta0_inr, Complex.star_def, map_add, map_sub,
    map_mul, Complex.conj_conj, Complex.conj_I]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (-(x₁ i - (starRingEnd ℂ) (y₁ i)) * ((starRingEnd ℂ) (x₂ i) - y₂ i)) * hI

theorem im_dotProduct_star_theta0 {n : ℕ} (x₁ y₁ x₂ y₂ : CZ.V n) :
    (dotProduct (star (theta0 x₁ y₁)) (theta0 x₂ y₂)).im =
      2 * (CZ.std y₁ y₂ - CZ.std x₁ x₂) := by
  rw [dotProduct_star_theta0, std_eq_im_l2Inner, std_eq_im_l2Inner]
  simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.add_im,
    Complex.star_def, Complex.conj_im]
  ring

theorem re_dotProduct_star_theta0 {n : ℕ} (x₁ y₁ x₂ y₂ : CZ.V n) :
    (dotProduct (star (theta0 x₁ y₁)) (theta0 x₂ y₂)).re =
      2 * (realInner x₁ x₂ + realInner y₁ y₂) := by
  rw [dotProduct_star_theta0]
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.add_re,
    Complex.star_def, Complex.conj_re, realInner]
  ring

/-- The complex frame matrix `Z(A)` whose `β`-th column is `Θ₀(e_β, A e_β)`. -/
def souriauZ {n : ℕ} (A : CZ.Mat n) : Matrix (Idx n) (Idx n) ℂ :=
  fun α β => theta0 (stdBasisVec n β) (A (stdBasisVec n β)) α

theorem souriauZ_mulVec_ofReal {n : ℕ} (A : CZ.Mat n) (x : CZ.V n) :
    (souriauZ A).mulVec (fun β => (toRealVec n x β : ℂ)) = theta0 x (A x) := by
  ext α
  conv_rhs => rw [← sum_toRealVec_stdBasisVec x, map_sum]
  have hsum : ∀ (s : Finset (Idx n)) (f g : Idx n → CZ.V n),
      theta0 (∑ β ∈ s, f β) (∑ β ∈ s, g β) α = ∑ β ∈ s, theta0 (f β) (g β) α := by
    intro s f g
    induction s using Finset.cons_induction with
    | empty =>
      cases α <;> simp [theta0]
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, Finset.sum_cons, theta0_add, Pi.add_apply, ih]
  rw [hsum]
  simp only [Matrix.mulVec, dotProduct, souriauZ]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [map_smul, theta0_smul_real, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem souriauZ_id (n : ℕ) : souriauZ (LinearMap.id : CZ.Mat n) = (2 : ℂ) • 1 := by
  ext α β
  simp only [souriauZ, LinearMap.id_apply, theta0_diag, stdBasisVec, LinearEquiv.apply_symm_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : α = β
  · subst h; simp
  · simp [Pi.single_eq_of_ne h, h]

theorem souriauZ_conjTranspose_mul_real {n : ℕ} {A : CZ.Mat n} (hA : CZ.symplectic A) :
    ((souriauZ A)ᴴ * souriauZ A).map star = (souriauZ A)ᴴ * souriauZ A := by
  ext β₁ β₂
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hval : ∑ α : Idx n, star (souriauZ A α β₁) * souriauZ A α β₂ =
      dotProduct (star (theta0 (stdBasisVec n β₁) (A (stdBasisVec n β₁))))
        (theta0 (stdBasisVec n β₂) (A (stdBasisVec n β₂))) := rfl
  rw [hval]
  have him : (dotProduct (star (theta0 (stdBasisVec n β₁) (A (stdBasisVec n β₁))))
      (theta0 (stdBasisVec n β₂) (A (stdBasisVec n β₂)))).im = 0 := by
    rw [im_dotProduct_star_theta0, hA, sub_self, mul_zero]
  rw [Complex.star_def]
  exact Complex.conj_eq_iff_im.mpr him

theorem souriauZ_transpose_mul_conj {n : ℕ} {A : CZ.Mat n} (hA : CZ.symplectic A) :
    (souriauZ A)ᵀ * (souriauZ A).map star = (souriauZ A)ᴴ * souriauZ A := by
  have h := souriauZ_conjTranspose_mul_real hA
  calc (souriauZ A)ᵀ * (souriauZ A).map star
      = ((souriauZ A)ᴴ * souriauZ A).map star := by
        ext β₁ β₂
        simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.conjTranspose_apply, star_sum, star_mul', star_star, mul_comm]
    _ = (souriauZ A)ᴴ * souriauZ A := h

theorem souriauZ_isUnit {n : ℕ} {A : CZ.Mat n} (hA : CZ.symplectic A) :
    IsUnit (souriauZ A).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨w, hw0, hZw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let x : CZ.V n := (toRealVec n).symm (fun β => (w β).re)
  let y : CZ.V n := (toRealVec n).symm (fun β => (w β).im)
  have hw_eq : w = (fun β => (toRealVec n x β : ℂ)) + Complex.I • (fun β => (toRealVec n y β : ℂ)) := by
    ext β
    simp only [x, y, LinearEquiv.apply_symm_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm Complex.I]
    exact (Complex.re_add_im (w β)).symm
  have hcomb : theta0 x (A x) + Complex.I • theta0 y (A y) = 0 := by
    rw [← souriauZ_mulVec_ofReal A x, ← souriauZ_mulVec_ofReal A y,
      ← Matrix.mulVec_smul, ← Matrix.mulVec_add, ← hw_eq, hZw]
  have hdp : dotProduct (star (theta0 x (A x))) (theta0 x (A x) + Complex.I • theta0 y (A y)) = 0 := by
    rw [hcomb, dotProduct_zero]
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hdp
  have hre := congrArg Complex.re hdp
  rw [Complex.zero_re, Complex.add_re, re_dotProduct_star_theta0, realInner_self_eq_l2NormSq,
    realInner_self_eq_l2NormSq, Complex.I_mul_re, im_dotProduct_star_theta0, hA, sub_self,
    mul_zero, neg_zero, add_zero] at hre
  have hx0 : x = 0 := l2NormSq_eq_zero_iff.mp (by linarith [l2NormSq_nonneg x, l2NormSq_nonneg (A x)])
  have hycomb : theta0 y (A y) = 0 := by
    rw [hx0, map_zero] at hcomb
    have h0 : theta0 (0 : CZ.V n) 0 = 0 := by ext α; cases α <;> simp [theta0]
    rw [h0, zero_add] at hcomb
    ext α
    have hα := congrFun hcomb α
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero, Complex.I_ne_zero,
      false_or] at hα
    exact hα
  have hyre : 2 * (l2NormSq y + l2NormSq (A y)) = 0 := by
    have h := congrArg Complex.re (show dotProduct (star (theta0 y (A y))) (theta0 y (A y)) = 0 by
      rw [hycomb, dotProduct_zero])
    rwa [re_dotProduct_star_theta0, realInner_self_eq_l2NormSq, realInner_self_eq_l2NormSq,
      Complex.zero_re] at h
  have hy0 : y = 0 := l2NormSq_eq_zero_iff.mp (by linarith [l2NormSq_nonneg y, l2NormSq_nonneg (A y)])
  apply hw0
  rw [hw_eq, hx0, hy0]
  ext β
  simp

theorem souriauZ_conj_isUnit {n : ℕ} {A : CZ.Mat n} (hA : CZ.symplectic A) :
    IsUnit ((souriauZ A).map star).det := by
  have hdet : ((souriauZ A).map star).det = star (souriauZ A).det := by
    simpa only [Complex.star_def] using (RingHom.map_det (starRingEnd ℂ) (souriauZ A)).symm
  rw [hdet, isUnit_iff_ne_zero]
  intro h0
  exact (isUnit_iff_ne_zero.mp (souriauZ_isUnit hA)) (star_eq_zero.mp h0)

/-- The Souriau symmetric unitary matrix `W(A) = Z(A) * conj(Z(A))⁻¹` associated to `A ∈ Sp(2n)`. -/
def souriauW {n : ℕ} (A : CZ.Mat n) : Matrix (Idx n) (Idx n) ℂ :=
  souriauZ A * ((souriauZ A).map star)⁻¹

theorem souriauW_id (n : ℕ) : souriauW (LinearMap.id : CZ.Mat n) = 1 := by
  unfold souriauW
  rw [souriauZ_id]
  have hmap : (((2 : ℂ) • (1 : Matrix (Idx n) (Idx n) ℂ)).map star) = (2 : ℂ) • 1 := by
    ext α β
    by_cases h : α = β
    · subst h; simp [Complex.star_def, map_ofNat]
    · simp [h]
  rw [hmap]
  have hunit : IsUnit ((2 : ℂ) • (1 : Matrix (Idx n) (Idx n) ℂ)).det := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0)).isUnit
  exact Matrix.mul_nonsing_inv _ hunit

theorem souriauW_conjTranspose_mul {n : ℕ} {A : CZ.Mat n} (hA : CZ.symplectic A) :
    (souriauW A)ᴴ * souriauW A = 1 := by
  unfold souriauW
  set Z := souriauZ A
  have hZc : IsUnit (Z.map star).det := souriauZ_conj_isUnit hA
  have hZt : IsUnit Zᵀ.det := by rw [Matrix.det_transpose]; exact souriauZ_isUnit hA
  have hHinv : ((Z.map star)⁻¹)ᴴ = (Zᵀ)⁻¹ := by
    have hH : (Z.map star)ᴴ = Zᵀ := by
      ext α β; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rw [← hH]
    symm
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul _ hZc, Matrix.conjTranspose_one]
  rw [Matrix.conjTranspose_mul, hHinv, Matrix.mul_assoc, ← Matrix.mul_assoc Zᴴ Z,
    ← souriauZ_transpose_mul_conj hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc (Zᵀ)⁻¹,
    Matrix.nonsing_inv_mul _ hZt, Matrix.one_mul, Matrix.mul_nonsing_inv _ hZc]

theorem souriauW_mul_conjTranspose {n : ℕ} {A : CZ.Mat n} (hA : CZ.symplectic A) :
    souriauW A * (souriauW A)ᴴ = 1 :=
  Matrix.mul_eq_one_comm.mp (souriauW_conjTranspose_mul hA)

theorem souriauW_mem_unitaryGroup {n : ℕ} {A : CZ.Mat n} (hA : CZ.symplectic A) :
    souriauW A ∈ Matrix.unitaryGroup (Idx n) ℂ :=
  ⟨souriauW_conjTranspose_mul hA, souriauW_mul_conjTranspose hA⟩

theorem souriauW_transpose {n : ℕ} {A : CZ.Mat n} (hA : CZ.symplectic A) :
    (souriauW A)ᵀ = souriauW A := by
  unfold souriauW
  set Z := souriauZ A
  have hZc : IsUnit (Z.map star).det := souriauZ_conj_isUnit hA
  have hZH : IsUnit Zᴴ.det := by
    rw [Matrix.det_conjTranspose, isUnit_iff_ne_zero]
    exact star_ne_zero.mpr (isUnit_iff_ne_zero.mp (souriauZ_isUnit hA))
  have hTinv : ((Z.map star)⁻¹)ᵀ = (Zᴴ)⁻¹ := by
    have hT : (Z.map star)ᵀ = Zᴴ := by
      ext α β; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rw [← hT]
    symm
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hZc, Matrix.transpose_one]
  rw [Matrix.transpose_mul, hTinv]
  calc (Zᴴ)⁻¹ * Zᵀ
      = (Zᴴ)⁻¹ * (Zᵀ * (Z.map star)) * (Z.map star)⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hZc, Matrix.mul_one]
    _ = (Zᴴ)⁻¹ * (Zᴴ * Z) * (Z.map star)⁻¹ := by rw [souriauZ_transpose_mul_conj hA]
    _ = Z * (Z.map star)⁻¹ := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hZH, Matrix.one_mul]

theorem souriauW_map_star {n : ℕ} {A : CZ.Mat n} (hA : CZ.symplectic A) :
    (souriauW A).map star = (souriauW A)ᴴ := by
  ext α β
  have h := congrFun (congrFun (souriauW_transpose hA) β) α
  simpa only [Matrix.map_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply] using
    congrArg star h

theorem souriauW_mulVec_star_theta0 {n : ℕ} {A : CZ.Mat n} (hA : CZ.symplectic A) (x : CZ.V n) :
    (souriauW A).mulVec (star (theta0 x (A x))) = theta0 x (A x) := by
  have hstar : star (theta0 x (A x)) =
      ((souriauZ A).map star).mulVec (fun β => (toRealVec n x β : ℂ)) := by
    rw [← souriauZ_mulVec_ofReal A x]
    ext α
    simp only [Pi.star_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, star_sum,
      star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm]
  rw [hstar, souriauW, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (souriauZ_conj_isUnit hA), Matrix.mul_one,
    souriauZ_mulVec_ofReal]

theorem souriauW_mulVec_diag_iff {n : ℕ} {A : CZ.Mat n} (hA : CZ.symplectic A) (x : CZ.V n) :
    (souriauW A).mulVec (theta0 x x) = theta0 x x ↔ A x = x := by
  constructor
  · intro h
    set Zc := (souriauZ A).map star
    have hZc : IsUnit Zc.det := souriauZ_conj_isUnit hA
    let u : Idx n → ℂ := Zc⁻¹.mulVec (theta0 x x)
    have hZu : (souriauZ A).mulVec u = theta0 x x := by
      simpa only [souriauW, ← Matrix.mulVec_mulVec] using h
    have hZcu : Zc.mulVec u = theta0 x x := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hZc, Matrix.one_mulVec]
    have hZcsu : Zc.mulVec (star u) = theta0 x x := by
      have h1 : star ((souriauZ A).mulVec u) = Zc.mulVec (star u) := by
        ext α
        simp only [Pi.star_apply, Matrix.mulVec, dotProduct, Zc, Matrix.map_apply, star_sum,
          star_mul', mul_comm]
      rw [← h1, hZu, star_theta0_diag]
    have hus : star u = u := by
      have hdiff : Zc.mulVec (star u - u) = 0 := by
        rw [Matrix.mulVec_sub, hZcsu, hZcu, sub_self]
      have := congrArg (Zc⁻¹.mulVec) hdiff
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hZc, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      exact sub_eq_zero.mp this
    let y : CZ.V n := (toRealVec n).symm (fun β => (u β).re)
    have hu_eq : u = fun β => (toRealVec n y β : ℂ) := by
      ext β
      simp only [y, LinearEquiv.apply_symm_apply]
      have him : (u β).im = 0 := Complex.conj_eq_iff_im.mp (congrFun hus β)
      apply Complex.ext <;> simp [him]
    have hty : theta0 y (A y) = theta0 x x := by
      rw [← souriauZ_mulVec_ofReal A y, ← hu_eq, hZu]
    have hAy : A y = y := (theta0_eq_real_iff y (A y)).mp (by rw [hty, star_theta0_diag])
    have hyx : y = x := by
      apply (toRealVec n).injective
      ext α
      have hα := congrFun hty α
      rw [hAy, theta0_diag, theta0_diag] at hα
      have hr := congrArg Complex.re hα
      simp only [Complex.ofReal_re] at hr
      linarith
    rw [← hyx, hAy]
  · intro hAx
    have h := souriauW_mulVec_star_theta0 hA x
    rwa [hAx, star_theta0_diag] at h

theorem souriauW_fixed_star {n : ℕ} {A : CZ.Mat n} (hA : CZ.symplectic A)
    {v : Idx n → ℂ} (hv : (souriauW A).mulVec v = v) :
    (souriauW A).mulVec (star v) = star v := by
  have h1 : ((souriauW A).map star).mulVec (star v) = star v := by
    have h := congrArg star hv
    have hlhs : star ((souriauW A).mulVec v) = ((souriauW A).map star).mulVec (star v) := by
      ext α
      simp only [Pi.star_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, star_sum,
        star_mul', mul_comm]
    rwa [hlhs] at h
  rw [souriauW_map_star hA] at h1
  have h2 := congrArg ((souriauW A).mulVec) h1
  rw [Matrix.mulVec_mulVec, souriauW_mul_conjTranspose hA, Matrix.one_mulVec] at h2
  exact h2.symm

theorem souriauW_fixed_iff {n : ℕ} {A : CZ.Mat n} (hA : CZ.symplectic A) (v : Idx n → ℂ) :
    (souriauW A).mulVec v = v ↔
      ∃ x y : CZ.V n, A x = x ∧ A y = y ∧ v = theta0 x x + Complex.I • theta0 y y := by
  constructor
  · intro hv
    have hvs := souriauW_fixed_star hA hv
    let vr : Idx n → ℂ := (2⁻¹ : ℂ) • (v + star v)
    let vi : Idx n → ℂ := (-(2⁻¹ : ℂ) * Complex.I) • (v - star v)
    have hvr_fix : (souriauW A).mulVec vr = vr := by
      simp only [vr, Matrix.mulVec_smul, Matrix.mulVec_add, hv, hvs]
    have hvi_fix : (souriauW A).mulVec vi = vi := by
      simp only [vi, Matrix.mulVec_smul, Matrix.mulVec_sub, hv, hvs]
    let x : CZ.V n := (toRealVec n).symm (fun α => (2⁻¹ : ℝ) * (v α).re)
    let y : CZ.V n := (toRealVec n).symm (fun α => (2⁻¹ : ℝ) * (v α).im)
    have htx : theta0 x x = vr := by
      ext α
      rw [theta0_diag]
      simp only [x, LinearEquiv.apply_symm_apply, vr, Pi.smul_apply, Pi.add_apply, Pi.star_apply,
        smul_eq_mul, Complex.star_def]
      apply Complex.ext
      · simp; ring
      · simp
    have hty : theta0 y y = vi := by
      ext α
      rw [theta0_diag]
      simp only [y, LinearEquiv.apply_symm_apply, vi, Pi.smul_apply, Pi.sub_apply, Pi.star_apply,
        smul_eq_mul, Complex.star_def]
      apply Complex.ext
      · simp; ring
      · simp
    refine ⟨x, y, (souriauW_mulVec_diag_iff hA x).mp (htx ▸ hvr_fix),
      (souriauW_mulVec_diag_iff hA y).mp (hty ▸ hvi_fix), ?_⟩
    rw [htx, hty]
    ext α
    simp only [vr, vi, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.star_apply, smul_eq_mul]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (2⁻¹ * (v α - star (v α))) * hI
  · rintro ⟨x, y, hAx, hAy, rfl⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul,
      (souriauW_mulVec_diag_iff hA x).mpr hAx, (souriauW_mulVec_diag_iff hA y).mpr hAy]

theorem souriauW_one_sub_isUnit_iff {n : ℕ} {A : CZ.Mat n} (hA : CZ.symplectic A) :
    IsUnit (1 - souriauW A).det ↔ ¬ CZ.crossing (fun _ => A) 0 := by
  rw [isUnit_iff_ne_zero]
  constructor
  · rintro hdet ⟨x, hx0, hAx⟩
    apply hdet
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨theta0 x x, ?_, ?_⟩
    · intro h0
      apply hx0
      apply (toRealVec n).injective
      ext α
      have hα := congrArg Complex.re (congrFun h0 α)
      rw [theta0_diag] at hα
      simp only [Complex.ofReal_re, Pi.zero_apply, Complex.zero_re] at hα
      rw [map_zero, Pi.zero_apply]
      linarith
    · rw [Matrix.sub_mulVec, Matrix.one_mulVec, (souriauW_mulVec_diag_iff hA x).mpr hAx, sub_self]
  · intro hno hdet
    obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hMv
    obtain ⟨x, y, hAx, hAy, rfl⟩ := (souriauW_fixed_iff hA v).mp hMv.symm
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · apply hv0
        rw [hx, hy]
        ext α
        simp [theta0_diag]
      · exact hno ⟨y, hy, hAy⟩
    · exact hno ⟨x, hx, hAx⟩

/-! ### Continuity and entrywise derivative of `souriauW` along paths -/

theorem continuousOn_souriauZ {X : Type*} [TopologicalSpace X] {n : ℕ}
    {A : X → CZ.Mat n} {s : Set X}
    (hA : ∀ v, ContinuousOn (fun x => A x v) s) :
    ContinuousOn (fun x => souriauZ (A x)) s := by
  rw [continuousOn_pi]
  intro α
  rw [continuousOn_pi]
  intro β
  cases α with
  | inl i =>
    exact continuousOn_const.add ((continuous_apply i).comp_continuousOn (hA (stdBasisVec n β)))
  | inr i =>
    exact continuousOn_const.mul
      (continuousOn_const.sub ((continuous_apply i).comp_continuousOn (hA (stdBasisVec n β))))

theorem continuousOn_souriauW {X : Type*} [TopologicalSpace X] {n : ℕ}
    {A : X → CZ.Mat n} {s : Set X}
    (hA : ∀ v, ContinuousOn (fun x => A x v) s)
    (hsymp : ∀ x ∈ s, CZ.symplectic (A x)) :
    ContinuousOn (fun x => souriauW (A x)) s := by
  have hZ : ContinuousOn (fun x => souriauZ (A x)) s := continuousOn_souriauZ hA
  have hZc : ContinuousOn (fun x => (souriauZ (A x)).map star) s := by
    rw [continuousOn_pi]; intro α; rw [continuousOn_pi]; intro β
    exact Complex.continuous_conj.comp_continuousOn
      (((continuous_apply β).comp (continuous_apply (π := fun _ : Idx n => Idx n → ℂ) α)).comp_continuousOn hZ)
  have hinv : ContinuousOn (fun x => ((souriauZ (A x)).map star)⁻¹) s := by
    intro x hx
    exact ContinuousAt.comp_continuousWithinAt (g := fun M : Matrix (Idx n) (Idx n) ℂ => M⁻¹)
      (continuousAt_matrix_inv (𝕜 := ℂ) _ (souriauZ_conj_isUnit (hsymp x hx))) (hZc x hx)
  exact hZ.mul hinv

theorem hasDerivAt_souriauZ {n : ℕ} {A : ℝ → CZ.Mat n}
    (hA : ∀ v, ContDiff ℝ 1 (fun t => A t v)) (t : ℝ) (α β : Idx n) :
    HasDerivAt (fun s => souriauZ (A s) α β)
      (theta0 0 (deriv (fun s => A s (stdBasisVec n β)) t) α) t := by
  have hd : HasDerivAt (fun s => A s (stdBasisVec n β))
      (deriv (fun s => A s (stdBasisVec n β)) t) t :=
    ((hA (stdBasisVec n β)).differentiable le_rfl t).hasDerivAt
  cases α with
  | inl i =>
    have h1 := ((hasDerivAt_pi.mp hd) i).const_add (star (stdBasisVec n β i))
    simpa only [souriauZ, theta0_inl, Pi.zero_apply, star_zero, zero_add] using h1
  | inr i =>
    have h1 := (((hasDerivAt_pi.mp hd) i).const_sub (star (stdBasisVec n β i))).const_mul Complex.I
    simpa only [souriauZ, theta0_inr, Pi.zero_apply, star_zero, zero_sub, mul_neg] using h1

theorem differentiableAt_souriauW_entry {n : ℕ} {A : ℝ → CZ.Mat n}
    (hA : ∀ v, ContDiff ℝ 1 (fun t => A t v)) {t : ℝ} (hAt : CZ.symplectic (A t)) (α β : Idx n) :
    DifferentiableAt ℝ (fun s => souriauW (A s) α β) t := by
  have hZ : ∀ i j, DifferentiableAt ℝ (fun s => souriauZ (A s) i j) t := fun i j =>
    (hasDerivAt_souriauZ hA t i j).differentiableAt
  have hZc : ∀ i j, DifferentiableAt ℝ (fun s => ((souriauZ (A s)).map star) i j) t := fun i j =>
    Complex.conjCLE.differentiableAt.comp t (hZ i j)
  have hdet_poly : ∀ (f : ℝ → Matrix (Idx n) (Idx n) ℂ),
      (∀ i j, DifferentiableAt ℝ (fun s => f s i j) t) →
      DifferentiableAt ℝ (fun s => (f s).det) t := by
    intro f hf
    have hpoly : (fun s => (f s).det) =
        fun s => ∑ σ : Equiv.Perm (Idx n), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Idx n, f s (σ i) i := by
      ext s
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
    rw [hpoly]
    refine DifferentiableAt.sum fun σ _ => DifferentiableAt.const_mul ?_ _
    exact DifferentiableAt.finset_prod fun i _ => hf (σ i) i
  have hdet : DifferentiableAt ℝ (fun s => ((souriauZ (A s)).map star).det) t :=
    hdet_poly _ hZc
  have hadj : ∀ i j, DifferentiableAt ℝ (fun s => ((souriauZ (A s)).map star).adjugate i j) t := by
    intro i j
    have heq : (fun s => ((souriauZ (A s)).map star).adjugate i j) =
        fun s => (((souriauZ (A s)).map star).updateRow j (Pi.single i 1)).det := by
      ext s; exact Matrix.adjugate_apply _ i j
    rw [heq]
    refine hdet_poly _ fun a b => ?_
    by_cases ha : a = j
    · subst ha
      simp only [Matrix.updateRow_self]
      exact differentiableAt_const _
    · simp only [Matrix.updateRow_ne ha]
      exact hZc a b
  have hinv : ∀ i j, DifferentiableAt ℝ (fun s => ((souriauZ (A s)).map star)⁻¹ i j) t := by
    intro i j
    have heq : (fun s => ((souriauZ (A s)).map star)⁻¹ i j) =
        fun s => (((souriauZ (A s)).map star).det)⁻¹ * ((souriauZ (A s)).map star).adjugate i j := by
      ext s
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
      rfl
    rw [heq]
    exact (hdet.inv (isUnit_iff_ne_zero.mp (souriauZ_conj_isUnit hAt))).mul (hadj i j)
  have hmul : (fun s => souriauW (A s) α β) =
      fun s => ∑ γ : Idx n, souriauZ (A s) α γ * ((souriauZ (A s)).map star)⁻¹ γ β := by
    ext s; rfl
  rw [hmul]
  exact DifferentiableAt.sum fun γ _ => (hZ α γ).mul (hinv γ β)

/-- Entrywise derivative matrix of `s ↦ souriauW (A s)` at time `t`. -/
def souriauWDeriv {n : ℕ} (A : ℝ → CZ.Mat n) (t : ℝ) : Matrix (Idx n) (Idx n) ℂ :=
  fun α β => deriv (fun s => souriauW (A s) α β) t

/-- The Hermitian velocity generator `-i W(t)ᴴ W'(t)` of `souriauW ∘ A` at time `t`. -/
def souriauVel {n : ℕ} (A : ℝ → CZ.Mat n) (t : ℝ) : Matrix (Idx n) (Idx n) ℂ :=
  (-Complex.I) • ((souriauW (A t))ᴴ * souriauWDeriv A t)

theorem souriauVel_isHermitian {n : ℕ} {A : ℝ → CZ.Mat n}
    (hA : ∀ v, ContDiff ℝ 1 (fun t => A t v))
    (hsymp : ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (A t))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (souriauVel A t).IsHermitian := by
  have hd_entry : ∀ α β, HasDerivAt (fun s => souriauW (A s) α β)
      (souriauWDeriv A t α β) t := fun α β =>
    (differentiableAt_souriauW_entry hA (hsymp t ht) α β).hasDerivAt
  have hzero : (souriauWDeriv A t)ᴴ * souriauW (A t) +
      (souriauW (A t))ᴴ * souriauWDeriv A t = 0 := by
    ext α β
    have hconst : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ∑ γ : Idx n, star (souriauW (A s) γ α) * souriauW (A s) γ β =
          (1 : Matrix (Idx n) (Idx n) ℂ) α β := fun s hs =>
      congrFun (congrFun (souriauW_conjTranspose_mul (hsymp s hs)) α) β
    have hprod : HasDerivAt (fun s => ∑ γ : Idx n, star (souriauW (A s) γ α) * souriauW (A s) γ β)
        (∑ γ : Idx n, (star (souriauWDeriv A t γ α) * souriauW (A t) γ β +
          star (souriauW (A t) γ α) * souriauWDeriv A t γ β)) t := by
      refine HasDerivAt.sum fun γ _ => ?_
      have h1 : HasDerivAt (fun s => star (souriauW (A s) γ α))
          (star (souriauWDeriv A t γ α)) t :=
        Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hd_entry γ α)
      exact h1.mul (hd_entry γ β)
    have hdw := hprod.hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1)
    have hdw0 : HasDerivWithinAt (fun s => ∑ γ : Idx n, star (souriauW (A s) γ α) * souriauW (A s) γ β)
        0 (Set.Icc (0 : ℝ) 1) t :=
      (hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) ((1 : Matrix (Idx n) (Idx n) ℂ) α β)).congr
        hconst (hconst t ht)
    have hu : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) t :=
      uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1) t ht
    have heq := hu.eq_deriv _ hdw hdw0
    simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply,
      Finset.sum_add_distrib] using heq
  unfold souriauVel Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Complex.star_def, map_neg, Complex.conj_I, neg_neg,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hneg : (souriauWDeriv A t)ᴴ * souriauW (A t) =
      -((souriauW (A t))ᴴ * souriauWDeriv A t) :=
    eq_neg_of_add_eq_zero_left hzero
  rw [hneg, smul_neg, ← neg_smul]

/-- **Crossing-form derivative identity**: for `x ∈ ker (A t - id)` and `v = Θ₀(x, x)`,
`⟨v, (-i W(t)ᴴ W'(t)) v⟩ = 4 · CZ.std x (A'(t) x)`. -/
theorem souriauVel_quad_eq_four_std {n : ℕ} {A : ℝ → CZ.Mat n}
    (hA : ∀ v, ContDiff ℝ 1 (fun t => A t v))
    (hsymp : ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (A t))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {x : CZ.V n} (hAx : A t x = x) :
    dotProduct (star (theta0 x x)) ((souriauVel A t).mulVec (theta0 x x)) =
      (4 * CZ.std x (deriv (fun s => A s x) t) : ℂ) := by
  have hdW_entry : ∀ α β, HasDerivAt (fun s => souriauW (A s) α β)
      (souriauWDeriv A t α β) t := fun α β =>
    (differentiableAt_souriauW_entry hA (hsymp t ht) α β).hasDerivAt
  have hdA : HasDerivAt (fun s => A s x) (deriv (fun s => A s x) t) t :=
    ((hA x).differentiable le_rfl t).hasDerivAt
  let z : ℝ → Idx n → ℂ := fun s => theta0 x (A s x)
  let dz : Idx n → ℂ := theta0 0 (deriv (fun s => A s x) t)
  have hdz : ∀ α, HasDerivAt (fun s => z s α) (dz α) t := by
    intro α
    cases α with
    | inl i =>
      simpa only [z, dz, theta0_inl, Pi.zero_apply, star_zero, zero_add] using
        ((hasDerivAt_pi.mp hdA) i).const_add (star (x i))
    | inr i =>
      simpa only [z, dz, theta0_inr, Pi.zero_apply, star_zero, zero_sub, mul_neg] using
        (((hasDerivAt_pi.mp hdA) i).const_sub (star (x i))).const_mul Complex.I
  have hzt : z t = theta0 x x := by simp [z, hAx]
  have hsz : ∀ α, HasDerivAt (fun s => star (z s α)) (star (dz α)) t := fun α =>
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hdz α)
  have hdiff_eq : (souriauWDeriv A t).mulVec (theta0 x x) +
      (souriauW (A t)).mulVec (star dz) = dz := by
    ext α
    have h1 : HasDerivAt (fun s => (souriauW (A s)).mulVec (star (z s)) α)
        (((souriauWDeriv A t).mulVec (star (z t)) +
          (souriauW (A t)).mulVec (star dz)) α) t := by
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.star_apply, ← Finset.sum_add_distrib]
      refine HasDerivAt.sum fun β _ => ?_
      exact (hdW_entry α β).mul (hsz β)
    have h2 : HasDerivWithinAt (fun s => (souriauW (A s)).mulVec (star (z s)) α)
        (dz α) (Set.Icc (0 : ℝ) 1) t :=
      (hdz α).hasDerivWithinAt.congr
        (fun s hs => congrFun (souriauW_mulVec_star_theta0 (hsymp s hs) x) α)
        (congrFun (souriauW_mulVec_star_theta0 (hsymp t ht) x) α)
    have hu : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) t :=
      uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1) t ht
    have heq := hu.eq_deriv _ h1.hasDerivWithinAt h2
    rwa [hzt, star_theta0_diag] at heq
  set v := theta0 x x
  have hv_fix : (souriauW (A t)).mulVec v = v := (souriauW_mulVec_diag_iff (hsymp t ht) x).mpr hAx
  have hv_fixH : (souriauW (A t))ᴴ.mulVec v = v := by
    have h := congrArg ((souriauW (A t))ᴴ.mulVec) hv_fix
    rw [Matrix.mulVec_mulVec, souriauW_conjTranspose_mul (hsymp t ht), Matrix.one_mulVec] at h
    exact h.symm
  have h1 : dotProduct (star v) ((souriauW (A t)).mulVec (star dz)) =
      star (dotProduct (star v) dz) := by
    have hstarv : star v = v := star_theta0_diag x
    calc dotProduct (star v) ((souriauW (A t)).mulVec (star dz))
        = dotProduct (Matrix.vecMul (star v) (souriauW (A t))) (star dz) :=
          Matrix.dotProduct_mulVec (star v) (souriauW (A t)) (star dz)
      _ = dotProduct ((souriauW (A t))ᵀ.mulVec (star v)) (star dz) := by
          rw [Matrix.mulVec_transpose]
      _ = dotProduct ((souriauW (A t)).mulVec v) (star dz) := by
          rw [souriauW_transpose (hsymp t ht), hstarv]
      _ = dotProduct v (star dz) := by rw [hv_fix]
      _ = star (dotProduct (star v) dz) := by
          unfold dotProduct
          rw [star_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          simp only [Pi.star_apply, star_mul', star_star, mul_comm]
  have hW'v : dotProduct (star v) ((souriauWDeriv A t).mulVec v) =
      (2 * Complex.I) * ((dotProduct (star v) dz).im : ℂ) := by
    have h := congrArg (dotProduct (star v)) hdiff_eq
    rw [dotProduct_add, h1] at h
    have hsub : dotProduct (star v) ((souriauWDeriv A t).mulVec v) =
        dotProduct (star v) dz - star (dotProduct (star v) dz) := eq_sub_of_add_eq h
    rw [hsub, Complex.star_def, Complex.sub_conj]
    push_cast
    ring
  have him : (dotProduct (star v) dz).im = 2 * CZ.std x (deriv (fun s => A s x) t) := by
    have h := im_dotProduct_star_theta0 x x 0 (deriv (fun s => A s x) t)
    have h0 : CZ.std x 0 = 0 := by simp [CZ.std]
    simpa only [v, dz, h0, sub_zero] using h
  have hvel : dotProduct (star v) ((souriauVel A t).mulVec v) =
      (-Complex.I) * dotProduct (star v) ((souriauWDeriv A t).mulVec v) := by
    unfold souriauVel
    rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec]
    congr 1
    calc dotProduct (star v) ((souriauW (A t))ᴴ.mulVec ((souriauWDeriv A t).mulVec v))
        = dotProduct (Matrix.vecMul (star v) (souriauW (A t))ᴴ)
            ((souriauWDeriv A t).mulVec v) :=
          Matrix.dotProduct_mulVec _ _ _
      _ = dotProduct (((souriauW (A t))ᴴ)ᵀ.mulVec (star v))
            ((souriauWDeriv A t).mulVec v) := by
          rw [Matrix.mulVec_transpose]
      _ = dotProduct (star v) ((souriauWDeriv A t).mulVec v) := by
          have hHT : ((souriauW (A t))ᴴ)ᵀ = (souriauW (A t))ᴴ := by
            ext α β
            have h := congrFun (congrFun (souriauW_transpose (hsymp t ht)) β) α
            simpa only [Matrix.transpose_apply, Matrix.conjTranspose_apply] using congrArg star h
          rw [hHT, star_theta0_diag, hv_fixH]
  rw [hvel, hW'v, him]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  push_cast
  linear_combination (-4 * (CZ.std x (deriv (fun s => A s x) t) : ℂ)) * hI

/-! ### Unitary conjugation and determinant formula `det (W U) = (det_ℂ U)²` -/

/-- Complexification of the real matrix of a unitary map `U : CZ.V n ≃ₗ[ℂ] CZ.V n`. -/
def unitaryRealMatC {n : ℕ} (U : CZ.V n ≃ₗ[ℂ] CZ.V n) : Matrix (Idx n) (Idx n) ℂ :=
  (toRealMat (U.toLinearMap.restrictScalars ℝ)).map (algebraMap ℝ ℂ)

theorem unitaryRealMatC_mulVec_theta0 {n : ℕ} (U : CZ.V n ≃ₗ[ℂ] CZ.V n) (x y : CZ.V n) :
    (unitaryRealMatC U).mulVec (theta0 x y) = theta0 (U x) (U y) := by
  have hreal : ∀ z : CZ.V n,
      (unitaryRealMatC U).mulVec (fun α => (toRealVec n z α : ℂ)) =
        fun α => (toRealVec n (U z) α : ℂ) := by
    intro z
    ext α
    have h := congrFun (toRealMat_mulVec (U.toLinearMap.restrictScalars ℝ) z) α
    have hc := congrArg (algebraMap ℝ ℂ) h
    simpa only [unitaryRealMatC, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum,
      map_mul, Complex.coe_algebraMap] using hc
  have hdecomp : ∀ x y : CZ.V n,
      theta0 x y =
        (fun α => (toRealVec n (x + y) α : ℂ)) -
          Complex.I • (fun α => (toRealVec n (stdJ n (y - x)) α : ℂ)) := by
    intro x y
    ext α
    cases α with
    | inl i =>
      simp only [theta0_inl, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, toRealVec,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl,
        stdJ_apply, Pi.add_apply, Complex.star_def]
      apply Complex.ext
      · simp
      · simp; ring
    | inr i =>
      simp only [theta0_inr, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, toRealVec,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr,
        stdJ_apply, Pi.add_apply, Complex.star_def]
      apply Complex.ext
      · simp; ring
      · simp
  rw [hdecomp x y, hdecomp (U x) (U y), Matrix.mulVec_sub, Matrix.mulVec_smul,
    hreal (x + y), hreal (stdJ n (y - x)), map_add]
  congr 2
  have hJU : U (stdJ n (y - x)) = stdJ n (U y - U x) := by
    simp only [stdJ_apply, map_smul, map_sub]
  rw [hJU]

theorem unitaryRealMatC_mem_unitaryGroup {n : ℕ} (U : CZ.V n ≃ₗ[ℂ] CZ.V n)
    (hU : CZ.symplectic (U.toLinearMap.restrictScalars ℝ)) :
    unitaryRealMatC U ∈ Matrix.unitaryGroup (Idx n) ℂ := by
  have hO : (toRealMat (U.toLinearMap.restrictScalars ℝ))ᵀ *
      toRealMat (U.toLinearMap.restrictScalars ℝ) = 1 := by
    ext α β
    have h := unitary_preserves_realInner U hU (stdBasisVec n α) (stdBasisVec n β)
    rw [realInner_eq_dotProduct_toRealVec, realInner_eq_dotProduct_toRealVec] at h
    have h1 : dotProduct (toRealVec n (U (stdBasisVec n α))) (toRealVec n (U (stdBasisVec n β))) =
        ((toRealMat (U.toLinearMap.restrictScalars ℝ))ᵀ *
          toRealMat (U.toLinearMap.restrictScalars ℝ)) α β := rfl
    have h2 : dotProduct (toRealVec n (stdBasisVec n α)) (toRealVec n (stdBasisVec n β)) =
        (1 : Matrix (Idx n) (Idx n) ℝ) α β := by
      simp only [stdBasisVec, LinearEquiv.apply_symm_apply, dotProduct_single, mul_one,
        Pi.single_apply, Matrix.one_apply]
      by_cases hab : α = β
      · subst hab; simp
      · simp [hab, Ne.symm hab]
    rw [← h1, ← h2]
    exact h
  have hH : (unitaryRealMatC U)ᴴ * unitaryRealMatC U = 1 := by
    ext α β
    have h := congrArg (algebraMap ℝ ℂ) (congrFun (congrFun hO α) β)
    simp only [unitaryRealMatC, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.transpose_apply, Matrix.map_apply, map_sum, map_mul, Complex.coe_algebraMap,
      Complex.star_def, Complex.conj_ofReal, Matrix.one_apply] at h ⊢
    by_cases hab : α = β
    · subst hab; simpa using h
    · simpa [hab] using h
  exact ⟨hH, Matrix.mul_eq_one_comm.mp hH⟩

theorem souriauW_conj_unitary {n : ℕ} (U : CZ.V n ≃ₗ[ℂ] CZ.V n)
    (hU : CZ.symplectic (U.toLinearMap.restrictScalars ℝ))
    {A : CZ.Mat n} (hA : CZ.symplectic A) :
    souriauW (((U.toLinearMap.restrictScalars ℝ).comp A).comp
        (U.symm.toLinearMap.restrictScalars ℝ)) =
      unitaryRealMatC U * souriauW A * (unitaryRealMatC U)ᴴ := by
  let O := unitaryRealMatC U
  have hOmem := unitaryRealMatC_mem_unitaryGroup U hU
  have hOH : Oᴴ * O = 1 := hOmem.1
  have hHO : O * Oᴴ = 1 := hOmem.2
  have hOstar : O.map star = O := by
    ext α β; simp [O, unitaryRealMatC, Complex.star_def]
  have hZ : souriauZ (((U.toLinearMap.restrictScalars ℝ).comp A).comp
      (U.symm.toLinearMap.restrictScalars ℝ)) = O * souriauZ A * Oᴴ := by
    have h1 : ∀ β, (souriauZ (((U.toLinearMap.restrictScalars ℝ).comp A).comp
        (U.symm.toLinearMap.restrictScalars ℝ))).mulVec (Pi.single β 1) =
        (O * souriauZ A * Oᴴ).mulVec (Pi.single β 1) := by
      intro β
      have hlhs : (souriauZ (((U.toLinearMap.restrictScalars ℝ).comp A).comp
          (U.symm.toLinearMap.restrictScalars ℝ))).mulVec (Pi.single β 1) =
          theta0 (stdBasisVec n β) (U (A (U.symm (stdBasisVec n β)))) := by
        ext α; simp [Matrix.mulVec_single, souriauZ]
      have hUinv : Oᴴ.mulVec (Pi.single β 1) =
          fun γ => (toRealVec n (U.symm (stdBasisVec n β)) γ : ℂ) := by
        have h2 : O.mulVec (fun γ => (toRealVec n (U.symm (stdBasisVec n β)) γ : ℂ)) =
            Pi.single β 1 := by
          ext α
          have h := congrFun (toRealMat_mulVec (U.toLinearMap.restrictScalars ℝ)
            (U.symm (stdBasisVec n β))) α
          have h3 : (U.toLinearMap.restrictScalars ℝ) (U.symm (stdBasisVec n β)) =
              stdBasisVec n β := U.apply_symm_apply _
          rw [h3, stdBasisVec, LinearEquiv.apply_symm_apply] at h
          have hc := congrArg (algebraMap ℝ ℂ) h
          simp only [O, unitaryRealMatC, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum,
            map_mul, Complex.coe_algebraMap, Pi.single_apply] at hc ⊢
          by_cases hab : α = β
          · subst hab; simpa [stdBasisVec] using hc
          · simpa [hab, stdBasisVec] using hc
        have h3 := congrArg (Oᴴ.mulVec) h2
        rw [Matrix.mulVec_mulVec, hOH, Matrix.one_mulVec] at h3
        exact h3.symm
      rw [hlhs, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUinv, souriauZ_mulVec_ofReal,
        unitaryRealMatC_mulVec_theta0, U.apply_symm_apply]
    ext α β
    have := congrFun (h1 β) α
    simpa only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.transpose_apply] using this
  have hZc : (souriauZ (((U.toLinearMap.restrictScalars ℝ).comp A).comp
      (U.symm.toLinearMap.restrictScalars ℝ))).map star = O * ((souriauZ A).map star) * Oᴴ := by
    rw [hZ]
    have hmap_mul : ∀ M₁ M₂ : Matrix (Idx n) (Idx n) ℂ,
        (M₁ * M₂).map star = M₁.map star * M₂.map star := fun M₁ M₂ => by
      ext α β; simp [Matrix.mul_apply, star_sum, star_mul', mul_comm]
    have hOHstar : Oᴴ.map star = Oᴴ := by
      ext α β
      have h := congrFun (congrFun hOstar β) α
      simp only [Matrix.map_apply, Matrix.conjTranspose_apply, star_star] at h ⊢
      exact h.symm
    rw [hmap_mul, hmap_mul, hOstar, hOHstar]
  have hZcinv : ((souriauZ (((U.toLinearMap.restrictScalars ℝ).comp A).comp
      (U.symm.toLinearMap.restrictScalars ℝ))).map star)⁻¹ =
      O * ((souriauZ A).map star)⁻¹ * Oᴴ := by
    rw [hZc]
    apply Matrix.inv_eq_right_inv
    calc (O * (souriauZ A).map star * Oᴴ) * (O * ((souriauZ A).map star)⁻¹ * Oᴴ)
        = O * ((souriauZ A).map star * (Oᴴ * O) * ((souriauZ A).map star)⁻¹) * Oᴴ := by
          simp only [Matrix.mul_assoc]
      _ = O * ((souriauZ A).map star * ((souriauZ A).map star)⁻¹) * Oᴴ := by
          rw [hOH, Matrix.mul_one]
      _ = O * Oᴴ := by
          rw [Matrix.mul_nonsing_inv _ (souriauZ_conj_isUnit hA), Matrix.mul_one]
      _ = 1 := hHO
  unfold souriauW
  rw [hZcinv, hZ]
  calc (O * souriauZ A * Oᴴ) * (O * ((souriauZ A).map star)⁻¹ * Oᴴ)
      = O * (souriauZ A * (Oᴴ * O) * ((souriauZ A).map star)⁻¹) * Oᴴ := by
        simp only [Matrix.mul_assoc]
    _ = O * (souriauZ A * ((souriauZ A).map star)⁻¹) * Oᴴ := by
        rw [hOH, Matrix.mul_one]

/-- **Unitary determinant square identity**: for unitary `U : V n ≃ₗ[ℂ] V n`,
`det (souriauW U) = (det_ℂ U) ^ 2`. -/
theorem det_souriauW_unitary {n : ℕ} (U : CZ.V n ≃ₗ[ℂ] CZ.V n)
    (hU : CZ.symplectic (U.toLinearMap.restrictScalars ℝ)) :
    (souriauW (U.toLinearMap.restrictScalars ℝ)).det = (LinearMap.det U.toLinearMap) ^ 2 := by
  let Umat : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix' U.toLinearMap
  have hUdet : Umat.det = LinearMap.det U.toLinearMap := LinearMap.det_toMatrix' U.toLinearMap
  let P : Matrix (Idx n) (Idx n) ℂ :=
    Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 1 (Complex.I • 1) ((-Complex.I) • 1)
  let Q : Matrix (Idx n) (Idx n) ℂ :=
    Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) ((-Complex.I) • 1) 1 (Complex.I • 1)
  let D : Matrix (Idx n) (Idx n) ℂ :=
    Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 0 Umat
  have hZ : souriauZ (U.toLinearMap.restrictScalars ℝ) = P * D * Q := by
    have hUcol : ∀ j i : Fin n, U (Pi.single j (1 : ℂ)) i = Umat i j := by
      intro j i
      simp only [Umat, LinearMap.toMatrix'_apply, Pi.basisFun_apply]
      exact congrFun (congrArg U (by ext k; simp [Pi.single_apply])) i
    have hUcolI : ∀ j i : Fin n, U (Pi.single j Complex.I) i = Complex.I * Umat i j := by
      intro j i
      have h1 : (Pi.single j Complex.I : CZ.V n) = Complex.I • (Pi.single j (1 : ℂ) : CZ.V n) := by
        ext k; by_cases hk : k = j
        · subst hk; simp
        · simp [Pi.single_eq_of_ne hk]
      rw [h1, map_smul, Pi.smul_apply, smul_eq_mul, hUcol]
    ext α β
    simp only [P, D, Q, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul]
    cases α with
    | inl i =>
      cases β with
      | inl j =>
        simp only [souriauZ, theta0_inl, stdBasisVec_inl, LinearMap.restrictScalars_apply,
          LinearEquiv.coe_coe, hUcol, Matrix.fromBlocks_apply₁₁, Matrix.add_apply,
          Matrix.one_apply, Pi.single_apply]
        by_cases h : i = j <;> simp [h]
      | inr j =>
        simp only [souriauZ, theta0_inl, stdBasisVec_inr, LinearMap.restrictScalars_apply,
          LinearEquiv.coe_coe, hUcolI, Matrix.fromBlocks_apply₁₂, Matrix.add_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Pi.single_apply]
        by_cases h : i = j <;> simp [h, Complex.star_def]
    | inr i =>
      cases β with
      | inl j =>
        simp only [souriauZ, theta0_inr, stdBasisVec_inl, LinearMap.restrictScalars_apply,
          LinearEquiv.coe_coe, hUcol, Matrix.fromBlocks_apply₂₁, Matrix.add_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Pi.single_apply]
        by_cases h : i = j
        · subst h; simp; ring
        · simp [h]
      | inr j =>
        simp only [souriauZ, theta0_inr, stdBasisVec_inr, LinearMap.restrictScalars_apply,
          LinearEquiv.coe_coe, hUcolI, Matrix.fromBlocks_apply₂₂, Matrix.add_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Pi.single_apply]
        have hI : Complex.I ^ 2 = -1 := Complex.I_sq
        by_cases h : i = j
        · subst h; simp only [↓reduceIte, Complex.star_def, Complex.conj_I, mul_one, mul_neg]
          ring
        · simp only [h, ↓reduceIte, map_zero, zero_sub, mul_neg, mul_zero, zero_add,
            star_zero]
          ring
  have hPQ : P * Q = (2 : ℂ) • 1 := by
    ext α β
    simp only [P, Q, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    cases α with
    | inl i =>
      cases β with
      | inl j =>
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.one_apply,
          Sum.inl.injEq]
        by_cases h : i = j
        · subst h; simp; ring
        · simp [h]
      | inr j =>
        simp only [Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, reduceCtorEq, ↓reduceIte, mul_zero]
        by_cases h : i = j <;> simp [h]
    | inr i =>
      cases β with
      | inl j =>
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, reduceCtorEq, ↓reduceIte, mul_zero]
        by_cases h : i = j <;> simp [h]
      | inr j =>
        simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, Sum.inr.injEq]
        have hI : Complex.I ^ 2 = -1 := Complex.I_sq
        by_cases h : i = j
        · subst h; simp only [↓reduceIte, mul_one, neg_mul, mul_neg]
          linear_combination (-2 : ℂ) * hI
        · simp [h]
  have hdetPQ : P.det * Q.det = (2 : ℂ) ^ Fintype.card (Idx n) := by
    rw [← Matrix.det_mul, hPQ, Matrix.det_smul, Matrix.det_one, mul_one]
  have hdetZ : (souriauZ (U.toLinearMap.restrictScalars ℝ)).det =
      (2 : ℂ) ^ Fintype.card (Idx n) * Umat.det := by
    rw [hZ, Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
      one_mul]
    calc P.det * Umat.det * Q.det = (P.det * Q.det) * Umat.det := by ring
      _ = (2 : ℂ) ^ Fintype.card (Idx n) * Umat.det := by rw [hdetPQ]
  have hdetZc : ((souriauZ (U.toLinearMap.restrictScalars ℝ)).map star).det =
      (2 : ℂ) ^ Fintype.card (Idx n) * star Umat.det := by
    have h1 : ((souriauZ (U.toLinearMap.restrictScalars ℝ)).map star).det =
        star (souriauZ (U.toLinearMap.restrictScalars ℝ)).det := by
      simpa only [Complex.star_def] using
        (RingHom.map_det (starRingEnd ℂ) (souriauZ (U.toLinearMap.restrictScalars ℝ))).symm
    rw [h1, hdetZ, star_mul', star_pow]
    simp only [Complex.star_def, map_ofNat, mul_comm]
  have hUmat_unitary : Umatᴴ * Umat = 1 := by
    ext i j
    have h := unitary_preserves_l2Inner U hU (Pi.single i (1 : ℂ)) (Pi.single j (1 : ℂ))
    have hlhs : l2Inner (U (Pi.single i 1)) (U (Pi.single j 1)) = (Umatᴴ * Umat) i j := by
      unfold l2Inner
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Umat, LinearMap.toMatrix'_apply,
        Pi.basisFun_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hcol : ∀ m : Fin n, U (Pi.single m (1 : ℂ)) k =
          U (fun j' => if j' = m then 1 else 0) k := fun m =>
        congrFun (congrArg U (by ext r; simp [Pi.single_apply])) k
      rw [hcol i, hcol j]
      rfl
    have hrhs : l2Inner (Pi.single i (1 : ℂ)) (Pi.single j (1 : ℂ)) =
        (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
      unfold l2Inner
      simp only [Pi.single_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        simp [Finset.sum_ite_eq']
      · simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hki : k = i
        · subst hki; simp [hij]
        · simp [hki]
    rw [← hlhs, ← hrhs]
    exact h
  have hdet_mul_star : star Umat.det * Umat.det = 1 := by
    have h := congrArg Matrix.det hUmat_unitary
    rwa [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h
  have h2ne : ((2 : ℂ) ^ Fintype.card (Idx n)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hdetW : (souriauW (U.toLinearMap.restrictScalars ℝ)).det =
      (souriauZ (U.toLinearMap.restrictScalars ℝ)).det *
        (((souriauZ (U.toLinearMap.restrictScalars ℝ)).map star).det)⁻¹ := by
    unfold souriauW
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  rw [hdetW, hdetZ, hdetZc, ← hUdet]
  have hstar_inv : (star Umat.det)⁻¹ = Umat.det := by
    apply inv_eq_of_mul_eq_one_right
    exact hdet_mul_star
  rw [mul_inv, hstar_inv]
  field_simp [h2ne]
  ring

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZLinear
end
