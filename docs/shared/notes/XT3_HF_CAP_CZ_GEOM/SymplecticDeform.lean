import ImplicitAtlas.Specs.Full.HF.CappedGeometrySplit

/-!
# Symplectic polar decomposition and frame independence of the Conley–Zehnder index

Pardon, arXiv:1309.2370v6, Definition 10.2.3(ii) & §10.5 (pp. 103, 106).
1. Any unitary (i.e. `ℂ`-linear symplectic) automorphism of `CZ.V n = Fin n → ℂ` has
   complex determinant of unit modulus.
2. Any symplectic automorphism `M₀ ∈ Sp(2n, ℝ)` admits a continuous path in `Sp(2n, ℝ)` to a
   unitary automorphism `U₀ ∈ U(n)` via the spectral polar decomposition `P_s = M₀ (M₀ᵀ M₀)^{-s/2}`.
3. Combined with radial contraction on `CappingDisk` and `CZLinearAll`, any two continuous
   symplectic frames over the same capping disk yield the same Conley–Zehnder index.
-/

noncomputable section

open scoped Classical Topology RealInnerProductSpace
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZGeom

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.CappedGeometrySplit

section SymplecticDeform

/-- Any `ℂ`-linear symplectic automorphism `U` of `CZ.V n = Fin n → ℂ` preserves the standard
Hermitian inner product and has `‖det_ℂ U‖ = 1`. -/
theorem norm_det_unitary {n : ℕ} (U : CZ.V n ≃ₗ[ℂ] CZ.V n)
    (hsymp : CZ.symplectic (U.toLinearMap.restrictScalars ℝ)) :
    ‖LinearMap.det U.toLinearMap‖ = 1 := by
  -- Standard Hermitian form on `Fin n → ℂ`: `∑ i, star (v i) * w i`
  have hherm : ∀ v w : CZ.V n, ∑ i : Fin n, star (U v i) * U w i = ∑ i : Fin n, star (v i) * w i := by
    intro v w
    have him : ∀ a b : CZ.V n, (∑ i : Fin n, star (a i) * b i).im = CZ.std a b := by
      intro a b
      rw [Complex.im_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have hre : ∀ a b : CZ.V n, (∑ i : Fin n, star (a i) * b i).re = CZ.std a (Complex.I • b) := by
      intro a b
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Pi.smul_apply, smul_eq_mul, Complex.I_re, Complex.I_im]
      ring
    apply Complex.ext
    · rw [hre, hre, ← U.map_smul]
      exact hsymp v (Complex.I • w)
    · rw [him, him]
      exact hsymp v w
  set M : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix' U.toLinearMap
  have hMmul : M.conjTranspose * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 := hherm (Pi.single i 1) (Pi.single j 1)
    have hrhs : (∑ k : Fin n, star ((Pi.single i (1 : ℂ) : CZ.V n) k) *
        (Pi.single j (1 : ℂ) : CZ.V n) k) = if i = j then 1 else 0 := by
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Pi.single_eq_of_ne hij]
      · intro k _ hki
        simp [Pi.single_eq_of_ne hki]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hrhs] at h1
    have hlhs : ∑ k : Fin n, M.conjTranspose i k * M k j =
        ∑ k : Fin n, star (U (Pi.single i 1) k) * U (Pi.single j 1) k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.conjTranspose_apply, M, LinearMap.toMatrix'_apply]
      rfl
    exact hlhs.trans h1
  have hdet_mul : star (M.det) * M.det = 1 := by
    have h1 := congrArg Matrix.det hMmul
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h1
    exact h1
  have hdet_eq : M.det = LinearMap.det U.toLinearMap := LinearMap.det_toMatrix' U.toLinearMap
  rw [hdet_eq] at hdet_mul
  have hnorm_sq : ‖LinearMap.det U.toLinearMap‖ ^ 2 = 1 := by
    have h1 := congrArg Complex.re hdet_mul
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re,
      neg_mul, sub_neg_eq_add] at h1
    rw [Complex.sq_norm, Complex.normSq_apply]
    exact h1
  nlinarith [norm_nonneg (LinearMap.det U.toLinearMap)]

/-- Continuity of the pointwise inverse of a continuous family of linear equivalences on `CZ.V n`. -/
theorem continuous_linearEquiv_symm {P : Type} [TopologicalSpace P] {n : ℕ}
    (M : P → (CZ.V n ≃ₗ[ℝ] CZ.V n))
    (hM : ∀ v, Continuous (fun p => M p v)) (v : CZ.V n) :
    Continuous (fun p => (M p).symm v) := by
  let f : P → (CZ.V n →L[ℝ] CZ.V n) := fun p => (M p).toLinearMap.toContinuousLinearMap
  have hf : Continuous f := by
    refine continuous_clm_apply.mpr fun w => hM w
  have hunit : ∀ p, IsUnit (f p) := fun p => by
    refine (ContinuousLinearMap.isUnit_iff_bijective).mpr (M p).bijective
  have hinv_cont : Continuous (fun p => Ring.inverse (f p)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (NormedRing.continuousAt_ringInverse (hunit p)).comp hf.continuousAt
  have heq : (fun p => (M p).symm v) = fun p => Ring.inverse (f p) v := by
    funext p
    have h1 : Ring.inverse (f p) * f p = 1 := Ring.inverse_mul_cancel (f p) (hunit p)
    have h2 := congrArg (fun T : CZ.V n →L[ℝ] CZ.V n => T ((M p).symm v)) h1
    change Ring.inverse (f p) (M p ((M p).symm v)) = (M p).symm v at h2
    rw [(M p).apply_symm_apply] at h2
    exact h2.symm
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ (CZ.V n) v).continuous.comp hinv_cont

/-! ### Spectral polar decomposition in `Sp(2n, ℝ)` -/

private abbrev RealE (n : ℕ) := EuclideanSpace ℝ (Fin n ⊕ Fin n)

/-- Canonical `ℝ`-linear equivalence `CZ.V n ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
private def toRealE (n : ℕ) : CZ.V n ≃ₗ[ℝ] RealE n where
  toFun v := (WithLp.equiv 2 (Fin n ⊕ Fin n → ℝ)).symm
    (Sum.elim (fun i => (v i).re) (fun i => (v i).im))
  invFun w := fun i => ⟨w (Sum.inl i), w (Sum.inr i)⟩
  map_add' v w := by
    ext x; cases x <;> simp [WithLp.equiv_symm_pi_apply]
  map_smul' c v := by
    ext x; cases x <;> simp [WithLp.equiv_symm_pi_apply]
  left_inv v := by
    funext i; apply Complex.ext <;> simp [WithLp.equiv_symm_pi_apply]
  right_inv w := by
    ext x; cases x <;> simp [WithLp.equiv_symm_pi_apply]

/-- Standard complex structure `J_std` on `RealE n` corresponding to multiplication by `i`. -/
private def Jstd (n : ℕ) : RealE n →ₗ[ℝ] RealE n :=
  { toFun := fun w => (WithLp.equiv 2 (Fin n ⊕ Fin n → ℝ)).symm
      (Sum.elim (fun i => -w (Sum.inr i)) (fun i => w (Sum.inl i)))
    map_add' := fun u v => by
      ext x; cases x <;> simp [WithLp.equiv_symm_pi_apply, neg_add]
    map_smul' := fun c u => by
      ext x; cases x <;> simp [WithLp.equiv_symm_pi_apply] }

private theorem Jstd_toRealE {n : ℕ} (v : CZ.V n) :
    Jstd n (toRealE n v) = toRealE n (Complex.I • v) := by
  ext x
  cases x <;> simp [Jstd, toRealE, WithLp.equiv_symm_pi_apply]

private theorem Jstd_sq {n : ℕ} (w : RealE n) : Jstd n (Jstd n w) = -w := by
  ext x
  cases x <;> simp [Jstd, WithLp.equiv_symm_pi_apply]

private theorem inner_Jstd_eq_std {n : ℕ} (v w : CZ.V n) :
    ⟪Jstd n (toRealE n v), toRealE n w⟫ = CZ.std v w := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type]
  simp only [star_trivial, Jstd, toRealE, WithLp.equiv_symm_pi_apply, Sum.elim_inl, Sum.elim_inr]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem inner_Jstd_skew {n : ℕ} (u v : RealE n) :
    ⟪Jstd n u, v⟫ = -⟪u, Jstd n v⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [star_trivial, Jstd, WithLp.equiv_symm_pi_apply, Sum.elim_inl, Sum.elim_inr]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Polar decomposition path in `Sp(2n, ℝ)` from any symplectic `M₀` to a unitary `U₀`. -/
theorem exists_symplectic_path_to_unitary {n : ℕ} (M₀ : CZ.V n ≃ₗ[ℝ] CZ.V n)
    (hM₀ : CZ.symplectic M₀.toLinearMap) :
    ∃ (P : ℝ → (CZ.V n ≃ₗ[ℝ] CZ.V n)) (U₀ : CZ.V n ≃ₗ[ℂ] CZ.V n),
      (∀ v, Continuous (fun s => P s v)) ∧
      (∀ s, CZ.symplectic (P s).toLinearMap) ∧
      P 0 = M₀ ∧
      P 1 = U₀.restrictScalars ℝ := by
  let L : RealE n ≃ₗ[ℝ] RealE n := (toRealE n).symm.trans (M₀.trans (toRealE n))
  have hL_symp : ∀ x y : RealE n, ⟪Jstd n (L x), L y⟫ = ⟪Jstd n x, y⟫ := by
    intro x y
    have hx : x = toRealE n ((toRealE n).symm x) := ((toRealE n).apply_symm_apply x).symm
    have hy : y = toRealE n ((toRealE n).symm y) := ((toRealE n).apply_symm_apply y).symm
    rw [hx, hy]
    change ⟪Jstd n (toRealE n (M₀ ((toRealE n).symm x))),
      toRealE n (M₀ ((toRealE n).symm y))⟫ = _
    rw [inner_Jstd_eq_std, inner_Jstd_eq_std]
    exact hM₀ _ _
  let Lt : RealE n →ₗ[ℝ] RealE n := LinearMap.adjoint L.toLinearMap
  have hLt_J_L : ∀ x : RealE n, Lt (Jstd n (L x)) = Jstd n x := by
    intro x
    refine ext_inner_right ℝ fun y => ?_
    rw [LinearMap.adjoint_inner_left]
    exact hL_symp x y
  have hL_J_Lt : ∀ x : RealE n, L (Jstd n (Lt x)) = Jstd n x := by
    intro x
    have h1 : ∀ z : RealE n, -Jstd n (Lt (Jstd n z)) = L.symm z := by
      intro z
      have h := congrArg (fun w => -Jstd n w) (hLt_J_L (L.symm z))
      simp only [L.apply_symm_apply, Jstd_sq, neg_neg] at h
      exact h
    have h2 := congrArg L (h1 (Jstd n x))
    rw [L.apply_symm_apply, Jstd_sq, map_neg, map_neg, map_neg] at h2
    have h3 : L (Jstd n (Lt (Jstd n (Jstd n x)))) = L (Jstd n (Lt (-x))) := by rw [Jstd_sq]
    rw [Jstd_sq] at h2
    simp only [map_neg, neg_neg] at h2
    exact h2.symm
  let S : RealE n →ₗ[ℝ] RealE n := Lt.comp L.toLinearMap
  have hS_symm : S.IsSymmetric := by
    intro x y
    change ⟪Lt (L x), y⟫ = ⟪x, Lt (L y)⟫
    rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
  have hS_J_S : ∀ x : RealE n, S (Jstd n (S x)) = Jstd n x := by
    intro x
    change Lt (L (Jstd n (Lt (L x)))) = Jstd n x
    rw [hL_J_Lt (L x), hLt_J_L x]
  set d := Fintype.card (Fin n ⊕ Fin n)
  have hdim : Module.finrank ℝ (RealE n) = d := finrank_euclideanSpace
  let b : OrthonormalBasis (Fin d) ℝ (RealE n) := hS_symm.eigenvectorBasis hdim
  let ev : Fin d → ℝ := hS_symm.eigenvalues hdim
  have heig : ∀ k : Fin d, S (b k) = ev k • b k := fun k => by
    simpa [b, ev] using hS_symm.apply_eigenvectorBasis hdim k
  have hev_pos : ∀ k : Fin d, 0 < ev k := by
    intro k
    have h1 : ⟪S (b k), b k⟫ = ev k := by
      rw [heig k, inner_smul_left, b.orthonormal.1 k]
      simp
    have h2 : ⟪S (b k), b k⟫ = ‖L (b k)‖ ^ 2 := by
      change ⟪Lt (L (b k)), b k⟫ = _
      rw [LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    have hne : L (b k) ≠ 0 := by
      intro h0
      have hb0 : b k = 0 := L.injective (h0.trans (map_zero L).symm)
      have hnorm := b.orthonormal.1 k
      rw [hb0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    rw [← h1, h2]
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hev_pair : ∀ i j : Fin d, ⟪Jstd n (b i), b j⟫ ≠ 0 → ev i * ev j = 1 := by
    intro i j hne
    have h1 : ⟪Jstd n (b i), b j⟫ = (ev i * ev j) * ⟪Jstd n (b i), b j⟫ := by
      calc ⟪Jstd n (b i), b j⟫
          = ⟪S (Jstd n (S (b i))), b j⟫ := by rw [hS_J_S]
        _ = ⟪Jstd n (S (b i)), S (b j)⟫ := hS_symm _ _
        _ = ⟪Jstd n (ev i • b i), ev j • b j⟫ := by rw [heig i, heig j]
        _ = (ev i * ev j) * ⟪Jstd n (b i), b j⟫ := by
            rw [map_smul, inner_smul_left, inner_smul_right]
            simp only [conj_trivial]
            ring
    have h2 : (ev i * ev j - 1) * ⟪Jstd n (b i), b j⟫ = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hne)
  -- Define `Q s` diagonal in basis `b` with eigenvalues `(ev k) ^ (-s / 2)`
  let Qmap : ℝ → (RealE n →ₗ[ℝ] RealE n) := fun s =>
    { toFun := fun x => ∑ k : Fin d, ((ev k) ^ (-s / 2) * ⟪b k, x⟫) • b k
      map_add' := fun x y => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [inner_add_right, mul_add, add_smul]
      map_smul' := fun c x => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [RingHom.id_apply, inner_smul_right, smul_smul]
        congr 1; ring }
  have hQ_basis : ∀ (s : ℝ) (k : Fin d), Qmap s (b k) = (ev k) ^ (-s / 2) • b k := by
    intro s k
    change ∑ j : Fin d, ((ev j) ^ (-s / 2) * ⟪b j, b k⟫) • b j = _
    rw [Finset.sum_eq_single k]
    · rw [b.orthonormal.inner_eq_one, mul_one]
    · intro j _ hjk
      rw [b.orthonormal.2 hjk, mul_zero, zero_smul]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hQ_comp : ∀ (s t : ℝ) (x : RealE n), Qmap s (Qmap t x) = Qmap (s + t) x := by
    intro s t x
    have hx : x = ∑ k : Fin d, ⟪b k, x⟫ • b k := (b.sum_repr' x).symm
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    simp only [map_sum, map_smul, hQ_basis, smul_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    have hpow : (ev k) ^ (-s / 2) * (ev k) ^ (-t / 2) = (ev k) ^ (-(s + t) / 2) := by
      rw [← Real.rpow_add (hev_pos k)]
      congr 1; ring
    rw [← mul_assoc, hpow]
  have hQ_zero : ∀ x : RealE n, Qmap 0 x = x := by
    intro x
    have hx : x = ∑ k : Fin d, ⟪b k, x⟫ • b k := (b.sum_repr' x).symm
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul, hQ_basis]
    have h0 : ∀ k : Fin d, (ev k) ^ (-(0 : ℝ) / 2) = 1 := fun k => by simp
    simp only [h0, one_smul]
    exact hx.symm
  let Qequiv : ℝ → (RealE n ≃ₗ[ℝ] RealE n) := fun s =>
    LinearEquiv.ofLinear (Qmap s) (Qmap (-s))
      (LinearMap.ext fun x => by rw [LinearMap.comp_apply, LinearMap.id_apply, hQ_comp, add_neg_cancel, hQ_zero])
      (LinearMap.ext fun x => by rw [LinearMap.comp_apply, LinearMap.id_apply, hQ_comp, neg_add_cancel, hQ_zero])
  have hQ_symp : ∀ (s : ℝ) (x y : RealE n), ⟪Jstd n (Qmap s x), Qmap s y⟫ = ⟪Jstd n x, y⟫ := by
    intro s x y
    have hx : x = ∑ i : Fin d, ⟪b i, x⟫ • b i := (b.sum_repr' x).symm
    have hy : y = ∑ j : Fin d, ⟪b j, y⟫ • b j := (b.sum_repr' y).symm
    conv_lhs => rw [hx, hy]
    conv_rhs => rw [hx, hy]
    simp only [map_sum, map_smul, hQ_basis, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      conj_trivial]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h0 : ⟪Jstd n (b i), b j⟫ = 0
    · simp [h0]
    · have hmul : (ev i) ^ (-s / 2) * (ev j) ^ (-s / 2) = 1 := by
        rw [← Real.mul_rpow (le_of_lt (hev_pos i)) (le_of_lt (hev_pos j)), hev_pair i j h0,
          Real.one_rpow]
      calc ⟪b i, x⟫ * ((ev i) ^ (-s / 2) * (⟪b j, y⟫ * ((ev j) ^ (-s / 2) * ⟪Jstd n (b i), b j⟫)))
          = ((ev i) ^ (-s / 2) * (ev j) ^ (-s / 2)) * (⟪b i, x⟫ * (⟪b j, y⟫ * ⟪Jstd n (b i), b j⟫)) := by ring
        _ = ⟪b i, x⟫ * (⟪b j, y⟫ * ⟪Jstd n (b i), b j⟫) := by rw [hmul, one_mul]
  let PE : ℝ → (RealE n ≃ₗ[ℝ] RealE n) := fun s => (Qequiv s).trans L
  -- At `s = 1`, `PE 1` is orthogonal and hence commutes with `Jstd`
  have hPE1_orth : ∀ x y : RealE n, ⟪PE 1 x, PE 1 y⟫ = ⟪x, y⟫ := by
    intro x y
    have hx : x = ∑ i : Fin d, ⟪b i, x⟫ • b i := (b.sum_repr' x).symm
    have hy : y = ∑ j : Fin d, ⟪b j, y⟫ • b j := (b.sum_repr' y).symm
    conv_lhs => rw [hx, hy]
    conv_rhs => rw [hx, hy]
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      conj_trivial]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hbij : ⟪PE 1 (b i), PE 1 (b j)⟫ = ⟪b i, b j⟫ := by
      change ⟪L (Qmap 1 (b i)), L (Qmap 1 (b j))⟫ = _
      rw [hQ_basis, hQ_basis, map_smul, map_smul, inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      have hLS : ⟪L (b i), L (b j)⟫ = ⟪S (b i), b j⟫ := by
        change _ = ⟪Lt (L (b i)), b j⟫
        rw [LinearMap.adjoint_inner_left]
      rw [hLS, heig i, inner_smul_left]
      simp only [conj_trivial]
      by_cases hij : i = j
      · subst hij
        rw [b.orthonormal.inner_eq_one, mul_one, mul_one]
        have hpow : (ev i) ^ (-(1 : ℝ) / 2) * ((ev i) ^ (-(1 : ℝ) / 2) * ev i) = 1 := by
          have h1 : (ev i) ^ (-(1 : ℝ) / 2) * (ev i) ^ (-(1 : ℝ) / 2) = (ev i) ^ (-1 : ℝ) := by
            rw [← Real.rpow_add (hev_pos i)]; congr 1; ring
          rw [← mul_assoc, h1, Real.rpow_neg_one, inv_mul_cancel₀ (ne_of_gt (hev_pos i))]
        exact hpow
      · rw [b.orthonormal.2 hij, mul_zero, mul_zero, mul_zero]
    rw [hbij]
  have hPE1_J : ∀ x : RealE n, PE 1 (Jstd n x) = Jstd n (PE 1 x) := by
    intro x
    refine ext_inner_right ℝ fun z => ?_
    set y := (PE 1).symm z
    have hz : z = PE 1 y := ((PE 1).apply_symm_apply z).symm
    rw [hz, hPE1_orth, ← hL_symp, ← hQ_symp 1]
    rfl
  let P : ℝ → (CZ.V n ≃ₗ[ℝ] CZ.V n) := fun s =>
    (toRealE n).trans ((PE s).trans (toRealE n).symm)
  have hP1_I : ∀ v : CZ.V n, P 1 (Complex.I • v) = Complex.I • P 1 v := by
    intro v
    apply (toRealE n).injective
    change PE 1 (toRealE n (Complex.I • v)) = toRealE n (Complex.I • (toRealE n).symm (PE 1 (toRealE n v)))
    rw [← Jstd_toRealE, hPE1_J, ← Jstd_toRealE, (toRealE n).apply_symm_apply]
  let U₀ : CZ.V n ≃ₗ[ℂ] CZ.V n :=
    { toFun := P 1
      invFun := (P 1).symm
      left_inv := (P 1).left_inv
      right_inv := (P 1).right_inv
      map_add' := (P 1).map_add
      map_smul' := fun c v => by
        have hdecomp : c • v = c.re • v + c.im • (Complex.I • v) := by
          funext i
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
          rw [← mul_assoc, ← add_mul, Complex.re_add_im]
        have hdecomp2 : c • P 1 v = c.re • P 1 v + c.im • (Complex.I • P 1 v) := by
          funext i
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
          rw [← mul_assoc, ← add_mul, Complex.re_add_im]
        rw [hdecomp, (P 1).map_add, (P 1).map_smul, (P 1).map_smul, hP1_I, ← hdecomp2]
        rfl }
  refine ⟨P, U₀, fun v => ?_, fun s v w => ?_, ?_, ?_⟩
  · have hQ_cont : Continuous (fun s : ℝ => Qmap s (toRealE n v)) := by
      refine continuous_finset_sum _ fun k _ => ?_
      have hrpow : Continuous (fun s : ℝ => (ev k) ^ (-s / 2)) :=
        Continuous.rpow continuous_const (continuous_neg.div_const 2)
          (fun _ => Or.inl (ne_of_gt (hev_pos k)))
      exact (hrpow.mul continuous_const).smul continuous_const
    have hL_cont : Continuous (L.toLinearMap.toContinuousLinearMap) :=
      L.toLinearMap.toContinuousLinearMap.continuous
    have hiso_cont : Continuous ((toRealE n).symm.toLinearMap.toContinuousLinearMap) :=
      (toRealE n).symm.toLinearMap.toContinuousLinearMap.continuous
    exact hiso_cont.comp (hL_cont.comp hQ_cont)
  · rw [← inner_Jstd_eq_std, ← inner_Jstd_eq_std]
    change ⟪Jstd n (toRealE n ((toRealE n).symm (L (Qmap s (toRealE n v))))),
      toRealE n ((toRealE n).symm (L (Qmap s (toRealE n w))))⟫ = _
    rw [(toRealE n).apply_symm_apply, (toRealE n).apply_symm_apply, hL_symp, hQ_symp]
  · ext v
    change (toRealE n).symm (L (Qmap 0 (toRealE n v))) = M₀ v
    rw [hQ_zero]
    change (toRealE n).symm (toRealE n (M₀ ((toRealE n).symm (toRealE n v)))) = M₀ v
    rw [(toRealE n).symm_apply_apply, (toRealE n).symm_apply_apply]
  · ext v
    rfl

/-- Conjugating a symplectic path by a constant symplectic matrix preserves `CZ.index`. -/
theorem cz_index_conj_symplectic (hCZL : CZLinearAll) {n : ℕ}
    (A : ℝ → CZ.Mat n)
    (hcont : ∀ v, ContinuousOn (fun t => A t v) (Set.Icc 0 1))
    (hsymp : ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (A t))
    (h0 : A 0 = LinearMap.id) (hnd : ¬ CZ.crossing A 1)
    (M₀ : CZ.V n ≃ₗ[ℝ] CZ.V n) (hM₀ : CZ.symplectic M₀.toLinearMap)
    {i j : ℤ} (hi : CZ.index A i)
    (hj : CZ.index (fun t => (M₀.symm.toLinearMap.comp (A t)).comp M₀.toLinearMap) j) :
    i = j := by
  obtain ⟨P, U₀, hPcont, hPsymp, hP0, hP1⟩ := exists_symplectic_path_to_unitary M₀ hM₀
  have hPsymm_cont : ∀ v, Continuous (fun s => (P s).symm v) :=
    continuous_linearEquiv_symm P hPcont
  let B : ℝ → ℝ → CZ.Mat n := fun s t =>
    ((P s).symm.toLinearMap.comp (A t)).comp (P s).toLinearMap
  have hBcont : ∀ v, ContinuousOn (fun p : ℝ × ℝ => B p.1 p.2 v)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    intro v
    have hA_clm : ContinuousOn (fun t : ℝ => (A t).toContinuousLinearMap) (Set.Icc 0 1) :=
      continuousOn_clm_apply.mpr hcont
    have hP_clm : Continuous (fun s : ℝ => (P s).toLinearMap.toContinuousLinearMap) :=
      continuous_clm_apply.mpr hPcont
    have hPs_clm : Continuous (fun s : ℝ => (P s).symm.toLinearMap.toContinuousLinearMap) :=
      continuous_clm_apply.mpr hPsymm_cont
    have hPv : ContinuousOn (fun p : ℝ × ℝ => P p.1 v) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      (hPcont v).continuousOn.comp continuousOn_fst (fun p _ => trivial)
    have hAPv : ContinuousOn (fun p : ℝ × ℝ => A p.2 (P p.1 v)) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      isBoundedBilinearMap_apply.continuous.comp_continuousOn
        ((hA_clm.comp continuousOn_snd (fun p hp => hp.2)).prod hPv)
    have hPs : ContinuousOn (fun p : ℝ × ℝ => (P p.1).symm.toLinearMap.toContinuousLinearMap)
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      hPs_clm.continuousOn.comp continuousOn_fst (fun p _ => trivial)
    exact isBoundedBilinearMap_apply.continuous.comp_continuousOn (hPs.prod hAPv)
  have hBsymp : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (B s t) := by
    intro s _ t ht v w
    change CZ.std ((P s).symm (A t (P s v))) ((P s).symm (A t (P s w))) = CZ.std v w
    have hinv : CZ.symplectic (P s).symm.toLinearMap := fun a b => by
      have h := hPsymp s ((P s).symm a) ((P s).symm b)
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h
      exact h.symm
    rw [hinv, hsymp t ht, hPsymp s]
  have hBends : ∀ s ∈ Set.Icc (0 : ℝ) 1, B s 0 = LinearMap.id ∧ ¬ CZ.crossing (B s) 1 := by
    intro s _
    refine ⟨?_, ?_⟩
    · ext v; simp [B, h0]
    · rintro ⟨v, hv, hfix⟩
      apply hnd
      refine ⟨P s v, fun h0 => hv ((P s).injective (h0.trans (map_zero (P s)).symm)), ?_⟩
      have h1 := congrArg (P s) hfix
      change P s ((P s).symm (A 1 (P s v))) = P s v at h1
      rwa [(P s).apply_symm_apply] at h1
  -- Existence of CZ.index for `B 1`
  have hB1_cont : ∀ v, ContinuousOn (fun t => B 1 t v) (Set.Icc 0 1) := fun v =>
    (hBcont v).comp (continuousOn_const.prod continuousOn_id)
      (fun t ht => ⟨⟨zero_le_one, le_rfl⟩, ht⟩)
  obtain ⟨k, hk, _⟩ := (hCZL n).1 (B 1) hB1_cont (hBsymp 1 ⟨zero_le_one, le_rfl⟩)
    (hBends 1 ⟨zero_le_one, le_rfl⟩).1 (hBends 1 ⟨zero_le_one, le_rfl⟩).2
  have hB0_eq : B 0 = fun t => (M₀.symm.toLinearMap.comp (A t)).comp M₀.toLinearMap := by
    funext t; simp [B, hP0]
  have hjk : j = k := (hCZL n).2.1 B hBcont hBsymp hBends j k (hB0_eq ▸ hj) hk
  -- Apply `hCZL` unitary loop shift with constant unitary loop `U₀.symm`
  have hU0_symp : CZ.symplectic (U₀.toLinearMap.restrictScalars ℝ) := by
    have h := hPsymp 1
    rwa [hP1] at h
  have hU0s_symp : CZ.symplectic (U₀.symm.toLinearMap.restrictScalars ℝ) := fun a b => by
    have h := hU0_symp (U₀.symm a) (U₀.symm b)
    simpa only [LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply] using h.symm
  have hnorm1 : ‖LinearMap.det U₀.symm.toLinearMap‖ = 1 := norm_det_unitary U₀.symm hU0s_symp
  let θ₀ : ℝ := Complex.arg (LinearMap.det U₀.symm.toLinearMap)
  have hexp : Complex.exp ((θ₀ : ℂ) * Complex.I) = LinearMap.det U₀.symm.toLinearMap := by
    have h := Complex.norm_mul_exp_arg_mul_I (LinearMap.det U₀.symm.toLinearMap)
    rw [hnorm1, Complex.ofReal_one, one_mul] at h
    exact h
  have hB1_eq : B 1 = fun t =>
      (((U₀.symm).toLinearMap.restrictScalars ℝ).comp (A t)).comp
        ((U₀.symm).symm.toLinearMap.restrictScalars ℝ) := by
    funext t
    ext v
    change (P 1).symm (A t (P 1 v)) = U₀.symm (A t (U₀ v))
    rw [hP1]
    rfl
  have hki : k - i = 2 * 0 :=
    (hCZL n).2.2 A (fun _ => U₀.symm) (fun _ => θ₀) 0
      hcont hsymp h0 hnd (fun _ => continuousOn_const) (fun _ _ => hU0s_symp) rfl
      continuousOn_const (fun _ _ => hexp) (by ring) i k hi (hB1_eq ▸ hk)
  omega

/-- Any two continuous symplectic frames over `CappingDisk` give the same Conley–Zehnder index. -/
theorem cz_index_frame_independent (hCZL : CZLinearAll) {n : ℕ}
    (A A_u : ℝ → CZ.Mat n)
    (hcont : ∀ v, ContinuousOn (fun t => A_u t v) (Set.Icc 0 1))
    (hsymp : ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (A_u t))
    (h0 : A_u 0 = LinearMap.id) (hnd : ¬ CZ.crossing A_u 1)
    (M : CappingDisk → (CZ.V n ≃ₗ[ℝ] CZ.V n))
    (hM_cont : ∀ v, Continuous (fun z => M z v))
    (hM_symp : ∀ z, CZ.symplectic (M z).toLinearMap)
    (hrel : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      A t = ((M (boundaryPoint (turn (t : AN.FloerTime)))).symm.toLinearMap.comp (A_u t)).comp
        (M (boundaryPoint (turn 0))).toLinearMap)
    {i j : ℤ} (hi : CZ.index A_u i) (hj : CZ.index A j) :
    i = j := by
  have hMs_cont : ∀ v, Continuous (fun z => (M z).symm v) :=
    continuous_linearEquiv_symm M hM_cont
  let zpath : ℝ → CappingDisk := fun t => boundaryPoint (turn (t : AN.FloerTime))
  have hzpath_cont : Continuous zpath := by
    have hbd : Continuous boundaryPoint := Continuous.subtype_mk continuous_subtype_val _
    have hq : Continuous (fun t : ℝ => (t : AN.FloerTime)) := continuous_quot_mk
    exact hbd.comp (turn.continuous.comp hq)
  let scale : ℝ × CappingDisk → CappingDisk := fun p =>
    ⟨(max 0 (min 1 p.1) : ℂ) * p.2.val, by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_max_left 0 _)]
      calc max 0 (min 1 p.1) * ‖p.2.val‖
          ≤ 1 * 1 := mul_le_mul (max_le zero_le_one (min_le_left 1 _)) p.2.property
            (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1⟩
  have hscale_cont : Continuous scale := by
    refine Continuous.subtype_mk ?_ _
    exact (Complex.continuous_ofReal.comp
      (continuous_const.max (continuous_const.min continuous_fst))).mul
      (continuous_subtype_val.comp continuous_snd)
  have hscale_0 : ∀ z : CappingDisk, scale (0, z) = ⟨0, by simp⟩ := fun z => by
    apply Subtype.ext; simp [scale]
  have hscale_1 : ∀ z : CappingDisk, scale (1, z) = z := fun z => by
    apply Subtype.ext; simp [scale]
  let B : ℝ → ℝ → CZ.Mat n := fun s t =>
    ((M (scale (s, zpath t))).symm.toLinearMap.comp (A_u t)).comp
      (M (scale (s, zpath 0))).toLinearMap
  have hBcont : ∀ v, ContinuousOn (fun p : ℝ × ℝ => B p.1 p.2 v)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    intro v
    have hA_clm : ContinuousOn (fun t : ℝ => (A_u t).toContinuousLinearMap) (Set.Icc 0 1) :=
      continuousOn_clm_apply.mpr hcont
    have hM_clm : Continuous (fun z : CappingDisk => (M z).toLinearMap.toContinuousLinearMap) :=
      continuous_clm_apply.mpr hM_cont
    have hMs_clm : Continuous (fun z : CappingDisk => (M z).symm.toLinearMap.toContinuousLinearMap) :=
      continuous_clm_apply.mpr hMs_cont
    have hs0 : Continuous (fun p : ℝ × ℝ => scale (p.1, zpath 0)) :=
      hscale_cont.comp (continuous_fst.prod_mk continuous_const)
    have hst : Continuous (fun p : ℝ × ℝ => scale (p.1, zpath p.2)) :=
      hscale_cont.comp (continuous_fst.prod_mk (hzpath_cont.comp continuous_snd))
    have hMv : ContinuousOn (fun p : ℝ × ℝ => M (scale (p.1, zpath 0)) v)
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      ((hM_cont v).comp hs0).continuousOn
    have hAMv : ContinuousOn (fun p : ℝ × ℝ => A_u p.2 (M (scale (p.1, zpath 0)) v))
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      isBoundedBilinearMap_apply.continuous.comp_continuousOn
        ((hA_clm.comp continuousOn_snd (fun p hp => hp.2)).prod hMv)
    have hMs : ContinuousOn (fun p : ℝ × ℝ => (M (scale (p.1, zpath p.2))).symm.toLinearMap.toContinuousLinearMap)
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      (hMs_clm.comp hst).continuousOn
    exact isBoundedBilinearMap_apply.continuous.comp_continuousOn (hMs.prod hAMv)
  have hBsymp : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (B s t) := by
    intro s _ t ht v w
    change CZ.std ((M (scale (s, zpath t))).symm (A_u t (M (scale (s, zpath 0)) v)))
      ((M (scale (s, zpath t))).symm (A_u t (M (scale (s, zpath 0)) w))) = CZ.std v w
    have hinv : CZ.symplectic (M (scale (s, zpath t))).symm.toLinearMap := fun a b => by
      have h := hM_symp _ ((M _).symm a) ((M _).symm b)
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h
      exact h.symm
    rw [hinv, hsymp t ht, hM_symp]
  have hz1 : zpath 1 = zpath 0 := by
    have h10 : ((1 : ℝ) : AN.FloerTime) = ((0 : ℝ) : AN.FloerTime) := by
      simp [AN.FloerTime]
    simp only [zpath, h10]
  have hBends : ∀ s ∈ Set.Icc (0 : ℝ) 1, B s 0 = LinearMap.id ∧ ¬ CZ.crossing (B s) 1 := by
    intro s _
    refine ⟨?_, ?_⟩
    · ext v; simp [B, h0]
    · rintro ⟨v, hv, hfix⟩
      apply hnd
      refine ⟨M (scale (s, zpath 0)) v,
        fun h0 => hv ((M _).injective (h0.trans (map_zero (M _)).symm)), ?_⟩
      have h1 := congrArg (M (scale (s, zpath 0))) hfix
      change M (scale (s, zpath 0))
        ((M (scale (s, zpath 1))).symm (A_u 1 (M (scale (s, zpath 0)) v))) =
        M (scale (s, zpath 0)) v at h1
      rw [hz1, (M _).apply_symm_apply] at h1
      exact h1
  -- Index of `B 0` equals `i` by `cz_index_conj_symplectic`
  have hB0_eq : B 0 = fun t =>
      ((M ⟨0, by simp⟩).symm.toLinearMap.comp (A_u t)).comp (M ⟨0, by simp⟩).toLinearMap := by
    funext t; simp only [B, hscale_0]
  have hB0_cont : ∀ v, ContinuousOn (fun t => B 0 t v) (Set.Icc 0 1) := fun v =>
    (hBcont v).comp (continuousOn_const.prod continuousOn_id)
      (fun t ht => ⟨⟨le_rfl, zero_le_one⟩, ht⟩)
  obtain ⟨k, hk, _⟩ := (hCZL n).1 (B 0) hB0_cont (hBsymp 0 ⟨le_rfl, zero_le_one⟩)
    (hBends 0 ⟨le_rfl, zero_le_one⟩).1 (hBends 0 ⟨le_rfl, zero_le_one⟩).2
  have hik : i = k := cz_index_conj_symplectic hCZL A_u hcont hsymp h0 hnd (M ⟨0, by simp⟩)
    (hM_symp _) hi (hB0_eq ▸ hk)
  -- `B 1` agrees with `A` on `[0, 1]`, so `CZ.index (B 1) j`!
  have hB1_j : CZ.index (B 1) j := by
    obtain ⟨H, hHcont, hHsymp, hHends, hH0, hH1⟩ := hj
    refine ⟨H, hHcont, hHsymp, ?_, ?_, hH1⟩
    · intro s hs
      have he0 : B 1 0 = A 0 := by
        rw [hrel 0 ⟨le_rfl, zero_le_one⟩]; simp [B, hscale_1, zpath]
      have he1 : B 1 1 = A 1 := by
        rw [hrel 1 ⟨zero_le_one, le_rfl⟩]; simp [B, hscale_1, zpath]
      rw [he0, he1]; exact hHends s hs
    · intro t ht
      have het : B 1 t = A t := by
        rw [hrel t ht]; simp [B, hscale_1, zpath]
      rw [het]; exact hH0 t ht
  have hkj : k = j := (hCZL n).2.1 B hBcont hBsymp hBends k j hk hB1_j
  exact hik.trans hkj

end SymplecticDeform

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZGeom
end
