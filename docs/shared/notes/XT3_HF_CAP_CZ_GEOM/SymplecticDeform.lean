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
      simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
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
      have hsingle : ∀ a : Fin n, (fun j' : Fin n => if j' = a then (1 : ℂ) else 0) = Pi.single a 1 := by
        intro a; funext j'; simp [Pi.single_apply, eq_comm]
      rw [hsingle i, hsingle j]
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
    rw [Complex.norm_eq_abs, ← Complex.normSq_eq_abs, Complex.normSq_apply]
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
    continuous_iff_continuousAt.mpr fun p => by
      obtain ⟨u, hu⟩ := hunit p
      have h1 : ContinuousAt Ring.inverse (f p) := by
        rw [← hu]
        exact NormedRing.inverse_continuousAt u
      exact h1.comp hf.continuousAt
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
      ext x; cases x <;> simp [WithLp.equiv_symm_pi_apply]; ring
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
  simp only [star_trivial, Jstd, toRealE, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_mk,
    Equiv.apply_symm_apply, WithLp.equiv_symm_pi_apply, Sum.elim_inl, Sum.elim_inr]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem inner_Jstd_skew {n : ℕ} (u v : RealE n) :
    ⟪Jstd n u, v⟫ = -⟪u, Jstd n v⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [star_trivial, Jstd, LinearMap.coe_mk, AddHom.coe_mk, Equiv.apply_symm_apply,
    WithLp.equiv_pi_apply, WithLp.equiv_symm_pi_apply, Sum.elim_inl, Sum.elim_inr]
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
    rw [L.apply_symm_apply, Jstd_sq, map_neg, map_neg, map_neg, map_neg, neg_neg] at h2
    exact h2
  let S : RealE n →ₗ[ℝ] RealE n := Lt.comp L.toLinearMap
  have hS_symm : S.IsSymmetric := by
    intro x y
    change ⟪Lt (L x), y⟫ = ⟪x, Lt (L y)⟫
    rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
    rfl
  have hS_J_S : ∀ x : RealE n, S (Jstd n (S x)) = Jstd n x := by
    intro x
    change Lt (L (Jstd n (Lt (L x)))) = Jstd n x
    rw [hL_J_Lt (L x), hLt_J_L x]
  set d := Fintype.card (Fin n ⊕ Fin n)
  have hdim : Module.finrank ℝ (RealE n) = d := finrank_euclideanSpace
  let b : OrthonormalBasis (Fin d) ℝ (RealE n) := hS_symm.eigenvectorBasis hdim
  let ev : Fin d → ℝ := hS_symm.eigenvalues hdim
  have heig : ∀ k : Fin d, S (b k) = ev k • b k := fun k => by
    simp [b, ev, hS_symm.apply_eigenvectorBasis hdim k]
  have hev_pos : ∀ k : Fin d, 0 < ev k := by
    intro k
    have h1 : ⟪S (b k), b k⟫ = ev k := by
      rw [heig k, inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 k]
      simp
    have h2 : ⟪S (b k), b k⟫ = ‖L (b k)‖ ^ 2 := by
      change ⟪Lt (L (b k)), b k⟫ = _
      rw [LinearMap.adjoint_inner_left]
      exact real_inner_self_eq_norm_sq (L (b k))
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
        dsimp only
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [RingHom.id_apply, inner_smul_right, smul_smul]
        congr 1; ring }
  have hQ_basis : ∀ (s : ℝ) (k : Fin d), Qmap s (b k) = (ev k) ^ (-s / 2) • b k := by
    intro s k
    change ∑ j : Fin d, ((ev j) ^ (-s / 2) * ⟪b j, b k⟫) • b j = _
    rw [Finset.sum_eq_single k]
    · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow, mul_one]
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
    rw [mul_assoc, mul_comm (ev k ^ (-t / 2)), hpow]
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
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h0 : ⟪Jstd n (b i), b j⟫ = 0
    · simp [h0]
    · have hmul : (ev i) ^ (-s / 2) * (ev j) ^ (-s / 2) = 1 := by
        rw [← Real.mul_rpow (le_of_lt (hev_pos i)) (le_of_lt (hev_pos j)), hev_pair i j h0,
          Real.one_rpow]
      calc ⟪b j, y⟫ * ((ev j) ^ (-s / 2) * (⟪b i, x⟫ * ((ev i) ^ (-s / 2) * ⟪Jstd n (b i), b j⟫)))
          = ((ev i) ^ (-s / 2) * (ev j) ^ (-s / 2)) * (⟪b j, y⟫ * (⟪b i, x⟫ * ⟪Jstd n (b i), b j⟫)) := by ring
        _ = ⟪b j, y⟫ * (⟪b i, x⟫ * ⟪Jstd n (b i), b j⟫) := by rw [hmul, one_mul]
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
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hbij : ⟪PE 1 (b i), PE 1 (b j)⟫ = ⟪b i, b j⟫ := by
      change ⟪L (Qmap 1 (b i)), L (Qmap 1 (b j))⟫ = _
      rw [hQ_basis, hQ_basis, map_smul, map_smul, inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      have hLS : ⟪L (b i), L (b j)⟫ = ⟪S (b i), b j⟫ := by
        change _ = ⟪Lt (L (b i)), b j⟫
        rw [LinearMap.adjoint_inner_left]
        rfl
      rw [hLS, heig i, inner_smul_left]
      simp only [conj_trivial]
      by_cases hij : i = j
      · subst hij
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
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
    calc ⟪PE 1 (Jstd n x), z⟫
        = ⟪PE 1 (Jstd n x), PE 1 y⟫ := by rw [hz]
      _ = ⟪Jstd n x, y⟫ := hPE1_orth _ _
      _ = ⟪Jstd n (Qmap 1 x), Qmap 1 y⟫ := (hQ_symp 1 x y).symm
      _ = ⟪Jstd n (L (Qmap 1 x)), L (Qmap 1 y)⟫ := (hL_symp _ _).symm
      _ = ⟪Jstd n (PE 1 x), z⟫ := by rw [hz]; rfl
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
        dsimp only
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
  · have heq : (fun s : ℝ => P s v) = fun s : ℝ =>
        ∑ k : Fin d, ((ev k) ^ (-s / 2) * ⟪b k, toRealE n v⟫) • (toRealE n).symm (L (b k)) := by
      funext s
      change (toRealE n).symm (L (∑ k : Fin d, ((ev k) ^ (-s / 2) * ⟪b k, toRealE n v⟫) • b k)) = _
      simp only [map_sum, map_smul]
    rw [heq]
    refine continuous_finset_sum _ fun k _ => ?_
    have hrpow : Continuous (fun s : ℝ => (ev k) ^ (-s / 2)) :=
      Continuous.rpow continuous_const (continuous_neg.div_const 2)
        (fun _ => Or.inl (ne_of_gt (hev_pos k)))
    exact (hrpow.mul continuous_const).smul continuous_const
  · rw [← inner_Jstd_eq_std, ← inner_Jstd_eq_std]
    change ⟪Jstd n (toRealE n ((toRealE n).symm (L (Qmap s (toRealE n v))))),
      toRealE n ((toRealE n).symm (L (Qmap s (toRealE n w))))⟫ = _
    rw [(toRealE n).apply_symm_apply, (toRealE n).apply_symm_apply, hL_symp, hQ_symp]
  · refine LinearEquiv.ext fun v => ?_
    change (toRealE n).symm (L (Qmap 0 (toRealE n v))) = M₀ v
    rw [hQ_zero]
    change (toRealE n).symm (toRealE n (M₀ ((toRealE n).symm (toRealE n v)))) = M₀ v
    rw [(toRealE n).symm_apply_apply, (toRealE n).symm_apply_apply]
  · refine LinearEquiv.ext fun v => rfl

/-- Pointwise-continuous families of `ℝ`-linear maps on `CZ.V n` act continuously on
continuous vector families. -/
private theorem continuousOn_mat_apply {P : Type} [TopologicalSpace P] {S : Set P} {n : ℕ}
    (T : P → CZ.Mat n) (w : P → CZ.V n)
    (hT : ∀ e, ContinuousOn (fun p => T p e) S) (hw : ContinuousOn w S) :
    ContinuousOn (fun p => T p (w p)) S := by
  let e1 : Fin n → CZ.V n := fun i => Pi.single i (1 : ℂ)
  let eI : Fin n → CZ.V n := fun i => Pi.single i Complex.I
  have heq : (fun p => T p (w p)) = fun p =>
      ∑ i : Fin n, ((w p i).re • T p (e1 i) + (w p i).im • T p (eI i)) := by
    funext p
    have hw_exp : w p = ∑ i : Fin n, ((w p i).re • e1 i + (w p i).im • eI i) := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp only [e1, eI, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Complex.real_smul, mul_one]
        exact (Complex.re_add_im (w p j)).symm
      · intro i _ hij
        simp only [e1, eI, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hij), smul_zero, add_zero]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    conv_lhs => rw [hw_exp]
    simp only [map_sum, map_add, map_smul]
  rw [heq]
  refine continuousOn_finset_sum _ fun i _ => ?_
  have hwi : ContinuousOn (fun p => w p i) S :=
    (continuous_apply i).continuousOn.comp hw (fun _ _ => Set.mem_univ _)
  exact ((Complex.continuous_re.continuousOn.comp hwi (fun _ _ => Set.mem_univ _)).smul (hT (e1 i))).add
    ((Complex.continuous_im.continuousOn.comp hwi (fun _ _ => Set.mem_univ _)).smul (hT (eI i)))

private def conjFamily {n : ℕ} (L R : ℝ → ℝ → (CZ.V n ≃ₗ[ℝ] CZ.V n))
    (A : ℝ → CZ.Mat n) (s t : ℝ) : CZ.Mat n :=
  ((L s t).symm.toLinearMap.comp (A t)).comp (R s t).toLinearMap

private theorem conjFamily_apply {n : ℕ} (L R : ℝ → ℝ → (CZ.V n ≃ₗ[ℝ] CZ.V n))
    (A : ℝ → CZ.Mat n) (s t : ℝ) (v : CZ.V n) :
    conjFamily L R A s t v = (L s t).symm (A t (R s t v)) := rfl

private theorem conjFamily_continuousOn {n : ℕ} (L R : ℝ → ℝ → (CZ.V n ≃ₗ[ℝ] CZ.V n))
    (A : ℝ → CZ.Mat n)
    (hA : ∀ v, ContinuousOn (fun t => A t v) (Set.Icc 0 1))
    (hL : ∀ v, ContinuousOn (fun p : ℝ × ℝ => (L p.1 p.2).symm v) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hR : ∀ v, ContinuousOn (fun p : ℝ × ℝ => R p.1 p.2 v) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (v : CZ.V n) :
    ContinuousOn (fun p : ℝ × ℝ => conjFamily L R A p.1 p.2 v) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
  have hAR : ContinuousOn (fun p : ℝ × ℝ => A p.2 (R p.1 p.2 v)) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    continuousOn_mat_apply (fun p : ℝ × ℝ => A p.2) (fun p => R p.1 p.2 v)
      (fun e => (hA e).comp continuousOn_snd (fun p hp => hp.2)) (hR v)
  have hLAR : ContinuousOn (fun p : ℝ × ℝ => (L p.1 p.2).symm.toLinearMap (A p.2 (R p.1 p.2 v)))
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    continuousOn_mat_apply (fun p : ℝ × ℝ => (L p.1 p.2).symm.toLinearMap)
      (fun p => A p.2 (R p.1 p.2 v)) hL hAR
  have heq : (fun p : ℝ × ℝ => conjFamily L R A p.1 p.2 v) =
      fun p : ℝ × ℝ => (L p.1 p.2).symm.toLinearMap (A p.2 (R p.1 p.2 v)) := by
    funext p; rfl
  rw [heq]
  exact hLAR

private theorem conjFamily_symplectic {n : ℕ} (L R : ℝ → ℝ → (CZ.V n ≃ₗ[ℝ] CZ.V n))
    (A : ℝ → CZ.Mat n)
    (hA : ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (A t))
    (hL : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (L s t).toLinearMap)
    (hR : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (R s t).toLinearMap)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    CZ.symplectic (conjFamily L R A s t) := by
  intro v w
  rw [conjFamily_apply, conjFamily_apply]
  have hinv : ∀ a b, CZ.std ((L s t).symm a) ((L s t).symm b) = CZ.std a b := fun a b => by
    have h := hL s hs t ht ((L s t).symm a) ((L s t).symm b)
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h
    exact h.symm
  rw [hinv, hA t ht]
  exact hR s hs t ht v w

private theorem conjFamily_ends {n : ℕ} (L R : ℝ → ℝ → (CZ.V n ≃ₗ[ℝ] CZ.V n))
    (A : ℝ → CZ.Mat n) (h0 : A 0 = LinearMap.id) (hnd : ¬ CZ.crossing A 1)
    (hLR0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, L s 0 = R s 0)
    (hLR1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, L s 1 = R s 1)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    conjFamily L R A s 0 = LinearMap.id ∧ ¬ CZ.crossing (conjFamily L R A s) 1 := by
  refine ⟨?_, ?_⟩
  · refine LinearMap.ext fun v => ?_
    rw [conjFamily_apply, h0, LinearMap.id_apply, hLR0 s hs, (R s 0).symm_apply_apply]
    rfl
  · rintro ⟨v, hv, hfix⟩
    apply hnd
    refine ⟨R s 1 v, fun h0 => hv ((R s 1).injective (h0.trans (map_zero (R s 1)).symm)), ?_⟩
    have h1 := congrArg (L s 1) hfix
    rw [conjFamily_apply, (L s 1).apply_symm_apply, hLR1 s hs] at h1
    exact h1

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
  let B : ℝ → ℝ → CZ.Mat n := conjFamily (fun s _ => P s) (fun s _ => P s) A
  have hBcont : ∀ v, ContinuousOn (fun p : ℝ × ℝ => B p.1 p.2 v)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := fun v =>
    conjFamily_continuousOn (fun s _ => P s) (fun s _ => P s) A hcont
      (fun w => ((hPsymm_cont w).comp continuous_fst).continuousOn)
      (fun w => ((hPcont w).comp continuous_fst).continuousOn) v
  have hBsymp : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (B s t) :=
    conjFamily_symplectic (fun s _ => P s) (fun s _ => P s) A hsymp
      (fun s _ _ _ => hPsymp s) (fun s _ _ _ => hPsymp s)
  have hBends : ∀ s ∈ Set.Icc (0 : ℝ) 1, B s 0 = LinearMap.id ∧ ¬ CZ.crossing (B s) 1 :=
    conjFamily_ends (fun s _ => P s) (fun s _ => P s) A h0 hnd (fun _ _ => rfl) (fun _ _ => rfl)
  -- Existence of CZ.index for `B 1`
  have hB1_cont : ∀ v, ContinuousOn (fun t => B 1 t v) (Set.Icc 0 1) := fun v =>
    (hBcont v).comp (f := fun t : ℝ => ((1 : ℝ), t))
      (continuousOn_const.prod continuousOn_id)
      (fun t ht => ⟨⟨zero_le_one, le_rfl⟩, ht⟩)
  obtain ⟨k, hk, _⟩ := (hCZL n).1 (B 1) hB1_cont (hBsymp 1 ⟨zero_le_one, le_rfl⟩)
    (hBends 1 ⟨zero_le_one, le_rfl⟩).1 (hBends 1 ⟨zero_le_one, le_rfl⟩).2
  have hB0_eq : B 0 = fun t => (M₀.symm.toLinearMap.comp (A t)).comp M₀.toLinearMap := by
    funext t
    change ((P 0).symm.toLinearMap.comp (A t)).comp (P 0).toLinearMap = _
    rw [hP0]
  have hj0 : CZ.index (B 0) j := by rw [hB0_eq]; exact hj
  have hjk : j = k := (hCZL n).2.1 B hBcont hBsymp hBends j k hj0 hk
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
    have h := Complex.abs_mul_exp_arg_mul_I (LinearMap.det U₀.symm.toLinearMap)
    rw [Complex.norm_eq_abs] at hnorm1
    rw [hnorm1, Complex.ofReal_one, one_mul] at h
    exact h
  have hB1_eq : B 1 = fun t =>
      (((U₀.symm).toLinearMap.restrictScalars ℝ).comp (A t)).comp
        ((U₀.symm).symm.toLinearMap.restrictScalars ℝ) := by
    funext t
    change ((P 1).symm.toLinearMap.comp (A t)).comp (P 1).toLinearMap = _
    rw [hP1]
    rfl
  have hk1 : CZ.index (fun t =>
      (((U₀.symm).toLinearMap.restrictScalars ℝ).comp (A t)).comp
        ((U₀.symm).symm.toLinearMap.restrictScalars ℝ)) k := by
    rw [← hB1_eq]; exact hk
  have hki : k - i = 2 * 0 :=
    (hCZL n).2.2 A (fun _ => U₀.symm) (fun _ => θ₀) 0
      hcont hsymp h0 hnd (fun _ => continuousOn_const) (fun _ _ => hU0s_symp) rfl
      continuousOn_const (fun _ _ => hexp) (by ring) i k hi hk1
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
    ⟨((max (0 : ℝ) (min (1 : ℝ) p.1) : ℝ) : ℂ) * p.2.val, by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_max_left 0 _)]
      calc max (0 : ℝ) (min (1 : ℝ) p.1) * ‖p.2.val‖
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
  have hz1 : zpath 1 = zpath 0 := by
    have h10 : ((1 : ℝ) : AN.FloerTime) = ((0 : ℝ) : AN.FloerTime) := by
      simp [AN.FloerTime]
    simp only [zpath, h10]
  let Lf : ℝ → ℝ → (CZ.V n ≃ₗ[ℝ] CZ.V n) := fun s t => M (scale (s, zpath t))
  let Rf : ℝ → ℝ → (CZ.V n ≃ₗ[ℝ] CZ.V n) := fun s _ => M (scale (s, zpath 0))
  let B : ℝ → ℝ → CZ.Mat n := conjFamily Lf Rf A_u
  have hs0 : Continuous (fun p : ℝ × ℝ => scale (p.1, zpath 0)) :=
    hscale_cont.comp (continuous_fst.prod_mk continuous_const)
  have hst : Continuous (fun p : ℝ × ℝ => scale (p.1, zpath p.2)) :=
    hscale_cont.comp (continuous_fst.prod_mk (hzpath_cont.comp continuous_snd))
  have hBcont : ∀ v, ContinuousOn (fun p : ℝ × ℝ => B p.1 p.2 v)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := fun v =>
    conjFamily_continuousOn Lf Rf A_u hcont
      (fun w => ((hMs_cont w).comp hst).continuousOn)
      (fun w => ((hM_cont w).comp hs0).continuousOn) v
  have hBsymp : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (B s t) :=
    conjFamily_symplectic Lf Rf A_u hsymp
      (fun s _ t _ => hM_symp _) (fun s _ _ _ => hM_symp _)
  have hBends : ∀ s ∈ Set.Icc (0 : ℝ) 1, B s 0 = LinearMap.id ∧ ¬ CZ.crossing (B s) 1 :=
    conjFamily_ends Lf Rf A_u h0 hnd (fun _ _ => rfl) (fun s _ => by simp only [Lf, Rf, hz1])
  -- Index of `B 0` equals `i` by `cz_index_conj_symplectic`
  have hB0_eq : B 0 = fun t =>
      ((M ⟨0, by simp⟩).symm.toLinearMap.comp (A_u t)).comp (M ⟨0, by simp⟩).toLinearMap := by
    funext t
    change ((M (scale (0, zpath t))).symm.toLinearMap.comp (A_u t)).comp
        (M (scale (0, zpath 0))).toLinearMap = _
    rw [hscale_0, hscale_0]
  have hB0_cont : ∀ v, ContinuousOn (fun t => B 0 t v) (Set.Icc 0 1) := fun v =>
    (hBcont v).comp (f := fun t : ℝ => ((0 : ℝ), t))
      (continuousOn_const.prod continuousOn_id)
      (fun t ht => ⟨⟨le_rfl, zero_le_one⟩, ht⟩)
  obtain ⟨k, hk, _⟩ := (hCZL n).1 (B 0) hB0_cont (hBsymp 0 ⟨le_rfl, zero_le_one⟩)
    (hBends 0 ⟨le_rfl, zero_le_one⟩).1 (hBends 0 ⟨le_rfl, zero_le_one⟩).2
  have hk0 : CZ.index (fun t =>
      ((M ⟨0, by simp⟩).symm.toLinearMap.comp (A_u t)).comp (M ⟨0, by simp⟩).toLinearMap) k := by
    rw [← hB0_eq]; exact hk
  have hik : i = k := cz_index_conj_symplectic hCZL A_u hcont hsymp h0 hnd (M ⟨0, by simp⟩)
    (hM_symp _) hi hk0
  -- `B 1` agrees with `A` on `[0, 1]`, so `CZ.index (B 1) j`!
  have hB1_eq_on : ∀ t ∈ Set.Icc (0 : ℝ) 1, B 1 t = A t := by
    intro t ht
    rw [hrel t ht]
    change ((M (scale (1, zpath t))).symm.toLinearMap.comp (A_u t)).comp
        (M (scale (1, zpath 0))).toLinearMap = _
    rw [hscale_1, hscale_1]
    rfl
  have hB1_j : CZ.index (B 1) j := by
    obtain ⟨H, hHcont, hHsymp, hHends, hH0, hH1⟩ := hj
    refine ⟨H, hHcont, hHsymp, ?_, ?_, hH1⟩
    · intro s hs
      rw [hB1_eq_on 0 ⟨le_rfl, zero_le_one⟩, hB1_eq_on 1 ⟨zero_le_one, le_rfl⟩]
      exact hHends s hs
    · intro t ht
      rw [hB1_eq_on t ht]
      exact hH0 t ht
  have hkj : k = j := (hCZL n).2.1 B hBcont hBsymp hBends k j hk hB1_j
  exact hik.trans hkj

end SymplecticDeform

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZGeom
end
