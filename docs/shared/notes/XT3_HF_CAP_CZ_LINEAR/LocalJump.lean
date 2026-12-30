import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZLinear.AngleSum

/-!
# Local crossing jump formula via algebraic Cayley homotopy

Establishes simultaneous unitary diagonalization of `souriauW (A t₀)` and the crossing form
`souriauVel A t₀` on `ker (W(t₀) - 1)`, Sylvester's law of inertia connecting `CZ.signature` to
eigenvalue counts, and the local jump theorem `local_jump_at_crossing` for
`(α(t) - angleSum (W(t))) / (2 π)` across a crossing `t₀`.
-/

noncomputable section

open scoped Topology ContDiff Matrix BigOperators
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZLinear

open ImplicitAtlas.Full.HF

/-! ### Unitary group, slice continuity, and phase-integer helper lemmas -/

theorem norm_det_unitary {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U : Matrix κ κ ℂ} (hU : U ∈ Matrix.unitaryGroup κ ℂ) : ‖U.det‖ = 1 := by
  have h1 : star U.det * U.det = 1 := by
    have h := congrArg Matrix.det hU.1
    rw [Matrix.star_eq_conjTranspose] at h
    rwa [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h
  have hsq : ‖U.det‖ ^ 2 = 1 := by
    have h2 := congrArg Complex.re h1
    rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re] at h2
    have hns : Complex.normSq U.det = 1 := by
      rw [Complex.normSq_apply]; linarith
    rwa [Complex.normSq_eq_norm_sq] at hns
  nlinarith [norm_nonneg U.det]

theorem mul_mem_unitaryGroup {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A B : Matrix κ κ ℂ} (hA : A ∈ Matrix.unitaryGroup κ ℂ) (hB : B ∈ Matrix.unitaryGroup κ ℂ) :
    A * B ∈ Matrix.unitaryGroup κ ℂ := by
  have hAH : Aᴴ * A = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact hA.1
  have hHA : A * Aᴴ = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact hA.2
  have hBH : Bᴴ * B = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact hB.1
  have hHB : B * Bᴴ = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact hB.2
  refine ⟨?_, ?_⟩
  · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Aᴴ A, hAH, Matrix.one_mul, hBH]
  · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc B Bᴴ, hHB, Matrix.one_mul, hHA]

theorem conjTranspose_mem_unitaryGroup {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℂ} (hA : A ∈ Matrix.unitaryGroup κ ℂ) :
    Aᴴ ∈ Matrix.unitaryGroup κ ℂ := by
  have hAH : Aᴴ * A = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact hA.1
  have hHA : A * Aᴴ = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact hA.2
  exact ⟨by rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]; exact hHA,
    by rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]; exact hAH⟩

theorem neg_mem_unitaryGroup {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℂ} (hA : A ∈ Matrix.unitaryGroup κ ℂ) :
    -A ∈ Matrix.unitaryGroup κ ℂ := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg, ← Matrix.star_eq_conjTranspose]; exact hA.1
  · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg, ← Matrix.star_eq_conjTranspose]; exact hA.2

theorem conj_unitary_mem_unitaryGroup {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Q W : Matrix κ κ ℂ} (hQ : Q ∈ Matrix.unitaryGroup κ ℂ) (hW : W ∈ Matrix.unitaryGroup κ ℂ) :
    Qᴴ * W * Q ∈ Matrix.unitaryGroup κ ℂ :=
  mul_mem_unitaryGroup (mul_mem_unitaryGroup (conjTranspose_mem_unitaryGroup hQ) hW) hQ

theorem continuousOn_slice_left {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {F : α × β → γ} {s : Set α} {t : Set β}
    (hF : ContinuousOn F (s ×ˢ t)) {a : α} (ha : a ∈ s) :
    ContinuousOn (fun b => F (a, b)) t :=
  hF.comp (f := fun b => (a, b)) ((continuousOn_const (c := a)).prod continuousOn_id)
    fun _ hb => ⟨ha, hb⟩

theorem continuousOn_slice_right {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {F : α × β → γ} {s : Set α} {t : Set β}
    (hF : ContinuousOn F (s ×ˢ t)) {b : β} (hb : b ∈ t) :
    ContinuousOn (fun a => F (a, b)) s :=
  hF.comp (f := fun a => (a, b)) (continuousOn_id.prod (continuousOn_const (c := b)))
    fun _ ha => ⟨ha, hb⟩

theorem div_two_pi_eq_int_of_exp_eq {a b : ℝ}
    (hexp : Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I)) :
    ∃ k : ℤ, (a - b) / (2 * Real.pi) = k := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him := congrArg Complex.im hk
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_mul,
    Complex.ofReal_ofNat, mul_one, mul_zero, add_zero, zero_mul, zero_add] at him
  have h2pi_re : ((2 : ℂ) * (Real.pi : ℂ)).re = 2 * Real.pi := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [h2pi_re] at him
  refine ⟨k, ?_⟩
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff h2pi]; linarith only [him]

/-- Continuous integer-valued function on `[a, b]` is constant. -/
theorem const_of_continuousOn_int {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hint : ∀ t ∈ Set.Icc a b, ∃ m : ℤ, f t = m) :
    ∀ t ∈ Set.Icc a b, f t = f a := by
  let S : Set (Set.Icc a b) := {t | f t.val = f a}
  have hS_open : IsOpen S := by
    have hEq : S = (fun t : Set.Icc a b => f t.val) ⁻¹' Set.Ioo (f a - 1 / 2) (f a + 1 / 2) := by
      ext ⟨t, ht⟩
      simp only [S, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ioo]
      constructor
      · intro h; rw [h]; constructor <;> linarith
      · rintro ⟨h1, h2⟩
        obtain ⟨m, hm⟩ := hint t ht
        obtain ⟨m₀, hm₀⟩ := hint a (Set.left_mem_Icc.mpr hab)
        rw [hm, hm₀] at h1 h2 ⊢
        have hlt1 : (m₀ : ℤ) - 1 < m := by
          have : (((m₀ - 1 : ℤ) : ℝ)) < (m : ℝ) := by push_cast; linarith
          exact_mod_cast this
        have hlt2 : m < (m₀ : ℤ) + 1 := by
          have : (m : ℝ) < (((m₀ + 1 : ℤ) : ℝ)) := by push_cast; linarith
          exact_mod_cast this
        have hmeq : m = m₀ := by omega
        rw [hmeq]
    rw [hEq]
    exact isOpen_Ioo.preimage hf.restrict
  have hS_closed : IsClosed S := isClosed_singleton.preimage hf.restrict
  have hS_ne : S.Nonempty := ⟨⟨a, Set.left_mem_Icc.mpr hab⟩, rfl⟩
  haveI : PreconnectedSpace (Set.Icc a b) :=
    Subtype.preconnectedSpace (isPreconnected_Icc (a := a) (b := b))
  have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hS_ne
  intro t ht
  have hmem : (⟨t, ht⟩ : Set.Icc a b) ∈ S := by rw [hS_univ]; trivial
  exact hmem

/-- Simultaneous unitary diagonalization of a unitary matrix `W₀` and the restriction of a
Hermitian matrix `H₀` to `ker (W₀ - 1)`. -/
theorem simultaneous_diag_ker {κ : Type*} [Fintype κ] [DecidableEq κ]
    {W₀ H₀ : Matrix κ κ ℂ} (hW₀ : W₀ ∈ Matrix.unitaryGroup κ ℂ) (hH₀ : H₀.IsHermitian) :
    ∃ (Q : Matrix κ κ ℂ) (d : κ → ℂ) (μ : κ → ℝ),
      Q ∈ Matrix.unitaryGroup κ ℂ ∧
      (∀ i, ‖d i‖ = 1) ∧
      Qᴴ * W₀ * Q = Matrix.diagonal d ∧
      (∀ i j, d i = 1 → d j = 1 → (Qᴴ * H₀ * Q) i j = if i = j then (μ i : ℂ) else 0) := by
  -- Step 1: Pick c ∈ S¹ with IsUnit (1 - c • W₀).det so unitaryCayley (c • W₀) is Hermitian
  have hc_ex : ∃ c : ℂ, ‖c‖ = 1 ∧ IsUnit (1 - c • W₀).det := by
    -- Polynomial p(z) = det(1 - z • W₀) has p(0) = 1 ≠ 0, so finite roots, hence misses some point on S¹
    let p : Polynomial ℂ :=
      ∑ σ : Equiv.Perm κ, Polynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i : κ, (Polynomial.C ((1 : Matrix κ κ ℂ) (σ i) i) - Polynomial.X * Polynomial.C (W₀ (σ i) i))
    have hp_eval : ∀ z : ℂ, p.eval z = (1 - z • W₀).det := by
      intro z
      simp only [p, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
      congr 1
    have hp_ne : p ≠ 0 := by
      intro h0
      have h1 := hp_eval 0
      rw [h0, Polynomial.eval_zero, zero_smul, sub_zero, Matrix.det_one] at h1
      exact zero_ne_one h1
    -- {exp (i k) | k : ℕ} is infinite on S¹
    have hinf : (Set.range (fun k : ℕ => Complex.exp ((k : ℂ) * Complex.I))).Infinite := by
      refine Set.infinite_range_of_injective fun a b hab => ?_
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hab
      have him := congrArg Complex.im hm
      simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.I_im,
        Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_mul,
        Complex.ofReal_ofNat, mul_one, mul_zero, add_zero, zero_mul, zero_add] at him
      have h2pi_re : ((2 : ℂ) * (Real.pi : ℂ)).re = 2 * Real.pi := by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [h2pi_re] at him
      by_cases hm0 : m = 0
      · rw [hm0, Int.cast_zero, zero_mul, add_zero] at him
        exact_mod_cast him
      · exfalso
        have hpi_rat : Irrational Real.pi := irrational_pi
        apply hpi_rat
        refine ⟨((a : ℤ) - (b : ℤ)) / (2 * m), ?_⟩
        push_cast
        have hmne : (2 * (m : ℝ)) ≠ 0 := mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hm0)
        rw [div_eq_iff hmne]
        linarith only [him]
    have hroots_fin : {z : ℂ | p.eval z = 0}.Finite :=
      (p.roots.toFinset.finite_toSet).subset fun z hz => by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]
        exact hz
    obtain ⟨c, ⟨k, rfl⟩, hc_not_root⟩ := (hinf.diff hroots_fin).nonempty
    refine ⟨Complex.exp ((k : ℂ) * Complex.I), ?_, ?_⟩
    · have : (k : ℂ) * Complex.I = ((k : ℝ) : ℂ) * Complex.I := by push_cast; rfl
      rw [this, Complex.norm_exp_ofReal_mul_I]
    · rw [isUnit_iff_ne_zero, ← hp_eval]
      exact hc_not_root
  obtain ⟨c, hcnorm, hcunit⟩ := hc_ex
  have hcstar : star c * c = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hcnorm]; norm_num
  have hcc : c * star c = 1 := by rw [mul_comm]; exact hcstar
  have hcW_unit : c • W₀ ∈ Matrix.unitaryGroup κ ℂ := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, hcstar, one_smul, ← Matrix.star_eq_conjTranspose]
      exact hW₀.1
    · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, hcc, one_smul, ← Matrix.star_eq_conjTranspose]
      exact hW₀.2
  have hC0 : (unitaryCayley (c • W₀)).IsHermitian := unitaryCayley_isHermitian hcW_unit hcunit
  set V₀ : Matrix κ κ ℂ := (hC0.eigenvectorUnitary : Matrix κ κ ℂ)
  have hV0H : V₀ᴴ * V₀ = 1 := Matrix.mem_unitaryGroup_iff'.mp hC0.eigenvectorUnitary.2
  have hHV0 : V₀ * V₀ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hC0.eigenvectorUnitary.2
  let d : κ → ℂ := fun i => star c * (((hC0.eigenvalues i : ℂ) - Complex.I) /
    ((hC0.eigenvalues i : ℂ) + Complex.I))
  have hV0W : V₀ᴴ * W₀ * V₀ = Matrix.diagonal d := by
    have hcW_eq := (inv_cayley_formula hcW_unit hcunit).2
    have hspec : unitaryCayley (c • W₀) = V₀ * Matrix.diagonal (fun i => (hC0.eigenvalues i : ℂ)) * V₀ᴴ := by
      simpa [Function.comp_def, Matrix.star_eq_conjTranspose, V₀] using hC0.spectral_theorem
    let dp : κ → ℂ := fun i => (hC0.eigenvalues i : ℂ) + Complex.I
    let dm : κ → ℂ := fun i => (hC0.eigenvalues i : ℂ) - Complex.I
    have hden_ne : ∀ i, dp i ≠ 0 := by
      intro i h0; have := congrArg Complex.im h0; simp [dp] at this
    have hHplus : unitaryCayley (c • W₀) + Complex.I • (1 : Matrix κ κ ℂ) =
        V₀ * Matrix.diagonal dp * V₀ᴴ := by
      have h1 : Complex.I • (1 : Matrix κ κ ℂ) = V₀ * Matrix.diagonal (fun _ => Complex.I) * V₀ᴴ := by
        have : Matrix.diagonal (fun _ : κ => Complex.I) = Complex.I • (1 : Matrix κ κ ℂ) := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [this, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hHV0]
      conv_lhs => rw [hspec, h1]
      rw [← Matrix.add_mul, ← Matrix.mul_add]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij, dp]
    have hHminus : unitaryCayley (c • W₀) - Complex.I • (1 : Matrix κ κ ℂ) =
        V₀ * Matrix.diagonal dm * V₀ᴴ := by
      have h1 : Complex.I • (1 : Matrix κ κ ℂ) = V₀ * Matrix.diagonal (fun _ => Complex.I) * V₀ᴴ := by
        have : Matrix.diagonal (fun _ : κ => Complex.I) = Complex.I • (1 : Matrix κ κ ℂ) := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [this, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hHV0]
      conv_lhs => rw [hspec, h1]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij, dm]
    have hHplus_inv : (unitaryCayley (c • W₀) + Complex.I • (1 : Matrix κ κ ℂ))⁻¹ =
        V₀ * Matrix.diagonal (fun i => (dp i)⁻¹) * V₀ᴴ := by
      rw [hHplus]
      apply Matrix.inv_eq_right_inv
      calc (V₀ * Matrix.diagonal dp * V₀ᴴ) * (V₀ * Matrix.diagonal (fun i => (dp i)⁻¹) * V₀ᴴ)
          = V₀ * (Matrix.diagonal dp * (V₀ᴴ * V₀) * Matrix.diagonal (fun i => (dp i)⁻¹)) * V₀ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = V₀ * Matrix.diagonal (fun i => dp i * (dp i)⁻¹) * V₀ᴴ := by
            rw [hV0H, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        _ = V₀ * Matrix.diagonal (fun _ => (1 : ℂ)) * V₀ᴴ := by
            congr 2; ext i j; by_cases hij : i = j
            · subst hij; simp [mul_inv_cancel₀ (hden_ne i)]
            · simp [hij]
        _ = 1 := by rw [Matrix.diagonal_one, Matrix.mul_one, hHV0]
    have hcW_diag : c • W₀ = V₀ * Matrix.diagonal (fun i => dm i / dp i) * V₀ᴴ := by
      conv_lhs => rw [hcW_eq]
      rw [hHminus, hHplus_inv]
      calc (V₀ * Matrix.diagonal dm * V₀ᴴ) * (V₀ * Matrix.diagonal (fun i => (dp i)⁻¹) * V₀ᴴ)
          = V₀ * (Matrix.diagonal dm * (V₀ᴴ * V₀) * Matrix.diagonal (fun i => (dp i)⁻¹)) * V₀ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = V₀ * Matrix.diagonal (fun i => dm i / dp i) * V₀ᴴ := by
            rw [hV0H, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            simp only [div_eq_mul_inv]
    have hW_diag : W₀ = V₀ * Matrix.diagonal d * V₀ᴴ := by
      have h1 := congrArg (star c • ·) hcW_diag
      dsimp only at h1
      rw [smul_smul, hcstar, one_smul, ← Matrix.smul_mul, ← Matrix.mul_smul] at h1
      rw [h1]
      congr 2; ext i j; by_cases hij : i = j <;> simp [d, dm, dp, hij]
    rw [hW_diag]
    calc V₀ᴴ * (V₀ * Matrix.diagonal d * V₀ᴴ) * V₀
        = (V₀ᴴ * V₀) * Matrix.diagonal d * (V₀ᴴ * V₀) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d := by rw [hV0H, Matrix.one_mul, Matrix.mul_one]
  have hd_norm : ∀ i, ‖d i‖ = 1 := by
    intro i
    simp only [d, ← exp_pi_add_two_arctan_mul_I, norm_mul, norm_star, hcnorm, one_mul,
      Complex.norm_exp_ofReal_mul_I]
  -- Step 2: Diagonalize the Hermitian submatrix of V₀ᴴ * H₀ * V₀ on I₁ = {i | d i = 1}
  let I₁ := {i : κ // d i = 1}
  let H₁ : Matrix I₁ I₁ ℂ := fun i j => (V₀ᴴ * H₀ * V₀) i.val j.val
  have hH1_herm : H₁.IsHermitian := by
    ext i j
    have hVHV : (V₀ᴴ * H₀ * V₀).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hH₀.eq, Matrix.mul_assoc]
    exact congrFun (congrFun hVHV.eq i.val) j.val
  set U₁ : Matrix I₁ I₁ ℂ := (hH1_herm.eigenvectorUnitary : Matrix I₁ I₁ ℂ)
  have hU1H : U₁ᴴ * U₁ = 1 := Matrix.mem_unitaryGroup_iff'.mp hH1_herm.eigenvectorUnitary.2
  have hHU1 : U₁ * U₁ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH1_herm.eigenvectorUnitary.2
  let V₁ : Matrix κ κ ℂ := fun i j =>
    if hi : d i = 1 then
      if hj : d j = 1 then U₁ ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else if i = j then 1 else 0
  have hV1_unit : V₁ ∈ Matrix.unitaryGroup κ ℂ := by
    have h1 : V₁ᴴ * V₁ = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
      by_cases hi : d i = 1 <;> by_cases hj : d j = 1
      · have hsum : ∑ k : κ, star (V₁ k i) * V₁ k j =
            ∑ k : I₁, star (U₁ k ⟨i, hi⟩) * U₁ k ⟨j, hj⟩ := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => d k = 1)]
          have hzero : ∑ k ∈ Finset.univ.filter (fun k => ¬ d k = 1), star (V₁ k i) * V₁ k j = 0 :=
            Finset.sum_eq_zero fun k hk => by
              have hnk : ¬ d k = 1 := (Finset.mem_filter.mp hk).2
              have hki : k ≠ i := fun h => hnk (h ▸ hi)
              simp [V₁, hnk, hki]
          rw [hzero, add_zero]
          refine Finset.sum_bij
            (fun (k : κ) (hk : k ∈ Finset.univ.filter fun k => d k = 1) =>
              (⟨k, (Finset.mem_filter.mp hk).2⟩ : I₁))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun ⟨k, hk⟩ _ => ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩, rfl⟩)
            (fun k hk => by have hdk : d k = 1 := (Finset.mem_filter.mp hk).2; simp [V₁, hdk, hi, hj])
        rw [hsum]
        have h := congrFun (congrFun hU1H ⟨i, hi⟩) ⟨j, hj⟩
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Subtype.mk.injEq] at h
        exact h
      · have hij : i ≠ j := fun h => hj (h ▸ hi)
        rw [if_neg hij]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : d k = 1
        · simp [V₁, hk, hj]
        · have hki : k ≠ i := fun h => hk (h ▸ hi)
          simp [V₁, hk, hki]
      · have hij : i ≠ j := fun h => hi (h ▸ hj)
        rw [if_neg hij]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : d k = 1
        · simp [V₁, hk, hi]
        · have hkj : k ≠ j := fun h => hk (h ▸ hj)
          simp [V₁, hk, hkj]
      · calc ∑ k : κ, star (V₁ k i) * V₁ k j
            = ∑ k : κ, if k = i then (if k = j then (1 : ℂ) else 0) else 0 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              by_cases hk : d k = 1
              · have hki : k ≠ i := fun h => hi (h ▸ hk)
                simp [V₁, hk, hi, hki]
              · by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [V₁, hk, hi, hj, hki, hkj]
          _ = if i = j then 1 else 0 := by simp [Finset.sum_ite_eq']
    exact ⟨by rwa [Matrix.star_eq_conjTranspose],
      by rw [Matrix.star_eq_conjTranspose]; exact Matrix.mul_eq_one_comm.mp h1⟩
  have hV1_comm_d : Matrix.diagonal d * V₁ = V₁ * Matrix.diagonal d := by
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hi : d i = 1 <;> by_cases hj : d j = 1
    · rw [hi, hj, one_mul, mul_one]
    · simp [V₁, hi, hj]
    · have hij : i ≠ j := fun h => hi (h ▸ hj)
      simp [V₁, hi, hj, hij]
    · by_cases hij : i = j
      · subst hij; simp [V₁, hi]
      · simp [V₁, hi, hij]
  let Q : Matrix κ κ ℂ := V₀ * V₁
  let μ : κ → ℝ := fun i => if hi : d i = 1 then hH1_herm.eigenvalues ⟨i, hi⟩ else 0
  have hV1H : V₁ᴴ * V₁ = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact hV1_unit.1
  have hHV1 : V₁ * V₁ᴴ = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact hV1_unit.2
  have hQ_unit : Q ∈ Matrix.unitaryGroup κ ℂ := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc V₀ᴴ V₀, hV0H, Matrix.one_mul, hV1H]
    · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc V₁ V₁ᴴ, hHV1, Matrix.one_mul, hHV0]
  refine ⟨Q, d, μ, hQ_unit, hd_norm, ?_, ?_⟩
  · calc Qᴴ * W₀ * Q = V₁ᴴ * (V₀ᴴ * W₀ * V₀) * V₁ := by simp only [Q, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = V₁ᴴ * Matrix.diagonal d * V₁ := by rw [hV0W]
      _ = V₁ᴴ * (V₁ * Matrix.diagonal d) := by rw [Matrix.mul_assoc, hV1_comm_d]
      _ = Matrix.diagonal d := by rw [← Matrix.mul_assoc, hV1H, Matrix.one_mul]
  · intro i j hi hj
    have hspec1 : U₁ᴴ * H₁ * U₁ = Matrix.diagonal (fun k => (hH1_herm.eigenvalues k : ℂ)) := by
      have h := hH1_herm.spectral_theorem
      have h' : H₁ = U₁ * Matrix.diagonal (fun k => (hH1_herm.eigenvalues k : ℂ)) * U₁ᴴ := by
        simpa [Function.comp_def, Matrix.star_eq_conjTranspose, U₁] using h
      conv_lhs => rw [h']
      calc U₁ᴴ * (U₁ * Matrix.diagonal (fun k => (hH1_herm.eigenvalues k : ℂ)) * U₁ᴴ) * U₁
          = (U₁ᴴ * U₁) * Matrix.diagonal (fun k => (hH1_herm.eigenvalues k : ℂ)) * (U₁ᴴ * U₁) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun k => (hH1_herm.eigenvalues k : ℂ)) := by
            rw [hU1H, Matrix.one_mul, Matrix.mul_one]
    have hEntry : (Qᴴ * H₀ * Q) i j = (U₁ᴴ * H₁ * U₁) ⟨i, hi⟩ ⟨j, hj⟩ := by
      set M : Matrix κ κ ℂ := V₀ᴴ * H₀ * V₀
      have h1 : Qᴴ * H₀ * Q = V₁ᴴ * M * V₁ := by
        simp only [Q, M, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [h1]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      have hsum1 : ∀ x, ∑ y : κ, star (V₁ y i) * M y x =
          ∑ y : I₁, star (U₁ y ⟨i, hi⟩) * M y.val x := by
        intro x
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => d k = 1)]
        have hz : ∑ y ∈ Finset.univ.filter (fun k => ¬ d k = 1),
            star (V₁ y i) * M y x = 0 :=
          Finset.sum_eq_zero fun y hy => by
            have hny := (Finset.mem_filter.mp hy).2
            have hyi : y ≠ i := fun h => hny (h ▸ hi)
            simp [V₁, hny, hyi]
        rw [hz, add_zero]
        refine Finset.sum_bij
          (fun (y : κ) (hy : y ∈ Finset.univ.filter fun k => d k = 1) =>
            (⟨y, (Finset.mem_filter.mp hy).2⟩ : I₁))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun ⟨y, hy⟩ _ => ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩, rfl⟩)
          (fun y hy => by have hdy := (Finset.mem_filter.mp hy).2; simp [V₁, hdy, hi])
      simp_rw [hsum1]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => d k = 1)]
      have hz : ∑ x ∈ Finset.univ.filter (fun k => ¬ d k = 1),
          (∑ y : I₁, star (U₁ y ⟨i, hi⟩) * M y.val x) * V₁ x j = 0 :=
        Finset.sum_eq_zero fun x hx => by
          have hnx := (Finset.mem_filter.mp hx).2
          have hxj : x ≠ j := fun h => hnx (h ▸ hj)
          simp [V₁, hnx, hxj]
      rw [hz, add_zero]
      refine Finset.sum_bij
        (fun (x : κ) (hx : x ∈ Finset.univ.filter fun k => d k = 1) =>
          (⟨x, (Finset.mem_filter.mp hx).2⟩ : I₁))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun ⟨x, hx⟩ _ => ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩, rfl⟩)
        (fun x hx => by
          have hdx := (Finset.mem_filter.mp hx).2
          simp only [V₁, hdx, hj, ↓reduceDIte, H₁, M])
    rw [hEntry, hspec1]
    by_cases hij : i = j
    · subst hij; simp [Matrix.diagonal_apply, μ, hi]
    · have hne : (⟨i, hi⟩ : I₁) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Subtype.val h)
      simp [Matrix.diagonal_apply, hne, hij]

/-- Helper: `souriauVel A t₀` induces a real bilinear form on real fixed vectors `theta0 x x`. -/
theorem souriauVel_im_zero_on_ker {n : ℕ} {A : ℝ → CZ.Mat n}
    (hA : ∀ v, ContDiff ℝ 1 (fun t => A t v))
    (hsymp : ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (A t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1)
    {x y : CZ.V n} (hAx : A t₀ x = x) (hAy : A t₀ y = y) :
    (dotProduct (star (theta0 x x)) ((souriauVel A t₀).mulVec (theta0 y y))).im = 0 := by
  have hAt₀ := hsymp t₀ ht₀
  have hH := souriauVel_isHermitian hA hsymp ht₀
  have hW'T : (souriauWDeriv A t₀)ᵀ = souriauWDeriv A t₀ := by
    ext α β
    have heq : ∀ s ∈ Set.Icc (0 : ℝ) 1, souriauW (A s) β α = souriauW (A s) α β := fun s hs =>
      congrFun (congrFun (souriauW_transpose (hsymp s hs)) α) β
    have hd1 := (differentiableAt_souriauW_entry hA hAt₀ β α).hasDerivAt.hasDerivWithinAt (s := Set.Icc 0 1)
    have hd2 := (differentiableAt_souriauW_entry hA hAt₀ α β).hasDerivAt.hasDerivWithinAt (s := Set.Icc 0 1)
    have hu := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1) t₀ ht₀
    exact hu.eq_deriv _ (hd1.congr (fun s hs => (heq s hs).symm) (heq t₀ ht₀).symm) hd2
  have hfix : ∀ z, A t₀ z = z → (souriauW (A t₀))ᴴ.mulVec (theta0 z z) = theta0 z z := by
    intro z hAz
    have h := (souriauW_mulVec_diag_iff hAt₀ z).mpr hAz
    have h2 := congrArg ((souriauW (A t₀))ᴴ.mulVec) h
    rw [Matrix.mulVec_mulVec, souriauW_conjTranspose_mul hAt₀, Matrix.one_mulVec] at h2
    exact h2.symm
  have hsimp : ∀ z w, A t₀ z = z → A t₀ w = w →
      dotProduct (star (theta0 z z)) ((souriauVel A t₀).mulVec (theta0 w w)) =
        (-Complex.I) * dotProduct (theta0 z z) ((souriauWDeriv A t₀).mulVec (theta0 w w)) := by
    intro z w hAz hAw
    unfold souriauVel
    rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
      star_theta0_diag]
    congr 1
    have hHT : ((souriauW (A t₀))ᴴ)ᵀ = (souriauW (A t₀))ᴴ := by
      ext α β
      have h := congrFun (congrFun (souriauW_transpose hAt₀) α) β
      simpa only [Matrix.transpose_apply, Matrix.conjTranspose_apply] using (congrArg star h).symm
    calc dotProduct (theta0 z z) ((souriauW (A t₀))ᴴ.mulVec ((souriauWDeriv A t₀).mulVec (theta0 w w)))
        = dotProduct (Matrix.vecMul (theta0 z z) (souriauW (A t₀))ᴴ)
            ((souriauWDeriv A t₀).mulVec (theta0 w w)) := Matrix.dotProduct_mulVec _ _ _
      _ = dotProduct (((souriauW (A t₀))ᴴ)ᵀ.mulVec (theta0 z z))
            ((souriauWDeriv A t₀).mulVec (theta0 w w)) := by rw [Matrix.mulVec_transpose]
      _ = dotProduct (theta0 z z) ((souriauWDeriv A t₀).mulVec (theta0 w w)) := by
            rw [hHT, hfix z hAz]
  have hsym : dotProduct (star (theta0 x x)) ((souriauVel A t₀).mulVec (theta0 y y)) =
      dotProduct (star (theta0 y y)) ((souriauVel A t₀).mulVec (theta0 x x)) := by
    rw [hsimp x y hAx hAy, hsimp y x hAy hAx]
    congr 1
    calc dotProduct (theta0 x x) ((souriauWDeriv A t₀).mulVec (theta0 y y))
        = dotProduct (Matrix.vecMul (theta0 x x) (souriauWDeriv A t₀)) (theta0 y y) :=
          Matrix.dotProduct_mulVec _ _ _
      _ = dotProduct ((souriauWDeriv A t₀)ᵀ.mulVec (theta0 x x)) (theta0 y y) := by
          rw [Matrix.mulVec_transpose]
      _ = dotProduct (theta0 y y) ((souriauWDeriv A t₀).mulVec (theta0 x x)) := by
          rw [hW'T, dotProduct_comm]
  have hconj : star (dotProduct (star (theta0 x x)) ((souriauVel A t₀).mulVec (theta0 y y))) =
      dotProduct (star (theta0 y y)) ((souriauVel A t₀).mulVec (theta0 x x)) := by
    calc star (dotProduct (star (theta0 x x)) ((souriauVel A t₀).mulVec (theta0 y y)))
        = dotProduct (star ((souriauVel A t₀).mulVec (theta0 y y))) (theta0 x x) := by
          unfold dotProduct; rw [star_sum]
          refine Finset.sum_congr rfl fun α _ => by simp [star_mul', mul_comm]
      _ = dotProduct (Matrix.vecMul (star (theta0 y y)) (souriauVel A t₀)) (theta0 x x) := by
          congr 1
          funext α
          simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, star_sum, star_mul']
          refine Finset.sum_congr rfl fun β _ => ?_
          have hHij : star (souriauVel A t₀ α β) = souriauVel A t₀ β α :=
            congrFun (congrFun hH.eq β) α
          rw [hHij, mul_comm]
      _ = dotProduct (star (theta0 y y)) ((souriauVel A t₀).mulVec (theta0 x x)) :=
          (Matrix.dotProduct_mulVec _ _ _).symm
  exact Complex.conj_eq_iff_im.mp (hconj.trans hsym.symm)

/-- Complexification of a real subspace `M ⊆ CZ.V n` via `Qᴴ *ᵥ (theta0 x x + i theta0 y y)`. -/
def liftKerSubmodule {n : ℕ} (Q : Matrix (Idx n) (Idx n) ℂ) (M : Submodule ℝ (CZ.V n)) :
    Submodule ℂ (Idx n → ℂ) where
  carrier := {v | ∃ x ∈ M, ∃ y ∈ M, v = Qᴴ.mulVec (theta0 x x + Complex.I • theta0 y y)}
  zero_mem' := ⟨0, M.zero_mem, 0, M.zero_mem, by
    have h0 : theta0 (0 : CZ.V n) 0 = 0 := by funext α; simp [theta0_diag]
    simp [h0]⟩
  add_mem' := by
    rintro _ _ ⟨x₁, hx₁, y₁, hy₁, rfl⟩ ⟨x₂, hx₂, y₂, hy₂, rfl⟩
    refine ⟨x₁ + x₂, M.add_mem hx₁ hx₂, y₁ + y₂, M.add_mem hy₁ hy₂, ?_⟩
    rw [theta0_add, theta0_add, smul_add, ← Matrix.mulVec_add]
    apply congrArg (Qᴴ.mulVec); funext α; simp only [Pi.add_apply]; ring
  smul_mem' := by
    rintro z _ ⟨x, hx, y, hy, rfl⟩
    refine ⟨z.re • x - z.im • y, M.sub_mem (M.smul_mem _ hx) (M.smul_mem _ hy),
      z.im • x + z.re • y, M.add_mem (M.smul_mem _ hx) (M.smul_mem _ hy), ?_⟩
    rw [← Matrix.mulVec_smul]
    apply congrArg (Qᴴ.mulVec)
    funext α
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, theta0_diag, map_sub, map_add,
      map_smul, Pi.sub_apply]
    have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
    conv_lhs => rw [hz]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring

theorem finrank_liftKerSubmodule {n : ℕ} {Q : Matrix (Idx n) (Idx n) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Idx n) ℂ) (M : Submodule ℝ (CZ.V n)) :
    Module.finrank ℂ (liftKerSubmodule Q M) = Module.finrank ℝ M := by
  have hHQ : Q * Qᴴ = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact hQ.2
  let e : (M × M) ≃ₗ[ℝ] liftKerSubmodule Q M :=
    { toFun := fun p => ⟨Qᴴ.mulVec (theta0 p.1.val p.1.val + Complex.I • theta0 p.2.val p.2.val),
        ⟨p.1.val, p.1.2, p.2.val, p.2.2, rfl⟩⟩
      map_add' := fun p q => by
        apply Subtype.ext
        change Qᴴ.mulVec _ = Qᴴ.mulVec _ + Qᴴ.mulVec _
        rw [← Matrix.mulVec_add]; apply congrArg (Qᴴ.mulVec)
        funext α
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, theta0_add, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        ring
      map_smul' := fun r p => by
        apply Subtype.ext
        change Qᴴ.mulVec _ = r • Qᴴ.mulVec _
        rw [← Matrix.mulVec_smul]
        apply congrArg (Qᴴ.mulVec); funext α
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, theta0_smul_real,
          Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
        ring
      invFun := fun v =>
        let w := Q.mulVec v.val
        let x : CZ.V n := (toRealVec n).symm (fun α => (2⁻¹ : ℝ) * (w α).re)
        let y : CZ.V n := (toRealVec n).symm (fun α => (2⁻¹ : ℝ) * (w α).im)
        have hxy : x ∈ M ∧ y ∈ M := by
          obtain ⟨x', hx', y', hy', hv⟩ := v.2
          have hw : w = theta0 x' x' + Complex.I • theta0 y' y' := by
            simp only [w, hv, Matrix.mulVec_mulVec, hHQ, Matrix.one_mulVec]
          have hxx : x = x' := by
            apply (toRealVec n).injective; funext α
            simp only [x, LinearEquiv.apply_symm_apply, hw, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul, theta0_diag, Complex.add_re, Complex.ofReal_re, Complex.I_mul_re,
              Complex.ofReal_im, sub_zero]
            ring
          have hyy : y = y' := by
            apply (toRealVec n).injective; funext α
            simp only [y, LinearEquiv.apply_symm_apply, hw, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul, theta0_diag, Complex.add_im, Complex.ofReal_im, Complex.I_mul_im,
              Complex.ofReal_re, zero_add]
            ring
          exact ⟨hxx ▸ hx', hyy ▸ hy'⟩
        (⟨x, hxy.1⟩, ⟨y, hxy.2⟩)
      left_inv := fun ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩ => by
        apply Prod.ext <;> apply Subtype.ext
        · apply (toRealVec n).injective; funext α
          simp only [LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, hHQ, Matrix.one_mulVec,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, theta0_diag, Complex.add_re,
            Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im, sub_zero]
          ring
        · apply (toRealVec n).injective; funext α
          simp only [LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, hHQ, Matrix.one_mulVec,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, theta0_diag, Complex.add_im,
            Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re, zero_add]
          ring
      right_inv := fun v => by
        apply Subtype.ext
        obtain ⟨x', hx', y', hy', hv⟩ := v.2
        have hw : Q.mulVec v.val = theta0 x' x' + Complex.I • theta0 y' y' := by
          rw [hv, Matrix.mulVec_mulVec, hHQ, Matrix.one_mulVec]
        rw [hv]
        apply congrArg (Qᴴ.mulVec); funext α
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, theta0_diag,
          LinearEquiv.apply_symm_apply, hw, Complex.add_re, Complex.ofReal_re, Complex.I_mul_re,
          Complex.ofReal_im, sub_zero, neg_zero, add_zero, Complex.add_im, Complex.I_mul_im,
          zero_add]
        push_cast
        ring }
  have hreal_dim : Module.finrank ℝ (liftKerSubmodule Q M) = 2 * Module.finrank ℝ M := by
    rw [← e.finrank_eq, Module.finrank_prod, two_mul]
  have hcmplx_dim : Module.finrank ℝ (liftKerSubmodule Q M) = 2 * Module.finrank ℂ (liftKerSubmodule Q M) := by
    have h := Module.finrank_mul_finrank ℝ ℂ (liftKerSubmodule Q M)
    rw [Complex.finrank_real_complex] at h
    exact h.symm
  omega

/-- Sylvester's law of inertia connecting `CZ.signature A t₀ s_val` to the eigenvalues `μ` of
`Qᴴ * souriauVel A t₀ * Q` on `{i | d i = 1}`. -/
theorem signature_eq_eigenvalue_counts {n : ℕ} {A : ℝ → CZ.Mat n}
    (hA : ∀ v, ContDiff ℝ 1 (fun t => A t v))
    (hsymp : ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (A t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1)
    {s_val : ℤ} (hsig : CZ.signature A t₀ s_val)
    {Q : Matrix (Idx n) (Idx n) ℂ} {d : Idx n → ℂ} {μ : Idx n → ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (Idx n) ℂ)
    (hWdiag : Qᴴ * souriauW (A t₀) * Q = Matrix.diagonal d)
    (hHdiag : ∀ i j, d i = 1 → d j = 1 →
      (Qᴴ * souriauVel A t₀ * Q) i j = if i = j then (μ i : ℂ) else 0) :
    (∀ i, d i = 1 → μ i ≠ 0) ∧
    (Finset.univ.filter fun i => d i = 1 ∧ 0 < μ i).card -
      ((Finset.univ.filter fun i => d i = 1 ∧ μ i < 0).card : ℤ) = s_val ∧
    ((Finset.univ.filter fun i => d i = 1 ∧ 0 < μ i).card : ℤ) +
      (Finset.univ.filter fun i => d i = 1 ∧ μ i < 0).card =
      (Finset.univ.filter fun i => d i = 1).card := by
  obtain ⟨U, Wsub, hUW, hUpos, hWneg, hs_eq⟩ := hsig
  have hAt₀ := hsymp t₀ ht₀
  have hQH : Qᴴ * Q = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact hQ.1
  have hHQ : Q * Qᴴ = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact hQ.2
  have hsupp : ∀ x : CZ.V n, A t₀ x = x → ∀ i, d i ≠ 1 → (Qᴴ.mulVec (theta0 x x)) i = 0 := by
    intro x hAx i hdi
    have hfix : (souriauW (A t₀)).mulVec (theta0 x x) = theta0 x x :=
      (souriauW_mulVec_diag_iff hAt₀ x).mpr hAx
    have h1 : (Matrix.diagonal d).mulVec (Qᴴ.mulVec (theta0 x x)) = Qᴴ.mulVec (theta0 x x) := by
      calc (Matrix.diagonal d).mulVec (Qᴴ.mulVec (theta0 x x))
          = (Qᴴ * souriauW (A t₀) * Q * Qᴴ).mulVec (theta0 x x) := by
            rw [← hWdiag, Matrix.mulVec_mulVec]
        _ = (Qᴴ * souriauW (A t₀)).mulVec (theta0 x x) := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, hHQ, Matrix.mul_one]
        _ = Qᴴ.mulVec ((souriauW (A t₀)).mulVec (theta0 x x)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = Qᴴ.mulVec (theta0 x x) := by rw [hfix]
    have hi := congrFun h1 i
    simp only [Matrix.mulVec_diagonal] at hi
    have hsub : (d i - 1) * (Qᴴ.mulVec (theta0 x x)) i = 0 := by linear_combination hi
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hdi)
  -- Quadratic form of `Qᴴ * souriauVel A t₀ * Q` on `v = Qᴴ *ᵥ (theta0 x x + i theta0 y y)`
  have hquad_eval : ∀ x y : CZ.V n, A t₀ x = x → A t₀ y = y →
      let v := Qᴴ.mulVec (theta0 x x + Complex.I • theta0 y y)
      (∑ i ∈ Finset.univ.filter fun i => d i = 1, μ i * Complex.normSq (v i)) =
        4 * (CZ.std x (deriv (fun s => A s x) t₀) + CZ.std y (deriv (fun s => A s y) t₀)) := by
    intro x y hAx hAy v
    have hv_supp : ∀ i, d i ≠ 1 → v i = 0 := by
      intro i hdi
      simp only [v, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        hsupp x hAx i hdi, hsupp y hAy i hdi, smul_zero, add_zero]
    have hlhs : dotProduct (star v) ((Qᴴ * souriauVel A t₀ * Q).mulVec v) =
        ((∑ i ∈ Finset.univ.filter fun i => d i = 1, μ i * Complex.normSq (v i) : ℝ) : ℂ) := by
      unfold dotProduct
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => d i = 1)]
      have hz1 : ∑ i ∈ Finset.univ.filter (fun i => ¬ d i = 1),
          star v i * (Qᴴ * souriauVel A t₀ * Q).mulVec v i = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [Pi.star_apply, hv_supp i (Finset.mem_filter.mp hi).2, star_zero, zero_mul]
      rw [hz1, add_zero, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hdi : d i = 1 := (Finset.mem_filter.mp hi).2
      have hrow : (Qᴴ * souriauVel A t₀ * Q).mulVec v i = (μ i : ℂ) * v i := by
        simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => d j = 1)]
        have hz2 : ∑ j ∈ Finset.univ.filter (fun j => ¬ d j = 1),
            (Qᴴ * souriauVel A t₀ * Q) i j * v j = 0 :=
          Finset.sum_eq_zero fun j hj => by
            rw [hv_supp j (Finset.mem_filter.mp hj).2, mul_zero]
        rw [hz2, add_zero]
        calc ∑ j ∈ Finset.univ.filter (fun j => d j = 1), (Qᴴ * souriauVel A t₀ * Q) i j * v j
            = ∑ j ∈ Finset.univ.filter (fun j => d j = 1), if i = j then (μ i : ℂ) * v j else 0 :=
              Finset.sum_congr rfl fun j hj => by
                rw [hHdiag i j hdi (Finset.mem_filter.mp hj).2]
                split_ifs <;> simp
          _ = (μ i : ℂ) * v i := by simp [Finset.sum_ite_eq, hi]
      rw [hrow, Pi.star_apply, Complex.ofReal_mul]
      have hns : star (v i) * v i = (Complex.normSq (v i) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      calc star (v i) * ((μ i : ℂ) * v i) = (μ i : ℂ) * (star (v i) * v i) := by ring
        _ = (μ i : ℂ) * (Complex.normSq (v i) : ℂ) := by rw [hns]
    have hrhs : dotProduct (star v) ((Qᴴ * souriauVel A t₀ * Q).mulVec v) =
        dotProduct (star (theta0 x x + Complex.I • theta0 y y))
          ((souriauVel A t₀).mulVec (theta0 x x + Complex.I • theta0 y y)) := by
      have hQv : Q.mulVec v = theta0 x x + Complex.I • theta0 y y := by
        simp only [v, Matrix.mulVec_mulVec, hHQ, Matrix.one_mulVec]
      have hstarQv : star (Q.mulVec v) = Matrix.vecMul (star v) Qᴴ := by
        funext α
        simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply,
          star_sum, star_mul', mul_comm]
      calc dotProduct (star v) ((Qᴴ * souriauVel A t₀ * Q).mulVec v)
          = dotProduct (Matrix.vecMul (star v) Qᴴ) ((souriauVel A t₀ * Q).mulVec v) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        _ = dotProduct (star (Q.mulVec v)) ((souriauVel A t₀).mulVec (Q.mulVec v)) := by
            rw [← hstarQv, ← Matrix.mulVec_mulVec]
        _ = dotProduct (star (theta0 x x + Complex.I • theta0 y y))
              ((souriauVel A t₀).mulVec (theta0 x x + Complex.I • theta0 y y)) := by rw [hQv]
    have hexpand : (dotProduct (star (theta0 x x + Complex.I • theta0 y y))
        ((souriauVel A t₀).mulVec (theta0 x x + Complex.I • theta0 y y))).re =
        4 * (CZ.std x (deriv (fun s => A s x) t₀) + CZ.std y (deriv (fun s => A s y) t₀)) := by
      set u := theta0 x x
      set w := theta0 y y
      set H := souriauVel A t₀
      rw [star_add, star_smul, Complex.star_def, Complex.conj_I, Matrix.mulVec_add,
        Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul]
      simp only [smul_eq_mul, neg_mul, Complex.add_re, Complex.neg_re, Complex.I_mul_re,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
        neg_neg, add_zero, zero_add]
      rw [souriauVel_quad_eq_four_std hA hsymp ht₀ hAx,
        souriauVel_quad_eq_four_std hA hsymp ht₀ hAy,
        souriauVel_im_zero_on_ker hA hsymp ht₀ hAx hAy,
        souriauVel_im_zero_on_ker hA hsymp ht₀ hAy hAx]
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
        Complex.re_ofNat, Complex.im_ofNat, zero_mul, mul_zero, sub_zero, add_zero]
      ring
    have hre := congrArg Complex.re (hlhs.symm.trans hrhs)
    rwa [Complex.ofReal_re, hexpand] at hre
  -- Bound finrank U ≤ #pos and finrank Wsub ≤ #neg using injective projections!
  let Ipos := Finset.univ.filter fun i : Idx n => d i = 1 ∧ 0 < μ i
  let Ineg := Finset.univ.filter fun i : Idx n => d i = 1 ∧ μ i < 0
  let Iker := Finset.univ.filter fun i : Idx n => d i = 1
  have hU_le : Module.finrank ℝ U ≤ Ipos.card := by
    rw [← finrank_liftKerSubmodule hQ U]
    let proj : liftKerSubmodule Q U →ₗ[ℂ] (Ipos → ℂ) :=
      { toFun := fun v i => v.val i.val
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective proj := by
      intro v₁ v₂ hEq
      apply sub_eq_zero.mp
      set v := v₁ - v₂
      have hv_proj : ∀ i ∈ Ipos, v.val i = 0 := fun i hi => by
        have := congrFun hEq ⟨i, hi⟩
        exact sub_eq_zero.mpr this
      obtain ⟨x, hx, y, hy, hv_eq⟩ := v.2
      have hxker : A t₀ x = x := by
        have hmem : x ∈ LinearMap.ker (A t₀ - LinearMap.id) := hUW ▸ Submodule.mem_sup_left hx
        exact sub_eq_zero.mp (LinearMap.mem_ker.mp hmem)
      have hyker : A t₀ y = y := by
        have hmem : y ∈ LinearMap.ker (A t₀ - LinearMap.id) := hUW ▸ Submodule.mem_sup_left hy
        exact sub_eq_zero.mp (LinearMap.mem_ker.mp hmem)
      have hquad := hquad_eval x y hxker hyker
      rw [← hv_eq] at hquad
      have hle0 : ∑ i ∈ Iker, μ i * Complex.normSq (v.val i) ≤ 0 := by
        refine Finset.sum_nonpos fun i hi => ?_
        have hdi : d i = 1 := (Finset.mem_filter.mp hi).2
        by_cases hμ : 0 < μ i
        · have hi_pos : i ∈ Ipos := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi, hμ⟩
          rw [hv_proj i hi_pos, map_zero, mul_zero]
        · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hμ) (Complex.normSq_nonneg _)
      have hx0 : x = 0 := by
        by_contra hxne
        have h1 : 0 < CZ.std x (deriv (fun s => A s x) t₀) := hUpos x hx hxne
        have h2 : 0 ≤ CZ.std y (deriv (fun s => A s y) t₀) := by
          by_cases hyne : y = 0
          · subst hyne; simp [CZ.std]
          · exact (hUpos y hy hyne).le
        linarith only [hquad, hle0, h1, h2]
      have hy0 : y = 0 := by
        by_contra hyne
        have h1 : 0 < CZ.std y (deriv (fun s => A s y) t₀) := hUpos y hy hyne
        rw [hx0] at hquad
        have hstd0 : CZ.std (0 : CZ.V n) (deriv (fun s => A s 0) t₀) = 0 := by simp [CZ.std]
        rw [hstd0, zero_add] at hquad
        linarith only [hquad, hle0, h1]
      apply Subtype.ext
      rw [hv_eq, hx0, hy0]
      have h0 : theta0 (0 : CZ.V n) 0 = 0 := by funext α; simp [theta0_diag]
      simp [h0]
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simpa only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, smul_eq_mul,
      mul_one, Finset.card_univ, Fintype.card_coe] using hle
  have hW_le : Module.finrank ℝ Wsub ≤ Ineg.card := by
    rw [← finrank_liftKerSubmodule hQ Wsub]
    let proj : liftKerSubmodule Q Wsub →ₗ[ℂ] (Ineg → ℂ) :=
      { toFun := fun v i => v.val i.val
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective proj := by
      intro v₁ v₂ hEq
      apply sub_eq_zero.mp
      set v := v₁ - v₂
      have hv_proj : ∀ i ∈ Ineg, v.val i = 0 := fun i hi => by
        have := congrFun hEq ⟨i, hi⟩
        exact sub_eq_zero.mpr this
      obtain ⟨x, hx, y, hy, hv_eq⟩ := v.2
      have hxker : A t₀ x = x := by
        have hmem : x ∈ LinearMap.ker (A t₀ - LinearMap.id) := hUW ▸ Submodule.mem_sup_right hx
        exact sub_eq_zero.mp (LinearMap.mem_ker.mp hmem)
      have hyker : A t₀ y = y := by
        have hmem : y ∈ LinearMap.ker (A t₀ - LinearMap.id) := hUW ▸ Submodule.mem_sup_right hy
        exact sub_eq_zero.mp (LinearMap.mem_ker.mp hmem)
      have hquad := hquad_eval x y hxker hyker
      rw [← hv_eq] at hquad
      have hge0 : 0 ≤ ∑ i ∈ Iker, μ i * Complex.normSq (v.val i) := by
        refine Finset.sum_nonneg fun i hi => ?_
        have hdi : d i = 1 := (Finset.mem_filter.mp hi).2
        by_cases hμ : μ i < 0
        · have hi_neg : i ∈ Ineg := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi, hμ⟩
          rw [hv_proj i hi_neg, map_zero, mul_zero]
        · exact mul_nonneg (le_of_not_gt hμ) (Complex.normSq_nonneg _)
      have hx0 : x = 0 := by
        by_contra hxne
        have h1 : CZ.std x (deriv (fun s => A s x) t₀) < 0 := hWneg x hx hxne
        have h2 : CZ.std y (deriv (fun s => A s y) t₀) ≤ 0 := by
          by_cases hyne : y = 0
          · subst hyne; simp [CZ.std]
          · exact (hWneg y hy hyne).le
        linarith only [hquad, hge0, h1, h2]
      have hy0 : y = 0 := by
        by_contra hyne
        have h1 : CZ.std y (deriv (fun s => A s y) t₀) < 0 := hWneg y hy hyne
        rw [hx0] at hquad
        have hstd0 : CZ.std (0 : CZ.V n) (deriv (fun s => A s 0) t₀) = 0 := by simp [CZ.std]
        rw [hstd0, zero_add] at hquad
        linarith only [hquad, hge0, h1]
      apply Subtype.ext
      rw [hv_eq, hx0, hy0]
      have h0 : theta0 (0 : CZ.V n) 0 = 0 := by funext α; simp [theta0_diag]
      simp [h0]
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simpa only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, smul_eq_mul,
      mul_one, Finset.card_univ, Fintype.card_coe] using hle
  -- Also `finrank ℝ (ker (A t₀ - id)) = Iker.card` via `liftKerSubmodule Q (ker (A t₀ - id)) ≃ₗ[ℂ] (Iker → ℂ)`!
  have hker_dim : Module.finrank ℝ (LinearMap.ker (A t₀ - LinearMap.id)) = Iker.card := by
    rw [← finrank_liftKerSubmodule hQ (LinearMap.ker (A t₀ - LinearMap.id))]
    let e : liftKerSubmodule Q (LinearMap.ker (A t₀ - LinearMap.id)) ≃ₗ[ℂ] (Iker → ℂ) :=
      { toFun := fun v i => v.val i.val
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun f =>
          let w : Idx n → ℂ := fun i => if hi : i ∈ Iker then f ⟨i, hi⟩ else 0
          have hw_fix : (souriauW (A t₀)).mulVec (Q.mulVec w) = Q.mulVec w := by
            have h1 : (Matrix.diagonal d).mulVec w = w := by
              funext i
              simp only [Matrix.mulVec_diagonal, w]
              by_cases hi : i ∈ Iker
              · have hdi : d i = 1 := (Finset.mem_filter.mp hi).2
                simp [hi, hdi]
              · simp [hi]
            have h2 := congrArg (Q.mulVec) h1
            rw [← hWdiag, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
              hHQ, Matrix.one_mul, ← Matrix.mulVec_mulVec] at h2
            exact h2
          have hw_mem : w ∈ liftKerSubmodule Q (LinearMap.ker (A t₀ - LinearMap.id)) := by
            obtain ⟨x, y, hAx, hAy, hQw⟩ := (souriauW_fixed_iff hAt₀ (Q.mulVec w)).mp hw_fix
            refine ⟨x, LinearMap.mem_ker.mpr (sub_eq_zero.mpr hAx),
              y, LinearMap.mem_ker.mpr (sub_eq_zero.mpr hAy), ?_⟩
            have := congrArg (Qᴴ.mulVec) hQw
            rwa [Matrix.mulVec_mulVec, hQH, Matrix.one_mulVec] at this
          ⟨w, hw_mem⟩
        left_inv := fun v => by
          apply Subtype.ext; funext i
          obtain ⟨x, hx, y, hy, hv⟩ := v.2
          have hAx : A t₀ x = x := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
          have hAy : A t₀ y = y := sub_eq_zero.mp (LinearMap.mem_ker.mp hy)
          by_cases hi : i ∈ Iker
          · dsimp only; rw [dif_pos hi]
          · have hdi : d i ≠ 1 := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
            dsimp only
            rw [dif_neg hi, hv, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
              Pi.smul_apply, hsupp x hAx i hdi, hsupp y hAy i hdi, smul_zero, add_zero]
        right_inv := fun f => by funext ⟨i, hi⟩; dsimp only; rw [dif_pos hi] }
    rw [e.finrank_eq]
    simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, smul_eq_mul,
      mul_one, Finset.card_univ, Fintype.card_coe]
  have hdisj : Disjoint Ipos Ineg := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 := (Finset.mem_filter.mp hi1).2.2
    have h2 := (Finset.mem_filter.mp hi2).2.2
    linarith only [h1, h2]
  have hsub_union : Ipos ∪ Ineg ⊆ Iker := by
    intro i hi
    rcases Finset.mem_union.mp hi with h1 | h2
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp h1).2.1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp h2).2.1⟩
  have hcard_le : Ipos.card + Ineg.card ≤ Iker.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub_union
  have hker_le_sum : Iker.card ≤ Module.finrank ℝ U + Module.finrank ℝ Wsub := by
    rw [← hker_dim, ← hUW]
    have := Submodule.finrank_sup_add_finrank_inf_eq U Wsub
    omega
  have hU_eq : Module.finrank ℝ U = Ipos.card := by omega
  have hW_eq : Module.finrank ℝ Wsub = Ineg.card := by omega
  have hsum_eq : Ipos.card + Ineg.card = Iker.card := by omega
  refine ⟨?_, ?_, by exact_mod_cast hsum_eq⟩
  · intro i hdi hμ0
    have hmem_ker : i ∈ Iker := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi⟩
    have hunion_eq : Ipos ∪ Ineg = Iker :=
      Finset.eq_of_subset_of_card_le hsub_union (by rw [Finset.card_union_of_disjoint hdisj, hsum_eq])
    rw [← hunion_eq] at hmem_ker
    rcases Finset.mem_union.mp hmem_ker with h1 | h2
    · linarith only [hμ0, (Finset.mem_filter.mp h1).2.2]
    · linarith only [hμ0, (Finset.mem_filter.mp h2).2.2]
  · rw [hs_eq, hU_eq, hW_eq]

/-- Algebraic Cayley inverse `(1 + i B)(1 - i B)⁻¹` is unitary whenever `B` is Hermitian. -/
theorem cayley_unitary_of_hermitian {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Matrix κ κ ℂ} (hB : B.IsHermitian) :
    IsUnit (1 - Complex.I • B).det ∧
      ((1 + Complex.I • B) * (1 - Complex.I • B)⁻¹) ∈ Matrix.unitaryGroup κ ℂ := by
  have hunit : IsUnit (1 - Complex.I • B).det := by
    rw [isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hdp : dotProduct (star v) ((1 - Complex.I • B).mulVec v) = 0 := by rw [hMv, dotProduct_zero]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec_assoc, dotProduct_sub, dotProduct_smul,
      smul_eq_mul] at hdp
    have hBv_real : (dotProduct (star v) (B.mulVec v)).im = 0 := by
      have hconj : star (dotProduct (star v) (B.mulVec v)) = dotProduct (star v) (B.mulVec v) := by
        calc star (dotProduct (star v) (B.mulVec v))
            = dotProduct (star (B.mulVec v)) v := by
              unfold dotProduct; rw [star_sum]
              refine Finset.sum_congr rfl fun i _ => by simp [star_mul', mul_comm]
          _ = dotProduct (Matrix.vecMul (star v) B) v := by
              congr 1; funext i
              simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, star_sum, star_mul']
              refine Finset.sum_congr rfl fun j _ => ?_
              have hBij : star (B i j) = B j i := congrFun (congrFun hB.eq j) i
              rw [hBij, mul_comm]
          _ = dotProduct (star v) (B.mulVec v) := (Matrix.dotProduct_mulVec _ _ _).symm
      exact Complex.conj_eq_iff_im.mp hconj
    have hre := congrArg Complex.re hdp
    rw [Complex.zero_re, Complex.sub_re, Complex.I_mul_re, hBv_real, neg_zero, sub_zero] at hre
    have hv_sum : (dotProduct (star v) v).re = ∑ i : κ, Complex.normSq (v i) := by
      unfold dotProduct; rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => by
        simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          Complex.normSq_apply]; ring
    rw [hv_sum] at hre
    apply hv0; funext i
    have hi : Complex.normSq (v i) = 0 := by
      have hle := Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (v j)) (Finset.mem_univ i)
      linarith [Complex.normSq_nonneg (v i)]
    exact Complex.normSq_eq_zero.mp hi
  refine ⟨hunit, ?_⟩
  have hinv_r := Matrix.mul_nonsing_inv _ hunit
  have hinv_l := Matrix.nonsing_inv_mul _ hunit
  have h1 : (1 - Complex.I • B) * (1 + Complex.I • B) = (1 + Complex.I • B) * (1 - Complex.I • B) := by
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul]
    abel
  have haddH : (1 + Complex.I • B)ᴴ = 1 - Complex.I • B := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hB.eq,
      Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
  have hsubH : (1 - Complex.I • B)ᴴ = 1 + Complex.I • B := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hB.eq,
      Complex.star_def, Complex.conj_I, neg_smul, sub_neg_eq_add]
  have hunit_add : IsUnit (1 + Complex.I • B).det := by
    rw [← hsubH, Matrix.det_conjTranspose, isUnit_iff_ne_zero]
    exact star_ne_zero.mpr (isUnit_iff_ne_zero.mp hunit)
  have hinvH : ((1 - Complex.I • B)⁻¹)ᴴ = (1 + Complex.I • B)⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    rw [← hsubH, ← Matrix.conjTranspose_mul, hinv_l, Matrix.conjTranspose_one]
  have hU1 : ((1 + Complex.I • B) * (1 - Complex.I • B)⁻¹)ᴴ *
      ((1 + Complex.I • B) * (1 - Complex.I • B)⁻¹) = 1 := by
    calc ((1 + Complex.I • B) * (1 - Complex.I • B)⁻¹)ᴴ *
          ((1 + Complex.I • B) * (1 - Complex.I • B)⁻¹)
        = (1 + Complex.I • B)⁻¹ * ((1 - Complex.I • B) * (1 + Complex.I • B)) *
            (1 - Complex.I • B)⁻¹ := by
          rw [Matrix.conjTranspose_mul, hinvH, haddH]; simp only [Matrix.mul_assoc]
      _ = (1 + Complex.I • B)⁻¹ * ((1 + Complex.I • B) * (1 - Complex.I • B)) *
            (1 - Complex.I • B)⁻¹ := by rw [h1]
      _ = ((1 + Complex.I • B)⁻¹ * (1 + Complex.I • B)) *
            ((1 - Complex.I • B) * (1 - Complex.I • B)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul _ hunit_add, hinv_r, Matrix.mul_one]
  exact ⟨by rwa [Matrix.star_eq_conjTranspose],
    by rw [Matrix.star_eq_conjTranspose]; exact Matrix.mul_eq_one_comm.mp hU1⟩


/-! ### Local Cayley homotopy definitions and decomposition -/

def localHdiag {n : ℕ} (d : Idx n → ℂ) (μ : Idx n → ℝ) : Matrix (Idx n) (Idx n) ℂ :=
  Matrix.diagonal fun i => if d i = 1 then (μ i : ℂ) else 0

theorem localHdiag_isHermitian {n : ℕ} (d : Idx n → ℂ) (μ : Idx n → ℝ) :
    (localHdiag d μ).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij; by_cases hi : d i = 1 <;> simp [localHdiag, hi]
  · simp [localHdiag, hij, Ne.symm hij]

def localBhom {n : ℕ} (B : ℝ → Matrix (Idx n) (Idx n) ℂ) (d : Idx n → ℂ) (μ : Idx n → ℝ)
    (t₀ r t : ℝ) : Matrix (Idx n) (Idx n) ℂ :=
  (((1 - r : ℝ) : ℂ)) • B t + (((r * (t - t₀) / 2 : ℝ) : ℂ)) • localHdiag d μ

def localUhom {n : ℕ} (B : ℝ → Matrix (Idx n) (Idx n) ℂ) (d : Idx n → ℂ) (μ : Idx n → ℝ)
    (t₀ r t : ℝ) : Matrix (Idx n) (Idx n) ℂ :=
  Matrix.diagonal d * ((1 + Complex.I • localBhom B d μ t₀ r t) *
    (1 - Complex.I • localBhom B d μ t₀ r t)⁻¹)

theorem diagonal_mem_unitaryGroup {κ : Type*} [Fintype κ] [DecidableEq κ]
    {d : κ → ℂ} (hd : ∀ i, ‖d i‖ = 1) :
    Matrix.diagonal d ∈ Matrix.unitaryGroup κ ℂ := by
  have h1 : (Matrix.diagonal d)ᴴ * Matrix.diagonal d = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, Complex.star_def]
      rw [Complex.conj_mul', hd i]; norm_num
    · simp [hij]
  exact ⟨by rwa [Matrix.star_eq_conjTranspose],
    by rw [Matrix.star_eq_conjTranspose]; exact Matrix.mul_eq_one_comm.mp h1⟩

theorem localBhom_isHermitian {n : ℕ} {B : ℝ → Matrix (Idx n) (Idx n) ℂ}
    {d : Idx n → ℂ} {μ : Idx n → ℝ} {t₀ r t : ℝ}
    (hB : (B t).IsHermitian) : (localBhom B d μ t₀ r t).IsHermitian := by
  change (localBhom B d μ t₀ r t)ᴴ = localBhom B d μ t₀ r t
  dsimp only [localBhom]
  rw [Matrix.conjTranspose_add]
  congr 1
  · rw [Matrix.conjTranspose_smul, hB.eq, Complex.star_def, Complex.conj_ofReal]
  · rw [Matrix.conjTranspose_smul, (localHdiag_isHermitian d μ).eq, Complex.star_def, Complex.conj_ofReal]

theorem localUhom_mem_unitaryGroup {n : ℕ} {B : ℝ → Matrix (Idx n) (Idx n) ℂ}
    {d : Idx n → ℂ} {μ : Idx n → ℝ} {t₀ r t : ℝ}
    (hd : ∀ i, ‖d i‖ = 1) (hB : (B t).IsHermitian) :
    localUhom B d μ t₀ r t ∈ Matrix.unitaryGroup (Idx n) ℂ :=
  mul_mem_unitaryGroup (diagonal_mem_unitaryGroup hd)
    (cayley_unitary_of_hermitian (localBhom_isHermitian (d := d) (μ := μ) (t₀ := t₀) (r := r) hB)).2

/-- Step 1 of the local jump: construct the local Cayley coordinates `V`, `B` near `t₀`
and prove `B(t₀) = 0`, Hermiticity, Cayley inversion, and `B'(t₀) = (1/2) Qᴴ H₀ Q`. -/
theorem local_cayley_setup {n : ℕ} {A : ℝ → CZ.Mat n}
    (hA : ∀ v, ContDiff ℝ 1 (fun t => A t v))
    (hsymp : ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (A t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1)
    {Q : Matrix (Idx n) (Idx n) ℂ} {d : Idx n → ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Idx n) ℂ)
    (hd_norm : ∀ i, ‖d i‖ = 1)
    (hWdiag : Qᴴ * souriauW (A t₀) * Q = Matrix.diagonal d) :
    let V : ℝ → Matrix (Idx n) (Idx n) ℂ := fun t => (Matrix.diagonal d)ᴴ * (Qᴴ * souriauW (A t) * Q)
    let B : ℝ → Matrix (Idx n) (Idx n) ℂ := fun t => Complex.I • ((1 - V t) * (1 + V t)⁻¹)
    ∃ δ₀ > (0 : ℝ),
      ContinuousOn V (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ₀ → IsUnit (1 + V t).det) ∧
      B t₀ = 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ₀ → (B t).IsHermitian) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ₀ → (1 + Complex.I • B t) * (1 - Complex.I • B t)⁻¹ = V t) ∧
      (∀ i j, HasDerivAt (fun t => B t i j) ((2⁻¹ : ℂ) * (Qᴴ * souriauVel A t₀ * Q) i j) t₀) := by
  intro V B
  have hAt₀ := hsymp t₀ ht₀
  have hD_unit : Matrix.diagonal d ∈ Matrix.unitaryGroup (Idx n) ℂ := diagonal_mem_unitaryGroup hd_norm
  have hDH : (Matrix.diagonal d)ᴴ * Matrix.diagonal d = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact hD_unit.1
  have hHQ : Q * Qᴴ = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact hQ.2
  have hVt₀ : V t₀ = 1 := by simp only [V, hWdiag, hDH]
  have hV_unit : ∀ t ∈ Set.Icc (0 : ℝ) 1, V t ∈ Matrix.unitaryGroup (Idx n) ℂ := fun t ht =>
    mul_mem_unitaryGroup (conjTranspose_mem_unitaryGroup hD_unit)
      (conj_unitary_mem_unitaryGroup hQ (souriauW_mem_unitaryGroup (hsymp t ht)))
  have hV_cont : ContinuousOn V (Set.Icc 0 1) :=
    continuousOn_const.mul ((continuousOn_const.mul
      (continuousOn_souriauW (fun v => (hA v).continuous.continuousOn) hsymp)).mul continuousOn_const)
  have h1V_det_t₀ : IsUnit (1 + V t₀).det := by
    rw [hVt₀]
    have h2 : (1 : Matrix (Idx n) (Idx n) ℂ) + 1 = (2 : ℂ) • 1 := by
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [h2, Matrix.det_smul, Matrix.det_one, mul_one]
    exact (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0)).isUnit
  have hopen_1V : {t ∈ Set.Icc (0 : ℝ) 1 | IsUnit (1 + V t).det} ∈ 𝓝[Set.Icc (0 : ℝ) 1] t₀ := by
    have hc : ContinuousWithinAt (fun t => (1 + V t).det) (Set.Icc (0 : ℝ) 1) t₀ :=
      continuous_matrix_det.continuousAt.comp_continuousWithinAt ((continuousOn_const.add hV_cont) t₀ ht₀)
    have hpre := hc (isOpen_ne.mem_nhds (isUnit_iff_ne_zero.mp h1V_det_t₀))
    refine Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin hpre) fun t ht => ?_
    exact ⟨ht.1, isUnit_iff_ne_zero.mpr ht.2⟩
  rw [Metric.mem_nhdsWithin_iff] at hopen_1V
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := hopen_1V
  have h1V_unit : ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ₀ → IsUnit (1 + V t).det := fun t ht hlt =>
    (hδ₀_sub ⟨by simpa only [Metric.mem_ball, Real.dist_eq] using hlt, ht⟩).2
  have hB_t₀ : B t₀ = 0 := by simp [B, hVt₀]
  have hB_herm : ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ₀ → (B t).IsHermitian := by
    intro t ht hlt
    have h1V := h1V_unit t ht hlt
    have hnegV_unit : (-V t) ∈ Matrix.unitaryGroup (Idx n) ℂ := neg_mem_unitaryGroup (hV_unit t ht)
    have h1sub : 1 - (-V t) = 1 + V t := by noncomm_ring
    have h1add : 1 + (-V t) = 1 - V t := by noncomm_ring
    have h := unitaryCayley_isHermitian hnegV_unit (by rwa [h1sub])
    unfold unitaryCayley at h
    rwa [h1add, h1sub] at h
  have hB_inv : ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ₀ →
      (1 + Complex.I • B t) * (1 - Complex.I • B t)⁻¹ = V t := by
    intro t ht hlt
    have h1V := h1V_unit t ht hlt
    have hinv_r := Matrix.mul_nonsing_inv _ h1V
    have hinv_l := Matrix.nonsing_inv_mul _ h1V
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hIB : Complex.I • B t = -(1 - V t) * (1 + V t)⁻¹ := by
      simp only [B, smul_smul, hI2, neg_smul, one_smul, Matrix.neg_mul]
    have h1plus : 1 + Complex.I • B t = (2 : ℂ) • (V t * (1 + V t)⁻¹) := by
      rw [hIB]
      calc 1 + -(1 - V t) * (1 + V t)⁻¹
          = (1 + V t) * (1 + V t)⁻¹ + -(1 - V t) * (1 + V t)⁻¹ := by rw [hinv_r]
        _ = ((1 + V t) + -(1 - V t)) * (1 + V t)⁻¹ := by rw [← Matrix.add_mul]
        _ = ((2 : ℂ) • V t) * (1 + V t)⁻¹ := by
            congr 1; ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply,
              Matrix.smul_apply, smul_eq_mul]; ring
        _ = (2 : ℂ) • (V t * (1 + V t)⁻¹) := by rw [Matrix.smul_mul]
    have h1minus : 1 - Complex.I • B t = (2 : ℂ) • (1 + V t)⁻¹ := by
      rw [hIB, Matrix.neg_mul, sub_neg_eq_add]
      calc 1 + (1 - V t) * (1 + V t)⁻¹
          = (1 + V t) * (1 + V t)⁻¹ + (1 - V t) * (1 + V t)⁻¹ := by rw [hinv_r]
        _ = ((1 + V t) + (1 - V t)) * (1 + V t)⁻¹ := by rw [← Matrix.add_mul]
        _ = ((2 : ℂ) • (1 : Matrix (Idx n) (Idx n) ℂ)) * (1 + V t)⁻¹ := by
            congr 1; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply,
              Matrix.smul_apply, smul_eq_mul]; ring
        _ = (2 : ℂ) • (1 + V t)⁻¹ := by rw [Matrix.smul_mul, Matrix.one_mul]
    have hinv2 : ((2 : ℂ) • (1 + V t)⁻¹)⁻¹ = (2⁻¹ : ℂ) • (1 + V t) := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),
        one_smul, hinv_l]
    rw [h1plus, h1minus, hinv2, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul, Matrix.mul_assoc, hinv_l, Matrix.mul_one]
  let Htilde : Matrix (Idx n) (Idx n) ℂ := Qᴴ * souriauVel A t₀ * Q
  have hB_deriv : ∀ i j, HasDerivAt (fun t => B t i j) ((2⁻¹ : ℂ) * Htilde i j) t₀ := by
    have hdW : ∀ a b, HasDerivAt (fun t => souriauW (A t) a b) (souriauWDeriv A t₀ a b) t₀ :=
      fun a b => (differentiableAt_souriauW_entry hA hAt₀ a b).hasDerivAt
    have hdV : ∀ a b, HasDerivAt (fun t => V t a b) ((Complex.I • Htilde) a b) t₀ := by
      intro a b
      have hVeq : (fun t => V t a b) =
          fun t => ∑ x : Idx n, ∑ y : Idx n, ((Matrix.diagonal d)ᴴ * Qᴴ) a x * souriauW (A t) x y * Q y b := by
        ext t
        have h1 : V t = ((Matrix.diagonal d)ᴴ * Qᴴ) * souriauW (A t) * Q := by simp [V, Matrix.mul_assoc]
        rw [h1]; simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      have hVder_mat : ((Matrix.diagonal d)ᴴ * Qᴴ) * souriauWDeriv A t₀ * Q = Complex.I • Htilde := by
        have hDQ : (Matrix.diagonal d)ᴴ * Qᴴ = Qᴴ * (souriauW (A t₀))ᴴ := by
          have h := congrArg Matrix.conjTranspose hWdiag
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h
          have h2 := congrArg (· * Qᴴ) h
          dsimp only at h2
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hHQ, Matrix.mul_one] at h2
          exact h2.symm
        rw [hDQ]
        unfold Htilde souriauVel
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
        simp only [Matrix.mul_assoc]
      rw [hVeq]
      have hd : HasDerivAt (fun t => ∑ x : Idx n, ∑ y : Idx n, ((Matrix.diagonal d)ᴴ * Qᴴ) a x * souriauW (A t) x y * Q y b)
          (∑ x : Idx n, ∑ y : Idx n, ((Matrix.diagonal d)ᴴ * Qᴴ) a x * souriauWDeriv A t₀ x y * Q y b) t₀ :=
        HasDerivAt.sum fun x _ => HasDerivAt.sum fun y _ => ((hdW x y).const_mul _).mul_const _
      refine hd.congr_deriv ?_
      rw [← hVder_mat]; simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    intro i j
    have h1V_inv_t₀ : (1 + V t₀)⁻¹ = (2⁻¹ : ℂ) • 1 := by
      rw [hVt₀]
      apply Matrix.inv_eq_right_inv
      ext a b
      rw [Matrix.mul_smul, Matrix.mul_one]
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      by_cases hab : a = b
      · subst hab; simp only [Matrix.one_apply_eq]; ring
      · simp only [Matrix.one_apply_ne hab]; ring
    have hinv_cont : ContinuousAt (fun t => (1 + V t)⁻¹) t₀ := by
      have hVc : ContinuousAt V t₀ := by
        rw [continuousAt_pi]; intro a; rw [continuousAt_pi]; intro b
        exact (hdV a b).continuousAt
      exact ContinuousAt.comp (g := fun M : Matrix (Idx n) (Idx n) ℂ => M⁻¹)
        (continuousAt_matrix_inv (𝕜 := ℂ) _ h1V_det_t₀) (continuousAt_const.add hVc)
    have hmul_der : HasDerivAt (fun t => ((1 - V t) * (1 + V t)⁻¹) i j)
        ((-(2⁻¹ : ℂ)) * (Complex.I • Htilde) i j) t₀ := by
      have heq : (fun t => ((1 - V t) * (1 + V t)⁻¹) i j) =
          fun t => ∑ k : Idx n, (1 - V t) i k * (1 + V t)⁻¹ k j := by ext t; rfl
      rw [heq]
      have hterm : ∀ k : Idx n,
          HasDerivAt (fun t => (1 - V t) i k * (1 + V t)⁻¹ k j)
            (-((Complex.I • Htilde) i k) * (1 + V t₀)⁻¹ k j) t₀ := by
        intro k
        have h1 : HasDerivAt (fun t => (1 - V t) i k) (-((Complex.I • Htilde) i k)) t₀ :=
          (hdV i k).const_sub ((1 : Matrix (Idx n) (Idx n) ℂ) i k)
        have h2 : (1 - V t₀) i k = 0 := by simp [hVt₀]
        have h3 : ContinuousAt (fun t => (1 + V t)⁻¹ k j) t₀ :=
          ((continuous_apply j).comp (continuous_apply (π := fun _ : Idx n => Idx n → ℂ) k)).continuousAt.comp hinv_cont
        rw [hasDerivAt_iff_tendsto_slope] at h1 ⊢
        have hslope : ∀ t ≠ t₀, slope (fun s => (1 - V s) i k * (1 + V s)⁻¹ k j) t₀ t =
            slope (fun s => (1 - V s) i k) t₀ t * (1 + V t)⁻¹ k j := by
          intro t _
          simp only [slope_def_module, Complex.real_smul, h2, zero_mul, sub_zero]
          ring
        have hlim := h1.mul (h3.tendsto.mono_left nhdsWithin_le_nhds)
        refine hlim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact (hslope t ht).symm
      have hsum := HasDerivAt.sum (u := Finset.univ) fun k _ => hterm k
      refine hsum.congr_deriv ?_
      simp only [h1V_inv_t₀, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hBder := hmul_der.const_mul Complex.I
    refine hBder.congr_deriv ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (-(2⁻¹ : ℂ) * Htilde i j) * hI2
  exact ⟨δ₀, hδ₀_pos, hV_cont, h1V_unit, hB_t₀, hB_herm, hB_inv, hB_deriv⟩

/-- Step 2 of the local jump: uniform nondegeneracy `1 ∉ spec(localUhom B d μ t₀ r t)` for all
`r ∈ [0, 1]` and `0 < |t - t₀| ≤ δ`. -/
theorem local_cayley_nondeg {n : ℕ}
    {B : ℝ → Matrix (Idx n) (Idx n) ℂ} {d : Idx n → ℂ} {μ : Idx n → ℝ}
    {Htilde : Matrix (Idx n) (Idx n) ℂ} {t₀ δ₀ : ℝ}
    (hδ₀_pos : 0 < δ₀)
    (hd_norm : ∀ i, ‖d i‖ = 1)
    (hHdiag : ∀ i j, d i = 1 → d j = 1 → Htilde i j = if i = j then (μ i : ℂ) else 0)
    (hμ_ne0 : ∀ i, d i = 1 → μ i ≠ 0)
    (hB_t₀ : B t₀ = 0)
    (hB_herm : ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ₀ → (B t).IsHermitian)
    (hB_deriv : ∀ i j, HasDerivAt (fun t => B t i j) ((2⁻¹ : ℂ) * Htilde i j) t₀) :
    ∃ δ > (0 : ℝ), δ < δ₀ ∧
      ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        t ≠ t₀ → |t - t₀| ≤ δ → IsUnit (1 - localUhom B d μ t₀ r t).det := by
  let D : Matrix (Idx n) (Idx n) ℂ := Matrix.diagonal d
  let I₁ := Finset.univ.filter fun i : Idx n => d i = 1
  let I₂ := Finset.univ.filter fun i : Idx n => d i ≠ 1
  have hc₁_ex : ∃ c₁ > (0 : ℝ), ∀ i ∈ I₁, c₁ ≤ |μ i| := by
    by_cases hne : I₁.Nonempty
    · refine ⟨I₁.inf' hne (fun i => |μ i|), (Finset.lt_inf'_iff hne).mpr fun i hi =>
        abs_pos.mpr (hμ_ne0 i (Finset.mem_filter.mp hi).2), fun i hi => Finset.inf'_le _ hi⟩
    · refine ⟨1, zero_lt_one, fun i hi => (hne ⟨i, hi⟩).elim⟩
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := hc₁_ex
  have hc₂_ex : ∃ c₂ > (0 : ℝ), ∀ i ∈ I₂, c₂ ≤ ‖1 - d i‖ := by
    by_cases hne : I₂.Nonempty
    · refine ⟨I₂.inf' hne (fun i => ‖1 - d i‖), (Finset.lt_inf'_iff hne).mpr fun i hi =>
        norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm (Finset.mem_filter.mp hi).2)),
        fun i hi => Finset.inf'_le _ hi⟩
    · refine ⟨1, zero_lt_one, fun i hi => (hne ⟨i, hi⟩).elim⟩
  obtain ⟨c₂, hc₂_pos, hc₂⟩ := hc₂_ex
  let N_idx : ℝ := (Fintype.card (Idx n) : ℝ) + 1
  have hN_pos : 0 < N_idx := by dsimp only [N_idx]; linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card (Idx n))]
  have hN1 : (1 : ℝ) ≤ N_idx := by dsimp only [N_idx]; linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card (Idx n))]
  let M_H : ℝ := (∑ i : Idx n, ∑ j : Idx n, ‖Htilde i j‖) + (∑ i : Idx n, |μ i|) + 1
  have hMH_pos : 0 < M_H := by
    have h1 : 0 ≤ ∑ i : Idx n, ∑ j : Idx n, ‖Htilde i j‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h2 : 0 ≤ ∑ i : Idx n, |μ i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [M_H]; linarith only [h1, h2]
  let ε_err : ℝ := c₁ / (16 * N_idx)
  have hε_pos : 0 < ε_err := div_pos hc₁_pos (mul_pos (by norm_num) hN_pos)
  have hB_approx : ∀ i j : Idx n, ∃ δ_ij > (0 : ℝ), ∀ t : ℝ, |t - t₀| ≤ δ_ij →
      ‖B t i j - (((t - t₀) / 2 : ℝ) : ℂ) * Htilde i j‖ ≤ ε_err * |t - t₀| := by
    intro i j
    have hd := hB_deriv i j
    rw [hasDerivAt_iff_isLittleO] at hd
    have hev := hd.bound hε_pos
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨ρ, hρ_pos, hρ⟩ := hev
    refine ⟨ρ / 2, by positivity, fun t ht => ?_⟩
    have h1 := hρ (by rw [Real.dist_eq]; linarith only [ht, hρ_pos])
    simp only [hB_t₀, Matrix.zero_apply, sub_zero, Complex.real_smul, Real.norm_eq_abs] at h1
    have hcast : ((t - t₀ : ℝ) : ℂ) * ((2⁻¹ : ℂ) * Htilde i j) =
        (((t - t₀) / 2 : ℝ) : ℂ) * Htilde i j := by push_cast; ring
    simpa only [hcast] using h1
  choose δ_mat hδ_mat_pos hδ_mat using hB_approx
  have hδ_err_ex : ∃ δ₁ > (0 : ℝ), ∀ i j : Idx n, ∀ t : ℝ, |t - t₀| ≤ δ₁ →
      ‖B t i j - (((t - t₀) / 2 : ℝ) : ℂ) * Htilde i j‖ ≤ ε_err * |t - t₀| := by
    by_cases hne : Nonempty (Idx n)
    · have huniv : (Finset.univ : Finset (Idx n × Idx n)).Nonempty :=
        ⟨(Classical.arbitrary (Idx n), Classical.arbitrary (Idx n)), Finset.mem_univ _⟩
      let δ₁ := Finset.univ.inf' huniv fun p : Idx n × Idx n => δ_mat p.1 p.2
      refine ⟨δ₁, (Finset.lt_inf'_iff huniv).mpr fun p _ => hδ_mat_pos p.1 p.2, fun i j t ht =>
        hδ_mat i j t (ht.trans (Finset.inf'_le (fun p : Idx n × Idx n => δ_mat p.1 p.2) (Finset.mem_univ (i, j))))⟩
    · refine ⟨1, zero_lt_one, fun i => (hne ⟨i⟩).elim⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hδ_err_ex
  let C_B : ℝ := M_H + N_idx * ε_err
  have hCB_pos : 0 < C_B := add_pos hMH_pos (mul_pos hN_pos hε_pos)
  let δ : ℝ := min (min (δ₀ / 2) δ₁) (min (c₂ / (8 * N_idx * C_B)) (c₁ * c₂ / (32 * N_idx * N_idx * C_B * C_B)))
  have hδ_pos : 0 < δ := lt_min (lt_min (div_pos hδ₀_pos (by norm_num)) hδ₁_pos)
    (lt_min (div_pos hc₂_pos (mul_pos (mul_pos (by norm_num) hN_pos) hCB_pos))
      (div_pos (mul_pos hc₁_pos hc₂_pos) (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hN_pos) hN_pos) hCB_pos) hCB_pos)))
  have hδ_lt_δ₀ : δ < δ₀ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith only [hδ₀_pos])
  have hδ_le_δ₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le_b1 : δ ≤ c₂ / (8 * N_idx * C_B) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_b2 : δ ≤ c₁ * c₂ / (32 * N_idx * N_idx * C_B * C_B) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ_pos, hδ_lt_δ₀, ?_⟩
  intro r hr t ht hne htle
  have hltδ₀ : |t - t₀| < δ₀ := lt_of_le_of_lt htle hδ_lt_δ₀
  have htleδ₁ : |t - t₀| ≤ δ₁ := htle.trans hδ_le_δ₁
  have ht_abs_pos : 0 < |t - t₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hBherm : (localBhom B d μ t₀ r t).IsHermitian :=
    localBhom_isHermitian (hB_herm t ht hltδ₀)
  have h1mB := (cayley_unitary_of_hermitian hBherm).1
  let w : Idx n → ℂ := (1 - Complex.I • localBhom B d μ t₀ r t)⁻¹.mulVec v
  have hw0 : w ≠ 0 := by
    intro h0
    have := congrArg ((1 - Complex.I • localBhom B d μ t₀ r t).mulVec) h0
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h1mB, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact hv0 this
  have hne_idx : Nonempty (Idx n) := by
    by_contra h; apply hw0; funext i; exact (h ⟨i⟩).elim
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i : Idx n => ‖w i‖) Finset.univ_nonempty
  have hMpos : 0 < ‖w i₀‖ := norm_pos_iff.mpr fun h0 => hw0 (by
    funext i
    have hle := hi₀_max i (Finset.mem_univ i)
    rw [h0, norm_zero] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
  have hkey : (1 - D).mulVec w = Complex.I • ((1 + D).mulVec ((localBhom B d μ t₀ r t).mulVec w)) := by
    have hv_eq : (1 - Complex.I • localBhom B d μ t₀ r t).mulVec w = v := by
      simp only [w, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h1mB, Matrix.one_mulVec]
    have hUw : D.mulVec ((1 + Complex.I • localBhom B d μ t₀ r t).mulVec w) = v := by
      have h1 : (localUhom B d μ t₀ r t).mulVec v = v := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hMv
        exact hMv.symm
      simpa only [localUhom, D, w, ← Matrix.mulVec_mulVec, Matrix.mul_assoc] using h1
    have hdiff : (1 - Complex.I • localBhom B d μ t₀ r t).mulVec w =
        D.mulVec ((1 + Complex.I • localBhom B d μ t₀ r t).mulVec w) :=
      hv_eq.trans hUw.symm
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec_assoc,
      Matrix.mulVec_add, Matrix.mulVec_smul] at hdiff
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.one_mulVec, smul_add]
    funext i
    have hi := congrFun hdiff i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linear_combination hi
  have hBhom_le : ∀ i j : Idx n, ‖localBhom B d μ t₀ r t i j‖ ≤ C_B * |t - t₀| := by
    intro i j
    have hBij : ‖B t i j‖ ≤ (‖Htilde i j‖ / 2 + ε_err) * |t - t₀| := by
      have h1 := hδ₁ i j t htleδ₁
      have h2 : ‖B t i j‖ - ‖(((t - t₀) / 2 : ℝ) : ℂ) * Htilde i j‖ ≤ ε_err * |t - t₀| :=
        (norm_sub_norm_le _ _).trans h1
      have h3 : ‖(((t - t₀) / 2 : ℝ) : ℂ) * Htilde i j‖ = (|t - t₀| / 2) * ‖Htilde i j‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith only [h2, h3]
    have hHij_le : ‖Htilde i j‖ ≤ M_H := by
      have h1 : ‖Htilde i j‖ ≤ ∑ a : Idx n, ∑ b : Idx n, ‖Htilde a b‖ :=
        (Finset.single_le_sum (fun b _ => norm_nonneg (Htilde i b)) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => norm_nonneg (Htilde a b)) (Finset.mem_univ i))
      have h2 : 0 ≤ ∑ a : Idx n, |μ a| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      dsimp only [M_H]; linarith only [h1, h2]
    have hHd_le : ‖localHdiag d μ i j‖ ≤ M_H := by
      by_cases hij : i = j
      · subst hij
        by_cases hdi : d i = 1
        · simp only [localHdiag, Matrix.diagonal_apply_eq, hdi, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
          have h1 : |μ i| ≤ ∑ a : Idx n, |μ a| :=
            Finset.single_le_sum (fun a _ => abs_nonneg (μ a)) (Finset.mem_univ i)
          have h2 : 0 ≤ ∑ a : Idx n, ∑ b : Idx n, ‖Htilde a b‖ :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
          dsimp only [M_H]; linarith only [h1, h2]
        · simp only [localHdiag, Matrix.diagonal_apply_eq, hdi, ↓reduceIte, norm_zero]; exact hMH_pos.le
      · simp only [localHdiag, Matrix.diagonal_apply_ne _ hij, norm_zero]; exact hMH_pos.le
    have h1 : ‖localBhom B d μ t₀ r t i j‖ ≤ (1 - r) * ‖B t i j‖ + (r * |t - t₀| / 2) * ‖localHdiag d μ i j‖ := by
      simp only [localBhom, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      calc ‖((1 - r : ℝ) : ℂ) * B t i j + ((r * (t - t₀) / 2 : ℝ) : ℂ) * localHdiag d μ i j‖
          ≤ ‖((1 - r : ℝ) : ℂ) * B t i j‖ + ‖((r * (t - t₀) / 2 : ℝ) : ℂ) * localHdiag d μ i j‖ :=
            norm_add_le _ _
        _ = (1 - r) * ‖B t i j‖ + (r * |t - t₀| / 2) * ‖localHdiag d μ i j‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr.2), abs_div, abs_mul,
              abs_of_nonneg hr.1, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hmid : ‖Htilde i j‖ / 2 + ε_err ≤ M_H / 2 + ε_err :=
      add_le_add_right (div_le_div_of_nonneg_right hHij_le (by norm_num)) ε_err
    have h3 : ‖B t i j‖ ≤ (M_H / 2 + ε_err) * |t - t₀| :=
      hBij.trans (mul_le_mul_of_nonneg_right hmid ht_abs_pos.le)
    have h4a : (1 - r) * ε_err ≤ 1 * ε_err := mul_le_mul_of_nonneg_right (by linarith only [hr.1]) hε_pos.le
    have h4b : 1 * ε_err ≤ N_idx * ε_err := mul_le_mul_of_nonneg_right hN1 hε_pos.le
    have h4eq : (1 - r) * (M_H / 2 + ε_err) + r * M_H / 2 = M_H / 2 + (1 - r) * ε_err := by ring
    have h4 : (1 - r) * (M_H / 2 + ε_err) + r * M_H / 2 ≤ C_B := by
      dsimp only [C_B]
      rw [h4eq]
      exact add_le_add (half_le_self hMH_pos.le) (h4a.trans h4b)
    have h2a : (1 - r) * ‖B t i j‖ ≤ (1 - r) * ((M_H / 2 + ε_err) * |t - t₀|) :=
      mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hr.2)
    have h2b : (r * |t - t₀| / 2) * ‖localHdiag d μ i j‖ ≤ (r * |t - t₀| / 2) * M_H :=
      mul_le_mul_of_nonneg_left hHd_le (div_nonneg (mul_nonneg hr.1 ht_abs_pos.le) (by norm_num))
    have h2c : ((1 - r) * (M_H / 2 + ε_err) + r * M_H / 2) * |t - t₀| ≤ C_B * |t - t₀| :=
      mul_le_mul_of_nonneg_right h4 ht_abs_pos.le
    have h2 : (1 - r) * ‖B t i j‖ + (r * |t - t₀| / 2) * ‖localHdiag d μ i j‖ ≤ C_B * |t - t₀| := by
      linarith only [h2a, h2b, h2c]
    exact h1.trans h2
  have hw_I2 : ∀ i ∈ I₂, ‖w i‖ ≤ (2 * N_idx * C_B / c₂) * |t - t₀| * ‖w i₀‖ := by
    intro i hi
    have hki := congrFun hkey i
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.add_mulVec, D, Matrix.mulVec_diagonal,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hki
    have hnorm_lhs : ‖(1 - d i) * w i‖ = ‖1 - d i‖ * ‖w i‖ := norm_mul _ _
    have hnorm_rhs : ‖Complex.I * ((1 + d i) * ((localBhom B d μ t₀ r t).mulVec w i))‖ ≤
        2 * (N_idx * (C_B * |t - t₀| * ‖w i₀‖)) := by
      rw [norm_mul, Complex.norm_I, one_mul, norm_mul]
      have h1d : ‖1 + d i‖ ≤ 2 := by
        calc ‖1 + d i‖ ≤ ‖(1 : ℂ)‖ + ‖d i‖ := norm_add_le _ _
          _ = 2 := by rw [norm_one, hd_norm i]; norm_num
      have hmv : ‖(localBhom B d μ t₀ r t).mulVec w i‖ ≤ N_idx * (C_B * |t - t₀| * ‖w i₀‖) := by
        calc ‖∑ j : Idx n, localBhom B d μ t₀ r t i j * w j‖
            ≤ ∑ j : Idx n, ‖localBhom B d μ t₀ r t i j * w j‖ := norm_sum_le _ _
          _ ≤ ∑ _j : Idx n, (C_B * |t - t₀| * ‖w i₀‖) := Finset.sum_le_sum fun j _ => by
              rw [norm_mul]
              exact mul_le_mul (hBhom_le i j) (hi₀_max j (Finset.mem_univ j)) (norm_nonneg _) (mul_nonneg hCB_pos.le ht_abs_pos.le)
          _ = (Fintype.card (Idx n) : ℝ) * (C_B * |t - t₀| * ‖w i₀‖) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ N_idx * (C_B * |t - t₀| * ‖w i₀‖) := by
              refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (mul_nonneg hCB_pos.le ht_abs_pos.le) hMpos.le)
              dsimp only [N_idx]; linarith only []
      exact mul_le_mul h1d hmv (norm_nonneg _) (by norm_num)
    have heq_l : w i - d i * w i = (1 - d i) * w i := by ring
    have heq_r : Complex.I * ((localBhom B d μ t₀ r t).mulVec w i + d i * (localBhom B d μ t₀ r t).mulVec w i) =
        Complex.I * ((1 + d i) * (localBhom B d μ t₀ r t).mulVec w i) := by ring
    rw [heq_l, heq_r] at hki
    have hle : c₂ * ‖w i‖ ≤ 2 * N_idx * C_B * |t - t₀| * ‖w i₀‖ := by
      have h1 : c₂ * ‖w i‖ ≤ ‖1 - d i‖ * ‖w i‖ := mul_le_mul_of_nonneg_right (hc₂ i hi) (norm_nonneg _)
      rw [← hnorm_lhs, hki] at h1
      linarith only [h1, hnorm_rhs]
    rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ hc₂_pos]
    linarith only [hle]
  have hi₀_I1 : i₀ ∈ I₁ := by
    by_contra hnot
    have hi₀_I2 : i₀ ∈ I₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, fun h =>
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, h⟩)⟩
    have h1 := hw_I2 i₀ hi₀_I2
    have h2 : (2 * N_idx * C_B / c₂) * |t - t₀| ≤ 1 / 4 := by
      have h3 : |t - t₀| ≤ c₂ / (8 * N_idx * C_B) := htle.trans hδ_le_b1
      have h4 : (2 * N_idx * C_B / c₂) * |t - t₀| ≤ (2 * N_idx * C_B / c₂) * (c₂ / (8 * N_idx * C_B)) :=
        mul_le_mul_of_nonneg_left h3 (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hN_pos.le) hCB_pos.le) hc₂_pos.le)
      have h5 : (2 * N_idx * C_B / c₂) * (c₂ / (8 * N_idx * C_B)) = 1 / 4 := by
        field_simp [hc₂_pos.ne', hN_pos.ne', hCB_pos.ne']; ring
      linarith only [h4, h5]
    have h12 : (2 * N_idx * C_B / c₂) * |t - t₀| * ‖w i₀‖ ≤ (1 / 4) * ‖w i₀‖ :=
      mul_le_mul_of_nonneg_right h2 hMpos.le
    linarith only [h1, h12, hMpos]
  have hdi₀ : d i₀ = 1 := (Finset.mem_filter.mp hi₀_I1).2
  have hBwi₀ : (localBhom B d μ t₀ r t).mulVec w i₀ = 0 := by
    have hki := congrFun hkey i₀
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.add_mulVec, D, Matrix.mulVec_diagonal,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdi₀, one_mul, sub_self] at hki
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    have h2 : (2 * Complex.I) * (localBhom B d μ t₀ r t).mulVec w i₀ = 0 := by linear_combination -hki
    exact (mul_eq_zero.mp h2).resolve_left h2I
  have hsplit : (((t - t₀) / 2 : ℝ) : ℂ) * (μ i₀ : ℂ) * w i₀ =
      -(∑ j ∈ I₁, (localBhom B d μ t₀ r t i₀ j - (((t - t₀) / 2 : ℝ) : ℂ) * localHdiag d μ i₀ j) * w j +
        ∑ j ∈ I₂, localBhom B d μ t₀ r t i₀ j * w j) := by
    have hsum : (localBhom B d μ t₀ r t).mulVec w i₀ =
        (∑ j ∈ I₁, localBhom B d μ t₀ r t i₀ j * w j) + (∑ j ∈ I₂, localBhom B d μ t₀ r t i₀ j * w j) := by
      simp only [Matrix.mulVec, dotProduct]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => d j = 1) _).symm
    have hdiag_sum : ∑ j ∈ I₁, (((t - t₀) / 2 : ℝ) : ℂ) * localHdiag d μ i₀ j * w j =
        (((t - t₀) / 2 : ℝ) : ℂ) * (μ i₀ : ℂ) * w i₀ := by
      have h1 : ∀ j ∈ I₁, (((t - t₀) / 2 : ℝ) : ℂ) * localHdiag d μ i₀ j * w j =
          if i₀ = j then (((t - t₀) / 2 : ℝ) : ℂ) * (μ i₀ : ℂ) * w j else 0 := by
        intro j _
        by_cases hij : i₀ = j
        · subst hij; simp [localHdiag, hdi₀]
        · simp [localHdiag, hij]
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq]
      simp [hi₀_I1]
    rw [hBwi₀] at hsum
    have hsub : ∑ j ∈ I₁, (localBhom B d μ t₀ r t i₀ j - (((t - t₀) / 2 : ℝ) : ℂ) * localHdiag d μ i₀ j) * w j =
        (∑ j ∈ I₁, localBhom B d μ t₀ r t i₀ j * w j) - (((t - t₀) / 2 : ℝ) : ℂ) * (μ i₀ : ℂ) * w i₀ := by
      rw [← hdiag_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linear_combination -hsum + hsub
  have hlhs_ge : (c₁ / 2) * |t - t₀| * ‖w i₀‖ ≤ ‖(((t - t₀) / 2 : ℝ) : ℂ) * (μ i₀ : ℂ) * w i₀‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hμ_ge := hc₁ i₀ hi₀_I1
    have hprod : 0 ≤ |t - t₀| * ‖w i₀‖ := mul_nonneg ht_abs_pos.le hMpos.le
    have hmul : (c₁ / 2) * (|t - t₀| * ‖w i₀‖) ≤ (|μ i₀| / 2) * (|t - t₀| * ‖w i₀‖) :=
      mul_le_mul_of_nonneg_right (by linarith only [hμ_ge]) hprod
    linarith only [hmul]
  have herr_I1 : ‖∑ j ∈ I₁, (localBhom B d μ t₀ r t i₀ j - (((t - t₀) / 2 : ℝ) : ℂ) * localHdiag d μ i₀ j) * w j‖ ≤
      (c₁ / 16) * |t - t₀| * ‖w i₀‖ := by
    have hterm : ∀ j ∈ I₁, ‖(localBhom B d μ t₀ r t i₀ j - (((t - t₀) / 2 : ℝ) : ℂ) * localHdiag d μ i₀ j) * w j‖ ≤
        ε_err * |t - t₀| * ‖w i₀‖ := by
      intro j hj
      rw [norm_mul]
      have hhd_eq : localHdiag d μ i₀ j = Htilde i₀ j := by
        have hdj : d j = 1 := (Finset.mem_filter.mp hj).2
        rw [hHdiag i₀ j hdi₀ hdj]
        by_cases hij : i₀ = j
        · subst hij; simp [localHdiag, hdi₀]
        · simp [localHdiag, hij]
      have hdiff : localBhom B d μ t₀ r t i₀ j - (((t - t₀) / 2 : ℝ) : ℂ) * localHdiag d μ i₀ j =
          ((1 - r : ℝ) : ℂ) * (B t i₀ j - (((t - t₀) / 2 : ℝ) : ℂ) * Htilde i₀ j) := by
        simp only [localBhom, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hhd_eq]
        push_cast; ring
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr.2)]
      have h1 : (1 - r) * ‖B t i₀ j - (((t - t₀) / 2 : ℝ) : ℂ) * Htilde i₀ j‖ ≤ ε_err * |t - t₀| := by
        have hle1 := hδ₁ i₀ j t htleδ₁
        have h1a : (1 - r) * ‖B t i₀ j - (((t - t₀) / 2 : ℝ) : ℂ) * Htilde i₀ j‖ ≤
            1 * ‖B t i₀ j - (((t - t₀) / 2 : ℝ) : ℂ) * Htilde i₀ j‖ :=
          mul_le_mul_of_nonneg_right (by linarith only [hr.1]) (norm_nonneg _)
        linarith only [h1a, hle1]
      exact mul_le_mul h1 (hi₀_max j (Finset.mem_univ j)) (norm_nonneg _) (mul_nonneg hε_pos.le ht_abs_pos.le)
    calc ‖∑ j ∈ I₁, (localBhom B d μ t₀ r t i₀ j - (((t - t₀) / 2 : ℝ) : ℂ) * localHdiag d μ i₀ j) * w j‖
        ≤ ∑ j ∈ I₁, ‖(localBhom B d μ t₀ r t i₀ j - (((t - t₀) / 2 : ℝ) : ℂ) * localHdiag d μ i₀ j) * w j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ I₁, (ε_err * |t - t₀| * ‖w i₀‖) := Finset.sum_le_sum hterm
      _ = (I₁.card : ℝ) * (ε_err * |t - t₀| * ‖w i₀‖) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N_idx * (ε_err * |t - t₀| * ‖w i₀‖) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (mul_nonneg hε_pos.le ht_abs_pos.le) hMpos.le)
          have hle : I₁.card ≤ Fintype.card (Idx n) := Finset.card_le_univ I₁
          have hleR : (I₁.card : ℝ) ≤ (Fintype.card (Idx n) : ℝ) := by exact_mod_cast hle
          dsimp only [N_idx]; linarith only [hleR]
      _ = (c₁ / 16) * |t - t₀| * ‖w i₀‖ := by simp only [ε_err]; field_simp [hN_pos.ne']; ring
  have htail_I2 : ‖∑ j ∈ I₂, localBhom B d μ t₀ r t i₀ j * w j‖ ≤ (c₁ / 16) * |t - t₀| * ‖w i₀‖ := by
    have hterm : ∀ j ∈ I₂, ‖localBhom B d μ t₀ r t i₀ j * w j‖ ≤
        (C_B * |t - t₀|) * ((2 * N_idx * C_B / c₂) * |t - t₀| * ‖w i₀‖) := fun j hj => by
      rw [norm_mul]
      exact mul_le_mul (hBhom_le i₀ j) (hw_I2 j hj) (norm_nonneg _) (mul_nonneg hCB_pos.le ht_abs_pos.le)
    have h1 : ‖∑ j ∈ I₂, localBhom B d μ t₀ r t i₀ j * w j‖ ≤
        N_idx * ((C_B * |t - t₀|) * ((2 * N_idx * C_B / c₂) * |t - t₀| * ‖w i₀‖)) := by
      calc ‖∑ j ∈ I₂, localBhom B d μ t₀ r t i₀ j * w j‖
          ≤ ∑ j ∈ I₂, ‖localBhom B d μ t₀ r t i₀ j * w j‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ I₂, ((C_B * |t - t₀|) * ((2 * N_idx * C_B / c₂) * |t - t₀| * ‖w i₀‖)) :=
            Finset.sum_le_sum hterm
        _ = (I₂.card : ℝ) * ((C_B * |t - t₀|) * ((2 * N_idx * C_B / c₂) * |t - t₀| * ‖w i₀‖)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ N_idx * ((C_B * |t - t₀|) * ((2 * N_idx * C_B / c₂) * |t - t₀| * ‖w i₀‖)) := by
            have hfac_nn : 0 ≤ (2 * N_idx * C_B / c₂) :=
              div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hN_pos.le) hCB_pos.le) hc₂_pos.le
            refine mul_le_mul_of_nonneg_right ?_
              (mul_nonneg (mul_nonneg hCB_pos.le ht_abs_pos.le) (mul_nonneg (mul_nonneg hfac_nn ht_abs_pos.le) hMpos.le))
            have hle : I₂.card ≤ Fintype.card (Idx n) := Finset.card_le_univ I₂
            have hleR : (I₂.card : ℝ) ≤ (Fintype.card (Idx n) : ℝ) := by exact_mod_cast hle
            dsimp only [N_idx]; linarith only [hleR]
    have h2 : N_idx * (C_B * ((2 * N_idx * C_B / c₂) * |t - t₀|)) ≤ c₁ / 16 := by
      have h3 : |t - t₀| ≤ c₁ * c₂ / (32 * N_idx * N_idx * C_B * C_B) := htle.trans hδ_le_b2
      have hfac_nn : 0 ≤ 2 * N_idx * C_B / c₂ :=
        div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hN_pos.le) hCB_pos.le) hc₂_pos.le
      have h4 : N_idx * (C_B * ((2 * N_idx * C_B / c₂) * |t - t₀|)) ≤
          N_idx * (C_B * ((2 * N_idx * C_B / c₂) * (c₁ * c₂ / (32 * N_idx * N_idx * C_B * C_B)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hfac_nn) hCB_pos.le) hN_pos.le
      have h5 : N_idx * (C_B * ((2 * N_idx * C_B / c₂) * (c₁ * c₂ / (32 * N_idx * N_idx * C_B * C_B)))) = c₁ / 16 := by
        field_simp [hc₂_pos.ne', hN_pos.ne', hCB_pos.ne']; ring
      linarith only [h4, h5]
    calc ‖∑ j ∈ I₂, localBhom B d μ t₀ r t i₀ j * w j‖
        ≤ (N_idx * (C_B * ((2 * N_idx * C_B / c₂) * |t - t₀|))) * |t - t₀| * ‖w i₀‖ := by
          have hrw : N_idx * ((C_B * |t - t₀|) * ((2 * N_idx * C_B / c₂) * |t - t₀| * ‖w i₀‖)) =
              (N_idx * (C_B * ((2 * N_idx * C_B / c₂) * |t - t₀|))) * |t - t₀| * ‖w i₀‖ := by ring
          linarith only [h1, hrw]
      _ ≤ (c₁ / 16) * |t - t₀| * ‖w i₀‖ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 ht_abs_pos.le) hMpos.le
  have hsum_bound : ‖(((t - t₀) / 2 : ℝ) : ℂ) * (μ i₀ : ℂ) * w i₀‖ ≤
      (c₁ / 8) * |t - t₀| * ‖w i₀‖ := by
    rw [hsplit, norm_neg]
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ (c₁ / 16) * |t - t₀| * ‖w i₀‖ + (c₁ / 16) * |t - t₀| * ‖w i₀‖ := add_le_add herr_I1 htail_I2
      _ = (c₁ / 8) * |t - t₀| * ‖w i₀‖ := by ring
  have hprod_pos : 0 < |t - t₀| * ‖w i₀‖ := mul_pos ht_abs_pos hMpos
  have hlt_c : (c₁ / 8) * (|t - t₀| * ‖w i₀‖) < (c₁ / 2) * (|t - t₀| * ‖w i₀‖) :=
    mul_lt_mul_of_pos_right (by linarith only [hc₁_pos]) hprod_pos
  linarith only [hlhs_ge, hsum_bound, hlt_c]

/-- Step 3 of the local jump: explicit diagonal evaluation of the model endpoint `r = 1`. -/
theorem local_model_diag_eq {n : ℕ} (B : ℝ → Matrix (Idx n) (Idx n) ℂ)
    (d : Idx n → ℂ) (μ : Idx n → ℝ) (t₀ t : ℝ) :
    localUhom B d μ t₀ 1 t = Matrix.diagonal (fun i : Idx n =>
      if d i = 1 then Complex.exp (((2 * Real.arctan ((t - t₀) * μ i / 2) : ℝ) : ℂ) * Complex.I)
      else d i) := by
  have hB1 : localBhom B d μ t₀ 1 t = Matrix.diagonal (fun i : Idx n =>
      if d i = 1 then (((t - t₀) * μ i / 2 : ℝ) : ℂ) else 0) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hdi : d i = 1
      · simp only [localBhom, sub_self, Complex.ofReal_zero, zero_smul, zero_add, one_mul, localHdiag,
          Matrix.smul_apply, Matrix.diagonal_apply_eq, hdi, ↓reduceIte, smul_eq_mul]
        push_cast; ring
      · simp [localBhom, localHdiag, hdi]
    · simp [localBhom, localHdiag, hij]
  have h1p : 1 + Complex.I • localBhom B d μ t₀ 1 t = Matrix.diagonal (fun i : Idx n =>
      if d i = 1 then 1 + Complex.I * (((t - t₀) * μ i / 2 : ℝ) : ℂ) else 1) := by
    rw [hB1]; ext i j; by_cases hij : i = j
    · subst hij; by_cases hdi : d i = 1 <;> simp [hdi]
    · simp [hij]
  have h1m : 1 - Complex.I • localBhom B d μ t₀ 1 t = Matrix.diagonal (fun i : Idx n =>
      if d i = 1 then 1 - Complex.I * (((t - t₀) * μ i / 2 : ℝ) : ℂ) else 1) := by
    rw [hB1]; ext i j; by_cases hij : i = j
    · subst hij; by_cases hdi : d i = 1 <;> simp [hdi]
    · simp [hij]
  have hne : ∀ x : ℝ, (1 - Complex.I * (x : ℂ)) ≠ 0 := fun x h0 => by
    have := congrArg Complex.re h0; simp at this
  have h1m_inv : (1 - Complex.I • localBhom B d μ t₀ 1 t)⁻¹ = Matrix.diagonal (fun i : Idx n =>
      if d i = 1 then (1 - Complex.I * (((t - t₀) * μ i / 2 : ℝ) : ℂ))⁻¹ else 1) := by
    rw [h1m]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; by_cases hdi : d i = 1
      · simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, hdi, ↓reduceIte]
        exact mul_inv_cancel₀ (hne _)
      · simp [hdi]
    · simp [hij]
  have hcay_exp : ∀ x : ℝ, (1 + Complex.I * (x : ℂ)) * (1 - Complex.I * (x : ℂ))⁻¹ =
      Complex.exp (((2 * Real.arctan x : ℝ) : ℂ) * Complex.I) := by
    intro x
    have h1 := exp_pi_add_two_arctan_mul_I x
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I] at h1
    have h2 : Complex.exp (((2 * Real.arctan x : ℝ) : ℂ) * Complex.I) =
        -(((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I)) := by linear_combination -h1
    rw [h2, ← div_eq_mul_inv]
    have hden1 : (1 - Complex.I * (x : ℂ)) ≠ 0 := hne x
    have hden2 : ((x : ℂ) + Complex.I) ≠ 0 := fun h0 => by
      have := congrArg Complex.im h0; simp at this
    rw [← neg_div, div_eq_div_iff hden1 hden2]
    ring_nf
    rw [Complex.I_sq]
    ring
  unfold localUhom
  rw [h1p, h1m_inv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij
    by_cases hdi : d i = 1
    · simp only [Matrix.diagonal_apply_eq, hdi, ↓reduceIte, one_mul, hcay_exp]
    · simp only [Matrix.diagonal_apply_eq, hdi, ↓reduceIte, mul_one]
  · simp [hij]

/-- Step 4 of the local jump: continuity of `localUhom` on `[0, 1] × [a, b]`. -/
theorem local_cayley_cont {n : ℕ}
    {V : ℝ → Matrix (Idx n) (Idx n) ℂ} {d : Idx n → ℂ} {μ : Idx n → ℝ}
    {t₀ δ₀ δ a b : ℝ}
    (hV_cont : ContinuousOn V (Set.Icc 0 1))
    (h1V_unit : ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ₀ → IsUnit (1 + V t).det)
    (hB_herm : ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ₀ → (Complex.I • ((1 - V t) * (1 + V t)⁻¹)).IsHermitian)
    (hδ_lt_δ₀ : δ < δ₀)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hab_δ : ∀ t ∈ Set.Icc a b, |t - t₀| ≤ δ) :
    ContinuousOn (fun p : ℝ × ℝ => localUhom (fun t => Complex.I • ((1 - V t) * (1 + V t)⁻¹)) d μ t₀ p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc a b) := by
  let B : ℝ → Matrix (Idx n) (Idx n) ℂ := fun t => Complex.I • ((1 - V t) * (1 + V t)⁻¹)
  have hV_ab : ContinuousOn V (Set.Icc a b) := hV_cont.mono fun t ht => ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
  have hB_ab : ContinuousOn B (Set.Icc a b) := by
    have hinv : ContinuousOn (fun t => (1 + V t)⁻¹) (Set.Icc a b) := fun t ht =>
      ContinuousAt.comp_continuousWithinAt (g := fun M : Matrix (Idx n) (Idx n) ℂ => M⁻¹)
        (continuousAt_matrix_inv (𝕜 := ℂ) _
          (h1V_unit t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩ (lt_of_le_of_lt (hab_δ t ht) hδ_lt_δ₀)))
        ((continuousOn_const.add hV_ab) t ht)
    exact continuousOn_const.smul ((continuousOn_const.sub hV_ab).mul hinv)
  have hBhom_c : ContinuousOn (fun p : ℝ × ℝ => localBhom B d μ t₀ p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc a b) :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).continuousOn.smul
      (hB_ab.comp continuousOn_snd fun p hp => hp.2)).add
      ((Complex.continuous_ofReal.comp
        ((continuous_fst.mul (continuous_snd.sub continuous_const)).div_const 2)).continuousOn.smul
        continuousOn_const)
  have h1m_inv : ContinuousOn (fun p : ℝ × ℝ => (1 - Complex.I • localBhom B d μ t₀ p.1 p.2)⁻¹)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc a b) := fun p hp =>
    ContinuousAt.comp_continuousWithinAt (g := fun M : Matrix (Idx n) (Idx n) ℂ => M⁻¹)
      (continuousAt_matrix_inv (𝕜 := ℂ) _
        (cayley_unitary_of_hermitian (localBhom_isHermitian (hB_herm p.2 ⟨ha.1.trans hp.2.1, hp.2.2.trans hb.2⟩
          (lt_of_le_of_lt (hab_δ p.2 hp.2) hδ_lt_δ₀)))).1)
      ((continuousOn_const.sub (continuousOn_const.smul hBhom_c)) p hp)
  exact continuousOn_const.mul ((continuousOn_const.add (continuousOn_const.smul hBhom_c)).mul h1m_inv)

/-- Step 5a of the local jump: endpoint evaluation at `t₀ = 0`. -/
theorem local_jump_zero {n : ℕ} {A : ℝ → CZ.Mat n}
    (hsymp : ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (A t))
    {s_val : ℤ} {α : ℝ → ℝ}
    (hα_cont : ContinuousOn α (Set.Icc 0 1))
    (hα_exp : ∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.exp ((α t : ℂ) * Complex.I) = (souriauW (A t)).det)
    {Q : Matrix (Idx n) (Idx n) ℂ} {d : Idx n → ℂ} {μ : Idx n → ℝ} {δ₀ δ : ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (Idx n) ℂ)
    (hd_norm : ∀ i, ‖d i‖ = 1)
    (hWdiag : Qᴴ * souriauW (A 0) * Q = Matrix.diagonal d)
    (hμ_ne0 : ∀ i, d i = 1 → μ i ≠ 0)
    (hsig_cnt : (Finset.univ.filter fun i => d i = 1 ∧ 0 < μ i).card -
      ((Finset.univ.filter fun i => d i = 1 ∧ μ i < 0).card : ℤ) = s_val)
    (hcard_sum : ((Finset.univ.filter fun i => d i = 1 ∧ 0 < μ i).card : ℤ) +
      (Finset.univ.filter fun i => d i = 1 ∧ μ i < 0).card =
      (Finset.univ.filter fun i => d i = 1).card)
    (hδ_lt_δ₀ : δ < δ₀)
    (hV_cont : ContinuousOn (fun t => (Matrix.diagonal d)ᴴ * (Qᴴ * souriauW (A t) * Q)) (Set.Icc 0 1))
    (h1V_unit : ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - 0| < δ₀ →
      IsUnit (1 + (Matrix.diagonal d)ᴴ * (Qᴴ * souriauW (A t) * Q)).det)
    (hB_t₀ : Complex.I • ((1 - (Matrix.diagonal d)ᴴ * (Qᴴ * souriauW (A 0) * Q)) *
      (1 + (Matrix.diagonal d)ᴴ * (Qᴴ * souriauW (A 0) * Q))⁻¹) = 0)
    (hB_herm : ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - 0| < δ₀ →
      (Complex.I • ((1 - (Matrix.diagonal d)ᴴ * (Qᴴ * souriauW (A t) * Q)) *
        (1 + (Matrix.diagonal d)ᴴ * (Qᴴ * souriauW (A t) * Q))⁻¹)).IsHermitian)
    (hUhom_r0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - 0| < δ₀ →
      localUhom (fun s => Complex.I • ((1 - (Matrix.diagonal d)ᴴ * (Qᴴ * souriauW (A s) * Q)) *
        (1 + (Matrix.diagonal d)ᴴ * (Qᴴ * souriauW (A s) * Q))⁻¹)) d μ 0 0 t = Qᴴ * souriauW (A t) * Q)
    (hUhom_nondeg : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t ≠ 0 → |t - 0| ≤ δ →
      IsUnit (1 - localUhom (fun s => Complex.I • ((1 - (Matrix.diagonal d)ᴴ * (Qᴴ * souriauW (A s) * Q)) *
        (1 + (Matrix.diagonal d)ᴴ * (Qᴴ * souriauW (A s) * Q))⁻¹)) d μ 0 r t).det)
    (hisol : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ≠ 0 → |t - 0| ≤ δ → ¬ CZ.crossing A t)
    (hA0 : A 0 = LinearMap.id) (hα0 : α 0 = 0) :
    ∀ t ∈ Set.Ioc (0 : ℝ) (min 1 δ),
      (α t - angleSum (souriauW (A t))) / (2 * Real.pi) = ((s_val : ℝ) - 2 * (n : ℝ)) / 2 := by
  intro t ht
  let V : ℝ → Matrix (Idx n) (Idx n) ℂ := fun s => (Matrix.diagonal d)ᴴ * (Qᴴ * souriauW (A s) * Q)
  let B : ℝ → Matrix (Idx n) (Idx n) ℂ := fun s => Complex.I • ((1 - V s) * (1 + V s)⁻¹)
  have hQH : Qᴴ * Q = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact hQ.1
  have hWt_det : ∀ s, (Qᴴ * souriauW (A s) * Q).det = (souriauW (A s)).det := fun s => by
    have hQQ : Qᴴ.det * Q.det = 1 := by rw [← Matrix.det_mul, hQH, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_mul]
    calc Qᴴ.det * (souriauW (A s)).det * Q.det = (Qᴴ.det * Q.det) * (souriauW (A s)).det := by ring
      _ = (souriauW (A s)).det := by rw [hQQ, one_mul]
  have hd_all1 : ∀ i : Idx n, d i = 1 := by
    have hD1 : Matrix.diagonal d = 1 := by
      calc Matrix.diagonal d = Qᴴ * souriauW (A 0) * Q := hWdiag.symm
        _ = Qᴴ * 1 * Q := by rw [hA0, souriauW_id]
        _ = 1 := by rw [Matrix.mul_one, hQH]
    intro i
    have := congrFun (congrFun hD1 i) i
    simpa only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] using this
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.trans (min_le_left _ _)⟩
  have ht_δ : |t - 0| ≤ δ := by rw [sub_zero, abs_of_pos ht.1]; exact ht.2.trans (min_le_right _ _)
  have hU0_t₀ : ∀ r ∈ Set.Icc (0 : ℝ) 1, localUhom B d μ 0 r 0 = 1 := by
    intro r _
    have hD1 : Matrix.diagonal d = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [hd_all1]
      · simp [hij]
    have hB0_zero : B 0 = 0 := hB_t₀
    have hB0 : localBhom B d μ 0 r 0 = 0 := by simp [localBhom, hB0_zero]
    simp [localUhom, hB0, hD1]
  let F : ℝ → ℝ → ℂ := fun r u => (localUhom B d μ 0 r (u * t)).det
  have hUc := local_cayley_cont (d := d) (μ := μ) (t₀ := 0) hV_cont h1V_unit hB_herm hδ_lt_δ₀
    (Set.left_mem_Icc.mpr zero_le_one) ht_mem fun s hs => by
      rw [sub_zero, abs_of_nonneg hs.1]; exact hs.2.trans (ht.2.trans (min_le_right _ _))
  have hFcont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    continuous_matrix_det.comp_continuousOn (hUc.comp
      (f := fun p : ℝ × ℝ => (p.1, p.2 * t))
      (continuousOn_fst.prod (continuousOn_snd.mul (continuousOn_const (c := t))))
      fun p hp => ⟨hp.1, ⟨mul_nonneg hp.2.1 ht.1.le, mul_le_of_le_one_left ht.1.le hp.2.2⟩⟩)
  have hFnorm : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖F r u‖ = 1 := fun r _ u hu => by
    have hu_mem : u * t ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg hu.1 ht.1.le, (mul_le_of_le_one_left ht.1.le hu.2).trans ht_mem.2⟩
    have hu_δ : |u * t - 0| < δ₀ := lt_of_le_of_lt (by
      rw [sub_zero, abs_of_nonneg (mul_nonneg hu.1 ht.1.le)]
      exact (mul_le_of_le_one_left ht.1.le hu.2).trans (ht.2.trans (min_le_right _ _))) hδ_lt_δ₀
    exact norm_det_unitary (localUhom_mem_unitaryGroup hd_norm (hB_herm (u * t) hu_mem hu_δ))
  have hF0 : ∀ r ∈ Set.Icc (0 : ℝ) 1, F r 0 = 1 := fun r hr => by simp [F, hU0_t₀ r hr]
  have hphase_c := continuousOn_phaseLiftEnd (F := F) hFcont hFnorm hF0
  have hUrt_c : ContinuousOn (fun r => localUhom B d μ 0 r t) (Set.Icc 0 1) :=
    continuousOn_slice_right hUc ⟨ht.1.le, le_rfl⟩
  have hSig_c : ContinuousOn (fun r => angleSum (localUhom B d μ 0 r t)) (Set.Icc 0 1) :=
    continuousOn_angleSum hUrt_c
      (fun r _ => localUhom_mem_unitaryGroup hd_norm (hB_herm t ht_mem (lt_of_le_of_lt ht_δ hδ_lt_δ₀)))
      (fun r hr => hUhom_nondeg r hr t ht_mem ht.1.ne' ht_δ)
  have hconst := const_of_continuousOn_int zero_le_one
    (f := fun r => (phaseLiftEnd (F r) - angleSum (localUhom B d μ 0 r t)) / (2 * Real.pi))
    ((hphase_c.sub hSig_c).div_const (2 * Real.pi))
    (fun r hr => by
      have hFr_c : ContinuousOn (F r) (Set.Icc 0 1) := continuousOn_slice_left hFcont hr
      have hexp : Complex.exp ((phaseLiftEnd (F r) : ℂ) * Complex.I) =
          Complex.exp ((angleSum (localUhom B d μ 0 r t) : ℂ) * Complex.I) := by
        rw [exp_phaseLiftEnd hFr_c (hFnorm r hr) (hF0 r hr),
          exp_angleSum_mul_I (localUhom_mem_unitaryGroup hd_norm (hB_herm t ht_mem (lt_of_le_of_lt ht_δ hδ_lt_δ₀)))
            (hUhom_nondeg r hr t ht_mem ht.1.ne' ht_δ)]
        simp only [F, one_mul]; rfl
      exact div_two_pi_eq_int_of_exp_eq hexp)
    1 (Set.right_mem_Icc.mpr zero_le_one)
  have hF0_val : phaseLiftEnd (F 0) = α t := by
    have hFr_c : ContinuousOn (F 0) (Set.Icc 0 1) :=
      continuousOn_slice_left hFcont (Set.left_mem_Icc.mpr zero_le_one)
    have hαu : ContinuousOn (fun u => α (u * t)) (Set.Icc 0 1) :=
      hα_cont.comp (f := fun u => u * t) (continuousOn_id.mul (continuousOn_const (c := t))) fun u hu =>
        ⟨mul_nonneg hu.1 ht.1.le, (mul_le_of_le_one_left ht.1.le hu.2).trans ht_mem.2⟩
    have hαu_exp : ∀ u ∈ Set.Icc (0 : ℝ) 1, Complex.exp ((α (u * t) : ℂ) * Complex.I) = F 0 u := by
      intro u hu
      have hu_mem : u * t ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg hu.1 ht.1.le, (mul_le_of_le_one_left ht.1.le hu.2).trans ht_mem.2⟩
      have hu_δ : |u * t - 0| < δ₀ := lt_of_le_of_lt (by
        rw [sub_zero, abs_of_nonneg (mul_nonneg hu.1 ht.1.le)]
        exact (mul_le_of_le_one_left ht.1.le hu.2).trans (ht.2.trans (min_le_right _ _))) hδ_lt_δ₀
      rw [hα_exp (u * t) hu_mem]
      have hr0 := hUhom_r0 (u * t) hu_mem hu_δ
      change (souriauW (A (u * t))).det = (localUhom B d μ 0 0 (u * t)).det
      rw [show localUhom B d μ 0 0 (u * t) = Qᴴ * souriauW (A (u * t)) * Q from hr0, hWt_det]
    rw [phaseLiftEnd_eq_of_lift hFr_c (hFnorm 0 (Set.left_mem_Icc.mpr zero_le_one))
      (hF0 0 (Set.left_mem_Icc.mpr zero_le_one)) hαu hαu_exp]
    simp [hα0]
  have hSig0_val : angleSum (localUhom B d μ 0 0 t) = angleSum (souriauW (A t)) := by
    rw [hUhom_r0 t ht_mem (lt_of_le_of_lt ht_δ hδ_lt_δ₀)]
    have hunit : IsUnit (1 - souriauW (A t)).det :=
      (souriauW_one_sub_isUnit_iff (hsymp t ht_mem)).mpr fun hc => hisol t ht_mem ht.1.ne' ht_δ hc
    simpa only [Matrix.conjTranspose_conjTranspose] using angleSum_conj_unitary (conjTranspose_mem_unitaryGroup hQ) hunit
  have hF1_val : phaseLiftEnd (F 1) = ∑ i : Idx n, 2 * Real.arctan (t * μ i / 2) := by
    have hFr_c : ContinuousOn (F 1) (Set.Icc 0 1) :=
      continuousOn_slice_left hFcont (Set.right_mem_Icc.mpr zero_le_one)
    let β : ℝ → ℝ := fun u => ∑ i : Idx n, 2 * Real.arctan ((u * t) * μ i / 2)
    have hβc : ContinuousOn β (Set.Icc 0 1) := by
      refine continuousOn_finset_sum _ fun i _ => continuousOn_const.mul ?_
      exact (Real.continuous_arctan.comp
        ((((continuous_id.mul continuous_const).mul continuous_const).div_const 2))).continuousOn
    have hβexp : ∀ u ∈ Set.Icc (0 : ℝ) 1, Complex.exp ((β u : ℂ) * Complex.I) = F 1 u := by
      intro u _
      simp only [F, local_model_diag_eq, hd_all1, ↓reduceIte, sub_zero, Matrix.det_diagonal, β]
      push_cast; rw [Finset.sum_mul, Complex.exp_sum]
    rw [phaseLiftEnd_eq_of_lift hFr_c (hFnorm 1 (Set.right_mem_Icc.mpr zero_le_one))
      (hF0 1 (Set.right_mem_Icc.mpr zero_le_one)) hβc hβexp]
    simp [β]
  let φ₁ : Idx n → ℝ := fun i =>
    if 0 < μ i then 2 * Real.arctan (t * μ i / 2)
    else 2 * Real.pi + 2 * Real.arctan (t * μ i / 2)
  have hφ₁_range : ∀ i, 0 < φ₁ i ∧ φ₁ i < 2 * Real.pi := by
    intro i
    by_cases hpos : 0 < μ i
    · simp only [φ₁, hpos, ↓reduceIte]
      have harg_pos : 0 < t * μ i / 2 := div_pos (mul_pos ht.1 hpos) (by norm_num)
      have h1 : 0 < Real.arctan (t * μ i / 2) := by rw [← Real.arctan_zero]; exact Real.arctan_strictMono harg_pos
      have h2 := Real.arctan_lt_pi_div_two (t * μ i / 2)
      exact ⟨by linarith only [h1], by linarith only [h2, Real.pi_pos]⟩
    · have hneg : μ i < 0 := lt_of_le_of_ne (le_of_not_gt hpos) (hμ_ne0 i (hd_all1 i))
      simp only [φ₁, hpos, ↓reduceIte]
      have harg_neg : t * μ i / 2 < 0 := by nlinarith only [ht.1, hneg]
      have h1 : Real.arctan (t * μ i / 2) < 0 := by rw [← Real.arctan_zero]; exact Real.arctan_strictMono harg_neg
      have h2 := Real.neg_pi_div_two_lt_arctan (t * μ i / 2)
      exact ⟨by linarith only [h2, Real.pi_pos], by linarith only [h1]⟩
  have hU1_eq : localUhom B d μ 0 1 t = Matrix.diagonal (fun i => Complex.exp ((φ₁ i : ℂ) * Complex.I)) := by
    rw [local_model_diag_eq]; apply congrArg Matrix.diagonal; funext i
    simp only [hd_all1 i, ↓reduceIte, sub_zero]
    by_cases hpos : 0 < μ i
    · simp [φ₁, hpos]
    · simp only [φ₁, hpos, ↓reduceIte, Complex.ofReal_add, add_mul, Complex.exp_add]
      have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
        have : ((2 * Real.pi : ℝ) : ℂ) * Complex.I = (1 : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [this, Complex.exp_int_mul_two_pi_mul_I]
      rw [h2pi, one_mul]
  have hSig1_val : angleSum (localUhom B d μ 0 1 t) =
      (∑ i : Idx n, 2 * Real.arctan (t * μ i / 2)) +
        2 * Real.pi * ((Finset.univ.filter fun i : Idx n => d i = 1 ∧ μ i < 0).card : ℝ) := by
    rw [hU1_eq, angleSum_diagonal_exp φ₁ hφ₁_range]
    have hsplit : ∀ i : Idx n, φ₁ i =
        2 * Real.arctan (t * μ i / 2) + if d i = 1 ∧ μ i < 0 then 2 * Real.pi else 0 := by
      intro i
      by_cases hpos : 0 < μ i
      · have hnot : ¬ (d i = 1 ∧ μ i < 0) := fun h => by linarith only [hpos, h.2]
        simp [φ₁, hpos, hnot]
      · have hneg : μ i < 0 := lt_of_le_of_ne (le_of_not_gt hpos) (hμ_ne0 i (hd_all1 i))
        have hmem : d i = 1 ∧ μ i < 0 := ⟨hd_all1 i, hneg⟩
        simp [φ₁, hpos, hmem]; ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, mul_comm]
  dsimp only at hconst
  rw [← hF0_val, ← hSig0_val, ← hconst, hF1_val, hSig1_val]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hcard_all : (Finset.univ.filter fun i : Idx n => d i = 1).card = 2 * n := by
    have hf : (Finset.univ.filter fun i : Idx n => d i = 1) = Finset.univ := by ext i; simp [hd_all1 i]
    rw [hf, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, two_mul]
  have hneg_val : -((Finset.univ.filter fun i : Idx n => d i = 1 ∧ μ i < 0).card : ℝ) =
      ((s_val : ℝ) - 2 * (n : ℝ)) / 2 := by
    have h1 : ((Finset.univ.filter fun i : Idx n => d i = 1 ∧ 0 < μ i).card : ℝ) -
        ((Finset.univ.filter fun i : Idx n => d i = 1 ∧ μ i < 0).card : ℝ) = (s_val : ℝ) := by
      exact_mod_cast hsig_cnt
    have h2 : ((Finset.univ.filter fun i : Idx n => d i = 1 ∧ 0 < μ i).card : ℝ) +
        ((Finset.univ.filter fun i : Idx n => d i = 1 ∧ μ i < 0).card : ℝ) = 2 * (n : ℝ) := by
      have h3 : ((Finset.univ.filter fun i : Idx n => d i = 1 ∧ 0 < μ i).card : ℤ) +
          ((Finset.univ.filter fun i : Idx n => d i = 1 ∧ μ i < 0).card : ℤ) = 2 * (n : ℤ) := by
        rw [hcard_sum, hcard_all]; push_cast; ring
      exact_mod_cast h3
    linarith only [h1, h2]
  rw [← hneg_val]
  field_simp [h2pi]
  ring

/-- Step 5b of the local jump: interior jump evaluation at `0 < t₀ < 1`. -/
theorem local_jump_interior {n : ℕ} {A : ℝ → CZ.Mat n}
    (hsymp : ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (A t))
    {t₀ : ℝ} {s_val : ℤ} {α : ℝ → ℝ}
    (hα_cont : ContinuousOn α (Set.Icc 0 1))
    (hα_exp : ∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.exp ((α t : ℂ) * Complex.I) = (souriauW (A t)).det)
    {Q : Matrix (Idx n) (Idx n) ℂ} {d : Idx n → ℂ} {μ : Idx n → ℝ} {δ₀ δ : ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (Idx n) ℂ)
    (hd_norm : ∀ i, ‖d i‖ = 1)
    (hμ_ne0 : ∀ i, d i = 1 → μ i ≠ 0)
    (hsig_cnt : (Finset.univ.filter fun i => d i = 1 ∧ 0 < μ i).card -
      ((Finset.univ.filter fun i => d i = 1 ∧ μ i < 0).card : ℤ) = s_val)
    (hδ_lt_δ₀ : δ < δ₀)
    (hV_cont : ContinuousOn (fun t => (Matrix.diagonal d)ᴴ * (Qᴴ * souriauW (A t) * Q)) (Set.Icc 0 1))
    (h1V_unit : ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ₀ →
      IsUnit (1 + (Matrix.diagonal d)ᴴ * (Qᴴ * souriauW (A t) * Q)).det)
    (hB_herm : ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ₀ →
      (Complex.I • ((1 - (Matrix.diagonal d)ᴴ * (Qᴴ * souriauW (A t) * Q)) *
        (1 + (Matrix.diagonal d)ᴴ * (Qᴴ * souriauW (A t) * Q))⁻¹)).IsHermitian)
    (hUhom_r0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ₀ →
      localUhom (fun s => Complex.I • ((1 - (Matrix.diagonal d)ᴴ * (Qᴴ * souriauW (A s) * Q)) *
        (1 + (Matrix.diagonal d)ᴴ * (Qᴴ * souriauW (A s) * Q))⁻¹)) d μ t₀ 0 t = Qᴴ * souriauW (A t) * Q)
    (hUhom_nondeg : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t ≠ t₀ → |t - t₀| ≤ δ →
      IsUnit (1 - localUhom (fun s => Complex.I • ((1 - (Matrix.diagonal d)ᴴ * (Qᴴ * souriauW (A s) * Q)) *
        (1 + (Matrix.diagonal d)ᴴ * (Qᴴ * souriauW (A s) * Q))⁻¹)) d μ t₀ r t).det)
    (hisol : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ≠ t₀ → |t - t₀| ≤ δ → ¬ CZ.crossing A t)
    (ht₀_pos : 0 < t₀) (ht₀_lt1 : t₀ < 1) :
    ∀ t₁ ∈ Set.Ico (max 0 (t₀ - δ)) t₀, ∀ t₂ ∈ Set.Ioc t₀ (min 1 (t₀ + δ)),
      (α t₂ - angleSum (souriauW (A t₂))) / (2 * Real.pi) -
        (α t₁ - angleSum (souriauW (A t₁))) / (2 * Real.pi) = s_val := by
  intro t₁ ht₁ t₂ ht₂
  let V : ℝ → Matrix (Idx n) (Idx n) ℂ := fun s => (Matrix.diagonal d)ᴴ * (Qᴴ * souriauW (A s) * Q)
  let B : ℝ → Matrix (Idx n) (Idx n) ℂ := fun s => Complex.I • ((1 - V s) * (1 + V s)⁻¹)
  let I₁ := Finset.univ.filter fun i : Idx n => d i = 1
  have hQH : Qᴴ * Q = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact hQ.1
  have hWt_det : ∀ s, (Qᴴ * souriauW (A s) * Q).det = (souriauW (A s)).det := fun s => by
    have hQQ : Qᴴ.det * Q.det = 1 := by rw [← Matrix.det_mul, hQH, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_mul]
    calc Qᴴ.det * (souriauW (A s)).det * Q.det = (Qᴴ.det * Q.det) * (souriauW (A s)).det := by ring
      _ = (souriauW (A s)).det := by rw [hQQ, one_mul]
  have h2pi_exp : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
    have : ((2 * Real.pi : ℝ) : ℂ) * Complex.I = (1 : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  have hφ_I2_ex : ∀ i : Idx n, ∃ φ : ℝ,
      (d i ≠ 1 → 0 < φ ∧ φ < 2 * Real.pi ∧ Complex.exp ((φ : ℂ) * Complex.I) = d i) := by
    intro i
    by_cases hdi : d i = 1
    · exact ⟨1, fun h => (h hdi).elim⟩
    · let a := Complex.arg (d i)
      have ha_exp : Complex.exp ((a : ℂ) * Complex.I) = d i := exp_arg_mul_I_of_norm_eq_one (hd_norm i)
      have ha_ne0 : a ≠ 0 := fun h0 => hdi (by rw [← ha_exp, h0]; simp)
      by_cases ha_pos : 0 < a
      · refine ⟨a, fun _ => ⟨ha_pos, by linarith only [Complex.arg_le_pi (d i), Real.pi_pos], ha_exp⟩⟩
      · have ha_neg : a < 0 := lt_of_le_of_ne (le_of_not_gt ha_pos) ha_ne0
        refine ⟨a + 2 * Real.pi, fun _ => ⟨by linarith only [Complex.neg_pi_lt_arg (d i), Real.pi_pos],
          by linarith only [ha_neg], ?_⟩⟩
        rw [Complex.ofReal_add, add_mul, Complex.exp_add, h2pi_exp, mul_one, ha_exp]
  choose φ_I2 hφ_I2 using hφ_I2_ex
  have ht₁_mem : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨(le_max_left _ _).trans ht₁.1, ht₁.2.le.trans ht₀_lt1.le⟩
  have ht₂_mem : t₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₀_pos.le.trans ht₂.1.le, ht₂.2.trans (min_le_left _ _)⟩
  have ht₁_low : t₀ - δ ≤ t₁ := (le_max_right (0 : ℝ) (t₀ - δ)).trans ht₁.1
  have ht₂_high : t₂ ≤ t₀ + δ := ht₂.2.trans (min_le_right (1 : ℝ) (t₀ + δ))
  have ht₁_δ : |t₁ - t₀| ≤ δ := by rw [abs_of_neg (sub_neg.mpr ht₁.2)]; linarith only [ht₁_low]
  have ht₂_δ : |t₂ - t₀| ≤ δ := by rw [abs_of_pos (sub_pos.mpr ht₂.1)]; linarith only [ht₂_high]
  have ht₁₂ : t₁ ≤ t₂ := ht₁.2.le.trans ht₂.1.le
  have hUc := local_cayley_cont (d := d) (μ := μ) (t₀ := t₀) hV_cont h1V_unit hB_herm hδ_lt_δ₀
    ht₁_mem ht₂_mem fun s hs => by
      rw [abs_le]; exact ⟨by linarith only [ht₁_low, hs.1], by linarith only [ht₂_high, hs.2]⟩
  let seg : ℝ → ℝ := fun u => t₁ + u * (t₂ - t₁)
  have hseg_mem : ∀ u ∈ Set.Icc (0 : ℝ) 1, seg u ∈ Set.Icc t₁ t₂ := fun u hu => by
    dsimp only [seg]
    exact ⟨by nlinarith only [hu.1, ht₁₂], by nlinarith only [hu.2, ht₁₂]⟩
  have hseg_01 : ∀ u ∈ Set.Icc (0 : ℝ) 1, seg u ∈ Set.Icc (0 : ℝ) 1 := fun u hu =>
    ⟨ht₁_mem.1.trans (hseg_mem u hu).1, (hseg_mem u hu).2.trans ht₂_mem.2⟩
  have hseg_δ : ∀ u ∈ Set.Icc (0 : ℝ) 1, |seg u - t₀| ≤ δ := fun u hu => by
    rw [abs_le]
    exact ⟨by linarith only [ht₁_low, (hseg_mem u hu).1], by linarith only [ht₂_high, (hseg_mem u hu).2]⟩
  let F : ℝ → ℝ → ℂ := fun r u => (localUhom B d μ t₀ r (seg u)).det / (localUhom B d μ t₀ r t₁).det
  have hUrt1_c : ContinuousOn (fun r => localUhom B d μ t₀ r t₁) (Set.Icc 0 1) :=
    continuousOn_slice_right hUc (Set.left_mem_Icc.mpr ht₁₂)
  have hUrt2_c : ContinuousOn (fun r => localUhom B d μ t₀ r t₂) (Set.Icc 0 1) :=
    continuousOn_slice_right hUc (Set.right_mem_Icc.mpr ht₁₂)
  have hFcont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    have hnum : ContinuousOn (fun p : ℝ × ℝ => (localUhom B d μ t₀ p.1 (seg p.2)).det) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      continuous_matrix_det.comp_continuousOn (hUc.comp
        (f := fun p : ℝ × ℝ => (p.1, seg p.2))
        (continuousOn_fst.prod ((continuousOn_const (c := t₁)).add (continuousOn_snd.mul (continuousOn_const (c := t₂ - t₁)))))
        fun p hp => ⟨hp.1, hseg_mem p.2 hp.2⟩)
    have hden : ContinuousOn (fun p : ℝ × ℝ => (localUhom B d μ t₀ p.1 t₁).det) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      continuous_matrix_det.comp_continuousOn (hUrt1_c.comp continuousOn_fst fun p hp => hp.1)
    refine hnum.div hden fun p _ h0 => ?_
    have hn := norm_det_unitary (localUhom_mem_unitaryGroup (B := B) (d := d) (μ := μ) (t₀ := t₀) (r := p.1) hd_norm (hB_herm t₁ ht₁_mem (lt_of_le_of_lt ht₁_δ hδ_lt_δ₀)))
    rw [h0, norm_zero] at hn; norm_num at hn
  have hFnorm : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖F r u‖ = 1 := fun r _ u hu => by
    rw [norm_div,
      norm_det_unitary (localUhom_mem_unitaryGroup hd_norm (hB_herm (seg u) (hseg_01 u hu) (lt_of_le_of_lt (hseg_δ u hu) hδ_lt_δ₀))),
      norm_det_unitary (localUhom_mem_unitaryGroup hd_norm (hB_herm t₁ ht₁_mem (lt_of_le_of_lt ht₁_δ hδ_lt_δ₀))),
      div_one]
  have hF0 : ∀ r ∈ Set.Icc (0 : ℝ) 1, F r 0 = 1 := fun r _ => by
    have hne : (localUhom B d μ t₀ r t₁).det ≠ 0 := fun h0 => by
      have hn := norm_det_unitary (localUhom_mem_unitaryGroup (B := B) (d := d) (μ := μ) (t₀ := t₀) (r := r) hd_norm (hB_herm t₁ ht₁_mem (lt_of_le_of_lt ht₁_δ hδ_lt_δ₀)))
      rw [h0, norm_zero] at hn; norm_num at hn
    simp [F, seg, div_self hne]
  have hphase_c := continuousOn_phaseLiftEnd (F := F) hFcont hFnorm hF0
  have hSig1_c : ContinuousOn (fun r => angleSum (localUhom B d μ t₀ r t₁)) (Set.Icc 0 1) :=
    continuousOn_angleSum hUrt1_c
      (fun r _ => localUhom_mem_unitaryGroup hd_norm (hB_herm t₁ ht₁_mem (lt_of_le_of_lt ht₁_δ hδ_lt_δ₀)))
      (fun r hr => hUhom_nondeg r hr t₁ ht₁_mem ht₁.2.ne ht₁_δ)
  have hSig2_c : ContinuousOn (fun r => angleSum (localUhom B d μ t₀ r t₂)) (Set.Icc 0 1) :=
    continuousOn_angleSum hUrt2_c
      (fun r _ => localUhom_mem_unitaryGroup hd_norm (hB_herm t₂ ht₂_mem (lt_of_le_of_lt ht₂_δ hδ_lt_δ₀)))
      (fun r hr => hUhom_nondeg r hr t₂ ht₂_mem ht₂.1.ne' ht₂_δ)
  have hconst := const_of_continuousOn_int zero_le_one
    (f := fun r => (phaseLiftEnd (F r) - (angleSum (localUhom B d μ t₀ r t₂) - angleSum (localUhom B d μ t₀ r t₁))) / (2 * Real.pi))
    ((hphase_c.sub (hSig2_c.sub hSig1_c)).div_const (2 * Real.pi))
    (fun r hr => by
      have hFr_c : ContinuousOn (F r) (Set.Icc 0 1) := continuousOn_slice_left hFcont hr
      have hexp : Complex.exp ((phaseLiftEnd (F r) : ℂ) * Complex.I) =
          Complex.exp (((angleSum (localUhom B d μ t₀ r t₂) - angleSum (localUhom B d μ t₀ r t₁) : ℝ) : ℂ) * Complex.I) := by
        rw [exp_phaseLiftEnd hFr_c (hFnorm r hr) (hF0 r hr), Complex.ofReal_sub, sub_mul,
          Complex.exp_sub,
          exp_angleSum_mul_I (localUhom_mem_unitaryGroup hd_norm (hB_herm t₂ ht₂_mem (lt_of_le_of_lt ht₂_δ hδ_lt_δ₀)))
            (hUhom_nondeg r hr t₂ ht₂_mem ht₂.1.ne' ht₂_δ),
          exp_angleSum_mul_I (localUhom_mem_unitaryGroup hd_norm (hB_herm t₁ ht₁_mem (lt_of_le_of_lt ht₁_δ hδ_lt_δ₀)))
            (hUhom_nondeg r hr t₁ ht₁_mem ht₁.2.ne ht₁_δ)]
        simp only [F, seg, one_mul, add_sub_cancel]; rfl
      exact div_two_pi_eq_int_of_exp_eq hexp)
    1 (Set.right_mem_Icc.mpr zero_le_one)
  have hF0_val : phaseLiftEnd (F 0) = α t₂ - α t₁ := by
    have hFr_c : ContinuousOn (F 0) (Set.Icc 0 1) :=
      continuousOn_slice_left hFcont (Set.left_mem_Icc.mpr zero_le_one)
    have hαu : ContinuousOn (fun u => α (seg u) - α t₁) (Set.Icc 0 1) :=
      (hα_cont.comp (f := seg) ((continuousOn_const (c := t₁)).add (continuousOn_id.mul (continuousOn_const (c := t₂ - t₁))))
        fun u hu => hseg_01 u hu).sub continuousOn_const
    have hαu_exp : ∀ u ∈ Set.Icc (0 : ℝ) 1, Complex.exp (((α (seg u) - α t₁ : ℝ) : ℂ) * Complex.I) = F 0 u := by
      intro u hu
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hα_exp (seg u) (hseg_01 u hu), hα_exp t₁ ht₁_mem]
      have hr0a := hUhom_r0 (seg u) (hseg_01 u hu) (lt_of_le_of_lt (hseg_δ u hu) hδ_lt_δ₀)
      have hr0b := hUhom_r0 t₁ ht₁_mem (lt_of_le_of_lt ht₁_δ hδ_lt_δ₀)
      change (souriauW (A (seg u))).det / (souriauW (A t₁)).det =
        (localUhom B d μ t₀ 0 (seg u)).det / (localUhom B d μ t₀ 0 t₁).det
      rw [show localUhom B d μ t₀ 0 (seg u) = Qᴴ * souriauW (A (seg u)) * Q from hr0a,
        show localUhom B d μ t₀ 0 t₁ = Qᴴ * souriauW (A t₁) * Q from hr0b, hWt_det, hWt_det]
    rw [phaseLiftEnd_eq_of_lift hFr_c (hFnorm 0 (Set.left_mem_Icc.mpr zero_le_one))
      (hF0 0 (Set.left_mem_Icc.mpr zero_le_one)) hαu hαu_exp]
    simp [seg]
  have hSig0_1 : angleSum (localUhom B d μ t₀ 0 t₁) = angleSum (souriauW (A t₁)) := by
    rw [hUhom_r0 t₁ ht₁_mem (lt_of_le_of_lt ht₁_δ hδ_lt_δ₀)]
    have hunit : IsUnit (1 - souriauW (A t₁)).det :=
      (souriauW_one_sub_isUnit_iff (hsymp t₁ ht₁_mem)).mpr fun hc => hisol t₁ ht₁_mem ht₁.2.ne ht₁_δ hc
    simpa only [Matrix.conjTranspose_conjTranspose] using angleSum_conj_unitary (conjTranspose_mem_unitaryGroup hQ) hunit
  have hSig0_2 : angleSum (localUhom B d μ t₀ 0 t₂) = angleSum (souriauW (A t₂)) := by
    rw [hUhom_r0 t₂ ht₂_mem (lt_of_le_of_lt ht₂_δ hδ_lt_δ₀)]
    have hunit : IsUnit (1 - souriauW (A t₂)).det :=
      (souriauW_one_sub_isUnit_iff (hsymp t₂ ht₂_mem)).mpr fun hc => hisol t₂ ht₂_mem ht₂.1.ne' ht₂_δ hc
    simpa only [Matrix.conjTranspose_conjTranspose] using angleSum_conj_unitary (conjTranspose_mem_unitaryGroup hQ) hunit
  have hF1_val : phaseLiftEnd (F 1) =
      ∑ i ∈ I₁, (2 * Real.arctan ((t₂ - t₀) * μ i / 2) - 2 * Real.arctan ((t₁ - t₀) * μ i / 2)) := by
    have hFr_c : ContinuousOn (F 1) (Set.Icc 0 1) :=
      continuousOn_slice_left hFcont (Set.right_mem_Icc.mpr zero_le_one)
    let β : ℝ → ℝ := fun u =>
      ∑ i ∈ I₁, (2 * Real.arctan ((seg u - t₀) * μ i / 2) - 2 * Real.arctan ((t₁ - t₀) * μ i / 2))
    have hβc : ContinuousOn β (Set.Icc 0 1) := by
      refine continuousOn_finset_sum _ fun i _ => ?_
      refine (continuousOn_const.mul ?_).sub continuousOn_const
      exact (Real.continuous_arctan.comp
        ((((continuous_const.add (continuous_id.mul continuous_const)).sub continuous_const).mul
          continuous_const).div_const 2)).continuousOn
    have hβexp : ∀ u ∈ Set.Icc (0 : ℝ) 1, Complex.exp ((β u : ℂ) * Complex.I) = F 1 u := by
      intro u _
      simp only [F, local_model_diag_eq, Matrix.det_diagonal, β]
      rw [← Finset.prod_div_distrib]
      have hsplit : ∏ i : Idx n,
          ((if d i = 1 then Complex.exp (((2 * Real.arctan ((seg u - t₀) * μ i / 2) : ℝ) : ℂ) * Complex.I) else d i) /
           (if d i = 1 then Complex.exp (((2 * Real.arctan ((t₁ - t₀) * μ i / 2) : ℝ) : ℂ) * Complex.I) else d i)) =
          ∏ i ∈ I₁, Complex.exp (((2 * Real.arctan ((seg u - t₀) * μ i / 2) -
            2 * Real.arctan ((t₁ - t₀) * μ i / 2) : ℝ) : ℂ) * Complex.I) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => d i = 1)]
        have hI2_one : ∏ i ∈ Finset.univ.filter (fun i => ¬ d i = 1),
            ((if d i = 1 then Complex.exp (((2 * Real.arctan ((seg u - t₀) * μ i / 2) : ℝ) : ℂ) * Complex.I) else d i) /
             (if d i = 1 then Complex.exp (((2 * Real.arctan ((t₁ - t₀) * μ i / 2) : ℝ) : ℂ) * Complex.I) else d i)) = 1 :=
          Finset.prod_eq_one fun i hi => by
            have hni : ¬ d i = 1 := (Finset.mem_filter.mp hi).2
            have hdne : d i ≠ 0 := fun h0 => by have := hd_norm i; rw [h0, norm_zero] at this; norm_num at this
            simp [hni, div_self hdne]
        rw [hI2_one, mul_one]
        refine Finset.prod_congr rfl fun i hi => ?_
        have hdi : d i = 1 := (Finset.mem_filter.mp hi).2
        simp only [hdi, ↓reduceIte, Complex.ofReal_sub, sub_mul, Complex.exp_sub]
      rw [hsplit]; push_cast; rw [Finset.sum_mul, Complex.exp_sum]
    rw [phaseLiftEnd_eq_of_lift hFr_c (hFnorm 1 (Set.right_mem_Icc.mpr zero_le_one))
      (hF0 1 (Set.right_mem_Icc.mpr zero_le_one)) hβc hβexp]
    simp [β, seg]
  let φ_r : Idx n → ℝ := fun i =>
    if d i = 1 then
      if 0 < μ i then 2 * Real.arctan ((t₂ - t₀) * μ i / 2)
      else 2 * Real.pi + 2 * Real.arctan ((t₂ - t₀) * μ i / 2)
    else φ_I2 i
  let φ_l : Idx n → ℝ := fun i =>
    if d i = 1 then
      if 0 < μ i then 2 * Real.pi + 2 * Real.arctan ((t₁ - t₀) * μ i / 2)
      else 2 * Real.arctan ((t₁ - t₀) * μ i / 2)
    else φ_I2 i
  have hφr_range : ∀ i, 0 < φ_r i ∧ φ_r i < 2 * Real.pi := by
    intro i
    by_cases hdi : d i = 1
    · by_cases hpos : 0 < μ i
      · simp only [φ_r, hdi, hpos, ↓reduceIte]
        have harg : 0 < (t₂ - t₀) * μ i / 2 := div_pos (mul_pos (sub_pos.mpr ht₂.1) hpos) (by norm_num)
        have h1 : 0 < Real.arctan ((t₂ - t₀) * μ i / 2) := by rw [← Real.arctan_zero]; exact Real.arctan_strictMono harg
        exact ⟨by linarith only [h1], by linarith only [Real.arctan_lt_pi_div_two ((t₂ - t₀) * μ i / 2), Real.pi_pos]⟩
      · have hneg : μ i < 0 := lt_of_le_of_ne (le_of_not_gt hpos) (hμ_ne0 i hdi)
        simp only [φ_r, hdi, hpos, ↓reduceIte]
        have harg : (t₂ - t₀) * μ i / 2 < 0 := by nlinarith only [ht₂.1, hneg]
        have h1 : Real.arctan ((t₂ - t₀) * μ i / 2) < 0 := by rw [← Real.arctan_zero]; exact Real.arctan_strictMono harg
        exact ⟨by linarith only [Real.neg_pi_div_two_lt_arctan ((t₂ - t₀) * μ i / 2), Real.pi_pos], by linarith only [h1]⟩
    · simp only [φ_r, hdi, ↓reduceIte]; exact ⟨(hφ_I2 i hdi).1, (hφ_I2 i hdi).2.1⟩
  have hφl_range : ∀ i, 0 < φ_l i ∧ φ_l i < 2 * Real.pi := by
    intro i
    by_cases hdi : d i = 1
    · by_cases hpos : 0 < μ i
      · simp only [φ_l, hdi, hpos, ↓reduceIte]
        have harg : (t₁ - t₀) * μ i / 2 < 0 := by nlinarith only [ht₁.2, hpos]
        have h1 : Real.arctan ((t₁ - t₀) * μ i / 2) < 0 := by rw [← Real.arctan_zero]; exact Real.arctan_strictMono harg
        exact ⟨by linarith only [Real.neg_pi_div_two_lt_arctan ((t₁ - t₀) * μ i / 2), Real.pi_pos], by linarith only [h1]⟩
      · have hneg : μ i < 0 := lt_of_le_of_ne (le_of_not_gt hpos) (hμ_ne0 i hdi)
        simp only [φ_l, hdi, hpos, ↓reduceIte]
        have harg : 0 < (t₁ - t₀) * μ i / 2 := by nlinarith only [ht₁.2, hneg]
        have h1 : 0 < Real.arctan ((t₁ - t₀) * μ i / 2) := by rw [← Real.arctan_zero]; exact Real.arctan_strictMono harg
        exact ⟨by linarith only [h1], by linarith only [Real.arctan_lt_pi_div_two ((t₁ - t₀) * μ i / 2), Real.pi_pos]⟩
    · simp only [φ_l, hdi, ↓reduceIte]; exact ⟨(hφ_I2 i hdi).1, (hφ_I2 i hdi).2.1⟩
  have hU1_r : localUhom B d μ t₀ 1 t₂ = Matrix.diagonal (fun i => Complex.exp ((φ_r i : ℂ) * Complex.I)) := by
    rw [local_model_diag_eq]; apply congrArg Matrix.diagonal; funext i
    by_cases hdi : d i = 1
    · by_cases hpos : 0 < μ i
      · simp [φ_r, hdi, hpos]
      · simp only [φ_r, hdi, hpos, ↓reduceIte, Complex.ofReal_add, add_mul, Complex.exp_add, h2pi_exp, one_mul]
    · simp only [φ_r, hdi, ↓reduceIte, (hφ_I2 i hdi).2.2]
  have hU1_l : localUhom B d μ t₀ 1 t₁ = Matrix.diagonal (fun i => Complex.exp ((φ_l i : ℂ) * Complex.I)) := by
    rw [local_model_diag_eq]; apply congrArg Matrix.diagonal; funext i
    by_cases hdi : d i = 1
    · by_cases hpos : 0 < μ i
      · simp only [φ_l, hdi, hpos, ↓reduceIte, Complex.ofReal_add, add_mul, Complex.exp_add, h2pi_exp, one_mul]
      · simp [φ_l, hdi, hpos]
    · simp only [φ_l, hdi, ↓reduceIte, (hφ_I2 i hdi).2.2]
  have hSig_diff : angleSum (localUhom B d μ t₀ 1 t₂) - angleSum (localUhom B d μ t₀ 1 t₁) =
      phaseLiftEnd (F 1) - 2 * Real.pi * (s_val : ℝ) := by
    rw [hU1_r, hU1_l, angleSum_diagonal_exp φ_r hφr_range, angleSum_diagonal_exp φ_l hφl_range,
      ← Finset.sum_sub_distrib, hF1_val]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => d i = 1)]
    have hI2_zero : ∑ i ∈ Finset.univ.filter (fun i => ¬ d i = 1), (φ_r i - φ_l i) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hni : ¬ d i = 1 := (Finset.mem_filter.mp hi).2
        simp [φ_r, φ_l, hni]
    rw [hI2_zero, add_zero]
    have hsplit : ∀ i ∈ I₁, φ_r i - φ_l i =
        (2 * Real.arctan ((t₂ - t₀) * μ i / 2) - 2 * Real.arctan ((t₁ - t₀) * μ i / 2)) +
        ((if d i = 1 ∧ μ i < 0 then 2 * Real.pi else 0) -
          if d i = 1 ∧ 0 < μ i then 2 * Real.pi else 0) := by
      intro i hi
      have hdi : d i = 1 := (Finset.mem_filter.mp hi).2
      by_cases hpos : 0 < μ i
      · have hnot : ¬ μ i < 0 := by linarith only [hpos]
        simp [φ_r, φ_l, hdi, hpos, hnot]; ring
      · have hneg : μ i < 0 := lt_of_le_of_ne (le_of_not_gt hpos) (hμ_ne0 i hdi)
        simp [φ_r, φ_l, hdi, hpos, hneg]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hsub_ite : ∑ x ∈ I₁, ((if d x = 1 ∧ μ x < 0 then 2 * Real.pi else 0) -
        if d x = 1 ∧ 0 < μ x then 2 * Real.pi else 0) =
        (∑ x ∈ I₁, if d x = 1 ∧ μ x < 0 then 2 * Real.pi else 0) -
        (∑ x ∈ I₁, if d x = 1 ∧ 0 < μ x then 2 * Real.pi else 0) := Finset.sum_sub_distrib
    rw [hsub_ite]
    have h1 : ∑ i ∈ I₁, (if d i = 1 ∧ μ i < 0 then 2 * Real.pi else 0) =
        ((Finset.univ.filter fun i : Idx n => d i = 1 ∧ μ i < 0).card : ℝ) * (2 * Real.pi) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hf : I₁.filter (fun i => d i = 1 ∧ μ i < 0) = Finset.univ.filter (fun i => d i = 1 ∧ μ i < 0) := by
        ext i; simp [I₁]
      rw [hf]
    have h2 : ∑ i ∈ I₁, (if d i = 1 ∧ 0 < μ i then 2 * Real.pi else 0) =
        ((Finset.univ.filter fun i : Idx n => d i = 1 ∧ 0 < μ i).card : ℝ) * (2 * Real.pi) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hf : I₁.filter (fun i => d i = 1 ∧ 0 < μ i) = Finset.univ.filter (fun i => d i = 1 ∧ 0 < μ i) := by
        ext i; simp [I₁]
      rw [hf]
    rw [h1, h2]
    have hs_real : ((Finset.univ.filter fun i : Idx n => d i = 1 ∧ 0 < μ i).card : ℝ) -
        ((Finset.univ.filter fun i : Idx n => d i = 1 ∧ μ i < 0).card : ℝ) = (s_val : ℝ) := by
      exact_mod_cast hsig_cnt
    have hs_pi : ((Finset.univ.filter fun i : Idx n => d i = 1 ∧ 0 < μ i).card : ℝ) * (2 * Real.pi) -
        ((Finset.univ.filter fun i : Idx n => d i = 1 ∧ μ i < 0).card : ℝ) * (2 * Real.pi) =
        2 * Real.pi * (s_val : ℝ) := by
      linear_combination (2 * Real.pi) * hs_real
    linarith only [hs_pi]
  have hval0 : (α t₂ - angleSum (souriauW (A t₂))) / (2 * Real.pi) -
      (α t₁ - angleSum (souriauW (A t₁))) / (2 * Real.pi) =
      (phaseLiftEnd (F 0) - (angleSum (localUhom B d μ t₀ 0 t₂) - angleSum (localUhom B d μ t₀ 0 t₁))) / (2 * Real.pi) := by
    rw [hF0_val, hSig0_1, hSig0_2]; ring
  dsimp only at hconst
  rw [hval0, ← hconst, hSig_diff]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [h2pi]

/-- **Local jump theorem** for `N(t) = (α(t) - angleSum (W(t))) / (2 π)` around a crossing `t₀`. -/
theorem local_jump_at_crossing {n : ℕ} {A : ℝ → CZ.Mat n}
    (hA : ∀ v, ContDiff ℝ 1 (fun t => A t v))
    (hsymp : ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (A t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1)
    {s_val : ℤ} (hsig : CZ.signature A t₀ s_val)
    {α : ℝ → ℝ} (hα_cont : ContinuousOn α (Set.Icc 0 1))
    (hα_exp : ∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.exp ((α t : ℂ) * Complex.I) = (souriauW (A t)).det) :
    ∃ δ > (0 : ℝ),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, t ≠ t₀ → |t - t₀| ≤ δ → ¬ CZ.crossing A t) ∧
      (t₀ = 0 → A 0 = LinearMap.id → α 0 = 0 → ∀ t ∈ Set.Ioc (0 : ℝ) (min 1 δ),
        (α t - angleSum (souriauW (A t))) / (2 * Real.pi) =
          ((s_val : ℝ) - 2 * (n : ℝ)) / 2) ∧
      (0 < t₀ → t₀ < 1 →
        ∀ t₁ ∈ Set.Ico (max 0 (t₀ - δ)) t₀, ∀ t₂ ∈ Set.Ioc t₀ (min 1 (t₀ + δ)),
          (α t₂ - angleSum (souriauW (A t₂))) / (2 * Real.pi) -
            (α t₁ - angleSum (souriauW (A t₁))) / (2 * Real.pi) = s_val) := by
  have hAt₀ := hsymp t₀ ht₀
  have hW₀ := souriauW_mem_unitaryGroup hAt₀
  have hH₀ := souriauVel_isHermitian hA hsymp ht₀
  obtain ⟨Q, d, μ, hQ, hd_norm, hWdiag, hHdiag⟩ := simultaneous_diag_ker hW₀ hH₀
  obtain ⟨hμ_ne0, hsig_cnt, hcard_sum⟩ := signature_eq_eigenvalue_counts hA hsymp ht₀ hsig hQ hWdiag hHdiag
  obtain ⟨δ₀, hδ₀_pos, hV_cont, h1V_unit, hB_t₀, hB_herm, hB_inv, hB_deriv⟩ :=
    local_cayley_setup hA hsymp ht₀ hQ hd_norm hWdiag
  obtain ⟨δ, hδ_pos, hδ_lt_δ₀, hUhom_nondeg⟩ :=
    local_cayley_nondeg hδ₀_pos hd_norm hHdiag hμ_ne0 hB_t₀ hB_herm hB_deriv
  have hD_unit : Matrix.diagonal d ∈ Matrix.unitaryGroup (Idx n) ℂ := diagonal_mem_unitaryGroup hd_norm
  have hHD : Matrix.diagonal d * (Matrix.diagonal d)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact hD_unit.2
  have hQH : Qᴴ * Q = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact hQ.1
  let V : ℝ → Matrix (Idx n) (Idx n) ℂ := fun t => (Matrix.diagonal d)ᴴ * (Qᴴ * souriauW (A t) * Q)
  let B : ℝ → Matrix (Idx n) (Idx n) ℂ := fun t => Complex.I • ((1 - V t) * (1 + V t)⁻¹)
  have hUhom_r0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ₀ → localUhom B d μ t₀ 0 t = Qᴴ * souriauW (A t) * Q := by
    intro t ht hlt
    have hB0 : localBhom B d μ t₀ 0 t = B t := by simp [localBhom]
    rw [show localUhom B d μ t₀ 0 t = Matrix.diagonal d * ((1 + Complex.I • B t) * (1 - Complex.I • B t)⁻¹) by
        simp [localUhom, hB0],
      hB_inv t ht hlt]
    dsimp only [V]
    rw [← Matrix.mul_assoc, hHD, Matrix.one_mul]
  have hisol : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ≠ t₀ → |t - t₀| ≤ δ → ¬ CZ.crossing A t := by
    intro t ht hne htle
    have hunit := hUhom_nondeg 0 (Set.left_mem_Icc.mpr zero_le_one) t ht hne htle
    rw [hUhom_r0 t ht (lt_of_le_of_lt htle hδ_lt_δ₀)] at hunit
    have hunitW : IsUnit (1 - souriauW (A t)).det := by
      have h1 : 1 - Qᴴ * souriauW (A t) * Q = Qᴴ * (1 - souriauW (A t)) * Q := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQH]
      rw [h1, Matrix.det_mul, Matrix.det_mul] at hunit
      have hQQ : Qᴴ.det * Q.det = 1 := by rw [← Matrix.det_mul, hQH, Matrix.det_one]
      have heq : Qᴴ.det * (1 - souriauW (A t)).det * Q.det = (1 - souriauW (A t)).det := by
        calc Qᴴ.det * (1 - souriauW (A t)).det * Q.det
            = (Qᴴ.det * Q.det) * (1 - souriauW (A t)).det := by ring
          _ = (1 - souriauW (A t)).det := by rw [hQQ, one_mul]
      rwa [heq] at hunit
    exact fun hc => (souriauW_one_sub_isUnit_iff (hsymp t ht)).mp hunitW hc
  refine ⟨δ, hδ_pos, hisol, ?_, ?_⟩
  · intro ht0 hA0 hα0
    subst ht0
    exact local_jump_zero hsymp hα_cont hα_exp hQ hd_norm hWdiag hμ_ne0 hsig_cnt hcard_sum
      hδ_lt_δ₀ hV_cont h1V_unit hB_t₀ hB_herm hUhom_r0 hUhom_nondeg hisol hA0 hα0
  · intro ht₀_pos ht₀_lt1
    exact local_jump_interior hsymp hα_cont hα_exp hQ hd_norm hμ_ne0 hsig_cnt
      hδ_lt_δ₀ hV_cont h1V_unit hB_herm hUhom_r0 hUhom_nondeg hisol ht₀_pos ht₀_lt1

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZLinear
end
