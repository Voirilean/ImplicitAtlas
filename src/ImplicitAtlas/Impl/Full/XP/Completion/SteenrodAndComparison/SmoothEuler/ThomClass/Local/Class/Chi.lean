import ImplicitAtlas.Specs.Full.SA.ThomEuler

/-!
# Counting simplices of `ℝ^r` around a perturbed origin

`chi q w` is the orientation sign of the simplex with vertices `q` if `w` lies in its interior,
and `0` otherwise.  Along the moment curve `w = (ε, ε², …)` the value stabilises, and the
limit `chiZ q` is an alternating cocycle on all tuples of points (Gale duality).  Near the
half-space points `-(e₁+…+e_r)`, `±e_i` it is the determinant of the incidence matrix of the
half-space cover.
-/

open Filter Polynomial
open scoped Topology
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Class

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

variable (r : ℕ)

/-- The square matrix with columns `(1, q_j - w)`. -/
def homMat (q : Fin (r + 1) → VFC.Rn r) (w : VFC.Rn r) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  Matrix.of fun i j => Fin.cons (α := fun _ => ℝ) 1 (fun k => q j k - w k) i

/-- `w` lies in the interior of the simplex with vertices `q`. -/
def Inside (q : Fin (r + 1) → VFC.Rn r) (w : VFC.Rn r) : Prop :=
  ∃ l : Fin (r + 1) → ℝ, (∀ j, 0 < l j) ∧ ∑ j, l j = 1 ∧ ∑ j, l j • (q j - w) = 0

open Classical in
/-- The oriented indicator of the simplex `q` at the point `w`. -/
def chi (q : Fin (r + 1) → VFC.Rn r) (w : VFC.Rn r) : ℤ :=
  if Inside r q w then (SignType.sign (homMat r q 0).det : ℤ) else 0

theorem chi_of_det (q : Fin (r + 1) → VFC.Rn r) (w : VFC.Rn r) (h : (homMat r q 0).det = 0) :
    chi r q w = 0 := by
  unfold chi
  rw [h]
  simp

theorem sum_smul_sub_apply {ι : Type} [Fintype ι] (l : ι → ℝ) (q : ι → VFC.Rn r) (w : VFC.Rn r)
    (k : Fin r) : (∑ j, l j • (q j - w)) k = ∑ j, l j * (q j k - w k) := by
  change EuclideanSpace.proj (𝕜 := ℝ) k (∑ j, l j • (q j - w)) = _
  rw [map_sum]
  rfl

theorem eqs_iff (q : Fin (r + 1) → VFC.Rn r) (w : VFC.Rn r) (l : Fin (r + 1) → ℝ) :
    (∑ j, l j = 1 ∧ ∑ j, l j • (q j - w) = 0) ↔
      (homMat r q 0).mulVec l = Fin.cons (α := fun _ => ℝ) 1 (fun k => w k) := by
  have h0 : (homMat r q 0).mulVec l 0 = ∑ j, l j := by
    change ∑ j, 1 * l j = _
    simp
  have hs : ∀ k : Fin r, (homMat r q 0).mulVec l k.succ = ∑ j, l j * q j k := by
    intro k
    change ∑ j, (q j k - 0) * l j = _
    exact Finset.sum_congr rfl fun j _ => by rw [sub_zero, mul_comm]
  have hw : ∑ j, l j = 1 → ∀ k : Fin r,
      (∑ j, l j • (q j - w)) k = (∑ j, l j * q j k) - w k := by
    intro h1 k
    rw [sum_smul_sub_apply]
    simp only [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul]
  constructor
  · rintro ⟨h1, h2⟩
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [h0, h1, Fin.cons_zero]
    · rw [hs, Fin.cons_succ]
      have h := hw h1 k
      rw [h2] at h
      exact sub_eq_zero.1 h.symm
  · intro h
    have h1 : ∑ j, l j = 1 := by
      rw [← h0, h, Fin.cons_zero]
    refine ⟨h1, PiLp.ext fun k => ?_⟩
    rw [hw h1 k, ← hs, h, Fin.cons_succ, sub_self]
    rfl

/-! ## Permutations and linear maps -/

theorem sign_unit_cast (u : ℤˣ) : (SignType.sign (((u : ℤ) : ℝ)) : ℤ) = (u : ℤ) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

theorem chi_perm (q : Fin (r + 1) → VFC.Rn r) (w : VFC.Rn r) (σ : Equiv.Perm (Fin (r + 1))) :
    chi r (fun j => q (σ j)) w = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * chi r q w := by
  have hdet : (homMat r (fun j => q (σ j)) 0).det =
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ) * (homMat r q 0).det :=
    Matrix.det_permute' σ (homMat r q 0)
  have hin : Inside r (fun j => q (σ j)) w ↔ Inside r q w := by
    constructor
    · rintro ⟨l, h1, h2, h3⟩
      refine ⟨fun j => l (σ.symm j), fun j => h1 _, ?_, ?_⟩
      · rw [← h2]
        exact Equiv.sum_comp σ.symm l
      · rw [← h3]
        refine Fintype.sum_equiv σ.symm _ _ fun j => ?_
        show l (σ.symm j) • (q j - w) = l (σ.symm j) • (q (σ (σ.symm j)) - w)
        rw [Equiv.apply_symm_apply]
    · rintro ⟨l, h1, h2, h3⟩
      refine ⟨fun j => l (σ j), fun j => h1 _, ?_, ?_⟩
      · rw [← h2]
        exact Equiv.sum_comp σ l
      · rw [← h3]
        exact Equiv.sum_comp σ (fun j => l j • (q j - w))
  unfold chi
  by_cases h : Inside r q w
  · rw [if_pos (hin.2 h), if_pos h, hdet, sign_mul, SignType.coe_mul, sign_unit_cast]
  · rw [if_neg (mt hin.1 h), if_neg h, mul_zero]

/-- The matrix of the edge vectors. -/
def diffMat (q : Fin (r + 1) → VFC.Rn r) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j => q j.succ i - q 0 i

theorem det_homMat (q : Fin (r + 1) → VFC.Rn r) : (homMat r q 0).det = (diffMat r q).det := by
  set A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := Matrix.of fun i j =>
    homMat r q 0 i j + (if j = 0 then 0 else -1) * homMat r q 0 i 0 with hA
  have h1 : A.det = (homMat r q 0).det := by
    rw [← Matrix.det_transpose A, ← Matrix.det_transpose (homMat r q 0)]
    exact Matrix.det_eq_of_forall_row_eq_smul_add_const (fun j => if j = 0 then 0 else -1) 0
      (if_pos rfl) (fun i j => rfl)
  have hrow : ∀ j : Fin r, A 0 j.succ = 0 := by
    intro j
    change (1 : ℝ) + (if j.succ = 0 then 0 else -1) * 1 = 0
    rw [if_neg (Fin.succ_ne_zero j)]
    ring
  have h00 : A 0 0 = 1 := by
    change (1 : ℝ) + (if (0 : Fin (r + 1)) = 0 then 0 else -1) * 1 = 1
    rw [if_pos rfl]
    ring
  have hsub : A.submatrix Fin.succ (Fin.succAbove 0) = diffMat r q := by
    ext i j
    rw [Matrix.submatrix_apply, Fin.zero_succAbove]
    change (q j.succ i - 0) + (if j.succ = 0 then 0 else -1) * (q 0 i - 0) = q j.succ i - q 0 i
    rw [if_neg (Fin.succ_ne_zero j)]
    ring
  rw [← h1, Matrix.det_succ_row_zero, Fin.sum_univ_succ, h00, hsub]
  simp [hrow]

theorem chi_linear (M : VFC.Rn r →ₗ[ℝ] VFC.Rn r) (hM : Function.Injective M)
    (q : Fin (r + 1) → VFC.Rn r) (w : VFC.Rn r) :
    chi r (fun j => M (q j)) (M w) = (SignType.sign (LinearMap.det M) : ℤ) * chi r q w := by
  set b := PiLp.basisFun 2 ℝ (Fin r) with hb
  have hdiff : diffMat r (fun j => M (q j)) = LinearMap.toMatrix b b M * diffMat r q := by
    ext i j
    have h := LinearMap.toMatrix_mulVec_repr b b M (q j.succ - q 0)
    have h' := congrFun h i
    change M (q j.succ) i - M (q 0) i = (LinearMap.toMatrix b b M).mulVec (b.repr (q j.succ - q 0)) i
    rw [h', map_sub]
    rfl
  have hdet : (homMat r (fun j => M (q j)) 0).det = LinearMap.det M * (homMat r q 0).det := by
    rw [det_homMat, det_homMat, hdiff, Matrix.det_mul, LinearMap.det_toMatrix]
  have hin : Inside r (fun j => M (q j)) (M w) ↔ Inside r q w := by
    have e : ∀ l : Fin (r + 1) → ℝ,
        ∑ j, l j • (M (q j) - M w) = M (∑ j, l j • (q j - w)) := by
      intro l
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, map_sub]
    constructor
    · rintro ⟨l, h1, h2, h3⟩
      rw [e] at h3
      exact ⟨l, h1, h2, hM (h3.trans (map_zero M).symm)⟩
    · rintro ⟨l, h1, h2, h3⟩
      exact ⟨l, h1, h2, by rw [e, h3, map_zero]⟩
  unfold chi
  by_cases h : Inside r q w
  · rw [if_pos (hin.2 h), if_pos h, hdet, sign_mul, SignType.coe_mul]
  · rw [if_neg (mt hin.1 h), if_neg h, mul_zero]

/-! ## The Gale identity -/

set_option maxHeartbeats 2000000 in
theorem chi_gale (p : Fin (r + 2) → VFC.Rn r) (w : VFC.Rn r)
    (hgen : ∀ m m' : Fin (r + 2), m ≠ m' → ∀ l : Fin (r + 2) → ℝ, l m = 0 → l m' = 0 →
      ∑ j, l j = 1 → ∑ j, l j • (p j - w) = 0 → False) :
    ∑ m : Fin (r + 2), (-1 : ℤ) ^ (m : ℕ) * chi r (fun j => p (m.succAbove j)) w = 0 := by
  classical
  set D : Fin (r + 2) → ℝ := fun m => (homMat r (fun j => p (m.succAbove j)) 0).det with hD
  set κ : Fin (r + 2) → ℝ := fun m => (-1) ^ (m : ℕ) * D m with hκ
  have hrel : ∀ i : Fin (r + 1),
      ∑ m, κ m * (Fin.cons (α := fun _ => ℝ) 1 (fun k => p m k) i) = 0 := by
    intro i
    set H : Fin (r + 1) → Fin (r + 2) → ℝ := fun i m =>
      Fin.cons (α := fun _ => ℝ) 1 (fun k => p m k) i with hH
    set N : Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ := Matrix.of fun a m =>
      Fin.cons (α := fun _ => ℝ) (H i m) (fun i' => H i' m) a with hN
    have h0 : N.det = 0 :=
      Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm (funext fun m => rfl)
    rw [Matrix.det_succ_row_zero] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h1 : N.submatrix Fin.succ m.succAbove = homMat r (fun j => p (m.succAbove j)) 0 := by
      ext a j
      refine Fin.cases rfl (fun k => ?_) a
      change p (m.succAbove j) k = p (m.succAbove j) k - 0
      rw [sub_zero]
    rw [h1]
    change (-1) ^ (m : ℕ) * D m * H i m = (-1) ^ (m : ℕ) * H i m * D m
    ring
  have hκ0 : ∑ m, κ m = 0 := by
    have h := hrel 0
    simpa using h
  have hκp : ∑ m, κ m • (p m - w) = 0 := by
    refine PiLp.ext fun k => ?_
    rw [sum_smul_sub_apply]
    have h := hrel k.succ
    simp only [Fin.cons_succ] at h
    simp only [mul_sub]
    rw [Finset.sum_sub_distrib, h, ← Finset.sum_mul, hκ0, zero_mul, sub_zero]
    rfl
  set G : Fin (r + 2) → Prop := fun m => κ m ≠ 0 ∧ ∃ l : Fin (r + 2) → ℝ, l m = 0 ∧
    (∀ j, j ≠ m → 0 < l j) ∧ ∑ j, l j = 1 ∧ ∑ j, l j • (p j - w) = 0 with hG
  have hterm : ∀ m : Fin (r + 2), (-1 : ℤ) ^ (m : ℕ) * chi r (fun j => p (m.succAbove j)) w =
      if G m then (SignType.sign (κ m) : ℤ) else 0 := by
    intro m
    have hin : Inside r (fun j => p (m.succAbove j)) w ↔
        ∃ l : Fin (r + 2) → ℝ, l m = 0 ∧ (∀ j, j ≠ m → 0 < l j) ∧ ∑ j, l j = 1 ∧
          ∑ j, l j • (p j - w) = 0 := by
      constructor
      · rintro ⟨l, h1, h2, h3⟩
        refine ⟨m.insertNth (α := fun _ => ℝ) 0 l, Fin.insertNth_apply_same _ _ _,
          fun j hj => ?_, ?_, ?_⟩
        · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hj
          rw [Fin.insertNth_apply_succAbove]
          exact h1 a
        · rw [Fin.sum_univ_succAbove _ m, Fin.insertNth_apply_same, zero_add, ← h2]
          exact Finset.sum_congr rfl fun a _ => Fin.insertNth_apply_succAbove _ _ _ _
        · rw [Fin.sum_univ_succAbove _ m, Fin.insertNth_apply_same, zero_smul, zero_add, ← h3]
          exact Finset.sum_congr rfl fun a _ => by rw [Fin.insertNth_apply_succAbove]
      · rintro ⟨l, h0, h1, h2, h3⟩
        refine ⟨fun a => l (m.succAbove a), fun a => h1 _ (Fin.succAbove_ne _ _), ?_, ?_⟩
        · rw [Fin.sum_univ_succAbove _ m, h0, zero_add] at h2
          exact h2
        · rw [Fin.sum_univ_succAbove _ m, h0, zero_smul, zero_add] at h3
          exact h3
    have hsign : (-1 : ℤ) ^ (m : ℕ) * (SignType.sign (D m) : ℤ) = (SignType.sign (κ m) : ℤ) := by
      change _ = (SignType.sign ((-1 : ℝ) ^ (m : ℕ) * D m) : ℤ)
      rw [sign_mul, SignType.coe_mul]
      congr 1
      rcases neg_one_pow_eq_or ℝ (m : ℕ) with h | h
      · rw [h, sign_one, SignType.coe_one]
        rcases neg_one_pow_eq_or ℤ (m : ℕ) with h' | h'
        · exact h'
        · have a := (neg_one_pow_eq_one_iff_even (R := ℝ) (by norm_num)).1 h
          rw [a.neg_one_pow] at h'
          exact absurd h' (by norm_num)
      · have a : Odd (m : ℕ) := by
          rcases Nat.even_or_odd (m : ℕ) with e | o
          · rw [e.neg_one_pow] at h
            norm_num at h
          · exact o
        rw [h, a.neg_one_pow, Left.sign_neg, sign_one]
        rfl
    unfold chi
    by_cases h : Inside r (fun j => p (m.succAbove j)) w
    · rw [if_pos h]
      change (-1 : ℤ) ^ (m : ℕ) * (SignType.sign (D m) : ℤ) = _
      rw [hsign]
      by_cases hk : κ m = 0
      · rw [if_neg (fun g => g.1 hk), hk, sign_zero, SignType.coe_zero]
      · rw [if_pos ⟨hk, hin.1 h⟩]
    · rw [if_neg h, mul_zero, if_neg fun g => h (hin.2 g.2)]
  simp only [hterm]
  by_cases hex : ∃ m, G m
  swap
  · exact Finset.sum_eq_zero fun m _ => if_neg fun h => hex ⟨m, h⟩
  have other : ∀ (ε : ℝ) (m : Fin (r + 2)), G m → 0 < ε * κ m → ∃ m', G m' ∧ ε * κ m' < 0 := by
    intro ε m hm hpos
    obtain ⟨_, l, hl0, hlp, hl1, hlw⟩ := hm
    set κ' : Fin (r + 2) → ℝ := fun j => ε * κ j with hκ'
    have hs0 : ∑ j, κ' j = 0 := by
      rw [hκ']
      simp only
      rw [← Finset.mul_sum, hκ0, mul_zero]
    have hsp : ∑ j, κ' j • (p j - w) = 0 := by
      rw [hκ']
      simp only [mul_smul]
      rw [← Finset.smul_sum, hκp, smul_zero]
    have hJ : (Finset.univ.filter fun j => κ' j < 0).Nonempty := by
      by_contra h
      have hnn : ∀ j, 0 ≤ κ' j := fun j => le_of_not_lt fun hj =>
        h ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
      have := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ m)
      rw [hs0] at this
      exact absurd hpos (not_lt.2 this)
    obtain ⟨m', hm', hmin⟩ := Finset.exists_min_image _ (fun j => l j / -κ' j) hJ
    have hm'neg : κ' m' < 0 := (Finset.mem_filter.1 hm').2
    have hm'ne : m' ≠ m := fun h => by
      rw [h] at hm'neg
      exact absurd hpos (not_lt.2 hm'neg.le)
    set t : ℝ := l m' / -κ' m' with ht
    have ht0 : 0 ≤ t := div_nonneg (hlp m' hm'ne).le (neg_nonneg.2 hm'neg.le)
    set ls : Fin (r + 2) → ℝ := fun j => l j + t * κ' j with hls
    have hls0 : ls m' = 0 := by
      have h0 : κ' m' ≠ 0 := hm'neg.ne
      have h : t * κ' m' = -l m' := by
        rw [ht, div_neg, neg_mul, div_mul_cancel₀ _ h0]
      change l m' + t * κ' m' = 0
      rw [h, add_neg_cancel]
    have hls1 : ∑ j, ls j = 1 := by
      rw [hls]
      simp only
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs0, mul_zero, add_zero, hl1]
    have hlsw : ∑ j, ls j • (p j - w) = 0 := by
      rw [hls]
      simp only [add_smul, mul_smul]
      rw [Finset.sum_add_distrib, ← Finset.smul_sum, hsp, smul_zero, add_zero, hlw]
    have hlsnn : ∀ j, 0 ≤ ls j := by
      intro j
      have hlj : 0 ≤ l j := by
        by_cases h : j = m
        · rw [h, hl0]
        · exact (hlp j h).le
      by_cases hj : κ' j < 0
      · have h := hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
        rw [le_div_iff₀ (neg_pos.2 hj)] at h
        change 0 ≤ l j + t * κ' j
        nlinarith
      · exact add_nonneg hlj (mul_nonneg ht0 (le_of_not_lt hj))
    have hlsp : ∀ j, j ≠ m' → 0 < ls j := by
      intro j hj
      refine lt_of_le_of_ne (hlsnn j) fun h => ?_
      exact hgen j m' hj ls h.symm hls0 hls1 hlsw
    refine ⟨m', ⟨fun h => ?_, ls, hls0, hlsp, hls1, hlsw⟩, hm'neg⟩
    have : κ' m' = 0 := by
      rw [hκ']
      simp only
      rw [h, mul_zero]
    exact hm'neg.ne this
  have unique : ∀ (ε : ℝ) (m1 m2 : Fin (r + 2)), G m1 → G m2 → 0 < ε * κ m1 → 0 < ε * κ m2 →
      m1 = m2 := by
    intro ε m1 m2 h1 h2 p1 p2
    by_contra hne
    obtain ⟨_, l1, a0, ap, a1, aw⟩ := h1
    obtain ⟨_, l2, b0, bp, b1, bw⟩ := h2
    obtain ⟨m0, hm0⟩ : ∃ m0, κ m0 ≠ 0 := ⟨m1, fun h => by
      rw [h, mul_zero] at p1
      exact lt_irrefl _ p1⟩
    set d : Fin (r + 2) → ℝ := fun j => l2 j - l1 j with hd
    have hd0 : ∑ j, d j = 0 := by
      rw [hd]
      simp only
      rw [Finset.sum_sub_distrib, a1, b1, sub_self]
    have hdp : ∑ j, d j • (p j - w) = 0 := by
      rw [hd]
      simp only [sub_smul]
      rw [Finset.sum_sub_distrib, aw, bw, sub_self]
    set t := d m0 / κ m0 with ht
    set e : Fin (r + 2) → ℝ := fun j => d j - t * κ j with he
    have he0 : e m0 = 0 := by
      rw [he]
      simp only
      rw [ht, div_mul_cancel₀ _ hm0, sub_self]
    have hes : ∑ j, e j = 0 := by
      rw [he]
      simp only
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hd0, hκ0, mul_zero, sub_zero]
    have hep : ∑ j, e j • (p j - w) = 0 := by
      rw [he]
      simp only [sub_smul, mul_smul]
      rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hdp, hκp, smul_zero, sub_zero]
    have hmv : (homMat r (fun j => p (m0.succAbove j)) w).mulVec
        (fun a => e (m0.succAbove a)) = 0 := by
      funext i
      refine Fin.cases ?_ (fun k => ?_) i
      · change ∑ a, 1 * e (m0.succAbove a) = 0
        rw [Fin.sum_univ_succAbove _ m0, he0, zero_add] at hes
        simpa using hes
      · have h := congrArg (fun v : VFC.Rn r => v k) hep
        change (∑ j, e j • (p j - w)) k = 0 at h
        rw [sum_smul_sub_apply, Fin.sum_univ_succAbove _ m0, he0, zero_mul, zero_add] at h
        change ∑ a, (p (m0.succAbove a) k - w k) * e (m0.succAbove a) = 0
        rw [← h]
        exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    have hdet : (homMat r (fun j => p (m0.succAbove j)) w).det ≠ 0 := by
      have h : (homMat r (fun j => p (m0.succAbove j)) w).det = D m0 := by
        rw [hD]
        refine Matrix.det_eq_of_forall_row_eq_smul_add_const
          (Fin.cons (α := fun _ => ℝ) 0 (fun k => -w k)) 0 rfl (fun i j => ?_)
        refine Fin.cases ?_ (fun k => ?_) i
        · change (1 : ℝ) = 1 + 0 * 1
          ring
        · change p (m0.succAbove j) k - w k = (p (m0.succAbove j) k - 0) + -w k * 1
          ring
      rw [h]
      intro h0
      apply hm0
      rw [hκ]
      simp only
      rw [h0, mul_zero]
    have hez : ∀ j, e j = 0 := by
      have h := Matrix.eq_zero_of_mulVec_eq_zero hdet hmv
      intro j
      by_cases hj : j = m0
      · rw [hj, he0]
      · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hj
        exact congrFun h a
    have hl : ∀ j, l2 j = l1 j + t * κ j := by
      intro j
      have h := hez j
      simp only [he, hd] at h
      linarith
    have x1 : 0 < t * κ m1 := by
      have h := bp m1 hne
      rw [hl, a0, zero_add] at h
      exact h
    have x2 : t * κ m2 < 0 := by
      have h := ap m2 (Ne.symm hne)
      have h' := hl m2
      rw [b0] at h'
      linarith
    have y1 : 0 < (t * κ m1) * (ε * κ m1) := mul_pos x1 p1
    have y2 : (t * κ m2) * (ε * κ m2) < 0 := mul_neg_of_neg_of_pos x2 p2
    have z1 : 0 < (t * ε) * (κ m1) ^ 2 := by nlinarith
    have z2 : (t * ε) * (κ m2) ^ 2 < 0 := by nlinarith
    have w1 : 0 < t * ε := pos_of_mul_pos_left z1 (sq_nonneg _)
    exact absurd z2 (not_lt.2 (mul_nonneg w1.le (sq_nonneg _)))
  obtain ⟨m, hm⟩ := hex
  obtain ⟨a, ha, hap, b, hb, hbn⟩ : ∃ a, G a ∧ 0 < κ a ∧ ∃ b, G b ∧ κ b < 0 := by
    rcases lt_or_gt_of_ne hm.1 with h | h
    · obtain ⟨m', hm', h'⟩ := other (-1) m hm (by linarith)
      exact ⟨m', hm', by linarith, m, hm, h⟩
    · obtain ⟨m', hm', h'⟩ := other 1 m hm (by rwa [one_mul])
      exact ⟨m, hm, h, m', hm', by rwa [one_mul] at h'⟩
  have hab : a ≠ b := fun h => by
    rw [h] at hap
    exact lt_asymm hap hbn
  have hall : ∀ c, G c → c = a ∨ c = b := by
    intro c hc
    rcases lt_or_gt_of_ne hc.1 with h | h
    · exact Or.inr (unique (-1) c b hc hb (by linarith) (by linarith))
    · exact Or.inl (unique 1 c a hc ha (by rwa [one_mul]) (by rwa [one_mul]))
  rw [Finset.sum_eq_add a b hab
      (fun c _ hc => if_neg fun g => (hall c g).elim hc.1 hc.2)
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h),
    if_pos ha, if_pos hb, sign_pos hap, sign_neg hbn]
  rfl

/-! ## The perturbed origin -/

/-- A point of the moment curve. -/
def zpt (ε : ℝ) : VFC.Rn r := (WithLp.equiv 2 (Fin r → ℝ)).symm fun k => ε ^ (k.val + 1)

theorem zpt_apply (ε : ℝ) (k : Fin r) : zpt r ε k = ε ^ (k.val + 1) := rfl

theorem continuous_zpt : Continuous (zpt r) :=
  (PiLp.continuous_equiv_symm 2 (fun _ : Fin r => ℝ)).comp
    (continuous_pi fun _ => continuous_pow _)

theorem tendsto_zpt : Tendsto (zpt r) (𝓝[>] 0) (𝓝 0) := by
  have h : zpt r 0 = 0 := PiLp.ext fun k => by
    rw [zpt_apply, zero_pow (Nat.succ_ne_zero _)]
    rfl
  have := (continuous_zpt r).tendsto 0
  rw [h] at this
  exact this.mono_left nhdsWithin_le_nhds

theorem eventually_sign (P : ℝ[X]) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < P.eval ε) ∨ (∀ᶠ ε in 𝓝[>] (0 : ℝ), P.eval ε = 0) ∨
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), P.eval ε < 0) := by
  by_cases hP : P = 0
  · exact Or.inr (Or.inl (Eventually.of_forall fun ε => by rw [hP, eval_zero]))
  have hfin : ({x | P.IsRoot x} \ {0}).Finite := (finite_setOf_isRoot hP).diff
  have hn : ({x | P.IsRoot x} \ {0})ᶜ ∈ 𝓝 (0 : ℝ) :=
    hfin.isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 hn
  have hne : ∀ ε ∈ Set.Ioo (0 : ℝ) δ, P.eval ε ≠ 0 := by
    intro ε hε h
    have : ε ∈ Metric.ball (0 : ℝ) δ := by
      rw [mem_ball_zero_iff, Real.norm_of_nonneg hε.1.le]
      exact hε.2
    exact hb this ⟨h, hε.1.ne'⟩
  have hI : Set.Ioo (0 : ℝ) δ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsWithin_Ioi' hδ
  have h2 : δ / 2 ∈ Set.Ioo (0 : ℝ) δ := ⟨by linarith, by linarith⟩
  have ivt : ∀ ε ∈ Set.Ioo (0 : ℝ) δ, (0 < P.eval ε ↔ 0 < P.eval (δ / 2)) := by
    intro ε hε
    have key : ∀ a ∈ Set.Ioo (0 : ℝ) δ, ∀ b ∈ Set.Ioo (0 : ℝ) δ,
        0 < P.eval a → 0 < P.eval b := by
      intro a ha b hb' hpos
      by_contra hcon
      have hneg : P.eval b < 0 := lt_of_le_of_ne (not_lt.1 hcon) (hne b hb')
      have := (isPreconnected_Ioo (a := (0 : ℝ)) (b := δ)).intermediate_value hb' ha
        P.continuous.continuousOn (show (0 : ℝ) ∈ Set.Icc (P.eval b) (P.eval a) from
          ⟨hneg.le, hpos.le⟩)
      obtain ⟨c, hc, hc0⟩ := this
      exact hne c hc hc0
    exact ⟨key ε hε _ h2, key _ h2 ε hε⟩
  rcases lt_or_gt_of_ne (hne _ h2) with h | h
  · refine Or.inr (Or.inr ?_)
    filter_upwards [hI] with ε hε
    exact lt_of_le_of_ne (not_lt.1 fun c => lt_asymm h ((ivt ε hε).1 c)) (hne ε hε)
  · refine Or.inl ?_
    filter_upwards [hI] with ε hε
    exact (ivt ε hε).2 h

theorem chi_eventually (p : Fin (r + 1) → VFC.Rn r) :
    ∃ c : ℤ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), chi r p (zpt r ε) = c := by
  classical
  by_cases h : (homMat r p 0).det = 0
  · exact ⟨0, Eventually.of_forall fun ε => chi_of_det r p _ h⟩
  set A := homMat r p 0 with hA
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 h
  set P : Fin (r + 1) → ℝ[X] := fun j =>
    C (A⁻¹ j 0) + ∑ k : Fin r, C (A⁻¹ j k.succ) * X ^ (k.val + 1) with hP
  have hev : ∀ j (ε : ℝ), (P j).eval ε =
      (A⁻¹.mulVec (Fin.cons (α := fun _ => ℝ) 1 (fun k => zpt r ε k))) j := by
    intro j ε
    change _ = ∑ i, A⁻¹ j i * (Fin.cons (α := fun _ => ℝ) 1 (fun k => zpt r ε k)) i
    rw [Fin.sum_univ_succ, hP]
    simp only [eval_add, eval_C, eval_finset_sum, eval_mul, eval_pow, eval_X, Fin.cons_zero,
      mul_one, Fin.cons_succ, zpt_apply]
  have hin : ∀ ε, Inside r p (zpt r ε) ↔ ∀ j, 0 < (P j).eval ε := by
    intro ε
    constructor
    · rintro ⟨l, h1, h2, h3⟩ j
      have he := (eqs_iff r p (zpt r ε) l).1 ⟨h2, h3⟩
      have : l = A⁻¹.mulVec (Fin.cons (α := fun _ => ℝ) 1 (fun k => zpt r ε k)) := by
        rw [← he, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hu, Matrix.one_mulVec]
      rw [hev, ← this]
      exact h1 j
    · intro h'
      set l := A⁻¹.mulVec (Fin.cons (α := fun _ => ℝ) 1 (fun k => zpt r ε k)) with hl
      have he : A.mulVec l = Fin.cons (α := fun _ => ℝ) 1 (fun k => zpt r ε k) := by
        rw [hl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hu, Matrix.one_mulVec]
      obtain ⟨h2, h3⟩ := (eqs_iff r p (zpt r ε) l).2 he
      exact ⟨l, fun j => lt_of_lt_of_eq (h' j) (hev j ε), h2, h3⟩
  have hdec : ∀ j, (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (P j).eval ε) ∨
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ¬ 0 < (P j).eval ε) := by
    intro j
    rcases eventually_sign (P j) with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (h'.mono fun ε e => by rw [e]; exact lt_irrefl _)
    · exact Or.inr (h'.mono fun ε e => not_lt.2 e.le)
  by_cases hall : ∀ j, ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (P j).eval ε
  · refine ⟨(SignType.sign A.det : ℤ), ?_⟩
    filter_upwards [eventually_all.2 hall] with ε hε
    unfold chi
    rw [if_pos ((hin ε).2 hε)]
  · obtain ⟨j, hj⟩ := not_forall.1 hall
    refine ⟨0, ?_⟩
    filter_upwards [(hdec j).resolve_left hj] with ε hε
    unfold chi
    rw [if_neg fun h' => hε ((hin ε).1 h' j)]

/-- The stable value of `chi` along the moment curve. -/
def chiZ (p : Fin (r + 1) → VFC.Rn r) : ℤ := Classical.choose (chi_eventually r p)

theorem chiZ_spec (p : Fin (r + 1) → VFC.Rn r) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), chi r p (zpt r ε) = chiZ r p :=
  Classical.choose_spec (chi_eventually r p)

theorem chiZ_eq (p : Fin (r + 1) → VFC.Rn r) (c : ℤ)
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), chi r p (zpt r ε) = c) : chiZ r p = c := by
  obtain ⟨ε, h1, h2⟩ := ((chiZ_spec r p).and h).exists
  exact h1.symm.trans h2

theorem chiZ_perm (q : Fin (r + 1) → VFC.Rn r) (σ : Equiv.Perm (Fin (r + 1))) :
    chiZ r (fun j => q (σ j)) = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * chiZ r q := by
  refine chiZ_eq r _ _ ((chiZ_spec r q).mono fun ε h => ?_)
  rw [chi_perm, h]

theorem chiZ_not_injective (q : Fin (r + 1) → VFC.Rn r) (h : ¬ Function.Injective q) :
    chiZ r q = 0 := by
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, q a = q b ∧ a ≠ b := by
    simp only [Function.Injective, not_forall] at h
    obtain ⟨a, b, hab, hne⟩ := h
    exact ⟨a, b, hab, hne⟩
  refine chiZ_eq r _ _ (Eventually.of_forall fun ε => chi_of_det r q _ ?_)
  refine Matrix.det_zero_of_column_eq hne fun i => ?_
  change Fin.cons (α := fun _ => ℝ) 1 (fun k => q a k - (0 : VFC.Rn r) k) i =
    Fin.cons (α := fun _ => ℝ) 1 (fun k => q b k - (0 : VFC.Rn r) k) i
  rw [hab]

theorem eventually_generic (p : Fin (r + 2) → VFC.Rn r) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ m m' : Fin (r + 2), m ≠ m' → ∀ l : Fin (r + 2) → ℝ, l m = 0 →
      l m' = 0 → ∑ j, l j = 1 → ∑ j, l j • (p j - zpt r ε) = 0 → False := by
  classical
  refine eventually_all.2 fun m => eventually_all.2 fun m' => ?_
  by_cases hmm : m = m'
  · exact Eventually.of_forall fun _ h => absurd hmm h
  set T := {j : Fin (r + 2) // j ≠ m ∧ j ≠ m'} with hT
  have hcard : Fintype.card T = r := by
    have h : Fintype.card T = (Finset.univ \ {m, m'} : Finset (Fin (r + 2))).card :=
      Fintype.card_of_subtype _ fun x => by
        simp [not_or]
    have hsub : ({m, m'} : Finset (Fin (r + 2))) ⊆ Finset.univ := Finset.subset_univ _
    rw [h, Finset.card_sdiff hsub, Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hmm]
    omega
  set Φ : (Fin r → ℝ) × ℝ →ₗ[ℝ] (T → ℝ) :=
    { toFun := fun a j => (∑ k, a.1 k * p j.1 k) - a.2
      map_add' := fun a b => by
        funext j
        simp only [Prod.fst_add, Pi.add_apply, Prod.snd_add, add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun c a => by
        funext j
        simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Prod.smul_snd, RingHom.id_apply,
          mul_assoc, ← Finset.mul_sum]
        ring } with hΦ
  have hker : LinearMap.ker Φ ≠ ⊥ := by
    refine LinearMap.ker_ne_bot_of_finrank_lt ?_
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self,
      Module.finrank_fintype_fun_eq_card, hcard]
    omega
  obtain ⟨⟨a, c⟩, hac, hne⟩ := (Submodule.ne_bot_iff _).1 hker
  have hac' : ∀ j : Fin (r + 2), j ≠ m → j ≠ m' → ∑ k, a k * p j k = c := by
    intro j h1 h2
    have h := congrFun (LinearMap.mem_ker.1 hac) ⟨j, h1, h2⟩
    exact sub_eq_zero.1 h
  set P : ℝ[X] := (∑ k : Fin r, C (a k) * X ^ (k.val + 1)) - C c with hP
  have hP0 : P ≠ 0 := by
    intro h
    apply hne
    have hc : c = 0 := by
      have h0 := congrArg (fun Q : ℝ[X] => Q.coeff 0) h
      simpa [hP, finset_sum_coeff, coeff_X_pow] using h0
    have ha : a = 0 := by
      funext i
      have h1 := congrArg (fun Q : ℝ[X] => Q.coeff (i.val + 1)) h
      simp only [hP, coeff_sub, finset_sum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero,
        coeff_C, if_neg (Nat.succ_ne_zero _), sub_zero] at h1
      rw [Finset.sum_eq_single i] at h1
      · simpa using h1
      · intro b _ hb
        rw [if_neg, mul_zero]
        exact fun e => hb (Fin.ext (by omega))
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [ha, hc]
    rfl
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), P.eval ε ≠ 0 := by
    rcases eventually_sign P with h | h | h
    · exact h.mono fun _ e => e.ne'
    · exfalso
      obtain ⟨δ, hδ, hsub⟩ := mem_nhdsWithin_Ioi_iff_exists_Ioo_subset.1 h
      exact hP0 (eq_zero_of_infinite_isRoot P ((Set.Ioo_infinite hδ).mono hsub))
    · exact h.mono fun _ e => e.ne
  refine hev.mono fun ε hε _ l hl hl' h1 h2 => hε ?_
  have hz : ∀ k, zpt r ε k = ∑ j, l j * p j k := by
    intro k
    have h := congrArg (fun v : VFC.Rn r => v k) h2
    change (∑ j, l j • (p j - zpt r ε)) k = 0 at h
    rw [sum_smul_sub_apply] at h
    simp only [mul_sub] at h
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul, sub_eq_zero] at h
    exact h.symm
  have hsum : ∑ k, a k * zpt r ε k = c := by
    simp only [hz, Finset.mul_sum]
    rw [Finset.sum_comm]
    have e : ∀ j, ∑ k, a k * (l j * p j k) = l j * c := by
      intro j
      by_cases hj : j = m
      · simp [hj, hl]
      by_cases hj' : j = m'
      · simp [hj', hl']
      rw [← hac' j hj hj', Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [e]
    rw [← Finset.sum_mul, h1, one_mul]
  rw [hP, eval_sub, eval_finset_sum, eval_C, sub_eq_zero, ← hsum]
  exact Finset.sum_congr rfl fun k _ => by
    rw [eval_mul, eval_C, eval_pow, eval_X, zpt_apply]

theorem chiZ_gale (p : Fin (r + 2) → VFC.Rn r) :
    ∑ m : Fin (r + 2), (-1 : ℤ) ^ (m : ℕ) * chiZ r (fun j => p (m.succAbove j)) = 0 := by
  have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ m : Fin (r + 2),
      chi r (fun j => p (m.succAbove j)) (zpt r ε) = chiZ r (fun j => p (m.succAbove j)) :=
    eventually_all.2 fun m => chiZ_spec r _
  obtain ⟨ε, h1, h2⟩ := (h.and (eventually_generic r p)).exists
  simp only [← h1]
  exact chi_gale r p _ h2

theorem chiZ_of_pos (q : Fin (r + 1) → VFC.Rn r) (v : VFC.Rn r)
    (h : ∀ j, 0 < ∑ k, v k * q j k) : chiZ r q = 0 := by
  classical
  refine chiZ_eq r _ _ ?_
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, 0 < ∑ k, v k * (q j k - zpt r ε k) := by
    refine eventually_all.2 fun j => ?_
    have hc : Continuous fun z : VFC.Rn r => ∑ k, v k * (q j k - z k) := by
      refine continuous_finset_sum _ fun k _ => continuous_const.mul (continuous_const.sub ?_)
      exact (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
    have ht := (hc.tendsto 0).comp (tendsto_zpt r)
    refine ht.eventually (lt_mem_nhds ?_)
    change 0 < ∑ k, v k * (q j k - 0)
    simpa using h j
  refine hev.mono fun ε hε => ?_
  unfold chi
  rw [if_neg]
  rintro ⟨l, h1, h2, h3⟩
  have hz : ∑ k, v k * (∑ j, l j • (q j - zpt r ε)) k = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [h3]
    exact mul_zero _
  simp only [sum_smul_sub_apply, Finset.mul_sum] at hz
  rw [Finset.sum_comm] at hz
  have e : ∀ j, ∑ k, v k * (l j * (q j k - zpt r ε k)) =
      l j * ∑ k, v k * (q j k - zpt r ε k) := by
    intro j
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [e] at hz
  have : 0 < ∑ j, l j * ∑ k, v k * (q j k - zpt r ε k) :=
    Finset.sum_pos (fun j _ => mul_pos (h1 j) (hε j)) Finset.univ_nonempty
  exact this.ne' hz

/-! ## The half-space points -/

/-- The point assigned to a member of the half-space cover. -/
def labelPt : Option (Fin r × Bool) → VFC.Rn r
  | none => -∑ i, EuclideanSpace.single i (1 : ℝ)
  | some (i, true) => EuclideanSpace.single i 1
  | some (i, false) => -EuclideanSpace.single i 1

theorem labelPt_top (j : Fin (r + 1)) : labelPt r (halfSpaceTop r j) = standardVertices r j := by
  refine Fin.cases rfl (fun i => rfl) j

/-- No two entries are opposite half spaces. -/
def NoOpp (k : Fin (r + 1) → Option (Fin r × Bool)) : Prop :=
  ∀ a b j, k a = some (j, false) → k b = some (j, true) → False

theorem labelPt_apply (a : Option (Fin r × Bool)) (i : Fin r) :
    labelPt r a i = (if a = some (i, true) then 1 else 0) - (if a = some (i, false) then 1 else 0)
      - (if a = none then 1 else 0) := by
  have hs : ∀ j : Fin r, EuclideanSpace.single j (1 : ℝ) i = if i = j then 1 else 0 :=
    fun j => EuclideanSpace.single_apply j 1 i
  rcases a with _ | ⟨j, b⟩
  · change -((∑ j : Fin r, EuclideanSpace.single j (1 : ℝ)) i) = _
    have h : (∑ j : Fin r, EuclideanSpace.single j (1 : ℝ)) i = 1 := by
      change EuclideanSpace.proj (𝕜 := ℝ) i (∑ j : Fin r, EuclideanSpace.single j (1 : ℝ)) = 1
      rw [map_sum]
      simp [EuclideanSpace.single_apply]
    rw [h]
    simp
  · cases b
    · change -(EuclideanSpace.single j (1 : ℝ) i) = _
      rw [hs]
      by_cases h : i = j
      · subst h
        simp
      · simp [h, Ne.symm h]
    · change EuclideanSpace.single j (1 : ℝ) i = _
      rw [hs]
      by_cases h : i = j
      · subst h
        simp
      · simp [h, Ne.symm h]

theorem near_standard :
    ∀ᶠ x : (Fin (r + 1) → VFC.Rn r) × VFC.Rn r in 𝓝 (standardVertices r, 0),
      chi r x.1 x.2 = 1 := by
  classical
  set v := standardVertices r with hv
  have hA : Continuous fun x : (Fin (r + 1) → VFC.Rn r) × VFC.Rn r => homMat r x.1 0 := by
    refine continuous_matrix fun i j => ?_
    refine Fin.cases ?_ (fun k => ?_) i
    · exact continuous_const
    · change Continuous fun x : (Fin (r + 1) → VFC.Rn r) × VFC.Rn r =>
        x.1 j k - (0 : VFC.Rn r) k
      exact ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
        ((continuous_apply j).comp continuous_fst)).sub continuous_const
  have hb : Continuous fun x : (Fin (r + 1) → VFC.Rn r) × VFC.Rn r =>
      (Fin.cons (α := fun _ => ℝ) 1 (fun k => x.2 k) : Fin (r + 1) → ℝ) := by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun k => ?_) i
    · exact continuous_const
    · exact (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_snd
  have hdet0 : (homMat r v 0).det = (r : ℝ) + 1 := by
    have h := Matrix.det_updateColumn_sum (homMat r v 0) 0 (fun _ => (1 : ℝ))
    rw [one_smul] at h
    rw [← h, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hcol : (fun k => ∑ i, (1 : ℝ) • (homMat r v 0) k i) =
        Fin.cons (α := fun _ => ℝ) ((r : ℝ) + 1) (fun _ => 0) := by
      funext k
      refine Fin.cases ?_ (fun m => ?_) k
      · change ∑ _i : Fin (r + 1), (1 : ℝ) • (1 : ℝ) = _
        simp
      · change ∑ i : Fin (r + 1), (1 : ℝ) • (v i m - 0) = _
        rw [Fin.cons_succ]
        have h := congrArg (fun z : VFC.Rn r => z m) (sum_standardVertices r)
        change (∑ i, standardVertices r i) m = 0 at h
        have h' : (∑ i, standardVertices r i) m = ∑ i, v i m := by
          change EuclideanSpace.proj (𝕜 := ℝ) m (∑ i, standardVertices r i) = _
          rw [map_sum]
          rfl
        simp only [one_smul, sub_zero]
        rw [← h', h]
    have hsub : ((homMat r v 0).updateCol 0 fun k => ∑ i, (1 : ℝ) • (homMat r v 0) k i).submatrix
        (Fin.succAbove 0) Fin.succ = 1 := by
      ext a b
      rw [Matrix.submatrix_apply, Fin.zero_succAbove]
      refine (Matrix.updateCol_ne (Fin.succ_ne_zero b)).trans ?_
      change v b.succ a - (0 : VFC.Rn r) a = _
      change EuclideanSpace.single b (1 : ℝ) a - 0 = _
      rw [sub_zero, EuclideanSpace.single_apply, Matrix.one_apply]
    rw [hsub]
    simp only [Matrix.updateCol_self, hcol, Fin.cons_zero, Fin.cons_succ, Fin.val_zero,
      pow_zero, one_mul, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Matrix.det_one,
      mul_one]
  have hpos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hsol : (homMat r v 0).mulVec (fun _ => ((r : ℝ) + 1)⁻¹) =
      Fin.cons (α := fun _ => ℝ) 1 (fun k => (0 : VFC.Rn r) k) := by
    refine (eqs_iff r v 0 _).1 ⟨?_, ?_⟩
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [mul_inv_cancel₀ hpos.ne']
    · simp only [sub_zero]
      rw [← Finset.smul_sum, hv, sum_standardVertices, smul_zero]
  have hcr : (homMat r v 0).cramer (Fin.cons (α := fun _ => ℝ) 1 (fun k => (0 : VFC.Rn r) k)) =
      fun _ => ((r : ℝ) + 1) * ((r : ℝ) + 1)⁻¹ := by
    rw [← hsol, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec_assoc, Matrix.one_mulVec, hdet0]
    rfl
  have ev1 : ∀ᶠ x in 𝓝 (v, (0 : VFC.Rn r)), 0 < (homMat r x.1 0).det := by
    refine (hA.matrix_det.tendsto _).eventually (lt_mem_nhds ?_)
    rw [hdet0]
    exact hpos
  have ev2 : ∀ᶠ x in 𝓝 (v, (0 : VFC.Rn r)), ∀ j,
      0 < (homMat r x.1 0).cramer (Fin.cons (α := fun _ => ℝ) 1 (fun k => x.2 k)) j := by
    refine eventually_all.2 fun j => ?_
    have hc : Continuous fun x : (Fin (r + 1) → VFC.Rn r) × VFC.Rn r =>
        (homMat r x.1 0).cramer (Fin.cons (α := fun _ => ℝ) 1 (fun k => x.2 k)) j := by
      simp only [Matrix.cramer_apply]
      exact (hA.matrix_updateColumn j hb).matrix_det
    refine (hc.tendsto _).eventually (lt_mem_nhds ?_)
    change 0 < (homMat r v 0).cramer (Fin.cons (α := fun _ => ℝ) 1 (fun k => (0 : VFC.Rn r) k)) j
    rw [hcr]
    exact mul_pos hpos (inv_pos.2 hpos)
  filter_upwards [ev1, ev2] with x h1 h2
  set A := homMat r x.1 0 with hAx
  set b : Fin (r + 1) → ℝ := Fin.cons (α := fun _ => ℝ) 1 (fun k => x.2 k) with hbx
  set l : Fin (r + 1) → ℝ := A.det⁻¹ • A.cramer b with hl
  have he : A.mulVec l = b := by
    rw [hl, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ h1.ne', one_smul]
  obtain ⟨e1, e2⟩ := (eqs_iff r x.1 x.2 l).2 he
  have hin : Inside r x.1 x.2 := ⟨l, fun j => mul_pos (inv_pos.2 h1) (h2 j), e1, e2⟩
  unfold chi
  rw [if_pos hin, ← hAx, sign_pos h1]
  rfl

theorem near_labels (k : Fin (r + 1) → Option (Fin r × Bool)) (hk : NoOpp r k) :
    ∀ᶠ x : (Fin (r + 1) → VFC.Rn r) × VFC.Rn r in 𝓝 (fun j => labelPt r (k j), 0),
      chi r x.1 x.2 = (halfSpaceMatrix r k).det := by
  classical
  by_cases hperm : ∃ σ : Equiv.Perm (Fin (r + 1)), ∀ j, k j = halfSpaceTop r (σ j)
  · obtain ⟨σ, hσ⟩ := hperm
    have hdet : (halfSpaceMatrix r k).det = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) := by
      have h : halfSpaceMatrix r k = (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ).submatrix id σ := by
        ext a b
        change (if k b = halfSpaceTop r a then (1 : ℤ) else 0) = (1 : Matrix _ _ ℤ) a (σ b)
        rw [hσ, Matrix.one_apply]
        exact if_congr ((halfSpaceTop_injective r).eq_iff.trans eq_comm) rfl rfl
      rw [h, Matrix.det_permute', Matrix.det_one, mul_one]
      simp
    have hc : Tendsto (fun x : (Fin (r + 1) → VFC.Rn r) × VFC.Rn r =>
        ((fun j => x.1 (σ.symm j)), x.2)) (𝓝 (fun j => labelPt r (k j), 0))
        (𝓝 (standardVertices r, 0)) := by
      have h : Continuous fun x : (Fin (r + 1) → VFC.Rn r) × VFC.Rn r =>
          ((fun j => x.1 (σ.symm j)), x.2) :=
        (continuous_pi fun j => (continuous_apply _).comp continuous_fst).prod_mk continuous_snd
      have e : (fun j => labelPt r (k (σ.symm j))) = standardVertices r := by
        funext j
        rw [hσ, Equiv.apply_symm_apply, labelPt_top]
      have := h.tendsto (fun j => labelPt r (k j), 0)
      rwa [e] at this
    filter_upwards [hc.eventually (near_standard r)] with x hx
    have h := chi_perm r (fun j => x.1 (σ.symm j)) x.2 σ
    simp only [Equiv.symm_apply_apply] at h
    rw [h, hx, mul_one, hdet]
  · have hmiss : ∃ m, ∀ j, k j ≠ halfSpaceTop r m := by
      by_contra h
      push_neg at h
      choose f hf using h
      have hfi : Function.Injective f := fun a b hab =>
        halfSpaceTop_injective r (by rw [← hf a, ← hf b, hab])
      set e := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfi) with he
      refine hperm ⟨e.symm, fun j => ?_⟩
      have h := hf (e.symm j)
      have h' : f (e.symm j) = j := e.apply_symm_apply j
      rwa [h'] at h
    have hdet : (halfSpaceMatrix r k).det = 0 := by
      obtain ⟨m, hm⟩ := hmiss
      refine Matrix.det_eq_zero_of_row_eq_zero m fun j => ?_
      change (if k j = halfSpaceTop r m then (1 : ℤ) else 0) = 0
      exact if_neg (hm j)
    set S : Set ((Fin (r + 1) → VFC.Rn r) × VFC.Rn r) :=
      {x | ∃ l ∈ stdSimplex ℝ (Fin (r + 1)), ∑ j, l j • (x.1 j - x.2) = 0} with hS
    have hclosed : IsClosed S := by
      haveI : CompactSpace (stdSimplex ℝ (Fin (r + 1))) :=
        isCompact_iff_compactSpace.1 (isCompact_stdSimplex _)
      have hT : IsClosed {y : ((Fin (r + 1) → VFC.Rn r) × VFC.Rn r) ×
          stdSimplex ℝ (Fin (r + 1)) | ∑ j, y.2.1 j • (y.1.1 j - y.1.2) = 0} := by
        refine isClosed_eq (continuous_finset_sum _ fun j _ => Continuous.smul ?_ ?_)
          continuous_const
        · exact (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
        · exact ((continuous_apply j).comp (continuous_fst.comp continuous_fst)).sub
            (continuous_snd.comp continuous_fst)
      have e : S = Prod.fst '' {y : ((Fin (r + 1) → VFC.Rn r) × VFC.Rn r) ×
          stdSimplex ℝ (Fin (r + 1)) | ∑ j, y.2.1 j • (y.1.1 j - y.1.2) = 0} := by
        ext x
        constructor
        · rintro ⟨l, hl, h⟩
          exact ⟨(x, ⟨l, hl⟩), h, rfl⟩
        · rintro ⟨⟨x', l⟩, h, rfl⟩
          exact ⟨l.1, l.2, h⟩
      rw [e]
      exact isClosedMap_fst_of_compactSpace _ hT
    have hnot : (fun j => labelPt r (k j), (0 : VFC.Rn r)) ∉ S := by
      rintro ⟨l, ⟨hl0, hl1⟩, h⟩
      simp only [sub_zero] at h
      obtain ⟨m, hm⟩ := hmiss
      set L : Option (Fin r × Bool) → ℝ := fun a => ∑ j, if k j = a then l j else 0 with hL
      have hLnn : ∀ a, 0 ≤ L a := fun a => Finset.sum_nonneg fun j _ => by
        split
        · exact hl0 j
        · exact le_rfl
      have hle : ∀ j, l j ≤ L (k j) := by
        intro j
        have h := Finset.single_le_sum (s := Finset.univ) (f := fun i => if k i = k j then l i else 0)
          (fun i _ => by
            show (0 : ℝ) ≤ if k i = k j then l i else 0
            split
            · exact hl0 i
            · exact le_rfl) (Finset.mem_univ j)
        simpa using h
      have hex : ∀ a, 0 < L a → ∃ j, k j = a := by
        intro a ha
        by_contra hc
        have : L a = 0 := Finset.sum_eq_zero fun j _ => if_neg fun e => hc ⟨j, e⟩
        rw [this] at ha
        exact lt_irrefl _ ha
      have hcoord : ∀ i : Fin r, L (some (i, true)) - L (some (i, false)) - L none = 0 := by
        intro i
        have h' := congrArg (fun z : VFC.Rn r => z i) h
        change (∑ j, l j • labelPt r (k j)) i = 0 at h'
        have e : (∑ j, l j • labelPt r (k j)) i = ∑ j, l j * labelPt r (k j) i := by
          change EuclideanSpace.proj (𝕜 := ℝ) i (∑ j, l j • labelPt r (k j)) = _
          rw [map_sum]
          rfl
        rw [e] at h'
        rw [← h', hL]
        simp only
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [labelPt_apply]
        simp only [mul_sub, mul_ite, mul_one, mul_zero]
      have hopp : ∀ i : Fin r, L (some (i, true)) = 0 ∨ L (some (i, false)) = 0 := by
        intro i
        by_contra hc
        push_neg at hc
        obtain ⟨a, ha⟩ := hex _ (lt_of_le_of_ne (hLnn _) (Ne.symm hc.1))
        obtain ⟨b, hb⟩ := hex _ (lt_of_le_of_ne (hLnn _) (Ne.symm hc.2))
        exact hk b a i hb ha
      have hnone : L none = 0 := by
        by_contra hc
        have hpos : 0 < L none := lt_of_le_of_ne (hLnn _) (Ne.symm hc)
        have hall : ∀ n : Fin (r + 1), ∃ j, k j = halfSpaceTop r n := by
          intro n
          refine Fin.cases ?_ (fun i => ?_) n
          · exact hex _ hpos
          · refine hex (some (i, true)) ?_
            have h1 := hcoord i
            have h2 := hLnn (some (i, false))
            linarith
        obtain ⟨j, hj⟩ := hall m
        exact hm j hj
      have hzero : ∀ a, L a = 0 := by
        intro a
        rcases a with _ | ⟨i, b⟩
        · exact hnone
        have h1 := hcoord i
        rw [hnone, sub_zero, sub_eq_zero] at h1
        have h2 : L (some (i, true)) = 0 ∧ L (some (i, false)) = 0 := by
          rcases hopp i with h | h
          · exact ⟨h, h1 ▸ h⟩
          · exact ⟨h1.trans h, h⟩
        cases b
        · exact h2.2
        · exact h2.1
      have : ∑ j, l j = 0 := Finset.sum_eq_zero fun j _ =>
        le_antisymm ((hle j).trans (hzero _).le) (hl0 j)
      rw [hl1] at this
      exact one_ne_zero this
    filter_upwards [hclosed.isOpen_compl.mem_nhds hnot] with x hx
    rw [hdet]
    unfold chi
    rw [if_neg]
    rintro ⟨l, h1, h2, h3⟩
    exact hx ⟨l, ⟨fun j => (h1 j).le, h2⟩, h3⟩

/-- A uniform radius around the half-space points on which `chi` is constant. -/
theorem exists_radius : ∃ δ > 0, ∀ k : Fin (r + 1) → Option (Fin r × Bool), NoOpp r k →
    ∀ (q : Fin (r + 1) → VFC.Rn r) (w : VFC.Rn r), (∀ j, dist (q j) (labelPt r (k j)) < δ) →
      dist w 0 < δ → chi r q w = (halfSpaceMatrix r k).det := by
  classical
  have h : ∀ k : Fin (r + 1) → Option (Fin r × Bool), ∃ δ > 0, NoOpp r k →
      ∀ (q : Fin (r + 1) → VFC.Rn r) (w : VFC.Rn r), (∀ j, dist (q j) (labelPt r (k j)) < δ) →
        dist w 0 < δ → chi r q w = (halfSpaceMatrix r k).det := by
    intro k
    by_cases hk : NoOpp r k
    swap
    · exact ⟨1, one_pos, fun h => absurd h hk⟩
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (near_labels r k hk)
    refine ⟨δ, hδ, fun _ q w hq hw => ?_⟩
    refine hb (y := (q, w)) ?_
    rw [Prod.dist_eq]
    exact max_lt ((dist_pi_lt_iff hδ).2 hq) hw
  choose δ hδ hb using h
  obtain ⟨k0, hk0⟩ := Finite.exists_min δ
  exact ⟨δ k0, hδ k0, fun k hk q w hq hw =>
    hb k hk q w (fun j => (hq j).trans_le (hk0 k)) (hw.trans_le (hk0 k))⟩

/-- The stable value on a linear image of points close to the half-space points. -/
theorem chiZ_near (δ : ℝ) (hδ : 0 < δ)
    (hb : ∀ k : Fin (r + 1) → Option (Fin r × Bool), NoOpp r k →
      ∀ (q : Fin (r + 1) → VFC.Rn r) (w : VFC.Rn r), (∀ j, dist (q j) (labelPt r (k j)) < δ) →
        dist w 0 < δ → chi r q w = (halfSpaceMatrix r k).det)
    (k : Fin (r + 1) → Option (Fin r × Bool)) (hk : NoOpp r k)
    (M : VFC.Rn r ≃ₗ[ℝ] VFC.Rn r) (q : Fin (r + 1) → VFC.Rn r)
    (hq : ∀ j, dist (q j) (labelPt r (k j)) < δ) :
    chiZ r (fun j => M (q j)) =
      (SignType.sign (LinearMap.det (M : VFC.Rn r →ₗ[ℝ] VFC.Rn r)) : ℤ) *
        (halfSpaceMatrix r k).det := by
  refine chiZ_eq r _ _ ?_
  have h : Tendsto (fun ε => M.symm (zpt r ε)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous M.symm :=
      (M.symm : VFC.Rn r →ₗ[ℝ] VFC.Rn r).continuous_of_finiteDimensional
    have h0 := (hc.tendsto 0).comp (tendsto_zpt r)
    rwa [map_zero] at h0
  filter_upwards [h.eventually (Metric.ball_mem_nhds 0 hδ)] with ε hε
  have e := chi_linear r (M : VFC.Rn r →ₗ[ℝ] VFC.Rn r) M.injective q (M.symm (zpt r ε))
  simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at e
  rw [e, hb k hk q _ hq hε]

theorem chiZ_labels (k : Fin (r + 1) → Option (Fin r × Bool)) (hk : NoOpp r k) :
    chiZ r (fun j => labelPt r (k j)) = (halfSpaceMatrix r k).det := by
  obtain ⟨δ, hδ, hb⟩ := exists_radius r
  have h := chiZ_near r δ hδ hb k hk (LinearEquiv.refl ℝ _) (fun j => labelPt r (k j))
    (fun j => by rw [dist_self]; exact hδ)
  simpa using h

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Class
end
