import Mathlib

/-!
# Brouwer's fixed point theorem

J. Milnor, *Analytic proofs of the "hairy ball theorem" and the Brouwer fixed point theorem*,
Amer. Math. Monthly 85 (1978). There is no `C¹` retraction of the closed ball onto the sphere,
because the volume of the image of `x ↦ x + t (r x - x)` is a polynomial in `t`. A continuous
self map without fixed points is approximated by a smooth one, which gives such a retraction.
-/

noncomputable section
open Set Metric MeasureTheory Filter Polynomial
open scoped Topology RealInnerProductSpace

namespace ImplicitAtlas.Impl.Full.MC.SameDimensionOpen

abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

theorem exists_contDiff_approx_real {S : Set (Euc n)} (hS : IsCompact S)
    (g : Euc n → ℝ) (hg : ContinuousOn g S) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : Euc n → ℝ, ContDiff ℝ 1 h ∧ ∀ x ∈ S, |h x - g x| < ε := by
  haveI : CompactSpace S := isCompact_iff_compactSpace.1 hS
  let B : Subalgebra ℝ C(S, ℝ) :=
    { carrier := {a | ∃ h : Euc n → ℝ, ContDiff ℝ 1 h ∧ ∀ x : S, h x = a x}
      mul_mem' := by
        rintro a b ⟨h, hh, e⟩ ⟨k, hk, f⟩
        exact ⟨fun x => h x * k x, hh.mul hk, fun x => by simp [e x, f x]⟩
      add_mem' := by
        rintro a b ⟨h, hh, e⟩ ⟨k, hk, f⟩
        exact ⟨fun x => h x + k x, hh.add hk, fun x => by simp [e x, f x]⟩
      algebraMap_mem' := fun r => ⟨fun _ => r, contDiff_const, fun x => rfl⟩ }
  have hsep : B.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i, hi⟩ : ∃ i, (x : Euc n) i ≠ (y : Euc n) i := by
      by_contra h
      push_neg at h
      exact hxy (Subtype.ext (PiLp.ext h))
    refine ⟨_, ⟨⟨fun z : S => (z : Euc n) i,
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val⟩,
      ⟨fun z => EuclideanSpace.proj (𝕜 := ℝ) i z,
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff, fun z => rfl⟩, rfl⟩, hi⟩
  let G : C(S, ℝ) := ⟨fun x => g x, continuousOn_iff_continuous_restrict.1 hg⟩
  have hG : G ∈ B.topologicalClosure := by
    rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints B hsep]
    exact Algebra.mem_top
  have hG' : G ∈ closure (B : Set C(S, ℝ)) := hG
  obtain ⟨a, ⟨h, hh, e⟩, hdist⟩ := Metric.mem_closure_iff.1 hG' ε hε
  refine ⟨h, hh, fun x hx => ?_⟩
  have h1 := (ContinuousMap.dist_apply_le_dist (f := G) (g := a) ⟨x, hx⟩).trans_lt hdist
  rw [Real.dist_eq, abs_sub_comm] at h1
  rw [e ⟨x, hx⟩]
  exact h1

theorem exists_contDiff_approx {S : Set (Euc n)} (hS : IsCompact S)
    (g : Euc n → Euc n) (hg : ContinuousOn g S) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : Euc n → Euc n, ContDiff ℝ 1 h ∧ ∀ x ∈ S, ‖h x - g x‖ < ε := by
  have hδ : 0 < ε / (n + 1) := by positivity
  choose h hh happ using fun i : Fin n => exists_contDiff_approx_real hS (fun x => g x i)
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hg) hδ
  refine ⟨fun x => (WithLp.equiv 2 (Fin n → ℝ)).symm fun i => h i x,
    contDiff_euclidean.2 fun i => hh i, fun x hx => ?_⟩
  set w := (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i => h i x) - g x with hw
  have hb := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w
  calc ‖w‖ = ‖∑ i, (EuclideanSpace.basisFun (Fin n) ℝ).repr w i •
        EuclideanSpace.basisFun (Fin n) ℝ i‖ := by rw [hb]
    _ ≤ ∑ i, ‖(EuclideanSpace.basisFun (Fin n) ℝ).repr w i •
        EuclideanSpace.basisFun (Fin n) ℝ i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, ε / (n + 1) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul, (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 i, mul_one,
          EuclideanSpace.basisFun_repr]
        exact le_of_lt (happ i x hx)
    _ < ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc',
          div_lt_iff₀ (by positivity)]
        nlinarith

/-- Milnor's volume argument. -/
theorem no_retraction (hn : 0 < n) (r : Euc n → Euc n) (U : Set (Euc n)) (hU : IsOpen U)
    (hBU : closedBall (0 : Euc n) 1 ⊆ U) (hr : ContDiffOn ℝ 1 r U)
    (hnorm : ∀ x ∈ closedBall (0 : Euc n) 1, ‖r x‖ = 1)
    (hfix : ∀ x ∈ sphere (0 : Euc n) 1, r x = x) : False := by
  have hv : ContDiffOn ℝ 1 (fun x => r x - x) U := hr.sub contDiffOn_id
  set v : Euc n → Euc n := fun x => r x - x with hvdef
  set D : Euc n → Euc n →L[ℝ] Euc n := fderiv ℝ v with hDdef
  have hDc : ContinuousOn D U := hv.continuousOn_fderiv_of_isOpen hU le_rfl
  have hder : ∀ x ∈ U, HasStrictFDerivAt v (D x) x := fun x hx =>
    (hv.contDiffAt (hU.mem_nhds hx)).hasStrictFDerivAt le_rfl
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : Euc n) 1).exists_bound_of_continuousOn
    (hDc.mono hBU)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 (mem_closedBall_self zero_le_one))
  have hlip : ∀ x ∈ closedBall (0 : Euc n) 1, ∀ y ∈ closedBall (0 : Euc n) 1,
      ‖v x - v y‖ ≤ L * ‖x - y‖ := fun x hx y hy =>
    (convex_closedBall (0 : Euc n) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hder z (hBU hz)).hasFDerivAt.hasFDerivWithinAt) hL hy hx
  set t₀ : ℝ := 1 / (L + 2) with ht₀
  have ht₀pos : 0 < t₀ := by positivity
  have ht₀1 : t₀ < 1 := by rw [ht₀, div_lt_one (by positivity)]; linarith
  have htL : ∀ t ∈ Icc (0:ℝ) t₀, t * L < 1 := by
    intro t ht
    calc t * L ≤ t₀ * L := mul_le_mul_of_nonneg_right ht.2 hL0
      _ < 1 := by rw [ht₀, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith
  have hzero : ∀ t ∈ Icc (0:ℝ) t₀, ∀ z : ℝ, 0 ≤ z → z ≤ t * L * z → z = 0 := by
    intro t ht z hz h
    by_contra hne
    have hpos : 0 < z := lt_of_le_of_ne hz (Ne.symm hne)
    have := mul_lt_mul_of_pos_right (htL t ht) hpos
    linarith
  have hinv : ∀ x ∈ closedBall (0 : Euc n) 1, ∀ t ∈ Icc (0:ℝ) t₀, Function.Injective
      (((1 : Euc n →L[ℝ] Euc n) + t • D x : Euc n →L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n) := by
    intro x hx t ht
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro h hh
    have h1 : h + t • D x h = 0 := hh
    have h2 : ‖h‖ ≤ t * L * ‖h‖ := by
      have : h = -(t • D x h) := eq_neg_of_add_eq_zero_left h1
      calc ‖h‖ = ‖t • D x h‖ := by
            conv_lhs => rw [this]
            rw [norm_neg]
        _ = t * ‖D x h‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1]
        _ ≤ t * (L * ‖h‖) :=
            mul_le_mul_of_nonneg_left ((D x).le_of_opNorm_le (hL x hx) h) ht.1
        _ = t * L * ‖h‖ := by ring
    exact norm_eq_zero.1 (hzero t ht _ (norm_nonneg _) h2)
  have hdet0 : ∀ x ∈ closedBall (0 : Euc n) 1, ∀ t ∈ Icc (0:ℝ) t₀,
      ((1 : Euc n →L[ℝ] Euc n) + t • D x).det ≠ 0 := fun x hx t ht =>
    (LinearEquiv.ofInjectiveEndo _ (hinv x hx t ht)).isUnit_det'.ne_zero
  have hdetpos : ∀ x ∈ closedBall (0 : Euc n) 1, ∀ t ∈ Icc (0:ℝ) t₀,
      0 < ((1 : Euc n →L[ℝ] Euc n) + t • D x).det := by
    intro x hx t ht
    by_contra hneg
    push_neg at hneg
    have hc : ContinuousOn (fun s : ℝ => ((1 : Euc n →L[ℝ] Euc n) + s • D x).det) (Icc 0 t) :=
      (ContinuousLinearMap.continuous_det.comp
        (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
    have h1 : ((1 : Euc n →L[ℝ] Euc n) + (0:ℝ) • D x).det = 1 := by
      rw [show (0:ℝ) • D x = 0 from zero_smul ℝ (D x), add_zero]
      exact LinearMap.det_id
    have hmem : (0:ℝ) ∈ Icc (((1 : Euc n →L[ℝ] Euc n) + t • D x).det)
        (((1 : Euc n →L[ℝ] Euc n) + (0:ℝ) • D x).det) := ⟨hneg, by rw [h1]; exact zero_le_one⟩
    obtain ⟨s, hs, h0⟩ := intermediate_value_Icc' ht.1 hc hmem
    exact hdet0 x hx s ⟨hs.1, hs.2.trans ht.2⟩ h0
  have himage : ∀ t ∈ Icc (0:ℝ) t₀,
      (fun x => x + t • v x) '' ball (0 : Euc n) 1 = ball (0 : Euc n) 1 := by
    intro t ht
    have ht1 : t < 1 := ht.2.trans_lt ht₀1
    have hconv : ∀ x, x + t • v x = (1 - t) • x + t • r x := by
      intro x
      simp only [hvdef, smul_sub, sub_smul, one_smul]
      abel
    have hball : ∀ x ∈ ball (0 : Euc n) 1, x + t • v x ∈ ball (0 : Euc n) 1 := by
      intro x hx
      rw [mem_ball_zero_iff] at hx ⊢
      rw [hconv]
      calc ‖(1 - t) • x + t • r x‖ ≤ ‖(1 - t) • x‖ + ‖t • r x‖ := norm_add_le _ _
        _ = (1 - t) * ‖x‖ + t := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht.1,
              hnorm x (mem_closedBall_zero_iff.2 hx.le), mul_one]
        _ < (1 - t) * 1 + t := by
            have := mul_lt_mul_of_pos_left hx (by linarith : (0:ℝ) < 1 - t)
            linarith
        _ = 1 := by ring
    have hopen : IsOpen ((fun x => x + t • v x) '' ball (0 : Euc n) 1) := by
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨x, hx, rfl⟩
      have hxc : x ∈ closedBall (0 : Euc n) 1 := ball_subset_closedBall hx
      have hs : HasStrictFDerivAt (fun x => x + t • v x)
          ((1 : Euc n →L[ℝ] Euc n) + t • D x) x :=
        (hasStrictFDerivAt_id x).add ((hder x (hBU hxc)).const_smul t)
      let e : Euc n ≃L[ℝ] Euc n :=
        (LinearEquiv.ofInjectiveEndo _ (hinv x hxc t ht)).toContinuousLinearEquiv
      have he : (e : Euc n →L[ℝ] Euc n) = (1 : Euc n →L[ℝ] Euc n) + t • D x :=
        ContinuousLinearMap.ext fun h => rfl
      rw [← he] at hs
      rw [← hs.map_nhds_eq_of_equiv]
      exact image_mem_map (isOpen_ball.mem_nhds hx)
    have hfB : IsCompact ((fun x => x + t • v x) '' closedBall (0 : Euc n) 1) :=
      (isCompact_closedBall _ _).image_of_continuousOn
        (continuousOn_id.add ((hv.continuousOn.mono hBU).const_smul t))
    refine Subset.antisymm (image_subset_iff.2 fun x hx => hball x hx) ?_
    refine (convex_ball (0 : Euc n) 1).isPreconnected.subset_of_closure_inter_subset hopen
      ⟨_, hball 0 (mem_ball_self one_pos), mem_image_of_mem _ (mem_ball_self one_pos)⟩ ?_
    rintro y ⟨hy, hyb⟩
    have hyc : y ∈ (fun x => x + t • v x) '' closedBall (0 : Euc n) 1 :=
      (hfB.isClosed.closure_subset_iff.2 (image_subset _ ball_subset_closedBall)) hy
    obtain ⟨x, hx, rfl⟩ := hyc
    rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with h | h
    · exact ⟨x, mem_ball_zero_iff.2 h, rfl⟩
    · have hvx : v x = 0 := by
        show r x - x = 0
        exact sub_eq_zero.2 (hfix x (mem_sphere_zero_iff_norm.2 h))
      rw [mem_ball_zero_iff] at hyb
      simp only [hvx, smul_zero, add_zero, h, lt_irrefl] at hyb
  have hP : ∀ t ∈ Icc (0:ℝ) t₀,
      ∫ x in ball (0 : Euc n) 1, ((1 : Euc n →L[ℝ] Euc n) + t • D x).det
        = (volume (ball (0 : Euc n) 1)).toReal := by
    intro t ht
    have hder' : ∀ x ∈ ball (0 : Euc n) 1, HasFDerivWithinAt (fun x => x + t • v x)
        ((1 : Euc n →L[ℝ] Euc n) + t • D x) (ball 0 1) x := fun x hx =>
      ((hasStrictFDerivAt_id x).add
        ((hder x (hBU (ball_subset_closedBall hx))).const_smul t)).hasFDerivAt.hasFDerivWithinAt
    have hinj : InjOn (fun x => x + t • v x) (ball (0 : Euc n) 1) := by
      intro x hx y hy hxy
      have h0 : x + t • v x = y + t • v y := hxy
      have h1 : x - y = t • (v y - v x) := by
        rw [smul_sub, sub_eq_sub_iff_add_eq_add, h0, add_comm]
      have h2 : ‖x - y‖ ≤ t * L * ‖x - y‖ := by
        calc ‖x - y‖ = t * ‖v y - v x‖ := by rw [h1, norm_smul, Real.norm_of_nonneg ht.1]
          _ ≤ t * (L * ‖y - x‖) := mul_le_mul_of_nonneg_left
              (hlip y (ball_subset_closedBall hy) x (ball_subset_closedBall hx)) ht.1
          _ = t * L * ‖x - y‖ := by rw [norm_sub_rev]; ring
      exact sub_eq_zero.1 (norm_eq_zero.1 (hzero t ht _ (norm_nonneg _) h2))
    have hcv := integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball hder'
      hinj (fun _ => (1:ℝ))
    rw [himage t ht] at hcv
    simp only [smul_eq_mul, mul_one] at hcv
    rw [setIntegral_const, smul_eq_mul, mul_one] at hcv
    rw [hcv]
    exact setIntegral_congr_fun measurableSet_ball fun x hx =>
      (abs_of_pos (hdetpos x (ball_subset_closedBall hx) t ht)).symm
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let M : Euc n → Matrix (Fin n) (Fin n) ℝ := fun x =>
    LinearMap.toMatrix b b (D x : Euc n →ₗ[ℝ] Euc n)
  have hdetM : ∀ x (s:ℝ), ((1 : Euc n →L[ℝ] Euc n) + s • D x).det = (1 + s • M x).det := by
    intro x s
    have e : (((1 : Euc n →L[ℝ] Euc n) + s • D x : Euc n →L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n)
        = LinearMap.id + s • (D x : Euc n →ₗ[ℝ] Euc n) := rfl
    show LinearMap.det _ = _
    rw [e, ← LinearMap.det_toMatrix b, map_add, _root_.map_smul, LinearMap.toMatrix_id]
  let p : Euc n → ℝ[X] := fun x =>
    ((X : ℝ[X]) • (M x).map C + (1 : Matrix (Fin n) (Fin n) ℝ).map C).det
  have heval : ∀ x (s:ℝ), (p x).eval s = (1 + s • M x).det := by
    intro x s
    show evalRingHom s _ = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, coe_evalRingHom, eval_add, eval_mul, eval_X, eval_C]
    ring
  let node : Fin (n+1) → ℝ := fun j => ((j : ℕ) : ℝ)
  have hnode : Set.InjOn node (Finset.univ : Finset (Fin (n+1))) := fun i _ j _ h =>
    Fin.ext (Nat.cast_injective h)
  have hinterp : ∀ x, p x = Lagrange.interpolate Finset.univ node
      (fun j => (p x).eval (node j)) := by
    intro x
    refine Lagrange.eq_interpolate hnode ?_
    refine lt_of_le_of_lt degree_le_natDegree ?_
    rw [Finset.card_univ, Fintype.card_fin]
    have : (p x).natDegree ≤ n := by
      have := natDegree_det_X_add_C_le (M x) (1 : Matrix (Fin n) (Fin n) ℝ)
      rwa [Fintype.card_fin] at this
    exact_mod_cast Nat.lt_succ_of_le this
  let Q : ℝ[X] := Lagrange.interpolate Finset.univ node
    (fun j => ∫ x in ball (0 : Euc n) 1, (1 + node j • M x).det)
  have hint : ∀ s : ℝ, IntegrableOn (fun x => (1 + s • M x).det) (ball (0 : Euc n) 1) := by
    intro s
    have hc : ContinuousOn (fun x => (1 + s • M x).det) (closedBall (0 : Euc n) 1) := by
      have : ContinuousOn (fun x => ((1 : Euc n →L[ℝ] Euc n) + s • D x).det) (closedBall 0 1) :=
        ContinuousLinearMap.continuous_det.comp_continuousOn
          (continuousOn_const.add ((hDc.mono hBU).const_smul s))
      exact this.congr fun x _ => (hdetM x s).symm
    exact (hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hQ : ∀ s : ℝ, ∫ x in ball (0 : Euc n) 1, (1 + s • M x).det = Q.eval s := by
    intro s
    have h1 : ∀ x, (1 + s • M x).det
        = ∑ j, (1 + node j • M x).det * (Lagrange.basis Finset.univ node j).eval s := by
      intro x
      rw [← heval x s]
      conv_lhs => rw [hinterp x]
      rw [Lagrange.interpolate_apply, eval_finset_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [eval_mul, eval_C, heval]
    simp only [Q, Lagrange.interpolate_apply, eval_finset_sum, eval_mul, eval_C]
    rw [setIntegral_congr_fun measurableSet_ball (fun x _ => h1 x),
      integral_finset_sum _ (fun j _ => (hint (node j)).mul_const _)]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_mul_right]
  have hQC : Q = C (volume (ball (0 : Euc n) 1)).toReal := by
    refine sub_eq_zero.1 (eq_zero_of_infinite_isRoot _ ?_)
    refine (Icc_infinite ht₀pos).mono fun t ht => ?_
    change Polynomial.IsRoot (Q - C (volume (ball (0 : Euc n) 1)).toReal) t
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C, ← hQ, sub_eq_zero, ← hP t ht]
    exact setIntegral_congr_fun measurableSet_ball fun x _ => (hdetM x t).symm
  have h1 : ∫ x in ball (0 : Euc n) 1, (1 + (1:ℝ) • M x).det = 0 := by
    refine (setIntegral_congr_fun measurableSet_ball fun x hx => ?_).trans (integral_zero _ _)
    show (1 + (1:ℝ) • M x).det = 0
    rw [← hdetM x 1, one_smul]
    have hxU : x ∈ U := hBU (ball_subset_closedBall hx)
    have hr' : HasFDerivAt r ((1 : Euc n →L[ℝ] Euc n) + D x) x := by
      have := (hder x hxU).hasFDerivAt.add (hasFDerivAt_id x)
      rw [add_comm] at this
      exact this.congr_of_eventuallyEq (Eventually.of_forall fun y => by simp [hvdef])
    have hsq := hr'.norm_sq
    have hconst : HasFDerivAt (fun y => ‖r y‖ ^ 2) (0 : Euc n →L[ℝ] ℝ) x := by
      refine (hasFDerivAt_const (1:ℝ) x).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      rw [hnorm y (ball_subset_closedBall hy), one_pow]
    have huniq := hsq.unique hconst
    by_contra hne
    obtain ⟨h, hh⟩ := (LinearMap.equivOfDetNeZero
      (((1 : Euc n →L[ℝ] Euc n) + D x : Euc n →L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n) hne).surjective
      (r x)
    have hh' : ((1 : Euc n →L[ℝ] Euc n) + D x) h = r x := hh
    have := congrArg (fun T : Euc n →L[ℝ] ℝ => T h) huniq
    simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, ContinuousLinearMap.coe_comp',
      Function.comp_apply, ContinuousLinearMap.zero_apply, innerSL_apply, hh',
      real_inner_self_eq_norm_sq, hnorm x (ball_subset_closedBall hx)] at this
    norm_num at this
  rw [hQ, hQC, eval_C] at h1
  have hpos' : 0 < (volume (ball (0 : Euc n) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  exact hpos'.ne' h1

/-- Brouwer's fixed point theorem for the closed unit ball. -/
theorem brouwer (f : Euc n → Euc n) (hf : ContinuousOn f (closedBall 0 1))
    (hm : MapsTo f (closedBall 0 1) (closedBall 0 1)) :
    ∃ x ∈ closedBall (0 : Euc n) 1, f x = x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, mem_closedBall_self zero_le_one, Subsingleton.elim _ _⟩
  by_contra hno
  push_neg at hno
  have hpos : ∀ x ∈ closedBall (0 : Euc n) 1, (0:ℝ) < ‖f x - x‖ := fun x hx =>
    norm_pos_iff.2 (sub_ne_zero.2 (hno x hx))
  obtain ⟨ε, hε, hfar⟩ := (isCompact_closedBall (0 : Euc n) 1).exists_forall_le'
    (hf.sub continuousOn_id).norm hpos
  obtain ⟨h, hh, happ⟩ := exists_contDiff_approx (isCompact_closedBall (0 : Euc n) 1) f hf
    (show 0 < ε / 4 by positivity)
  set c : ℝ := 1 + ε / 4 with hcdef
  have hc : 0 < c := by positivity
  set q : Euc n → Euc n := fun x => c⁻¹ • h x with hqdef
  have hq : ContDiff ℝ 1 q := hh.const_smul c⁻¹
  have hqB : ∀ x ∈ closedBall (0 : Euc n) 1, ‖q x‖ ≤ 1 := by
    intro x hx
    have h1 : ‖h x‖ ≤ c := by
      calc ‖h x‖ = ‖(h x - f x) + f x‖ := by rw [sub_add_cancel]
        _ ≤ ‖h x - f x‖ + ‖f x‖ := norm_add_le _ _
        _ ≤ ε / 4 + 1 := add_le_add (happ x hx).le (mem_closedBall_zero_iff.1 (hm hx))
        _ = c := add_comm _ _
    show ‖c⁻¹ • h x‖ ≤ 1
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hc.le, inv_mul_le_iff₀ hc, mul_one]
    exact h1
  have hne : ∀ x ∈ closedBall (0 : Euc n) 1, x - q x ≠ 0 := by
    intro x hx hz
    rw [sub_eq_zero] at hz
    have h1 : ‖h x - q x‖ ≤ ε / 4 := by
      have e : h x - q x = (ε / 4) • q x := by
        have : h x = c • q x := (smul_inv_smul₀ hc.ne' (h x)).symm
        rw [this, hcdef, add_smul, one_smul, add_sub_cancel_left]
      rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (hqB x hx)
    have h2 : ε ≤ ‖f x - x‖ := hfar x hx
    have h3 : ‖f x - x‖ ≤ ‖f x - h x‖ + ‖h x - q x‖ := by
      calc ‖f x - x‖ = ‖(f x - h x) + (h x - q x)‖ := by rw [← hz]; congr 1; abel
        _ ≤ _ := norm_add_le _ _
    rw [norm_sub_rev (f x) (h x)] at h3
    linarith [happ x hx]
  set u : Euc n → Euc n := fun x => x - q x with hudef
  set a : Euc n → ℝ := fun x => ‖u x‖ ^ 2 with hadef
  set bb : Euc n → ℝ := fun x => ⟪x, u x⟫ with hbdef
  set Δ : Euc n → ℝ := fun x => bb x ^ 2 + a x * (1 - ‖x‖ ^ 2) with hΔdef
  set r : Euc n → Euc n := fun x => x + ((-(bb x) + Real.sqrt (Δ x)) / a x) • u x with hrdef
  have huc : ContDiff ℝ 1 u := contDiff_id.sub hq
  have hac : ContDiff ℝ 1 a := huc.norm_sq ℝ
  have hbc : ContDiff ℝ 1 bb := contDiff_id.inner ℝ huc
  have hΔc : ContDiff ℝ 1 Δ :=
    (hbc.pow 2).add (hac.mul (contDiff_const.sub (contDiff_id.norm_sq ℝ)))
  have hsph : ∀ x ∈ sphere (0 : Euc n) 1, 0 < bb x := by
    intro x hx
    have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
    have hxB : x ∈ closedBall (0 : Euc n) 1 := mem_closedBall_zero_iff.2 hx1.le
    have h1 : ‖u x‖ ^ 2 ≤ 2 * bb x := by
      have e1 : bb x = ‖x‖ ^ 2 - ⟪x, q x⟫ := by
        show ⟪x, x - q x⟫ = _
        rw [inner_sub_right, real_inner_self_eq_norm_sq]
      have e2 : ‖u x‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, q x⟫ + ‖q x‖ ^ 2 := norm_sub_sq_real _ _
      have := hqB x hxB
      rw [e1, e2, hx1]
      nlinarith [norm_nonneg (q x)]
    have h2 : 0 < ‖u x‖ := norm_pos_iff.2 (hne x hxB)
    nlinarith
  have ha0 : ∀ x ∈ closedBall (0 : Euc n) 1, 0 < a x := fun x hx =>
    pow_pos (norm_pos_iff.2 (hne x hx)) 2
  have hΔ : ∀ x ∈ closedBall (0 : Euc n) 1, 0 < Δ x := by
    intro x hx
    rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with h | h
    · have : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (ha0 x hx) this)
    · have := hsph x (mem_sphere_zero_iff_norm.2 h)
      have e : Δ x = bb x ^ 2 := by simp only [hΔdef, h]; ring
      rw [e]
      positivity
  set U : Set (Euc n) := {x | 0 < Δ x} ∩ {x | u x ≠ 0} with hUdef
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const hΔc.continuous).inter
      (isOpen_ne_fun huc.continuous continuous_const)
  have hr : ContDiffOn ℝ 1 r U := by
    refine contDiffOn_id.add (ContDiffOn.smul (ContDiffOn.div ?_ hac.contDiffOn ?_) huc.contDiffOn)
    · exact hbc.neg.contDiffOn.add (hΔc.contDiffOn.sqrt fun x hx => (hx.1 : 0 < Δ x).ne')
    · intro x hx
      exact pow_ne_zero 2 (norm_ne_zero_iff.2 hx.2)
  refine no_retraction hn r U hUo (fun x hx => ⟨hΔ x hx, hne x hx⟩) hr ?_ ?_
  · intro x hx
    have ha := ha0 x hx
    have hs : Real.sqrt (Δ x) ^ 2 = bb x ^ 2 + a x * (1 - ‖x‖ ^ 2) := Real.sq_sqrt (hΔ x hx).le
    set s := Real.sqrt (Δ x) with hsdef
    set τ := (-(bb x) + s) / a x with hτ
    have hτa : τ * a x = -(bb x) + s := div_mul_cancel₀ _ ha.ne'
    have e : ‖r x‖ ^ 2 = 1 := by
      have e0 : r x = x + τ • u x := rfl
      rw [e0, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      show ‖x‖ ^ 2 + 2 * (τ * bb x) + τ ^ 2 * a x = 1
      apply mul_right_cancel₀ ha.ne'
      linear_combination (τ * a x + bb x + s) * hτa + hs
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by rw [e, one_pow])
  · intro x hx
    have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
    have hb := hsph x hx
    have e : Real.sqrt (Δ x) = bb x := by
      have : Δ x = bb x ^ 2 := by simp only [hΔdef, hx1]; ring
      rw [this, Real.sqrt_sq hb.le]
    show x + ((-(bb x) + Real.sqrt (Δ x)) / a x) • u x = x
    rw [e, neg_add_cancel, zero_div, zero_smul, add_zero]

end ImplicitAtlas.Impl.Full.MC.SameDimensionOpen
end
