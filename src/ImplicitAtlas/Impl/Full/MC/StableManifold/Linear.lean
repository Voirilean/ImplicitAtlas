import ImplicitAtlas.Impl.Full.MC.StableManifold.Model

/-!
# Linear algebra for the stable manifold theorem

Simultaneous diagonalization of an inner product and an invertible symmetric operator, the
negative index of a diagonal form, and the decay criterion given by a continuous family of forms
which is positive definite at the base point.
-/

noncomputable section
open scoped Topology
open Set Filter

set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.MC.StableManifold

/-! ### Linear algebra -/

/-- Simultaneous diagonalization of an inner product and an invertible symmetric operator. -/
theorem exists_eigenframe {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hsymm : ∀ v w, g v w = g w v) (hpos : ∀ v, v ≠ 0 → 0 < g v v)
    (A : E →ₗ[ℝ] E) (hA : ∀ v w, g (A v) w = g v (A w)) (hinj : Function.Injective A) :
    ∃ (k m : ℕ) (a : Fin k → ℝ) (b : Fin m → ℝ) (L : Ph k m ≃ₗ[ℝ] E),
      (∀ i, 0 < a i) ∧ (∀ j, 0 < b j) ∧
      (∀ z : Ph k m, A (L z) = L (fun i => -(a i) * z.1 i, fun j => b j * z.2 j)) ∧
      (∀ z z' : Ph k m, g (L z) (L z') = ∑ i, z.1 i * z'.1 i + ∑ j, z.2 j * z'.2 j) := by
  letI core : InnerProductSpace.Core ℝ E :=
    { inner := fun v w => g v w
      conj_symm := fun v w => by
        simp only [conj_trivial]
        exact hsymm w v
      nonneg_re := fun v => by
        rcases eq_or_ne v 0 with h | h
        · simp [h]
        · exact (hpos v h).le
      add_left := fun u v w => by simp
      smul_left := fun u v r => by simp
      definite := fun v h => by
        by_contra hv
        exact (hpos v hv).ne' h }
  letI : NormedAddCommGroup E := core.toNormedAddCommGroup
  letI : InnerProductSpace ℝ E := InnerProductSpace.ofCore core
  have hin : ∀ v w : E, inner v w = g v w := fun _ _ => rfl
  have hsym : A.IsSymmetric := fun v w => hA v w
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℝ E = n := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : OrthonormalBasis (Fin n) ℝ E, e = hsym.eigenvectorBasis hn := ⟨_, rfl⟩
  obtain ⟨ev, hev⟩ : ∃ ev : Fin n → ℝ, ev = hsym.eigenvalues hn := ⟨_, rfl⟩
  have hAe : ∀ i, A (e i) = ev i • e i := fun i => by
    rw [he, hev]
    exact hsym.apply_eigenvectorBasis hn i
  have hev0 : ∀ i, ev i ≠ 0 := fun i h => by
    have h1 : A (e i) = A 0 := by
      rw [hAe, h, zero_smul, map_zero]
    exact e.orthonormal.ne_zero i (hinj h1)
  classical
  obtain ⟨p, hp⟩ : ∃ p : Fin n → Prop, ∀ i, p i ↔ ev i < 0 := ⟨_, fun _ => Iff.rfl⟩
  let σ : Fin (Fintype.card {i // p i}) ⊕ Fin (Fintype.card {i // ¬p i}) ≃ Fin n :=
    (Equiv.sumCongr (Fintype.equivFin {i // p i}).symm
      (Fintype.equivFin {i // ¬p i}).symm).trans (Equiv.sumCompl p)
  let B : Basis (Fin (Fintype.card {i // p i}) ⊕ Fin (Fintype.card {i // ¬p i})) ℝ E :=
    e.toBasis.reindex σ.symm
  have hB : ∀ s, B s = e (σ s) := fun s => by
    simp [B]
  let L : Ph (Fintype.card {i // p i}) (Fintype.card {i // ¬p i}) ≃ₗ[ℝ] E :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).symm.trans B.equivFun.symm
  have hLB : ∀ z : Ph (Fintype.card {i // p i}) (Fintype.card {i // ¬p i}),
      L z = ∑ s, Sum.elim z.1 z.2 s • B s := fun z => by
    show B.equivFun.symm ((LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).symm z) = _
    rw [Basis.equivFun_symm_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rcases s with i | j <;> rfl
  refine ⟨_, _, fun i => -ev (σ (Sum.inl i)), fun j => ev (σ (Sum.inr j)), L, ?_, ?_, ?_, ?_⟩
  · intro i
    have h1 : p (σ (Sum.inl i)) := ((Fintype.equivFin {i // p i}).symm i).2
    exact neg_pos.mpr ((hp _).mp h1)
  · intro j
    have h1 : ¬p (σ (Sum.inr j)) := ((Fintype.equivFin {i // ¬p i}).symm j).2
    exact lt_of_le_of_ne (not_lt.mp fun h => h1 ((hp _).mpr h)) (hev0 _).symm
  · intro z
    rw [hLB, hLB, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, hB, hAe, smul_smul]
    congr 1
    rcases s with i | j
    · simp only [Sum.elim_inl, neg_neg]
      ring
    · simp only [Sum.elim_inr]
      ring
  · intro z z'
    have horth : ∀ s t, g (B s) (B t) = if s = t then 1 else 0 := by
      intro s t
      rw [hB, hB, ← hin, orthonormal_iff_ite.mp e.orthonormal]
      simp only [σ.injective.eq_iff]
    have h1 : g (L z) (L z') = ∑ s, Sum.elim z.1 z.2 s * Sum.elim z'.1 z'.2 s := by
      simp only [hLB, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, horth,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [h1, Fintype.sum_sum_type]
    rfl

/-- The negative dimensions of a diagonal form. -/
theorem isGreatest_negative {E : Type} [AddCommGroup E] [Module ℝ E]
    (H : E → E → ℝ) (k m : ℕ) (a : Fin k → ℝ) (b : Fin m → ℝ) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (L : Ph k m ≃ₗ[ℝ] E)
    (hH : ∀ z : Ph k m, H (L z) (L z) =
      -(∑ i, a i * z.1 i ^ 2) + ∑ j, b j * z.2 j ^ 2) :
    IsGreatest {d | ∃ W : Submodule ℝ E, Module.finrank ℝ W = d ∧
      ∀ v ∈ W, v ≠ 0 → H v v < 0} k := by
  have hinl : Function.Injective (L.toLinearMap.comp (LinearMap.inl ℝ (Fin k → ℝ) (Fin m → ℝ))) :=
    L.injective.comp LinearMap.inl_injective
  constructor
  · refine ⟨LinearMap.range (L.toLinearMap.comp (LinearMap.inl ℝ (Fin k → ℝ) (Fin m → ℝ))),
      ?_, ?_⟩
    · rw [LinearMap.finrank_range_of_inj hinl, Module.finrank_fin_fun]
    · rintro _ ⟨x, rfl⟩ hv
      have hx : x ≠ 0 := by
        rintro rfl
        exact hv (map_zero _)
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
      change H (L (x, 0)) (L (x, 0)) < 0
      rw [hH]
      have h1 : 0 < ∑ i, a i * x i ^ 2 :=
        Finset.sum_pos' (fun j _ => mul_nonneg (ha j).le (sq_nonneg _))
          ⟨i, Finset.mem_univ i, mul_pos (ha i) (by positivity)⟩
      have h2 : ∑ j, b j * (0 : Fin m → ℝ) j ^ 2 = 0 :=
        Finset.sum_eq_zero fun j _ => by simp
      change -(∑ i, a i * x i ^ 2) + ∑ j, b j * (0 : Fin m → ℝ) j ^ 2 < 0
      rw [h2]
      linarith
  · rintro d ⟨W, rfl, hW⟩
    let T : W →ₗ[ℝ] (Fin k → ℝ) :=
      (LinearMap.fst ℝ (Fin k → ℝ) (Fin m → ℝ)).comp (L.symm.toLinearMap.comp W.subtype)
    have hT : Function.Injective T := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      by_contra hne
      have hv0 : (v : E) ≠ 0 := fun h => hne (Subtype.ext h)
      have h1 := hW v v.2 hv0
      have h2 := hH (L.symm v)
      rw [L.apply_symm_apply] at h2
      have h3 : (L.symm (v : E)).1 = 0 := hv
      rw [h2, h3] at h1
      have h4 : ∑ i, a i * (0 : Fin k → ℝ) i ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by simp
      have h5 : 0 ≤ ∑ j, b j * (L.symm (v : E)).2 j ^ 2 :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hb j).le (sq_nonneg _)
      rw [h4] at h1
      linarith
    have := LinearMap.finrank_le_finrank_of_injective hT
    rwa [Module.finrank_fin_fun] at this

/-- A continuous family of forms which is positive definite at the base point detects decay. -/
theorem tendsto_quadratic {P N : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [TopologicalSpace N] (G : N → P →ₗ[ℝ] P →ₗ[ℝ] ℝ) (u0 : N)
    (hc : ∀ v w, ContinuousAt (fun u => G u v w) u0) (hpos : ∀ v, v ≠ 0 → 0 < G u0 v v)
    (u : ℝ → N) (ℓ : ℝ → P) (hu : Tendsto u atTop (𝓝 u0)) :
    Tendsto (fun t => G (u t) (ℓ t) (ℓ t)) atTop (𝓝 0) ↔ Tendsto ℓ atTop (𝓝 0) := by
  let e := Module.finBasis ℝ P
  let x : Fin (Module.finrank ℝ P) → (P →L[ℝ] ℝ) := fun i =>
    LinearMap.toContinuousLinearMap (e.coord i)
  obtain ⟨H, hHdef⟩ : ∃ H : N → P →L[ℝ] P →L[ℝ] ℝ,
      H = fun u => ∑ i, ∑ j, G u (e i) (e j) • (x i).smulRight (x j) := ⟨_, rfl⟩
  have hHG : ∀ u v w, H u v w = G u v w := by
    intro u v w
    have h1 : G u v w = ∑ i, ∑ j, e.repr v i * e.repr w j * G u (e i) (e j) := by
      conv_lhs => rw [← e.sum_repr v, ← e.sum_repr w]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h1, hHdef]
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change G u (e i) (e j) * (e.repr v i * e.repr w j) = e.repr v i * e.repr w j * G u (e i) (e j)
    ring
  have hHc : ContinuousAt H u0 := by
    rw [hHdef]
    exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
      (hc (e i) (e j)).tendsto.smul_const _
  have hlim : Tendsto (fun t => H (u t)) atTop (𝓝 (H u0)) := hHc.tendsto.comp hu
  have hcoer : ∃ c > (0 : ℝ), ∀ v : P, c * ‖v‖ ^ 2 ≤ H u0 v v := by
    rcases em (∀ v : P, v = 0) with htriv | htriv
    · refine ⟨1, one_pos, fun v => ?_⟩
      rw [htriv v]
      simp
    push_neg at htriv
    obtain ⟨v0, hv0⟩ := htriv
    haveI : ProperSpace P := FiniteDimensional.proper ℝ P
    have hne : (Metric.sphere (0 : P) 1).Nonempty := by
      refine ⟨‖v0‖⁻¹ • v0, ?_⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
    have hcont : Continuous fun v : P => H u0 v v := (H u0).continuous.clm_apply continuous_id
    obtain ⟨vm, hvm, hmin⟩ := (isCompact_sphere (0 : P) 1).exists_isMinOn hne hcont.continuousOn
    have hvm0 : vm ≠ 0 := by
      intro h
      rw [mem_sphere_zero_iff_norm, h, norm_zero] at hvm
      exact zero_ne_one hvm
    refine ⟨H u0 vm vm, by rw [hHG]; exact hpos _ hvm0, fun v => ?_⟩
    rcases eq_or_ne v 0 with h | h
    · simp [h]
    have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr h
    have hs : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : P) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    have h1 := hmin hs
    simp only [mem_setOf_eq, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖v‖)
    have e1 : ‖v‖⁻¹ * (‖v‖⁻¹ * H u0 v v) * ‖v‖ ^ 2 = H u0 v v := by
      have e2 : ‖v‖⁻¹ * (‖v‖⁻¹ * H u0 v v) * ‖v‖ ^ 2 = (‖v‖⁻¹ * ‖v‖) ^ 2 * H u0 v v := by ring
      rw [e2, inv_mul_cancel₀ hn, one_pow, one_mul]
    rw [e1] at h2
    exact h2
  obtain ⟨c, hcpos, hcv⟩ := hcoer
  have hnear : ∀ᶠ t in atTop, ‖H (u t) - H u0‖ < c / 2 := by
    have h2 := hlim (Metric.ball_mem_nhds (α := P →L[ℝ] P →L[ℝ] ℝ) (H u0) (half_pos hcpos))
    refine Filter.Eventually.mono h2 fun t ht => ?_
    exact (mem_ball_iff_norm (E := P →L[ℝ] P →L[ℝ] ℝ)).mp ht
  have hbound : ∀ᶠ t in atTop, ∀ v : P, c / 2 * ‖v‖ ^ 2 ≤ H (u t) v v ∧
      |H (u t) v v| ≤ (‖H u0‖ + c / 2) * ‖v‖ ^ 2 := by
    filter_upwards [hnear] with t ht v
    have h1 : ‖(H (u t) - H u0) v v‖ ≤ c / 2 * ‖v‖ ^ 2 := by
      refine le_trans ((H (u t) - H u0).le_opNorm₂ v v) ?_
      rw [mul_assoc, ← pow_two]
      exact mul_le_mul_of_nonneg_right ht.le (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_le] at h1
    simp only [ContinuousLinearMap.sub_apply] at h1
    have h2 := hcv v
    have h3 : ‖H u0 v v‖ ≤ ‖H u0‖ * ‖v‖ ^ 2 := by
      have := (H u0).le_opNorm₂ v v
      rwa [mul_assoc, ← pow_two] at this
    rw [Real.norm_eq_abs, abs_le] at h3
    constructor
    · linarith [h1.1]
    · rw [abs_le]
      constructor <;> nlinarith [h1.1, h1.2, h3.1, h3.2]
  have heq : (fun t => G (u t) (ℓ t) (ℓ t)) = fun t => H (u t) (ℓ t) (ℓ t) :=
    funext fun t => (hHG _ _ _).symm
  rw [heq]
  constructor
  · intro h
    have h1 : Tendsto (fun t => ‖ℓ t‖ ^ 2) atTop (𝓝 0) := by
      have h2 : Tendsto (fun t => 2 / c * H (u t) (ℓ t) (ℓ t)) atTop (𝓝 0) := by
        simpa using h.const_mul (2 / c)
      refine squeeze_zero' (Eventually.of_forall fun t => sq_nonneg _) ?_ h2
      filter_upwards [hbound] with t ht
      have h3 := mul_le_mul_of_nonneg_left (ht (ℓ t)).1 (div_nonneg zero_le_two hcpos.le)
      have e1 : 2 / c * (c / 2 * ‖ℓ t‖ ^ 2) = ‖ℓ t‖ ^ 2 := by
        have e2 : 2 / c * (c / 2) = 1 := by
          rw [div_mul_div_comm, mul_comm, div_self (mul_ne_zero hcpos.ne' two_ne_zero)]
        rw [← mul_assoc, e2, one_mul]
      rwa [e1] at h3
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at h2
    refine h2.congr fun t => ?_
    exact Real.sqrt_sq (norm_nonneg _)
  · intro h
    have h1 : Tendsto (fun t => (‖H u0‖ + c / 2) * ‖ℓ t‖ ^ 2) atTop (𝓝 0) := by
      simpa using ((h.norm.pow 2).const_mul (‖H u0‖ + c / 2))
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hbound] with t ht
    exact (ht (ℓ t)).2

end ImplicitAtlas.Impl.Full.MC.StableManifold
end
