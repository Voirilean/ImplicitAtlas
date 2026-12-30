import ImplicitAtlas.Specs.Full.AN.NeckDecay

/-!
# Uniform Nonlinearity Bounds for `ConnectingCylinderData`

Derives uniform small-ball Lipschitz and Taylor bounds for `A(t, 0, v)` and `Q(t, 0, v)`
on `ℝ × B(0, ε₀)` for an arbitrary real normed space `V` (without `[FiniteDimensional ℝ V]`
or `[CompleteSpace V]`), using compactness of `[0, 1] × {0} ⊆ ℝ × V`, `1`-periodicity in `t`,
and the vanishing conditions `A(t, 0, 0) = 0`, `Q(t, 0, 0) = 0`, `D_v Q(t, 0, 0) = 0`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylL2

open MeasureTheory Filter Topology Set
open ImplicitAtlas.Full

section Nonlinearity

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
/-- Compactness on `[0, 1] × {0} ⊆ ℝ × V`: any continuous function `F : ℝ × V → E`
is uniformly bounded on `[0, 1] × B(0, r)` for some `r > 0`. -/
lemma exists_bound_Icc_ball_of_continuous {E : Type*} [SeminormedAddCommGroup E]
    {F : ℝ × V → E} (hF : Continuous F) :
    ∃ r : ℝ, 0 < r ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : V, ‖v‖ < r → ‖F (t, v)‖ ≤ M := by
  have hloc : ∀ t ∈ Icc (0 : ℝ) 1,
      ∃ r : ℝ, 0 < r ∧ ∃ M : ℝ, 0 ≤ M ∧
        ∀ t' : ℝ, ∀ v : V, |t' - t| < r → ‖v‖ < r → ‖F (t', v)‖ ≤ M := by
    intro t _
    have hcont : ContinuousAt F (t, (0 : V)) := hF.continuousAt
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨r, hr, hball⟩ := hcont 1 zero_lt_one
    refine ⟨r, hr, ‖F (t, 0)‖ + 1, by positivity, ?_⟩
    intro t' v ht' hv
    have hdist : dist (t', v) (t, (0 : V)) < r := by
      rw [Prod.dist_eq, Real.dist_eq, dist_zero_right]
      exact max_lt ht' hv
    have h1 := hball hdist
    rw [dist_eq_norm] at h1
    have h2 := norm_sub_norm_le (F (t', v)) (F (t, 0))
    linarith only [h1, h2]
  choose r hr M hM hbound using hloc
  have hcover : Icc (0 : ℝ) 1 ⊆ ⋃ t : Icc (0 : ℝ) 1, Metric.ball t.1 (r t.1 t.2) := by
    intro t ht
    exact mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hr t ht)⟩
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : Icc (0 : ℝ) 1 => Metric.ball t.1 (r t.1 t.2))
    (fun _ => Metric.isOpen_ball) hcover
  have hs_ne : s.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have := hs h0
    simp [hempty] at this
  let r₀ : ℝ := s.inf' hs_ne (fun t => r t.1 t.2)
  let M₀ : ℝ := s.sup' hs_ne (fun t => M t.1 t.2)
  have hr₀ : 0 < r₀ := (Finset.lt_inf'_iff hs_ne).mpr fun t _ => hr t.1 t.2
  have hM₀ : 0 ≤ M₀ := by
    obtain ⟨t₀, ht₀⟩ := hs_ne
    exact le_trans (hM t₀.1 t₀.2) (Finset.le_sup' (fun t : Icc (0 : ℝ) 1 => M t.1 t.2) ht₀)
  refine ⟨r₀, hr₀, M₀, hM₀, ?_⟩
  intro t ht v hv
  have hmem := hs ht
  simp only [mem_iUnion, exists_prop] at hmem
  obtain ⟨tᵢ, htᵢ_mem, htᵢ_ball⟩ := hmem
  rw [Metric.mem_ball, Real.dist_eq] at htᵢ_ball
  have hv' : ‖v‖ < r tᵢ.1 tᵢ.2 :=
    lt_of_lt_of_le hv (Finset.inf'_le (fun t : Icc (0 : ℝ) 1 => r t.1 t.2) htᵢ_mem)
  have hle : ‖F (t, v)‖ ≤ M tᵢ.1 tᵢ.2 := hbound tᵢ.1 tᵢ.2 t v htᵢ_ball hv'
  exact le_trans hle (Finset.le_sup' (fun t : Icc (0 : ℝ) 1 => M t.1 t.2) htᵢ_mem)

/-- Uniform `1`-periodic shift of `fderiv` in the first coordinate. -/
lemma fderiv_periodic_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × V → E} (hper : ∀ t v, F (t + 1, v) = F (t, v)) (t : ℝ) (v : V) :
    fderiv ℝ F (t + 1, v) = fderiv ℝ F (t, v) := by
  have heq : (fun p : ℝ × V => F (p + (1, 0))) = F := by
    funext ⟨t', v'⟩
    simpa [Prod.mk_add_mk] using hper t' v'
  have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := F) (1, (0 : V)) (x := (t, v))
  rw [heq] at h1
  simpa [Prod.mk_add_mk] using h1.symm

/-- `1`-periodic function on `ℝ × V` satisfies any bound on all `t ∈ ℝ` once it holds on `[0, 1]`. -/
lemma forall_real_of_periodic_Icc {P : ℝ → Prop}
    (hper : ∀ t, P (t + 1) ↔ P t) (hIcc : ∀ t ∈ Icc (0 : ℝ) 1, P t) :
    ∀ t : ℝ, P t := by
  have hadd_int : ∀ (n : ℤ) (t : ℝ), P (t + n) ↔ P t := by
    intro n
    induction n using Int.induction_on with
    | hz => intro t; simp
    | hp n ih =>
      intro t
      have : t + ((n : ℤ) + 1 : ℤ) = (t + (n : ℤ)) + 1 := by push_cast; ring
      rw [this, hper, ih]
    | hn n ih =>
      intro t
      have h1 : t + (-(n : ℤ) - 1 : ℤ) + 1 = t + (-(n : ℤ) : ℤ) := by push_cast; ring
      rw [← hper (t + (-(n : ℤ) - 1 : ℤ)), h1, ih]
  intro t
  let t₀ : ℝ := t - ⌊t⌋
  have ht₀ : t₀ ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hEq : t₀ + (⌊t⌋ : ℤ) = t := by simp [t₀]
  rw [← hEq, hadd_int]
  exact hIcc t₀ ht₀

/-- Mean value bound along the fiber segment `u ↦ (t, u • v)` for `‖v‖ < r`. -/
lemma norm_sub_zero_le_of_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × V → E} (hF : ContDiff ℝ 1 F) {t r M : ℝ}
    (hbound : ∀ w : V, ‖w‖ < r → ‖fderiv ℝ F (t, w)‖ ≤ M)
    {v : V} (hv : ‖v‖ < r) :
    ‖F (t, v) - F (t, 0)‖ ≤ M * ‖v‖ := by
  let γ : ℝ → E := fun u => F (t, u • v)
  have hderiv : ∀ u ∈ Icc (0 : ℝ) 1,
      HasDerivAt γ (fderiv ℝ F (t, u • v) (0, v)) u := by
    intro u _
    have h1 : HasFDerivAt F (fderiv ℝ F (t, u • v)) (t, u • v) :=
      (hF.differentiable le_rfl (t, u • v)).hasFDerivAt
    have h2 : HasDerivAt (fun x : ℝ => (t, x • v)) (0, v) u := by
      have hsm : HasDerivAt (fun x : ℝ => x • v) ((1 : ℝ) • v) u :=
        (hasDerivAt_id u).smul_const v
      simpa using (hasDerivAt_const u t).prod hsm
    exact h1.comp_hasDerivAt u h2
  have hnorm_deriv : ∀ u ∈ Ico (0 : ℝ) 1, ‖fderiv ℝ F (t, u • v) (0, v)‖ ≤ M * ‖v‖ := by
    intro u hu
    have hu_norm : ‖u • v‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg hu.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v) hu.2.le) hv
    have hle1 : ‖fderiv ℝ F (t, u • v) (0, v)‖ ≤ ‖fderiv ℝ F (t, u • v)‖ * ‖((0 : ℝ), v)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have hpair : ‖((0 : ℝ), v)‖ = ‖v‖ := by simp [Prod.norm_def]
    rw [hpair] at hle1
    exact le_trans hle1 (mul_le_mul_of_nonneg_right (hbound (u • v) hu_norm) (norm_nonneg v))
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Icc (0 : ℝ) 1) (f := γ) (f' := fun u => fderiv ℝ F (t, u • v) (0, v)) (C := M * ‖v‖)
    (fun u hu => (hderiv u hu).hasDerivWithinAt)
    (fun u hu => by
      dsimp only
      rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · have hle1 : ‖fderiv ℝ F (t, (1 : ℝ) • v) (0, v)‖ ≤
            ‖fderiv ℝ F (t, (1 : ℝ) • v)‖ * ‖((0 : ℝ), v)‖ := ContinuousLinearMap.le_opNorm _ _
        have hpair : ‖((0 : ℝ), v)‖ = ‖v‖ := by simp [Prod.norm_def]
        rw [hpair, one_smul] at hle1
        rw [one_smul]
        exact le_trans hle1 (mul_le_mul_of_nonneg_right (hbound v hv) (norm_nonneg v))
      · exact hnorm_deriv u ⟨hu.1, hlt⟩)
    (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hsub : ‖(1 : ℝ) - 0‖ = 1 := by simp
  simpa [γ, hsub] using hmvt

/-- Uniform small-ball bounds for `A` and `Q` from `ConnectingCylinderData A Q`.
Works in any real normed space `V` without finite-dimensionality or completeness. -/
theorem exists_uniform_AQ_bounds
    {A : ℝ → ℝ → V → (V →L[ℝ] V)} {Q : ℝ → ℝ → V → V}
    (hAQ : AN.ConnectingCylinderData A Q) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ K : ℝ, 1 ≤ K ∧
      ∀ t : ℝ, ∀ v : V, ‖v‖ < ε₀ →
        ‖A t 0 v‖ ≤ K * ‖v‖ ∧
        ‖fderiv ℝ (fun p : ℝ × V => A p.1 0 p.2) (t, v) (1, 0)‖ ≤ K * ‖v‖ ∧
        (∀ w : V, ‖fderiv ℝ (fun p : ℝ × V => A p.1 0 p.2) (t, v) (0, w)‖ ≤ K * ‖w‖) ∧
        ‖Q t 0 v‖ ≤ K * ‖v‖ ^ 2 ∧
        (∀ w : V, ‖fderiv ℝ (fun p : ℝ × V => Q p.1 0 p.2) (t, v) (0, w)‖ ≤ K * ‖v‖ * ‖w‖) := by
  rcases hAQ with ⟨hA_cd, hQ_cd, hA_per, hQ_per, hA0, hQ0, hQd0, _, _⟩
  let A₀ : ℝ × V → (V →L[ℝ] V) := fun p => A p.1 0 p.2
  let Q₀ : ℝ × V → V := fun p => Q p.1 0 p.2
  have hA₀_cd : ContDiff ℝ ⊤ A₀ := by
    have hmap : ContDiff ℝ ⊤ (fun p : ℝ × V => ((p.1, (0 : ℝ)), p.2)) :=
      (contDiff_fst.prod contDiff_const).prod contDiff_snd
    exact hA_cd.comp hmap
  have hQ₀_cd : ContDiff ℝ ⊤ Q₀ := by
    have hmap : ContDiff ℝ ⊤ (fun p : ℝ × V => ((p.1, (0 : ℝ)), p.2)) :=
      (contDiff_fst.prod contDiff_const).prod contDiff_snd
    exact hQ_cd.comp hmap
  have hA₀_d1_cd : ContDiff ℝ ⊤ (fderiv ℝ A₀) := hA₀_cd.fderiv_right (m := ⊤) le_top
  let gA : ℝ × V → (V →L[ℝ] V) := fun p => fderiv ℝ A₀ p (1, 0)
  have hgA_cd : ContDiff ℝ ⊤ gA := hA₀_d1_cd.clm_apply contDiff_const
  have hgA_d1_cont : Continuous (fderiv ℝ gA) := (hgA_cd.fderiv_right (m := 0) le_top).continuous
  have hQ₀_d1_cd : ContDiff ℝ ⊤ (fderiv ℝ Q₀) := hQ₀_cd.fderiv_right (m := ⊤) le_top
  have hQ₀_d2_cont : Continuous (fderiv ℝ (fderiv ℝ Q₀)) :=
    (hQ₀_d1_cd.fderiv_right (m := 0) le_top).continuous
  obtain ⟨r₁, hr₁, M₁, hM₁, hb₁⟩ :=
    exists_bound_Icc_ball_of_continuous (F := fderiv ℝ A₀) hA₀_d1_cd.continuous
  obtain ⟨r₂, hr₂, M₂, hM₂, hb₂⟩ :=
    exists_bound_Icc_ball_of_continuous (F := fderiv ℝ gA) hgA_d1_cont
  obtain ⟨r₃, hr₃, M₃, hM₃, hb₃⟩ :=
    exists_bound_Icc_ball_of_continuous (F := fderiv ℝ (fderiv ℝ Q₀)) hQ₀_d2_cont
  let ε₀ : ℝ := min r₁ (min r₂ r₃)
  let K : ℝ := max 1 (max M₁ (max M₂ M₃))
  have hε₀ : 0 < ε₀ := lt_min hr₁ (lt_min hr₂ hr₃)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK0 : 0 ≤ K := le_trans zero_le_one hK1
  have hM₁_le : M₁ ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM₂_le : M₂ ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hM₃_le : M₃ ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hA₀_per : ∀ t v, A₀ (t + 1, v) = A₀ (t, v) := fun t v => by
    change A (t + 1) 0 v = A t 0 v; rw [hA_per]
  have hQ₀_per : ∀ t v, Q₀ (t + 1, v) = Q₀ (t, v) := fun t v => by
    change Q (t + 1) 0 v = Q t 0 v; rw [hQ_per]
  have hA₀_d1_per : ∀ t v, fderiv ℝ A₀ (t + 1, v) = fderiv ℝ A₀ (t, v) :=
    fderiv_periodic_fst hA₀_per
  have hQ₀_d1_per : ∀ t v, fderiv ℝ Q₀ (t + 1, v) = fderiv ℝ Q₀ (t, v) :=
    fderiv_periodic_fst hQ₀_per
  have hb₁_all : ∀ t : ℝ, ∀ v : V, ‖v‖ < ε₀ → ‖fderiv ℝ A₀ (t, v)‖ ≤ K := by
    apply forall_real_of_periodic_Icc (P := fun t => ∀ v : V, ‖v‖ < ε₀ → ‖fderiv ℝ A₀ (t, v)‖ ≤ K)
    · intro t; constructor <;> intro h v hv <;> [rw [← hA₀_d1_per]; rw [hA₀_d1_per]] <;> exact h v hv
    · intro t ht v hv
      exact le_trans (hb₁ t ht v (lt_of_lt_of_le hv (min_le_left _ _))) hM₁_le
  have hb₂_all : ∀ t : ℝ, ∀ v : V, ‖v‖ < ε₀ → ‖fderiv ℝ gA (t, v)‖ ≤ K := by
    apply forall_real_of_periodic_Icc
      (P := fun t => ∀ v : V, ‖v‖ < ε₀ → ‖fderiv ℝ gA (t, v)‖ ≤ K)
    · intro t
      have hgA_per : ∀ t' v', gA (t' + 1, v') = gA (t', v') := fun t' v' => by
        dsimp only [gA]; rw [hA₀_d1_per]
      have hper2 : ∀ v, fderiv ℝ gA (t + 1, v) = fderiv ℝ gA (t, v) :=
        fun v => fderiv_periodic_fst hgA_per t v
      constructor <;> intro h v hv <;> [rw [← hper2]; rw [hper2]] <;> exact h v hv
    · intro t ht v hv
      exact le_trans (hb₂ t ht v (lt_of_lt_of_le hv (le_trans (min_le_right _ _) (min_le_left _ _)))) hM₂_le
  have hb₃_all : ∀ t : ℝ, ∀ v : V, ‖v‖ < ε₀ → ‖fderiv ℝ (fderiv ℝ Q₀) (t, v)‖ ≤ K := by
    apply forall_real_of_periodic_Icc
      (P := fun t => ∀ v : V, ‖v‖ < ε₀ → ‖fderiv ℝ (fderiv ℝ Q₀) (t, v)‖ ≤ K)
    · intro t
      have hper2 : ∀ v, fderiv ℝ (fderiv ℝ Q₀) (t + 1, v) = fderiv ℝ (fderiv ℝ Q₀) (t, v) :=
        fun v => fderiv_periodic_fst hQ₀_d1_per t v
      constructor <;> intro h v hv <;> [rw [← hper2]; rw [hper2]] <;> exact h v hv
    · intro t ht v hv
      exact le_trans (hb₃ t ht v (lt_of_lt_of_le hv (le_trans (min_le_right _ _) (min_le_right _ _)))) hM₃_le
  refine ⟨ε₀, hε₀, K, hK1, ?_⟩
  intro t v hv
  have h1 : ‖A t 0 v‖ ≤ K * ‖v‖ := by
    have h := norm_sub_zero_le_of_fderiv_le (hA₀_cd.of_le le_top) (hb₁_all t) hv
    simpa [A₀, hA0 t 0] using h
  have hA_t0 : fderiv ℝ A₀ (t, 0) (1, 0) = 0 := by
    have hzero : (fun u : ℝ => A₀ (u, (0 : V))) = fun _ => 0 := by
      funext u; exact hA0 u 0
    have hpair : HasDerivAt (fun u : ℝ => (u, (0 : V))) ((1 : ℝ), (0 : V)) t :=
      (hasDerivAt_id t).prod (hasDerivAt_const t (0 : V))
    have hd1 : HasDerivAt (fun u : ℝ => A₀ (u, (0 : V))) (fderiv ℝ A₀ (t, (0 : V)) ((1 : ℝ), (0 : V))) t := by
      have h := ((hA₀_cd.differentiable le_top (t, (0 : V))).hasFDerivAt).comp_hasDerivAt t hpair
      exact h
    have hd2 : HasDerivAt (fun u : ℝ => A₀ (u, (0 : V))) 0 t := by
      rw [hzero]; exact hasDerivAt_const t 0
    exact hd1.unique hd2
  have h2 : ‖fderiv ℝ A₀ (t, v) (1, 0)‖ ≤ K * ‖v‖ := by
    have hsub := norm_sub_zero_le_of_fderiv_le (hgA_cd.of_le le_top) (hb₂_all t) hv
    simpa [gA, hA_t0] using hsub
  have h3 : ∀ w : V, ‖fderiv ℝ A₀ (t, v) (0, w)‖ ≤ K * ‖w‖ := by
    intro w
    have heval : ‖fderiv ℝ A₀ (t, v) (0, w)‖ ≤ ‖fderiv ℝ A₀ (t, v)‖ * ‖((0 : ℝ), w)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have hpair : ‖((0 : ℝ), w)‖ = ‖w‖ := by simp [Prod.norm_def]
    rw [hpair] at heval
    exact le_trans heval (mul_le_mul_of_nonneg_right (hb₁_all t v hv) (norm_nonneg w))
  have hQ_v0 : ∀ w : V, fderiv ℝ Q₀ (t, 0) (0, w) = 0 := by
    intro w
    have hcomp : HasFDerivAt (fun x : V => Q₀ (t, x))
        ((fderiv ℝ Q₀ (t, 0)).comp (ContinuousLinearMap.inr ℝ ℝ V)) 0 :=
      ((hQ₀_cd.differentiable le_top (t, 0)).hasFDerivAt).comp 0
        ((hasFDerivAt_const t (0 : V)).prod (hasFDerivAt_id (0 : V)))
    have hfd : fderiv ℝ (Q t 0) 0 = (fderiv ℝ Q₀ (t, 0)).comp (ContinuousLinearMap.inr ℝ ℝ V) :=
      hcomp.fderiv
    have hev := congr_arg (fun L : V →L[ℝ] V => L w) hfd
    simp only [hQd0 t 0, ContinuousLinearMap.zero_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply] at hev
    exact hev.symm
  have h5 : ∀ w : V, ‖fderiv ℝ Q₀ (t, v) (0, w)‖ ≤ K * ‖v‖ * ‖w‖ := by
    intro w
    have hsub := norm_sub_zero_le_of_fderiv_le (hQ₀_d1_cd.of_le le_top) (hb₃_all t) hv
    have heval : ‖fderiv ℝ Q₀ (t, v) (0, w) - fderiv ℝ Q₀ (t, 0) (0, w)‖ ≤
        ‖fderiv ℝ Q₀ (t, v) - fderiv ℝ Q₀ (t, 0)‖ * ‖((0 : ℝ), w)‖ :=
      ContinuousLinearMap.le_opNorm (fderiv ℝ Q₀ (t, v) - fderiv ℝ Q₀ (t, 0)) (0, w)
    have hpair : ‖((0 : ℝ), w)‖ = ‖w‖ := by simp [Prod.norm_def]
    rw [hQ_v0 w, sub_zero, hpair] at heval
    exact le_trans heval (mul_le_mul_of_nonneg_right hsub (norm_nonneg w))
  have h4 : ‖Q t 0 v‖ ≤ K * ‖v‖ ^ 2 := by
    let γ : ℝ → V := fun u => Q₀ (t, u • v)
    have hderiv : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt γ (fderiv ℝ Q₀ (t, u • v) (0, v)) u := by
      intro u _
      have h1 : HasFDerivAt Q₀ (fderiv ℝ Q₀ (t, u • v)) (t, u • v) :=
        (hQ₀_cd.differentiable le_top (t, u • v)).hasFDerivAt
      have h2 : HasDerivAt (fun x : ℝ => (t, x • v)) (0, v) u := by
        have hsm : HasDerivAt (fun x : ℝ => x • v) ((1 : ℝ) • v) u :=
          (hasDerivAt_id u).smul_const v
        simpa using (hasDerivAt_const u t).prod hsm
      exact h1.comp_hasDerivAt u h2
    have hbd : ∀ u ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ Q₀ (t, u • v) (0, v)‖ ≤ K * ‖v‖ ^ 2 := by
      intro u hu
      have huv : ‖u • v‖ < ε₀ := by
        rw [norm_smul, Real.norm_of_nonneg hu.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v) hu.2) hv
      have hsub := norm_sub_zero_le_of_fderiv_le (hQ₀_d1_cd.of_le le_top) (hb₃_all t) huv
      have heval : ‖fderiv ℝ Q₀ (t, u • v) (0, v) - fderiv ℝ Q₀ (t, 0) (0, v)‖ ≤
          ‖fderiv ℝ Q₀ (t, u • v) - fderiv ℝ Q₀ (t, 0)‖ * ‖((0 : ℝ), v)‖ :=
        ContinuousLinearMap.le_opNorm (fderiv ℝ Q₀ (t, u • v) - fderiv ℝ Q₀ (t, 0)) (0, v)
      have hpair : ‖((0 : ℝ), v)‖ = ‖v‖ := by simp [Prod.norm_def]
      rw [hQ_v0 v, sub_zero, hpair] at heval
      have hnorm_uv : ‖u • v‖ ≤ ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg hu.1]
        exact mul_le_of_le_one_left (norm_nonneg v) hu.2
      calc ‖fderiv ℝ Q₀ (t, u • v) (0, v)‖
          ≤ ‖fderiv ℝ Q₀ (t, u • v) - fderiv ℝ Q₀ (t, 0)‖ * ‖v‖ := heval
        _ ≤ (K * ‖u • v‖) * ‖v‖ := mul_le_mul_of_nonneg_right hsub (norm_nonneg v)
        _ ≤ (K * ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_uv hK0) (norm_nonneg v)
        _ = K * ‖v‖ ^ 2 := by ring
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Icc (0 : ℝ) 1) (f := γ) (f' := fun u => fderiv ℝ Q₀ (t, u • v) (0, v))
      (C := K * ‖v‖ ^ 2)
      (fun u hu => (hderiv u hu).hasDerivWithinAt)
      hbd (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    have hsub : ‖(1 : ℝ) - 0‖ = 1 := by simp
    simpa [γ, Q₀, hQ0 t 0, hsub] using hmvt
  exact ⟨h1, h2, h3, h4, h5⟩

end Nonlinearity

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylL2
