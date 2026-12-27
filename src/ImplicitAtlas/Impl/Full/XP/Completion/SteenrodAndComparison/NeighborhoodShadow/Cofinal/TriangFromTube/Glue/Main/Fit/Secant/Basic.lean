import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Secant.Kuhn

/-!
# Secant Map Embedding Preservation on a Closed Affine Simplex

Let `v : Fin (n + 1) → VFC.Rn n` be affinely independent, and let `F : VFC.Rn n → VFC.Rn N`
be injective and smooth on `closedAffineSimplex v` with injective differential `fderiv ℝ F x`
at every point `x ∈ closedAffineSimplex v`. For every `ε > 0`, we construct a triangulation
`T : Tri ↥(closedAffineSimplex v)` (the Kuhn / Freudenthal uniform `m`-subdivision for
sufficiently large `m`) and vertex values `c i := F (kuhnVert v i)` such that the piecewise-linear
secant map `x ↦ ∑ i, lam T x i • c i` uniformly `ε`-approximates `F` and is injective.

## Literature alignment
* Munkres, *Elementary Differential Topology*, §9 (Lemma 9.4 / Theorem 9.6: secant maps on
  sufficiently fine triangulations of bounded fullness approximate smooth embeddings and remain
  embeddings).
-/

open scoped BigOperators Manifold ContDiff Topology TensorProduct Classical
open Metric Finset Set
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Local
  (baryMap closedAffineSimplex)

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Secant

/-- If `[0, 1]` is covered by finitely many closed sets `C a` (`a ∈ I`) and a continuous function
`f : ℝ → E` is `M`-Lipschitz on each `C a ∩ [0, 1]`, then `‖f 1 - f 0‖ ≤ M`. -/
private lemma norm_sub_le_of_finite_closed_cover {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (I : Finset ι) (C : ι → Set ℝ)
    (hclosed : ∀ a ∈ I, IsClosed (C a))
    (hcov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ a ∈ I, C a)
    (f : ℝ → E) (hcont : ContinuousOn f (Set.Icc 0 1))
    {M : ℝ} (_hM : 0 ≤ M)
    (hlip : ∀ a ∈ I, ∀ s ∈ C a, ∀ t ∈ C a,
      s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 → ‖f t - f s‖ ≤ M * |t - s|) :
    ‖f 1 - f 0‖ ≤ M := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let S : Set ℝ := {t | t ∈ Set.Icc (0 : ℝ) 1 ∧ ‖f t - f 0‖ ≤ (M + δ) * t}
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    simp
  have hS_bdd : BddAbove S := ⟨1, fun t ht => ht.1.2⟩
  have hS_closed : IsClosed S := by
    have hcont_g : ContinuousOn (fun t : ℝ => ‖f t - f 0‖ - (M + δ) * t) (Set.Icc 0 1) :=
      ((hcont.sub continuousOn_const).norm).sub (continuousOn_const.mul continuousOn_id)
    have heq : S = Set.Icc (0 : ℝ) 1 ∩
        (fun t : ℝ => ‖f t - f 0‖ - (M + δ) * t) ⁻¹' Set.Iic 0 := by
      ext t
      simp only [S, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic,
        sub_nonpos]
    rw [heq]
    exact hcont_g.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set t₀ : ℝ := sSup S
  have ht₀S : t₀ ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd
  have ht₀_eq : t₀ = 1 := by
    by_contra hne
    have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀S.1.2 hne
    let I₁ : Finset ι := I.filter fun a => t₀ ∉ C a
    let U₁ : Set ℝ := ⋃ a ∈ I₁, C a
    have hU₁_closed : IsClosed U₁ :=
      isClosed_biUnion_finset fun a ha => hclosed a (Finset.mem_filter.1 ha).1
    have ht₀_not : t₀ ∉ U₁ := by
      intro hmem
      obtain ⟨a, ha, ht₀a⟩ := Set.mem_iUnion₂.1 hmem
      exact (Finset.mem_filter.1 ha).2 ht₀a
    obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.1 hU₁_closed.isOpen_compl t₀ ht₀_not
    set t₁ : ℝ := min 1 (t₀ + r / 2)
    have ht₁_gt : t₀ < t₁ := lt_min ht₀_lt (by linarith)
    have ht₁_mem : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ht₀S.1.1 ht₁_gt.le, min_le_left _ _⟩
    have ht₁_ball : t₁ ∈ Metric.ball t₀ r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 ht₁_gt)]
      have : t₁ ≤ t₀ + r / 2 := min_le_right _ _
      linarith
    have ht₁_notU₁ : t₁ ∉ U₁ := hrsub ht₁_ball
    obtain ⟨a, haI, ht₁a⟩ := Set.mem_iUnion₂.1 (hcov ht₁_mem)
    have ht₀a : t₀ ∈ C a := by
      by_contra hnot
      exact ht₁_notU₁ (Set.mem_iUnion₂.2 ⟨a, Finset.mem_filter.2 ⟨haI, hnot⟩, ht₁a⟩)
    have hstep : ‖f t₁ - f t₀‖ ≤ M * (t₁ - t₀) := by
      have := hlip a haI t₀ ht₀a t₁ ht₁a ht₀S.1 ht₁_mem
      rwa [abs_of_pos (sub_pos.2 ht₁_gt)] at this
    have ht₁S : t₁ ∈ S := by
      refine ⟨ht₁_mem, ?_⟩
      have htri : ‖f t₁ - f 0‖ ≤ ‖f t₁ - f t₀‖ + ‖f t₀ - f 0‖ := by
        have : f t₁ - f 0 = (f t₁ - f t₀) + (f t₀ - f 0) := by abel
        rw [this]
        exact norm_add_le _ _
      have hdt : 0 < t₁ - t₀ := sub_pos.2 ht₁_gt
      nlinarith [ht₀S.2]
    have hle : t₁ ≤ t₀ := le_csSup hS_bdd ht₁S
    linarith
  have h1S : (1 : ℝ) ∈ S := ht₀_eq ▸ ht₀S
  simpa using h1S.2

private lemma isCompact_closedAffineSimplex {n : ℕ} (v : Fin (n + 1) → VFC.Rn n) :
    IsCompact (closedAffineSimplex v) := by
  have hcont : Continuous (baryMap v) := by
    unfold baryMap
    exact continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const
  exact (isCompact_stdSimplex (Fin (n + 1))).image hcont

private lemma convex_closedAffineSimplex {n : ℕ} (v : Fin (n + 1) → VFC.Rn n) :
    Convex ℝ (closedAffineSimplex v) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨w, hw, rfl⟩ := hx
  obtain ⟨w', hw', rfl⟩ := hy
  have hmem : a • w + b • w' ∈ stdSimplex ℝ (Fin (n + 1)) := by
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hw.1 i)) (mul_nonneg hb (hw'.1 i)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hw.2, hw'.2, hab, mul_one]
  refine ⟨a • w + b • w', hmem, ?_⟩
  simp only [baryMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib,
    ← smul_smul, ← Finset.smul_sum]

private lemma vertex_mem_closedAffineSimplex {n : ℕ} (v : Fin (n + 1) → VFC.Rn n)
    (i : Fin (n + 1)) : v i ∈ closedAffineSimplex v := by
  have hs : Pi.single i (1 : ℝ) ∈ stdSimplex ℝ (Fin (n + 1)) := by
    refine ⟨fun k => by by_cases h : k = i <;> simp [Pi.single_apply, h], ?_⟩
    simp
  refine ⟨Pi.single i (1 : ℝ), hs, ?_⟩
  simp [baryMap, Pi.single_apply, Finset.sum_ite_eq']

set_option maxHeartbeats 800000 in
/-- **Secant map embedding preservation on a closed affine simplex.**
See `verify_XT3_TRF_FIT_SECANT`. -/
theorem proved :
    ∀ (n N : ℕ) (v : Fin (n + 1) → VFC.Rn n),
      AffineIndependent ℝ v →
      ∀ (F : VFC.Rn n → VFC.Rn N),
        (∀ x ∈ closedAffineSimplex v, ContDiffAt ℝ ∞ F x) →
        (∀ x ∈ closedAffineSimplex v, Function.Injective (fderiv ℝ F x)) →
        Function.Injective F →
        ∀ ε : ℝ, 0 < ε →
        ∃ (T : Tri ↥(closedAffineSimplex v)) (c : T.V → VFC.Rn N),
          (∀ x : ↥(closedAffineSimplex v),
            dist (∑ i, lam T x i • c i) (F x.1) ≤ ε) ∧
          Function.Injective (fun x : ↥(closedAffineSimplex v) =>
            ∑ i, lam T x i • c i) := by
  intro n N v hv F hF_smooth hF_imm hF_inj ε hε
  -- Handle `n = 0` separately (domain is a subsingleton)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨kuhnTri v hv 1 one_pos, fun p => F (kuhnVert v p), ?_, ?_⟩
    · intro x
      have hEq : ∀ p : KuhnV 0 1, kuhnVert v p = x.1 := fun p => Subsingleton.elim _ _
      simp only [hEq, ← Finset.sum_smul, lam_sum, one_smul, dist_self]
      exact hε.le
    · intro x y _
      exact Subtype.ext (Subsingleton.elim x.1 y.1)
  -- Now `0 < n`. Set `K := closedAffineSimplex v`.
  set K : Set (VFC.Rn n) := closedAffineSimplex v
  have hK_comp : IsCompact K := isCompact_closedAffineSimplex v
  have hK_conv : Convex ℝ K := convex_closedAffineSimplex v
  have hK_ne : K.Nonempty := ⟨v 0, vertex_mem_closedAffineSimplex v 0⟩
  have hF_diff : ∀ x ∈ K, DifferentiableAt ℝ F x := fun x hx =>
    (hF_smooth x hx).differentiableAt (by simp)
  have hF_cont : ContinuousOn F K := fun x hx =>
    (hF_smooth x hx).continuousAt.continuousWithinAt
  have hDF_cont : ContinuousOn (fderiv ℝ F) K := fun x hx =>
    ((hF_smooth x hx).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  -- 1. Uniform anti-Lipschitz lower bound `c > 0` for `fderiv ℝ F` on `K`
  obtain ⟨c, hcpos, hcbound⟩ : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ u : VFC.Rn n,
      c * ‖u‖ ≤ ‖fderiv ℝ F x u‖ := by
    let S : Set (VFC.Rn n) := Metric.sphere (0 : VFC.Rn n) 1
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    have hS_ne : S.Nonempty := by
      refine ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), ?_⟩
      simp [S, EuclideanSpace.norm_single]
    have hKS_comp : IsCompact (K ×ˢ S) := hK_comp.prod hS_comp
    have hKS_ne : (K ×ˢ S).Nonempty := hK_ne.prod hS_ne
    have hcont_ev : ContinuousOn (fun p : VFC.Rn n × VFC.Rn n => ‖fderiv ℝ F p.1 p.2‖) (K ×ˢ S) := by
      have h1 : ContinuousOn (fun p : VFC.Rn n × VFC.Rn n => fderiv ℝ F p.1) (K ×ˢ S) :=
        hDF_cont.comp continuousOn_fst (fun p hp => hp.1)
      have h2 : ContinuousOn (fun p : VFC.Rn n × VFC.Rn n => p.2) (K ×ˢ S) := continuousOn_snd
      exact (h1.clm_apply h2).norm
    obtain ⟨⟨x₀, u₀⟩, hx₀u₀, hmin⟩ := hKS_comp.exists_isMinOn hKS_ne hcont_ev
    have hu₀_norm : ‖u₀‖ = 1 := by simpa [S, Metric.mem_sphere] using hx₀u₀.2
    have hu₀_ne : u₀ ≠ 0 := by intro h; rw [h, norm_zero] at hu₀_norm; norm_num at hu₀_norm
    have hDF_ne : fderiv ℝ F x₀ u₀ ≠ 0 := by
      intro h
      apply hu₀_ne
      exact hF_imm x₀ hx₀u₀.1 (by rw [h, map_zero])
    refine ⟨‖fderiv ℝ F x₀ u₀‖, norm_pos_iff.2 hDF_ne, fun x hx u => ?_⟩
    by_cases hu : u = 0
    · simp [hu]
    · have hunorm : 0 < ‖u‖ := norm_pos_iff.2 hu
      let u' : VFC.Rn n := ‖u‖⁻¹ • u
      have hu'S : u' ∈ S := by
        change dist (‖u‖⁻¹ • u) 0 = 1
        rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hunorm),
          inv_mul_cancel₀ hunorm.ne']
      have hle : ‖fderiv ℝ F x₀ u₀‖ ≤ ‖fderiv ℝ F x u'‖ :=
        isMinOn_iff.1 hmin (x, u') ⟨hx, hu'S⟩
      have heq : ‖fderiv ℝ F x u'‖ = ‖u‖⁻¹ * ‖fderiv ℝ F x u‖ := by
        change ‖fderiv ℝ F x (‖u‖⁻¹ • u)‖ = ‖u‖⁻¹ * ‖fderiv ℝ F x u‖
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hunorm)]
      rw [heq, le_inv_mul_iff₀ hunorm] at hle
      linarith
  -- 2. Uniform Lipschitz bound `M ≥ 0` for `F` on `K`
  obtain ⟨M, hMnonneg, hMlip⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ∀ y ∈ K,
      ‖F x - F y‖ ≤ M * ‖x - y‖ := by
    obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn hDF_cont
    refine ⟨max M₀ 0, le_max_right _ _, fun x hx y hy => ?_⟩
    exact hK_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hF_diff z hz).hasFDerivAt.hasFDerivWithinAt)
      (fun z hz => (hM₀ z hz).trans (le_max_left _ _)) hy hx
  -- 3. Uniform continuity of `fderiv ℝ F` on `K`
  set C₂ : ℝ := ‖(orderLinEquiv v hv).toContinuousLinearMap‖
  set K₀ : ℝ := 2 * (n : ℝ) * C₂ * ‖(orderLinEquiv v hv).symm.toContinuousLinearMap‖
  have hK₀_nonneg : 0 ≤ K₀ := by positivity
  set η : ℝ := c / (2 * (K₀ + 1))
  have hηpos : 0 < η := by positivity
  have hDF_uc : UniformContinuousOn (fderiv ℝ F) K :=
    hK_comp.uniformContinuousOn_of_continuous hDF_cont
  rw [Metric.uniformContinuousOn_iff] at hDF_uc
  obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := hDF_uc η hηpos
  set δ₀ : ℝ := δ₁ / 3
  have hδ₀pos : 0 < δ₀ := by positivity
  -- 4. Far-point separation `α > 0` for pairs in `K × K` at distance `≥ δ₀`
  obtain ⟨α, hαpos, hαbound⟩ : ∃ α : ℝ, 0 < α ∧ ∀ x ∈ K, ∀ y ∈ K,
      δ₀ ≤ dist x y → α ≤ dist (F x) (F y) := by
    let D : Set (VFC.Rn n × VFC.Rn n) :=
      (K ×ˢ K) ∩ {p | δ₀ ≤ dist p.1 p.2}
    have hD_closed : IsClosed {p : VFC.Rn n × VFC.Rn n | δ₀ ≤ dist p.1 p.2} :=
      isClosed_le continuous_const (continuous_fst.dist continuous_snd)
    have hD_comp : IsCompact D := (hK_comp.prod hK_comp).inter_right hD_closed
    by_cases hDne : D.Nonempty
    · have hcont_d : ContinuousOn (fun p : VFC.Rn n × VFC.Rn n => dist (F p.1) (F p.2)) D := by
        simp_rw [dist_eq_norm]
        exact ((hF_cont.comp continuousOn_fst (fun p (hp : p ∈ D) => hp.1.1)).sub
          (hF_cont.comp continuousOn_snd (fun p (hp : p ∈ D) => hp.1.2))).norm
      obtain ⟨p₀, hp₀D, hp₀min⟩ := hD_comp.exists_isMinOn hDne hcont_d
      have hp₀_ne : p₀.1 ≠ p₀.2 := by
        intro h
        have hdist := hp₀D.2
        simp only [Set.mem_setOf_eq, h, dist_self] at hdist
        linarith
      have hF_ne : F p₀.1 ≠ F p₀.2 := fun h => hp₀_ne (hF_inj h)
      refine ⟨dist (F p₀.1) (F p₀.2), dist_pos.2 hF_ne, fun x hx y hy hxy => ?_⟩
      exact isMinOn_iff.1 hp₀min (x, y) ⟨⟨hx, hy⟩, hxy⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hDne
      refine ⟨1, one_pos, fun x hx y hy hxy => ?_⟩
      exfalso
      have : (x, y) ∈ D := ⟨⟨hx, hy⟩, hxy⟩
      rw [hDne] at this
      exact this
  -- 5. Choose `m : ℕ` large enough for both mesh `< δ₀` and PL error `≤ min ε (α / 3)`
  set ε' : ℝ := min ε (α / 3)
  have hε'pos : 0 < ε' := lt_min hε (by positivity)
  set thresh : ℝ := min (δ₀ / 2) (ε' / (M + 1))
  have hthresh_pos : 0 < thresh := lt_min (by positivity) (by positivity)
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (C₂ / thresh)
  have hm_pos : 0 < m := by
    by_contra h
    have hm0 : m = 0 := by omega
    subst hm0
    have : 0 ≤ C₂ / thresh := by positivity
    simp at hm_gt
    linarith
  have hmposR : (0 : ℝ) < m := Nat.cast_pos.2 hm_pos
  have hmesh_lt : C₂ / (m : ℝ) < thresh := by
    rw [div_lt_iff₀ hmposR]
    have := (div_lt_iff₀ hthresh_pos).1 hm_gt
    linarith
  have hmesh_δ₀ : C₂ / (m : ℝ) < δ₀ := lt_trans hmesh_lt (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  have hmesh_ε' : M * (C₂ / (m : ℝ)) ≤ ε' := by
    have h1 : C₂ / (m : ℝ) ≤ ε' / (M + 1) := le_trans hmesh_lt.le (min_le_right _ _)
    calc M * (C₂ / (m : ℝ)) ≤ (M + 1) * (C₂ / (m : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (M + 1) * (ε' / (M + 1)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ε' := by field_simp
  -- 6. Build the triangulation `T := kuhnTri v hv m hm_pos` and secant map `S`
  set T := kuhnTri v hv m hm_pos
  let S_map : ↥K → VFC.Rn N := fun x => ∑ p : KuhnV n m, lam T x p • F (kuhnVert v p)
  -- Vertexwise distance to `x` for any `p ∈ A` when `supp (lam T x) ⊆ A`
  have hv_dist : ∀ (x : ↥K) (A : Finset (KuhnV n m)), A ∈ KuhnF n m →
      supp (lam T x) ⊆ A → ∀ p ∈ A, dist (kuhnVert v p) x.1 ≤ C₂ / (m : ℝ) := by
    intro x A hA hxA p hp
    have hzero : ∀ q ∉ A, lam T x q = 0 := fun q hq => by
      by_contra hnz; exact hq (hxA (mem_supp.2 hnz))
    have hsumA : ∑ q ∈ A, lam T x q = 1 := by
      rw [← lam_sum T x]
      exact Finset.sum_subset (Finset.subset_univ _) fun q _ hq => hzero q hq
    have hrep : x.1 = ∑ q ∈ A, lam T x q • kuhnVert v q := by
      rw [← kuhn_rep v hv hm_pos x]
      exact (Finset.sum_subset (Finset.subset_univ _) fun q _ hq => by
        rw [hzero q hq, zero_smul]).symm
    have hdiff : kuhnVert v p - x.1 = ∑ q ∈ A, lam T x q • (kuhnVert v p - kuhnVert v q) := by
      have hp1 : kuhnVert v p = ∑ q ∈ A, lam T x q • kuhnVert v p := by
        rw [← Finset.sum_smul, hsumA, one_smul]
      rw [hrep]
      conv_lhs => arg 1; rw [hp1]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ => (smul_sub _ _ _).symm
    rw [dist_eq_norm, hdiff]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ q ∈ A, ‖lam T x q • (kuhnVert v p - kuhnVert v q)‖
        ≤ ∑ q ∈ A, lam T x q * (C₂ / (m : ℝ)) := by
          refine Finset.sum_le_sum fun q hq => ?_
          rw [norm_smul, Real.norm_of_nonneg (lam_nonneg T x q), ← dist_eq_norm]
          exact mul_le_mul_of_nonneg_left (kuhn_mesh v hv hm_pos hA hp hq) (lam_nonneg T x q)
      _ = C₂ / (m : ℝ) := by rw [← Finset.sum_mul, hsumA, one_mul]
  -- Uniform `ε'`-approximation bound
  have happrox : ∀ x : ↥K, dist (S_map x) (F x.1) ≤ ε' := by
    intro x
    set A := supp (lam T x)
    have hAF : A ∈ KuhnF n m := lam_supp T x
    have hlam1 : ∑ p : KuhnV n m, lam T x p = 1 := lam_sum T x
    have hsplit : S_map x - F x.1 = ∑ p : KuhnV n m, lam T x p • (F (kuhnVert v p) - F x.1) := by
      have hF1 : F x.1 = ∑ p : KuhnV n m, lam T x p • F x.1 := by
        rw [← Finset.sum_smul, hlam1, one_smul]
      dsimp only [S_map]
      conv_lhs => arg 2; rw [hF1]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ => (smul_sub _ _ _).symm
    rw [dist_eq_norm, hsplit]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ p : KuhnV n m, ‖lam T x p • (F (kuhnVert v p) - F x.1)‖
        ≤ ∑ p : KuhnV n m, lam T x p * (M * (C₂ / (m : ℝ))) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [norm_smul, Real.norm_of_nonneg (lam_nonneg T x p)]
          by_cases hp : p ∈ A
          · refine mul_le_mul_of_nonneg_left ?_ (lam_nonneg T x p)
            refine (hMlip (kuhnVert v p) (kuhnVert_mem v hm_pos p) x.1 x.2).trans ?_
            rw [← dist_eq_norm]
            exact mul_le_mul_of_nonneg_left (hv_dist x A hAF Finset.Subset.rfl p hp) hMnonneg
          · have h0 : lam T x p = 0 := by by_contra h; exact hp (mem_supp.2 h)
            simp [h0]
      _ = M * (C₂ / (m : ℝ)) := by rw [← Finset.sum_mul, hlam1, one_mul]
      _ ≤ ε' := hmesh_ε'
  refine ⟨T, fun p => F (kuhnVert v p), fun x => (happrox x).trans (min_le_left _ _), ?_⟩
  -- 7. Injectivity of `S_map`
  intro x₁ x₂ hSeq
  change S_map x₁ = S_map x₂ at hSeq
  by_cases hfar : δ₀ ≤ dist x₁.1 x₂.1
  · -- Far case: impossible because `dist (F x₁) (F x₂) ≥ α` while `dist (S xᵢ) (F xᵢ) ≤ α / 3`
    exfalso
    have h1 := (happrox x₁).trans (min_le_right _ _)
    have h2 := (happrox x₂).trans (min_le_right _ _)
    have h3 : α ≤ dist (F x₁.1) (F x₂.1) := hαbound x₁.1 x₁.2 x₂.1 x₂.2 hfar
    have h5 : S_map x₁ = S_map x₂ := hSeq
    have h4 : dist (F x₁.1) (F x₂.1) ≤
        dist (S_map x₁) (F x₁.1) + dist (S_map x₂) (F x₂.1) := by
      calc dist (F x₁.1) (F x₂.1)
          ≤ dist (F x₁.1) (S_map x₁) + dist (S_map x₁) (F x₂.1) := dist_triangle _ _ _
        _ = dist (S_map x₁) (F x₁.1) + dist (S_map x₂) (F x₂.1) := by
            rw [dist_comm (F x₁.1) (S_map x₁), h5]
    linarith
  · -- Near case: `dist x₁.1 x₂.1 < δ₀`
    push_neg at hfar
    let γ : ℝ → VFC.Rn n := fun t => (1 - t) • x₁.1 + t • x₂.1
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ K := fun t ht =>
      hK_conv x₁.2 x₂.2 (by linarith [ht.2]) ht.1 (by ring)
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hγ_sub : ∀ s t : ℝ, γ t - γ s = (t - s) • (x₂.1 - x₁.1) := by
      intro s t
      dsimp only [γ]
      rw [sub_smul, one_smul, sub_smul, one_smul, smul_sub, sub_smul, sub_smul]
      abel
    let γSub : ↥(Set.Icc (0 : ℝ) 1) → ↥K := fun t => ⟨γ t.1, hγ_mem t.1 t.2⟩
    let L : VFC.Rn n →L[ℝ] VFC.Rn N := fderiv ℝ F x₁.1
    -- Define `f : ℝ → VFC.Rn N` on `[0, 1]` (and 0 outside; we only need `ContinuousOn` on `[0, 1]`)
    let f : ℝ → VFC.Rn N := fun t =>
      if ht : t ∈ Set.Icc (0 : ℝ) 1 then S_map ⟨γ t, hγ_mem t ht⟩ - L (γ t) else 0
    -- Continuity of `S_map`
    have hS_cont : Continuous S_map :=
      continuous_finset_sum _ fun p _ =>
        ((continuous_apply p).comp (continuous_lam T)).smul continuous_const
    have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
      have h1 : ContinuousOn (fun t : ℝ => γ t) (Set.Icc 0 1) := hγ_cont.continuousOn
      have h2 : Continuous (fun t : ↥(Set.Icc (0 : ℝ) 1) => S_map ⟨γ t.1, hγ_mem t.1 t.2⟩ - L (γ t.1)) :=
        (hS_cont.comp (Continuous.subtype_mk (hγ_cont.comp continuous_subtype_val) _)).sub
          (L.continuous.comp (hγ_cont.comp continuous_subtype_val))
      rw [continuousOn_iff_continuous_restrict]
      convert h2 using 1
      funext t
      exact dif_pos t.2
    -- Closed sets `C A := {t ∈ [0, 1] | supp (lam T ⟨γ t, _⟩) ⊆ A}` for `A ∈ KuhnF n m`
    let C : Finset (KuhnV n m) → Set ℝ := fun A =>
      {t | ∃ ht : t ∈ Set.Icc (0 : ℝ) 1, supp (lam T ⟨γ t, hγ_mem t ht⟩) ⊆ A}
    have hC_closed : ∀ A ∈ KuhnF n m, IsClosed (C A) := by
      intro A _
      have hsub_closed : IsClosed {x : ↥K | supp (lam T x) ⊆ A} := by
        have heq : {x : ↥K | supp (lam T x) ⊆ A} = ⋂ p ∈ Aᶜ, {x : ↥K | lam T x p = 0} := by
          ext x
          simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_compl]
          constructor
          · intro h p hp
            by_contra hnz; exact hp (h (mem_supp.2 hnz))
          · intro h p hp
            by_contra hpA
            exact mem_supp.1 hp (h p hpA)
        rw [heq]
        exact isClosed_biInter fun p _ =>
          isClosed_eq ((continuous_apply p).comp (continuous_lam T)) continuous_const
      have hpre : IsClosed {t : ↥(Set.Icc (0 : ℝ) 1) | supp (lam T ⟨γ t.1, hγ_mem t.1 t.2⟩) ⊆ A} :=
        hsub_closed.preimage (Continuous.subtype_mk (hγ_cont.comp continuous_subtype_val) _)
      have hcomp : IsCompact (C A) := by
        have hIcc_comp : CompactSpace ↥(Set.Icc (0 : ℝ) 1) :=
          isCompact_iff_compactSpace.1 isCompact_Icc
        have hsub_comp : IsCompact {t : ↥(Set.Icc (0 : ℝ) 1) |
            supp (lam T ⟨γ t.1, hγ_mem t.1 t.2⟩) ⊆ A} := hpre.isCompact
        have himg : Subtype.val '' {t : ↥(Set.Icc (0 : ℝ) 1) |
            supp (lam T ⟨γ t.1, hγ_mem t.1 t.2⟩) ⊆ A} = C A := by
          ext t
          simp [C]
        rw [← himg]
        exact hsub_comp.image continuous_subtype_val
      exact hcomp.isClosed
    have hC_cov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ A ∈ KuhnF n m, C A := by
      intro t ht
      exact Set.mem_iUnion₂.2 ⟨supp (lam T ⟨γ t, hγ_mem t ht⟩), lam_supp T _, ht, Finset.Subset.rfl⟩
    -- Mean value estimate on `U := K ∩ Metric.closedBall x₁.1 (2 * δ₀)`
    let U : Set (VFC.Rn n) := K ∩ Metric.closedBall x₁.1 (2 * δ₀)
    have hU_conv : Convex ℝ U := hK_conv.inter (convex_closedBall x₁.1 (2 * δ₀))
    have hF_mvt : ∀ y₁ ∈ U, ∀ y₂ ∈ U, ‖(F y₂ - F y₁) - L (y₂ - y₁)‖ ≤ η * ‖y₂ - y₁‖ := by
      intro y₁ hy₁ y₂ hy₂
      let G : VFC.Rn n → VFC.Rn N := fun z => F z - L z
      have hG_eq : (F y₂ - F y₁) - L (y₂ - y₁) = G y₂ - G y₁ := by
        dsimp only [G]; rw [map_sub]; abel
      rw [hG_eq]
      refine hU_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le (f' := fun z => fderiv ℝ F z - L)
        (fun z hz => ((hF_diff z hz.1).hasFDerivAt.sub L.hasFDerivAt).hasFDerivWithinAt)
        (fun z hz => ?_) hy₁ hy₂
      have hdist : dist z x₁.1 < δ₁ := by
        have hle : dist z x₁.1 ≤ 2 * δ₀ := Metric.mem_closedBall.1 hz.2
        dsimp only [δ₀] at hle
        linarith
      have hlt := hδ₁ z hz.1 x₁.1 x₁.2 hdist
      rw [dist_eq_norm] at hlt
      exact hlt.le
    -- Lipschitz bound on each `C A`
    have hlip_CA : ∀ A ∈ KuhnF n m, ∀ s ∈ C A, ∀ t ∈ C A,
        s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
        ‖f t - f s‖ ≤ (η * K₀ * ‖x₂.1 - x₁.1‖) * |t - s| := by
      intro A hA s hs t ht hsI htI
      obtain ⟨_, hsA⟩ := hs
      obtain ⟨_, htA⟩ := ht
      have hf_eq : f t - f s =
          (S_map ⟨γ t, hγ_mem t htI⟩ - S_map ⟨γ s, hγ_mem s hsI⟩) - L (γ t - γ s) := by
        simp only [f, dif_pos htI, dif_pos hsI, map_sub]
        abel
      rw [hf_eq]
      -- Every vertex `p ∈ A` lies in `U`
      have hvert_U : ∀ p ∈ A, kuhnVert v p ∈ U := by
        intro p hp
        refine ⟨kuhnVert_mem v hm_pos p, Metric.mem_closedBall.2 ?_⟩
        have h1 : dist (kuhnVert v p) (γ s) ≤ C₂ / (m : ℝ) :=
          hv_dist ⟨γ s, hγ_mem s hsI⟩ A hA hsA p hp
        have h2 : dist (γ s) x₁.1 ≤ dist x₁.1 x₂.1 := by
          rw [dist_eq_norm, show γ s - x₁.1 = s • (x₂.1 - x₁.1) by
            simpa [γ] using hγ_sub 0 s, norm_smul, Real.norm_of_nonneg hsI.1,
            dist_comm, dist_eq_norm]
          exact mul_le_of_le_one_left (norm_nonneg _) hsI.2
        calc dist (kuhnVert v p) x₁.1
            ≤ dist (kuhnVert v p) (γ s) + dist (γ s) x₁.1 := dist_triangle _ _ _
          _ ≤ C₂ / (m : ℝ) + dist x₁.1 x₂.1 := add_le_add h1 h2
          _ ≤ 2 * δ₀ := by linarith
      have hkey := kuhn_simplex_secant_lip v hv hm_pos F L hA hηpos.le
        (fun p hp q hq => hF_mvt (kuhnVert v q) (hvert_U q hq) (kuhnVert v p) (hvert_U p hp))
        (x₁ := ⟨γ s, hγ_mem s hsI⟩) (x₂ := ⟨γ t, hγ_mem t htI⟩) hsA htA
      dsimp only [S_map]
      refine le_trans hkey ?_
      rw [hγ_sub s t, norm_smul, Real.norm_eq_abs]
      dsimp only [K₀, C₂]
      exact le_of_eq (by ring)
    -- Apply finite closed cover lemma!
    have hmain := norm_sub_le_of_finite_closed_cover (KuhnF n m) C hC_closed hC_cov f hf_cont
      (mul_nonneg (mul_nonneg hηpos.le hK₀_nonneg) (norm_nonneg _)) hlip_CA
    have hf1 : f 1 = S_map x₂ - L x₂.1 := by
      have h1I : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have hγ1' : γ 1 = x₂.1 := by simp [γ]
      have hγ1 : (⟨γ 1, hγ_mem 1 h1I⟩ : ↥K) = x₂ := Subtype.ext hγ1'
      simp only [f, dif_pos h1I, hγ1, hγ1']
    have hf0 : f 0 = S_map x₁ - L x₁.1 := by
      have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have hγ0' : γ 0 = x₁.1 := by simp [γ]
      have hγ0 : (⟨γ 0, hγ_mem 0 h0I⟩ : ↥K) = x₁ := Subtype.ext hγ0'
      simp only [f, dif_pos h0I, hγ0, hγ0']
    rw [hf1, hf0] at hmain
    have hS0 : S_map x₂ - L x₂.1 - (S_map x₁ - L x₁.1) = -L (x₂.1 - x₁.1) := by
      have hS : S_map x₁ = S_map x₂ := hSeq
      rw [hS, map_sub]
      abel
    rw [hS0, norm_neg] at hmain
    have hlow : c * ‖x₂.1 - x₁.1‖ ≤ ‖L (x₂.1 - x₁.1)‖ := hcbound x₁.1 x₁.2 (x₂.1 - x₁.1)
    have hηK₀ : η * K₀ < c := by
      dsimp only [η]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (K₀ + 1))]
      nlinarith
    have hnorm0 : ‖x₂.1 - x₁.1‖ = 0 := by
      by_contra hnz
      have hpos : 0 < ‖x₂.1 - x₁.1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnz)
      have : c * ‖x₂.1 - x₁.1‖ ≤ η * K₀ * ‖x₂.1 - x₁.1‖ := le_trans hlow hmain
      nlinarith
    have hsub0 : x₂.1 - x₁.1 = 0 := norm_eq_zero.1 hnorm0
    exact Subtype.ext (sub_eq_zero.1 hsub0).symm

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Secant
end
