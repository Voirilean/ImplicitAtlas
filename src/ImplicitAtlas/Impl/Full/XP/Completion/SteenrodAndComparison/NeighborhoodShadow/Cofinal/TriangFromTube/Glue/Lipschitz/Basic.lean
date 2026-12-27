import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Local.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison.Triangulation

/-!
# Piecewise-linear interpolation of a Lipschitz map on a closed affine simplex

Let `v : Fin (n+1) → ℝ^n` be affinely independent and let `F : ℝ^n → ℝ^m` be Lipschitz with
constant `L` on the closed affine simplex `closedAffineSimplex v`. For every `ε > 0` we produce a
triangulation `T` of `closedAffineSimplex v` and vertex values `c : T.V → ℝ^m` such that the
piecewise-linear extension `x ↦ ∑ i, lam T x i • c i` uniformly `ε`-approximates `F`.

## Construction
* `tri0`: the trivial triangulation of `closedAffineSimplex v` by the barycentric-coordinate
  homeomorphism with the standard simplex (`realSet` of the full powerset complex).
* `Geo v T ε N`: a triangulation `T` together with geometric vertex points `g : T.V → ℝ^n`
  lying in the simplex, representing every point as `x = ∑ i, lam T x i • g i`, with all
  vertices of a common face at distance at most `ε`, and faces of size at most `N`.
* `geo_sub`: one barycentric subdivision replaces `g` by barycenters and shrinks the mesh by
  the factor `(N - 1) / N < 1` (purely metric computation in the normed space `ℝ^n`).
* `exists_geo`: iterating subdivision reaches any mesh `δ > 0`.

## Estimate
With `c i := F (g i)`, for `x` in the simplex the points `g i` with `lam T x i ≠ 0` span a face,
so `dist (g i) x ≤ ε'` and Lipschitz-ness gives `‖∑ lam i • F (g i) - F x‖ ≤ ∑ lam i • L • ε' ≤ ε`.

## Literature alignment
* Munkres, *Elementary Differential Topology*, §9 (secant maps approximated by piecewise-linear
  maps on fine triangulations; the metric core of the approximation estimate).
* The mesh-shrinking factor for barycentric subdivision is the one of
  `Comparison.Triangulation.fine_sub`.
-/

open scoped BigOperators
open Metric Finset
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Local
  (baryMap closedAffineSimplex)

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Lipschitz

section Barycentric

variable {n : ℕ}

/-- The barycentric coordinate map is continuous (it is linear). -/
private lemma continuous_baryMap (v : Fin (n + 1) → VFC.Rn n) : Continuous (baryMap v) := by
  unfold baryMap
  exact continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const

/-- On barycentric coordinate vectors the barycentric map is injective. -/
private lemma baryMap_inj (v : Fin (n + 1) → VFC.Rn n) (hv : AffineIndependent ℝ v)
    {w w' : Fin (n + 1) → ℝ} (hw : ∑ i, w i = 1) (hw' : ∑ i, w' i = 1)
    (h : baryMap v w = baryMap v w') : w = w' := by
  simp only [baryMap] at h
  have hs : (∑ i, (w i - w' i)) = 0 := by
    rw [Finset.sum_sub_distrib, hw, hw', sub_self]
  have hz : (∑ i, (w i - w' i) • v i) = 0 := by
    rw [show (∑ i, (w i - w' i) • v i) = (∑ i, (w i • v i - w' i • v i)) from
      Finset.sum_congr rfl fun i _ => sub_smul (w i) (w' i) (v i)]
    rw [Finset.sum_sub_distrib, ← h, sub_self]
  have key := (affineIndependent_iff.mp hv) Finset.univ (fun i => w i - w' i) hs hz
  funext i
  have hi : w i - w' i = 0 := key i (Finset.mem_univ i)
  exact sub_eq_zero.1 hi

/-- The linear barycentric map, as a map on subtypes of the standard simplex. -/
private def baryFun (v : Fin (n + 1) → VFC.Rn n) :
    ↥(stdSimplex ℝ (Fin (n + 1))) → ↥(closedAffineSimplex v) :=
  fun w => ⟨baryMap v w.1, ⟨w.1, w.2, rfl⟩⟩

private lemma coe_baryFun (v : Fin (n + 1) → VFC.Rn n) (w : ↥(stdSimplex ℝ (Fin (n + 1)))) :
    (baryFun v w : VFC.Rn n) = baryMap v w.1 := rfl

private lemma baryFun_bijective (v : Fin (n + 1) → VFC.Rn n) (hv : AffineIndependent ℝ v) :
    Function.Bijective (baryFun v) := by
  constructor
  · intro w w' h
    have h' := congrArg Subtype.val h
    rw [coe_baryFun, coe_baryFun] at h'
    exact Subtype.ext (baryMap_inj v hv w.2.2 w'.2.2 h')
  · rintro ⟨y, w, hw, rfl⟩
    exact ⟨⟨w, hw⟩, rfl⟩

/-- The closed affine simplex of an affinely independent family is homeomorphic to the
standard simplex through barycentric coordinates. -/
private def baryHomeo (v : Fin (n + 1) → VFC.Rn n) (hv : AffineIndependent ℝ v) :
    ↥(stdSimplex ℝ (Fin (n + 1))) ≃ₜ ↥(closedAffineSimplex v) := by
  haveI : CompactSpace ↥(stdSimplex ℝ (Fin (n + 1))) :=
    isCompact_iff_compactSpace.mp (isCompact_stdSimplex (Fin (n + 1)))
  let e : ↥(stdSimplex ℝ (Fin (n + 1))) ≃ ↥(closedAffineSimplex v) :=
    Equiv.ofBijective (baryFun v) (baryFun_bijective v hv)
  have hcont : Continuous e :=
    Continuous.subtype_mk
      (f := fun w : ↥(stdSimplex ℝ (Fin (n + 1))) => baryMap v w.1)
      ((continuous_baryMap v).comp continuous_subtype_val)
      (fun w => ⟨w.1, w.2, rfl⟩)
  exact Continuous.homeoOfEquivCompactToT2 (f := e) hcont

private lemma coe_baryHomeo (v : Fin (n + 1) → VFC.Rn n) (hv : AffineIndependent ℝ v)
    (w : ↥(stdSimplex ℝ (Fin (n + 1)))) :
    (baryHomeo v hv w : VFC.Rn n) = baryMap v w.1 := by
  have h1 : baryHomeo v hv w = baryFun v w := rfl
  rw [h1]
  rfl

/-- The barycentric coordinates of a point of the simplex reproduce the point. -/
private lemma baryMap_baryHomeo_symm (v : Fin (n + 1) → VFC.Rn n) (hv : AffineIndependent ℝ v)
    (x : ↥(closedAffineSimplex v)) : baryMap v ((baryHomeo v hv).symm x).1 = (x : VFC.Rn n) := by
  rw [← coe_baryHomeo v hv ((baryHomeo v hv).symm x), Homeomorph.apply_symm_apply]

/-- `realSet` of the full powerset complex is the standard simplex. -/
private lemma realSet_powerset (ι : Type) [Fintype ι] [DecidableEq ι] :
    realSet (Finset.univ.powerset : Finset (Finset ι)) = stdSimplex ℝ ι := by
  ext w
  constructor
  · rintro ⟨h1, h2, -⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2, Finset.mem_powerset.2 (Finset.subset_univ _)⟩

/-- The trivial triangulation of the closed affine simplex `v`: vertices `Fin (n+1)`,
all subsets as faces, barycentric coordinates as the homeomorphism. -/
private def tri0 (v : Fin (n + 1) → VFC.Rn n) (hv : AffineIndependent ℝ v) :
    Tri ↥(closedAffineSimplex v) where
  V := Fin (n + 1)
  F := Finset.univ.powerset
  down := fun _ hA _ hB => Finset.mem_powerset.2 (hB.trans (Finset.mem_powerset.1 hA))
  e := (baryHomeo v hv).symm.trans (Homeomorph.setCongr (realSet_powerset (Fin (n + 1))).symm)

/-- The closed affine simplex is convex (image of the convex standard simplex under a
linear map). -/
private lemma convex_closedAffineSimplex (v : Fin (n + 1) → VFC.Rn n) :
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

end Barycentric

section Refine

variable {n : ℕ} (v : Fin (n + 1) → VFC.Rn n)

/-- A triangulation `T` of `closedAffineSimplex v` with geometric vertex points `g` in the
simplex, barycentric representation of points, mesh at most `ε`, and faces of size at most `N`. -/
private def Geo (T : Tri ↥(closedAffineSimplex v)) (ε : ℝ) (N : ℕ) : Prop :=
  ∃ g : T.V → VFC.Rn n, (∀ i, g i ∈ closedAffineSimplex v) ∧
    (∀ x : ↥(closedAffineSimplex v), ∑ i, lam T x i • g i = (x : VFC.Rn n)) ∧
    (∀ A ∈ T.F, ∀ i ∈ A, ∀ j ∈ A, dist (g i) (g j) ≤ ε) ∧ (∀ A ∈ T.F, A.card ≤ N)

private lemma geo_self (hv : AffineIndependent ℝ v) :
    Geo v (tri0 v hv) (2 * ∑ i, ‖v i‖) (n + 2) := by
  have hv_mem : ∀ i : Fin (n + 1), v i ∈ closedAffineSimplex v := by
    intro i
    have hs : Pi.single i (1 : ℝ) ∈ stdSimplex ℝ (Fin (n + 1)) := by
      refine ⟨fun k => by by_cases h : k = i <;> simp [Pi.single_apply, h], ?_⟩
      simp
    refine ⟨Pi.single i (1 : ℝ), hs, ?_⟩
    simp [baryMap, Pi.single_apply, Finset.sum_ite_eq']
  refine ⟨fun i => v i, hv_mem, fun x => baryMap_baryHomeo_symm v hv x, ?_, ?_⟩
  · have key : ∀ i j : Fin (n + 1), dist (v i) (v j) ≤ 2 * ∑ k, ‖v k‖ := by
      intro i j
      have h1 : dist (v i) (v j) ≤ ‖v i‖ + ‖v j‖ := dist_le_norm_add_norm _ _
      refine h1.trans ?_
      have h2 : ‖v i‖ ≤ ∑ k, ‖v k‖ := single_le_sum (fun k _ => norm_nonneg _) (Finset.mem_univ i)
      have h3 : ‖v j‖ ≤ ∑ k, ‖v k‖ := single_le_sum (fun k _ => norm_nonneg _) (Finset.mem_univ j)
      have h4 : 0 ≤ ∑ k, ‖v k‖ := Finset.sum_nonneg fun k _ => norm_nonneg _
      linarith
    intro A _ i _ j _
    exact key i j
  · intro A _
    have hcard : Fintype.card (tri0 v hv).V = n + 1 := by simp [tri0]
    refine le_trans A.card_le_univ ?_
    rw [hcard]
    omega

/-- One barycentric subdivision: replace the vertex points by barycenters; the mesh shrinks
by the factor `(N - 1) / N`. -/
private lemma geo_sub {T : Tri ↥(closedAffineSimplex v)} {ε : ℝ} {N : ℕ}
    (hε : 0 ≤ ε) (hN : 1 ≤ N) (h : Geo v T ε N) :
    Geo v T.sub (((N : ℝ) - 1) / N * ε) N := by
  obtain ⟨g, hg_mem, hg_rep, hd, hc⟩ := h
  set q : SV T.F → VFC.Rn n := fun a => (a.1.card : ℝ)⁻¹ • ∑ i ∈ a.1, g i with hq
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hθ : 0 ≤ ((N : ℝ) - 1) / N := div_nonneg (by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith) hNpos.le
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · intro a
    have hcard : (0 : ℝ) < a.1.card := Nat.cast_pos.2 (Finset.card_pos.2 a.2.2)
    have hqa : q a = ∑ i ∈ a.1, (a.1.card : ℝ)⁻¹ • g i := by
      simp only [hq]
      rw [Finset.smul_sum]
    rw [hqa]
    refine Convex.sum_mem (convex_closedAffineSimplex v) (fun i _ => inv_nonneg.2 hcard.le) ?_
      (fun i _ => hg_mem i)
    simp [Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 a.2.2)]
  · intro x
    have h1 : ∀ i : T.V, lam T x i • g i =
        ∑ a ∈ univ.filter (fun a : SV T.F => i ∈ a.1), (lam T.sub x a / a.1.card) • g i := by
      intro i
      rw [lam_sub T x i, Finset.sum_smul]
    rw [← hg_rep x, Finset.sum_congr rfl (fun i _ => h1 i)]
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun (a : SV T.F) _ => ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.smul_sum, hq, div_eq_mul_inv, mul_smul]
  · intro s hs a ha b hb
    have key : ∀ a b : SV T.F, a.1 ⊆ b.1 → dist (q a) (q b) ≤ ((N : ℝ) - 1) / N * ε := by
      intro a b hab
      have hapos : (0 : ℝ) < a.1.card := Nat.cast_pos.2 (Finset.card_pos.2 a.2.2)
      have hbpos : (0 : ℝ) < b.1.card := Nat.cast_pos.2 (Finset.card_pos.2 b.2.2)
      have hdiff : q b - q a = (b.1.card : ℝ)⁻¹ • ∑ i ∈ b.1 \ a.1, (g i - q a) := by
        have h1 : ∑ i ∈ a.1, g i = (a.1.card : ℝ) • q a := by
          rw [hq]
          simp only
          rw [smul_inv_smul₀ hapos.ne']
        have h2 : q b = (b.1.card : ℝ)⁻¹ • (∑ i ∈ b.1 \ a.1, g i + (a.1.card : ℝ) • q a) := by
          rw [← h1, Finset.sum_sdiff hab]
        have h3 : ((b.1 \ a.1).card : ℝ) = b.1.card - a.1.card := by
          rw [Finset.card_sdiff hab, Nat.cast_sub (Finset.card_le_card hab)]
        rw [h2, Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, h3]
        have h4 : q a = (b.1.card : ℝ)⁻¹ • (b.1.card : ℝ) • q a :=
          (inv_smul_smul₀ hbpos.ne' _).symm
        conv_lhs => arg 2; rw [h4]
        rw [← smul_sub]
        congr 1
        rw [sub_smul]
        abel
      have hnorm : ∀ i ∈ b.1 \ a.1, ‖g i - q a‖ ≤ ε := by
        intro i hi
        have e : g i - q a = (a.1.card : ℝ)⁻¹ • ∑ u ∈ a.1, (g i - g u) := by
          rw [hq]
          simp only
          rw [Finset.sum_sub_distrib, Finset.sum_const, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ,
            inv_smul_smul₀ hapos.ne']
        rw [e, norm_smul, norm_inv, Real.norm_natCast, inv_mul_le_iff₀ hapos]
        refine (norm_sum_le _ _).trans ?_
        rw [← nsmul_eq_mul]
        refine Finset.sum_le_card_nsmul _ _ _ fun u hu => ?_
        rw [← dist_eq_norm]
        exact hd b.1 b.2.1 i (Finset.mem_sdiff.1 hi).1 u (hab hu)
      rw [dist_comm, dist_eq_norm, hdiff, norm_smul, norm_inv, Real.norm_natCast]
      have h5 : ‖∑ i ∈ b.1 \ a.1, (g i - q a)‖ ≤ ((b.1 \ a.1).card : ℝ) * ε := by
        refine (norm_sum_le _ _).trans ?_
        rw [← nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ hnorm
      have h3 : ((b.1 \ a.1).card : ℝ) = b.1.card - a.1.card := by
        rw [Finset.card_sdiff hab, Nat.cast_sub (Finset.card_le_card hab)]
      have h6 : (b.1.card : ℝ)⁻¹ * (((b.1 \ a.1).card : ℝ) * ε) ≤ ((N : ℝ) - 1) / N * ε := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hε
        rw [h3, inv_mul_le_iff₀ hbpos]
        have hbN : (b.1.card : ℝ) ≤ N := by exact_mod_cast hc b.1 b.2.1
        have ha1 : (1 : ℝ) ≤ a.1.card := by exact_mod_cast Finset.card_pos.2 a.2.2
        rw [mul_div_assoc', le_div_iff₀ hNpos]
        nlinarith
      exact le_trans (mul_le_mul_of_nonneg_left h5 (inv_nonneg.2 hbpos.le)) h6
    rcases (Finset.mem_filter.1 hs).2 a ha b hb with h | h
    · exact key a b h
    · rw [dist_comm]; exact key b a h
  · intro s hs
    exact chain_card_le T.F N hc s (Finset.mem_filter.1 hs).2

private lemma exists_geo (hv : AffineIndependent ℝ v) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (T : Tri ↥(closedAffineSimplex v)) (ε : ℝ) (N : ℕ), 0 ≤ ε ∧ ε ≤ δ ∧ Geo v T ε N := by
  set ε0 : ℝ := 2 * ∑ i, ‖v i‖ with hε0
  set N := n + 2 with hN
  set θ : ℝ := ((N : ℝ) - 1) / N with hθ
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hθ0 : 0 ≤ θ := div_nonneg (by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    linarith) hNpos.le
  have hθ1 : θ < 1 := (div_lt_one hNpos).2 (by linarith)
  have hε0pos : 0 ≤ ε0 := mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => norm_nonneg _)
  have h : ∀ r : ℕ, ∃ T : Tri ↥(closedAffineSimplex v), Geo v T (θ ^ r * ε0) N := by
    intro r
    induction r with
    | zero => exact ⟨tri0 v hv, by rw [pow_zero, one_mul]; exact geo_self v hv⟩
    | succ r ih =>
      obtain ⟨T, hT⟩ := ih
      refine ⟨T.sub, ?_⟩
      have := geo_sub v (mul_nonneg (pow_nonneg hθ0 r) hε0pos) hN1 hT
      convert this using 1
      rw [pow_succ', mul_assoc]
  by_cases h0 : ε0 = 0
  · obtain ⟨T, hT⟩ := h 0
    exact ⟨T, 0, N, le_rfl, by simpa [h0] using hδ.le,
      by simpa [h0, pow_zero, one_mul] using hT⟩
  · have h0ne : (0 : ℝ) ≠ ε0 := fun hh => h0 hh.symm
    obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (div_pos hδ (lt_of_le_of_ne hε0pos h0ne)) hθ1
    obtain ⟨T, hT⟩ := h r
    refine ⟨T, θ ^ r * ε0, N, mul_nonneg (pow_nonneg hθ0 r) hε0pos, ?_, hT⟩
    rw [lt_div_iff₀ (lt_of_le_of_ne hε0pos h0ne)] at hr
    exact hr.le

end Refine

/-- **Piecewise-linear approximation of Lipschitz maps on a simplex.**
See `verify_XT3_TRF_GLUE_LIPSCH`. -/
theorem proved :
    ∀ (n m : ℕ) (v : Fin (n + 1) → VFC.Rn n),
      AffineIndependent ℝ v →
      ∀ (F : VFC.Rn n → VFC.Rn m) (L : NNReal),
        LipschitzOnWith L F (closedAffineSimplex v) →
        ∀ ε : ℝ, 0 < ε →
        ∃ (T : Tri ↥(closedAffineSimplex v)) (c : T.V → VFC.Rn m),
          ∀ x : ↥(closedAffineSimplex v),
            dist (∑ i, lam T x i • c i) (F x.1) ≤ ε := by
  intro n m v hv F L hL ε hε
  obtain ⟨T, η, N, hηpos, hηle, hg⟩ := exists_geo v hv (ε / ((L : ℝ) + 1)) (by positivity)
  obtain ⟨g, hg_mem, hg_rep, hd, hc⟩ := hg
  refine ⟨T, fun i => F (g i), fun x => ?_⟩
  set A : Finset T.V := supp (lam T x) with hAdef
  have hsupp : A ∈ T.F := lam_supp T x
  have hzero : ∀ i ∉ A, lam T x i = 0 := fun i hi => by simpa [hAdef, mem_supp] using hi
  have hsum : ∑ i ∈ A, lam T x i = 1 := by
    rw [← lam_sum T x]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by rw [hzero i hi]
  -- every vertex carried by `x` is within `η` of `x`
  have hdista : ∀ i ∈ A, dist (g i) (x : VFC.Rn n) ≤ η := by
    intro i hi
    have hrep : (x : VFC.Rn n) = ∑ j ∈ A, lam T x j • g j := by
      rw [← hg_rep x]
      exact (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
        rw [hzero j hj, zero_smul]).symm
    have hi' : g i - (x : VFC.Rn n) = ∑ j ∈ A, lam T x j • (g i - g j) := by
      have hg1 : g i = ∑ j ∈ A, lam T x j • g i := by
        rw [show (∑ j ∈ A, lam T x j • g i) = (∑ j ∈ A, lam T x j) • g i from
          Finset.sum_smul.symm, hsum, one_smul]
      rw [hrep]
      conv_lhs => arg 1; rw [hg1]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => (smul_sub _ _ _).symm
    rw [dist_eq_norm, hi']
    refine le_trans (norm_sum_le _ _) ?_
    calc (∑ j ∈ A, ‖lam T x j • (g i - g j)‖) ≤ ∑ j ∈ A, lam T x j * η := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [norm_smul, Real.norm_of_nonneg (lam_nonneg T x j), ← dist_eq_norm]
          exact mul_le_mul_of_nonneg_left (hd A hsupp i hi j hj) (lam_nonneg T x j)
      _ = η := by rw [← Finset.sum_mul, hsum, one_mul]
  -- Lipschitz estimate vertexwise
  have hlip : ∀ i ∈ A, dist (F (g i)) (F (x : VFC.Rn n)) ≤ (L : ℝ) * η := by
    intro i hi
    refine (LipschitzOnWith.dist_le_mul hL (g i) (hg_mem i) (x : VFC.Rn n) x.2).trans ?_
    exact mul_le_mul_of_nonneg_left (hdista i hi) (NNReal.coe_nonneg L)
  -- combine
  rw [dist_eq_norm]
  have hsplit : (∑ i, lam T x i • F (g i)) - F (x : VFC.Rn n) =
      ∑ i, lam T x i • (F (g i) - F (x : VFC.Rn n)) := by
    have hF : F (x : VFC.Rn n) = ∑ i, lam T x i • F (x : VFC.Rn n) := by
      rw [show (∑ i, lam T x i • F (x : VFC.Rn n)) = (∑ i, lam T x i) • F (x : VFC.Rn n) from
        Finset.sum_smul.symm, lam_sum T x, one_smul]
    conv_lhs => arg 2; rw [hF]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (smul_sub _ _ _).symm
  rw [hsplit]
  refine le_trans (norm_sum_le _ _) ?_
  calc (∑ i, ‖lam T x i • (F (g i) - F (x : VFC.Rn n))‖) ≤ ∑ i, lam T x i * ((L : ℝ) * η) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul, Real.norm_of_nonneg (lam_nonneg T x i), ← dist_eq_norm]
        by_cases hi : i ∈ A
        · exact mul_le_mul_of_nonneg_left (hlip i hi) (lam_nonneg T x i)
        · rw [hzero i hi]; simp
    _ = (L : ℝ) * η := by rw [← Finset.sum_mul, lam_sum T x, one_mul]
  calc (L : ℝ) * η ≤ ((L : ℝ) + 1) * η :=
          mul_le_mul_of_nonneg_right (by linarith [NNReal.coe_nonneg L]) hηpos
    _ ≤ ((L : ℝ) + 1) * (ε / ((L : ℝ) + 1)) := mul_le_mul_of_nonneg_left hηle (by positivity)
    _ = ε := by field_simp

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Lipschitz
end
