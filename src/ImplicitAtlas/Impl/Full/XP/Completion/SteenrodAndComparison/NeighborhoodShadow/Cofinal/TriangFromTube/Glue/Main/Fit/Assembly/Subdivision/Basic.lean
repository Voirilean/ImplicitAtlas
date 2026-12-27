import ImplicitAtlas.Specs.Full.XP.TrfFitting
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Secant.Kuhn

/-!
# Uniformly thick subdivisions of a finite complex

A finite complex on `k + 1` vertices is subdivided by restricting the Kuhn `m`-subdivision of the
simplex spanned by all its vertices.  The vertices of the Kuhn subdivision are monotone tuples, so
a barycentric coordinate which vanishes at a point vanishes at every vertex of its carrier.
-/

open scoped BigOperators Classical
open Finset
open ImplicitAtlas.Specs.Full.XP.TrfFitting
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Local
  (baryMap closedAffineSimplex)
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Secant

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Subdivision

/-- The cumulative coordinates determine the barycentric coordinates injectively. -/
theorem orderToStd_injective {k : ℕ} (v : Fin (k + 1) → VFC.Rn k) (hv : AffineIndependent ℝ v) :
    Function.Injective (orderToStd (n := k)) := by
  intro s s' h
  refine orderLinMap_injective v hv (add_left_cancel (a := v (Fin.last k)) ?_)
  rw [← baryMap_orderToStd, ← baryMap_orderToStd, h]

theorem stdToOrder_orderToStd {k : ℕ} (v : Fin (k + 1) → VFC.Rn k) (hv : AffineIndependent ℝ v)
    (s : Fin k → ℝ) : stdToOrder (orderToStd s) = s :=
  orderToStd_injective v hv (orderToStd_stdToOrder (orderToStd_sum s))

theorem orderToStd_sub_le {k : ℕ} (s s' : Fin k → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ j, |s j - s' j| ≤ c) (i : Fin (k + 1)) :
    |orderToStd s i - orderToStd s' i| ≤ 2 * c := by
  unfold orderToStd
  have h1 : |(if h : i.1 < k then s ⟨i.1, h⟩ else 1) -
      (if h : i.1 < k then s' ⟨i.1, h⟩ else 1)| ≤ c := by
    split_ifs with h'
    · exact h _
    · simpa using hc
  have h2 : |(if h : 0 < i.1 then s ⟨i.1 - 1, by omega⟩ else 0) -
      (if h : 0 < i.1 then s' ⟨i.1 - 1, by omega⟩ else 0)| ≤ c := by
    split_ifs with h'
    · exact h _
    · simpa using hc
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem proved : ThickSubdivision := by
  intro V _ F _
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨0, fun δ _ => ⟨Empty, inferInstance, ∅, fun w => w.elim, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro A hA
      simp at hA
    · have h1 : real (∅ : Finset (Finset Empty)) = ∅ := by simp [real]
      have h2 : real F = ∅ := by
        ext w
        simp only [real, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false]
        rintro ⟨A, -, hw⟩
        have h := hw.2.1
        rw [Finset.univ_eq_empty, Finset.sum_empty] at h
        exact zero_ne_one h
      rw [h1, h2]
      exact Set.bijOn_empty _
    · intro B hB
      simp at hB
    · intro B hB
      simp at hB
    · intro B hB
      simp at hB
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card V = k + 1 :=
    ⟨Fintype.card V - 1, by have := Fintype.card_pos (α := V); omega⟩
  let e : V ≃ Fin (k + 1) := (Fintype.equivFin V).trans (finCongr hk)
  obtain ⟨b⟩ : Nonempty (AffineBasis (Fin (k + 1)) ℝ (VFC.Rn k)) :=
    AffineBasis.exists_affineBasis_of_finiteDimensional (by simp [finrank_euclideanSpace_fin])
  set v : Fin (k + 1) → VFC.Rn k := ⇑b with hvdef
  have hv : AffineIndependent ℝ v := b.ind
  set α : ℝ := ‖(orderLinEquiv v hv).toContinuousLinearMap‖ with hα
  set β : ℝ := ‖(orderLinEquiv v hv).symm.toContinuousLinearMap‖ with hβ
  have hα0 : 0 ≤ α := norm_nonneg _
  have hβ0 : 0 ≤ β := norm_nonneg _
  refine ⟨2 * β * (2 * (k : ℝ) * α * β) * (α * (k + 1)), fun δ hδ => ?_⟩
  obtain ⟨m, hm, hmδ⟩ : ∃ m : ℕ, 0 < m ∧ 2 * (1 / (m : ℝ)) ≤ δ := by
    refine ⟨⌈2 / δ⌉₊ + 1, Nat.succ_pos _, ?_⟩
    have h1 : 2 / δ ≤ ((⌈2 / δ⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      exact le_trans (Nat.le_ceil _) (by linarith)
    have h2 : (0 : ℝ) < ((⌈2 / δ⌉₊ + 1 : ℕ) : ℝ) := by positivity
    rw [mul_one_div, div_le_iff₀ h2]
    rw [div_le_iff₀ hδ] at h1
    linarith
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm
  let q : KuhnV k m → V → ℝ := fun p x => orderToStd (kuhnOrderPos p) (e x)
  let G : Finset (Finset (KuhnV k m)) :=
    (KuhnF k m).filter fun B => ∃ A ∈ F, ∀ p ∈ B, q p ∈ face A
  have hG : ∀ B ∈ G, B ∈ KuhnF k m ∧ ∃ A ∈ F, ∀ p ∈ B, q p ∈ face A := fun B hB =>
    Finset.mem_filter.mp hB
  have hqmem : ∀ p : KuhnV k m, orderToStd (kuhnOrderPos p) ∈ stdSimplex ℝ (Fin (k + 1)) :=
    fun p => orderToStd_mem_stdSimplex (kuhnOrderPos_mem hm p)
  have hqsum : ∀ p : KuhnV k m, ∑ x, q p x = 1 := fun p =>
    (Equiv.sum_comp e (orderToStd (kuhnOrderPos p))).trans (hqmem p).2
  -- the linear extension of the vertex map
  have hlin : ∀ t : KuhnV k m → ℝ, ∑ p, t p = 1 → ∀ x,
      lin q t x = orderToStd (kuhnOrderMap t) (e x) := by
    intro t ht x
    simp only [lin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, q, orderToStd, mul_sub,
      Finset.sum_sub_distrib]
    congr 1
    · split_ifs with h
      · rfl
      · simpa using ht
    · split_ifs with h
      · rfl
      · simp
  have hreal : ∀ B ∈ G, ∀ t ∈ face B, t ∈ realSet (KuhnF k m) := by
    intro B hB t ht
    refine ⟨ht.1, ht.2.1, KuhnF_down k m B (hG B hB).1 _ fun p hp => ?_⟩
    exact ht.2.2 p (mem_supp.1 hp)
  have hreal' : ∀ t ∈ real G, t ∈ realSet (KuhnF k m) := by
    intro t ht
    simp only [real, Set.mem_iUnion] at ht
    obtain ⟨B, hB, htB⟩ := ht
    exact hreal B hB t htB
  refine ⟨KuhnV k m, inferInstance, G, q, ?_, ⟨?_, ?_, ?_⟩, fun B hB => (hG B hB).2, ?_, ?_⟩
  · intro B hB C hC
    obtain ⟨hBK, A, hA, h⟩ := hG B hB
    exact Finset.mem_filter.mpr ⟨KuhnF_down k m B hBK C hC, A, hA, fun p hp => h p (hC hp)⟩
  · intro t ht
    simp only [real, Set.mem_iUnion] at ht
    obtain ⟨B, hB, htB⟩ := ht
    obtain ⟨-, A, hA, h⟩ := hG B hB
    simp only [real, Set.mem_iUnion]
    refine ⟨A, hA, fun x => ?_, ?_, fun x hx => ?_⟩
    · simp only [lin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_nonneg fun p _ => mul_nonneg (htB.1 p) ?_
      exact (hqmem p).1 (e x)
    · simp only [lin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hqsum, mul_one]
      exact htB.2.1
    · simp only [lin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hx
      obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      exact (h p (htB.2.2 p (left_ne_zero_of_mul hp))).2.2 x (right_ne_zero_of_mul hp)
  · intro t ht t' ht' h
    have h1 := hreal' t ht
    have h2 := hreal' t' ht'
    have h3 : orderToStd (kuhnOrderMap t) = orderToStd (kuhnOrderMap t') := by
      funext i
      have h4 := congrFun h (e.symm i)
      rw [hlin t h1.2.1, hlin t' h2.2.1, e.apply_symm_apply] at h4
      exact h4
    have h5 := orderToStd_injective v hv h3
    have h6 : kuhnOrderHomeo hm ⟨t, h1⟩ = kuhnOrderHomeo hm ⟨t', h2⟩ := Subtype.ext h5
    exact congrArg Subtype.val ((kuhnOrderHomeo hm).injective h6)
  · intro y hy
    simp only [real, Set.mem_iUnion] at hy
    obtain ⟨A, hA, hyA⟩ := hy
    set y' : Fin (k + 1) → ℝ := fun i => y (e.symm i) with hy'
    have hy1 : ∑ i, y' i = 1 := (Equiv.sum_comp e.symm y).trans hyA.2.1
    have hy'mem : y' ∈ stdSimplex ℝ (Fin (k + 1)) := ⟨fun i => hyA.1 _, hy1⟩
    set s : ↥(orderSimplex k) := ⟨stdToOrder y', stdToOrder_mem_orderSimplex hy'mem⟩ with hs
    set t := (kuhnOrderHomeo (n := k) hm).symm s with ht
    have hts : kuhnOrderMap t.1 = stdToOrder y' :=
      congrArg Subtype.val ((kuhnOrderHomeo hm).apply_symm_apply s)
    have htmem := t.2
    have hlt : lin q t.1 = y := by
      funext x
      rw [hlin t.1 htmem.2.1, hts, orderToStd_stdToOrder hy1]
      simp only [hy', e.symm_apply_apply]
    refine ⟨t.1, ?_, hlt⟩
    have hsupp : supp t.1 ∈ G := by
      refine Finset.mem_filter.mpr ⟨htmem.2.2, A, hA, fun p hp => ?_⟩
      refine ⟨fun x => (hqmem p).1 (e x), hqsum p, fun x hx => ?_⟩
      by_contra hxA
      have hyx : y x = 0 := by
        by_contra h
        exact hxA (hyA.2.2 x h)
      have hsum : ∑ p, t.1 p * q p x = 0 := by
        rw [← hyx, ← congrFun hlt x]
        simp only [lin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun p _ =>
        mul_nonneg (htmem.1 p) ((hqmem p).1 (e x))).1 hsum p (Finset.mem_univ p)
      exact hx ((mul_eq_zero.mp hzero).resolve_left (mem_supp.1 hp))
    simp only [real, Set.mem_iUnion]
    exact ⟨supp t.1, hsupp, htmem.1, htmem.2.1, fun p hp => mem_supp.2 hp⟩
  · intro B hB p hp p' hp'
    have hBK := (hG B hB).1
    rw [KuhnF, Finset.mem_filter] at hBK
    have hpos : ∀ j, |kuhnOrderPos p j - kuhnOrderPos p' j| ≤ 1 / (m : ℝ) := by
      intro j
      have h1 : (p.1 j : ℕ) ≤ (p'.1 j : ℕ) + 1 := hBK.2.2 p hp p' hp' j
      have h2 : (p'.1 j : ℕ) ≤ (p.1 j : ℕ) + 1 := hBK.2.2 p' hp' p hp j
      have h1' : ((p.1 j : ℕ) : ℝ) ≤ ((p'.1 j : ℕ) : ℝ) + 1 := by exact_mod_cast h1
      have h2' : ((p'.1 j : ℕ) : ℝ) ≤ ((p.1 j : ℕ) : ℝ) + 1 := by exact_mod_cast h2
      simp only [kuhnOrderPos, ← sub_div, abs_div, abs_of_pos hmR]
      refine div_le_div_of_nonneg_right ?_ hmR.le
      rw [abs_le]
      constructor <;> linarith
    refine (dist_pi_le_iff hδ.le).2 fun x => ?_
    rw [Real.dist_eq]
    exact le_trans (orderToStd_sub_le _ _ _ (by positivity) hpos (e x)) hmδ
  · intro B hB t ht t' ht' u η hη hu
    have hBK := (hG B hB).1
    have htR := hreal B hB t ht
    have htR' := hreal B hB t' ht'
    set T := kuhnTri v hv m hm with hT
    have hinj : Function.Injective (kuhnVert v (m := m)) := by
      intro p p' h
      have h1 : kuhnOrderPos p = kuhnOrderPos p' :=
        orderLinMap_injective v hv (add_left_cancel h)
      refine Subtype.ext (funext fun j => Fin.ext ?_)
      have h2 := congrFun h1 j
      simp only [kuhnOrderPos] at h2
      exact_mod_cast (div_left_inj' hmR.ne').1 h2
    let Φ : VFC.Rn k → VFC.Rn 1 := fun z =>
      if h : ∃ p : KuhnV k m, kuhnVert v p = z then EuclideanSpace.single 0 (u h.choose) else 0
    have hΦ : ∀ p : KuhnV k m, Φ (kuhnVert v p) = EuclideanSpace.single 0 (u p) := by
      intro p
      have h : ∃ p' : KuhnV k m, kuhnVert v p' = kuhnVert v p := ⟨p, rfl⟩
      simp only [Φ, dif_pos h]
      rw [hinj h.choose_spec]
    have hsingle : ∀ a c : ℝ,
        ‖(EuclideanSpace.single 0 a : VFC.Rn 1) - EuclideanSpace.single 0 c‖ = |a - c| := by
      intro a c
      have h : (EuclideanSpace.single 0 a : VFC.Rn 1) - EuclideanSpace.single 0 c =
          EuclideanSpace.single 0 (a - c) := by
        ext i
        have hi : i = 0 := Subsingleton.elim _ _
        subst hi
        simp
      rw [h, EuclideanSpace.norm_single, Real.norm_eq_abs]
    have hvert : ∀ p p' : KuhnV k m,
        kuhnVert v p - kuhnVert v p' =
          orderLinEquiv v hv (kuhnOrderPos p - kuhnOrderPos p') := by
      intro p p'
      unfold kuhnVert
      rw [orderLinEquiv_apply, map_sub]
      abel
    have hF : ∀ p ∈ B, ∀ p' ∈ B,
        ‖(Φ (kuhnVert v p) - Φ (kuhnVert v p')) -
          (0 : VFC.Rn k →L[ℝ] VFC.Rn 1) (kuhnVert v p - kuhnVert v p')‖ ≤
          η * (2 * β) * ‖kuhnVert v p - kuhnVert v p'‖ := by
      intro p hp p' hp'
      rw [ContinuousLinearMap.zero_apply, sub_zero, hΦ, hΦ, hsingle]
      have hpos : ‖kuhnOrderPos p - kuhnOrderPos p'‖ ≤ β * ‖kuhnVert v p - kuhnVert v p'‖ := by
        have h : kuhnOrderPos p - kuhnOrderPos p' =
            (orderLinEquiv v hv).symm (kuhnVert v p - kuhnVert v p') := by
          rw [hvert, ContinuousLinearEquiv.symm_apply_apply]
        rw [h]
        exact ContinuousLinearMap.le_opNorm ((orderLinEquiv v hv).symm :
          VFC.Rn k →L[ℝ] (Fin k → ℝ)) _
      have hq : dist (q p) (q p') ≤ 2 * (β * ‖kuhnVert v p - kuhnVert v p'‖) := by
        refine (dist_pi_le_iff (by positivity)).2 fun x => ?_
        rw [Real.dist_eq]
        refine orderToStd_sub_le _ _ _ (by positivity) (fun j => ?_) (e x)
        refine le_trans ?_ hpos
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm (kuhnOrderPos p - kuhnOrderPos p') j
      calc |u p - u p'| ≤ η * dist (q p) (q p') := hu p hp p' hp'
        _ ≤ η * (2 * (β * ‖kuhnVert v p - kuhnVert v p'‖)) := mul_le_mul_of_nonneg_left hq hη
        _ = η * (2 * β) * ‖kuhnVert v p - kuhnVert v p'‖ := by ring
    set x₁ := T.e.symm ⟨t, htR⟩ with hx₁
    set x₂ := T.e.symm ⟨t', htR'⟩ with hx₂
    have hl₁ : lam T x₁ = t := congrArg Subtype.val (T.e.apply_symm_apply ⟨t, htR⟩)
    have hl₂ : lam T x₂ = t' := congrArg Subtype.val (T.e.apply_symm_apply ⟨t', htR'⟩)
    have hsupp₁ : supp (lam T x₁) ⊆ B := by
      rw [hl₁]
      exact fun p hp => ht.2.2 p (mem_supp.1 hp)
    have hsupp₂ : supp (lam T x₂) ⊆ B := by
      rw [hl₂]
      exact fun p hp => ht'.2.2 p (mem_supp.1 hp)
    have hkey := kuhn_simplex_secant_lip v hv hm Φ (0 : VFC.Rn k →L[ℝ] VFC.Rn 1) hBK
      (η := η * (2 * β)) (by positivity) hF (x₁ := x₁) (x₂ := x₂) hsupp₁ hsupp₂
    have hsum : ∀ c : KuhnV k m → ℝ, (∑ p, c p • Φ (kuhnVert v p)) =
        EuclideanSpace.single 0 (lin u c) := by
      intro c
      have hs : ∀ a : ℝ, (EuclideanSpace.single 0 a : VFC.Rn 1) =
          a • EuclideanSpace.single 0 1 := by
        intro a
        ext i
        have hi : i = 0 := Subsingleton.elim _ _
        subst hi
        simp
      simp only [hΦ, lin]
      rw [hs (∑ p, c p • u p), Finset.sum_smul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hs (u p), smul_smul, smul_eq_mul]
    rw [ContinuousLinearMap.zero_apply, sub_zero, hl₁, hl₂, ← hα, ← hβ] at hkey
    have hkey' : ‖(∑ p : KuhnV k m, t' p • Φ (kuhnVert v p)) -
        ∑ p : KuhnV k m, t p • Φ (kuhnVert v p)‖ ≤
        η * (2 * β) * (2 * (k : ℝ) * α * β) * ‖x₂.1 - x₁.1‖ := hkey
    rw [hsum, hsum, hsingle] at hkey'
    -- the two points of the affine simplex are close
    have hpt : ∀ (c : KuhnV k m → ℝ) (x : ↥(closedAffineSimplex v)), lam T x = c → ∑ p, c p = 1 →
        x.1 = v (Fin.last k) + orderLinEquiv v hv (kuhnOrderMap c) := by
      intro c x hc hc1
      have h1 : (∑ p : KuhnV k m, lam T x p • kuhnVert v p) = x.1 := kuhn_rep v hv hm x
      rw [hc] at h1
      rw [← h1]
      unfold kuhnVert
      simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hc1, one_smul]
      congr 1
      have h2 : (∑ p : KuhnV k m, c p • kuhnOrderPos p) = kuhnOrderMap c := by
        funext j
        simp [kuhnOrderMap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [orderLinEquiv_apply, ← h2, map_sum]
      exact Finset.sum_congr rfl fun p _ => (map_smul (orderLinMap v) _ _).symm
    have hcum : ∀ (c : KuhnV k m → ℝ), ∑ p, c p = 1 →
        kuhnOrderMap c = stdToOrder (fun i => lin q c (e.symm i)) := by
      intro c hc
      have h : (fun i => lin q c (e.symm i)) = orderToStd (kuhnOrderMap c) := by
        funext i
        rw [hlin c hc, e.apply_symm_apply]
      rw [h, stdToOrder_orderToStd v hv]
    have hdist : ‖x₂.1 - x₁.1‖ ≤ α * (k + 1) * dist (lin q t) (lin q t') := by
      have h1 : x₂.1 - x₁.1 = orderLinEquiv v hv (kuhnOrderMap t' - kuhnOrderMap t) := by
        rw [hpt t' x₂ hl₂ htR'.2.1, hpt t x₁ hl₁ htR.2.1, map_sub]
        abel
      have h2 : ‖kuhnOrderMap t' - kuhnOrderMap t‖ ≤ (k + 1) * dist (lin q t) (lin q t') := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
        rw [Real.norm_eq_abs, Pi.sub_apply, hcum t' htR'.2.1, hcum t htR.2.1]
        unfold stdToOrder
        rw [← Finset.sum_sub_distrib]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        have h3 : ∀ i : Fin (k + 1),
            |(if i.1 ≤ j.1 then lin q t' (e.symm i) else 0) -
              (if i.1 ≤ j.1 then lin q t (e.symm i) else 0)| ≤ dist (lin q t) (lin q t') := by
          intro i
          split_ifs
          · rw [← Real.dist_eq, dist_comm]
            exact dist_le_pi_dist (lin q t) (lin q t') (e.symm i)
          · rw [sub_zero, abs_zero]
            exact dist_nonneg
        refine le_trans (Finset.sum_le_sum fun i _ => h3 i) ?_
        simp
      rw [h1]
      calc ‖orderLinEquiv v hv (kuhnOrderMap t' - kuhnOrderMap t)‖
          ≤ α * ‖kuhnOrderMap t' - kuhnOrderMap t‖ :=
            ContinuousLinearMap.le_opNorm (orderLinEquiv v hv).toContinuousLinearMap _
        _ ≤ α * ((k + 1) * dist (lin q t) (lin q t')) := mul_le_mul_of_nonneg_left h2 hα0
        _ = α * (k + 1) * dist (lin q t) (lin q t') := by ring
    rw [abs_sub_comm]
    refine le_trans hkey' ?_
    have hc : 0 ≤ η * (2 * β) * (2 * (k : ℝ) * α * β) := by positivity
    refine le_trans (mul_le_mul_of_nonneg_left hdist hc) (le_of_eq ?_)
    ring

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Subdivision
