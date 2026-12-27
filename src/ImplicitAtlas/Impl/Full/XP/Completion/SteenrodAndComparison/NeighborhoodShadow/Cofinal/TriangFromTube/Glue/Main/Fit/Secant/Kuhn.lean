import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Local.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison.Triangulation

/-!
# Kuhn / Freudenthal Uniform Subdivision of a Closed Affine Simplex

For an affinely independent family `v : Fin (n + 1) → VFC.Rn n` and any `m ≥ 1`, we construct
the Kuhn (Freudenthal) `m`-subdivision `kuhnTri v hv m : Tri ↥(closedAffineSimplex v)` of the
closed affine `n`-simplex. Every simplex in this triangulation is a `1/m`-scaled translate of a
standard Kuhn simplex (a chain of `{0,1}`-steps in cumulative barycentric coordinates), so:
1. The mesh is `O(1/m)`.
2. Every simplex has uniformly bounded fullness/thickness, giving a mesh-independent constant
   `K₀` such that on every simplex `A`, the secant map error `‖(L_m x₂ - L_m x₁) - L (x₂ - x₁)‖`
   is bounded by `η * K₀ * ‖x₂ - x₁‖` whenever `F` is `η`-close to the affine map `L` on `A`.
-/

open scoped BigOperators Classical
open Metric Finset
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Local
  (baryMap closedAffineSimplex)

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Secant

section OrderSimplex

variable {n : ℕ}

/-- The order `n`-simplex `{s : Fin n → ℝ | 0 ≤ s 0 ≤ ... ≤ s (n-1) ≤ 1}`. -/
def orderSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  { s | (∀ k, 0 ≤ s k) ∧ (∀ k, s k ≤ 1) ∧ Monotone s }

/-- Convert cumulative coordinates `s : Fin n → ℝ` to barycentric coordinates `Fin (n+1) → ℝ`. -/
def orderToStd (s : Fin n → ℝ) (i : Fin (n + 1)) : ℝ :=
  (if h : i.1 < n then s ⟨i.1, h⟩ else 1) -
    (if h : 0 < i.1 then s ⟨i.1 - 1, by omega⟩ else 0)

/-- Convert barycentric coordinates to cumulative coordinates. -/
def stdToOrder (w : Fin (n + 1) → ℝ) (k : Fin n) : ℝ :=
  ∑ i : Fin (n + 1), if i.1 ≤ k.1 then w i else 0

lemma orderToStd_sum (s : Fin n → ℝ) : ∑ i : Fin (n + 1), orderToStd s i = 1 := by
  unfold orderToStd
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ i : Fin (n + 1), if h : i.1 < n then s ⟨i.1, h⟩ else 1) =
      (∑ k : Fin n, s k) + 1 := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp [k.isLt]
    · simp
  have h2 : (∑ i : Fin (n + 1), if h : 0 < i.1 then s ⟨i.1 - 1, by omega⟩ else 0) =
      ∑ k : Fin n, s k := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Fin.val_succ]
  rw [h1, h2]
  ring

lemma orderToStd_mem_stdSimplex {s : Fin n → ℝ} (hs : s ∈ orderSimplex n) :
    orderToStd s ∈ stdSimplex ℝ (Fin (n + 1)) := by
  refine ⟨fun i => ?_, orderToStd_sum s⟩
  unfold orderToStd
  by_cases h1 : i.1 < n
  · by_cases h2 : 0 < i.1
    · simp only [h1, h2, ↓reduceDIte]
      have hle : (⟨i.1 - 1, by omega⟩ : Fin n) ≤ ⟨i.1, h1⟩ := by
        show i.1 - 1 ≤ i.1; omega
      linarith [hs.2.2 hle]
    · simp only [h1, h2, ↓reduceDIte, sub_zero]
      exact hs.1 ⟨i.1, h1⟩
  · by_cases h2 : 0 < i.1
    · simp only [h1, h2, ↓reduceDIte]
      linarith [hs.2.1 ⟨i.1 - 1, by omega⟩]
    · simp only [h1, h2, ↓reduceDIte, sub_zero]
      norm_num

/-- The linear map from cumulative coordinates to `ℝ^n` associated with `v`. -/
def orderLinMap (v : Fin (n + 1) → VFC.Rn n) : (Fin n → ℝ) →ₗ[ℝ] VFC.Rn n where
  toFun s := ∑ k : Fin n, s k • (v (Fin.castSucc k) - v (Fin.succ k))
  map_add' s₁ s₂ := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a s := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

lemma baryMap_orderToStd (v : Fin (n + 1) → VFC.Rn n) (s : Fin n → ℝ) :
    baryMap v (orderToStd s) = v (Fin.last n) + orderLinMap v s := by
  unfold baryMap orderToStd orderLinMap
  simp only [LinearMap.coe_mk, AddHom.coe_mk, sub_smul, Finset.sum_sub_distrib]
  have h1 : (∑ i : Fin (n + 1), (if h : i.1 < n then s ⟨i.1, h⟩ else 1) • v i) =
      (∑ k : Fin n, s k • v (Fin.castSucc k)) + v (Fin.last n) := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp [k.isLt]
    · simp
  have h2 : (∑ i : Fin (n + 1), (if h : 0 < i.1 then s ⟨i.1 - 1, by omega⟩ else 0) • v i) =
      ∑ k : Fin n, s k • v (Fin.succ k) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_smul, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Fin.val_succ]
  rw [h1, h2]
  simp only [smul_sub, Finset.sum_sub_distrib]
  abel

lemma orderLinMap_injective (v : Fin (n + 1) → VFC.Rn n) (hv : AffineIndependent ℝ v) :
    Function.Injective (orderLinMap v) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  let c : Fin (n + 1) → ℝ := fun i =>
    (if h : i.1 < n then s ⟨i.1, h⟩ else 0) -
      (if h : 0 < i.1 then s ⟨i.1 - 1, by omega⟩ else 0)
  have hsum : ∑ i : Fin (n + 1), c i = 0 := by
    simp only [c, Finset.sum_sub_distrib]
    have h1 : (∑ i : Fin (n + 1), if h : i.1 < n then s ⟨i.1, h⟩ else 0) = ∑ k : Fin n, s k := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [k.isLt]
    have h2 : (∑ i : Fin (n + 1), if h : 0 < i.1 then s ⟨i.1 - 1, by omega⟩ else 0) =
        ∑ k : Fin n, s k := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Fin.val_succ]
    rw [h1, h2, sub_self]
  have hvec : ∑ i : Fin (n + 1), c i • v i = 0 := by
    simp only [c, sub_smul, Finset.sum_sub_distrib]
    have h1 : (∑ i : Fin (n + 1), (if h : i.1 < n then s ⟨i.1, h⟩ else 0) • v i) =
        ∑ k : Fin n, s k • v (Fin.castSucc k) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [k.isLt]
    have h2 : (∑ i : Fin (n + 1), (if h : 0 < i.1 then s ⟨i.1 - 1, by omega⟩ else 0) • v i) =
        ∑ k : Fin n, s k • v (Fin.succ k) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_smul, zero_add]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Fin.val_succ]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    have h3 : (∑ k : Fin n, (s k • v (Fin.castSucc k) - s k • v (Fin.succ k))) =
        orderLinMap v s := by
      unfold orderLinMap
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun k _ => (smul_sub _ _ _).symm
    rw [h3, hs]
  have hc0 := (affineIndependent_iff.mp hv) Finset.univ c hsum hvec
  have hzero : ∀ j : ℕ, (hj : j < n) → s ⟨j, hj⟩ = 0 := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h0 := hc0 ⟨0, by omega⟩ (Finset.mem_univ _)
      simpa [c, hj] using h0
    | succ j ih =>
      intro hj
      have hj' : j < n := by omega
      have h1 := hc0 ⟨j + 1, by omega⟩ (Finset.mem_univ _)
      simp only [c, hj, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel] at h1
      rw [ih hj', sub_zero] at h1
      exact h1
  funext k
  exact hzero k.1 k.isLt

/-- The continuous linear equivalence `orderLinEquiv v hv : (Fin n → ℝ) ≃L[ℝ] VFC.Rn n`. -/
def orderLinEquiv (v : Fin (n + 1) → VFC.Rn n) (hv : AffineIndependent ℝ v) :
    (Fin n → ℝ) ≃L[ℝ] VFC.Rn n := by
  have hinj := orderLinMap_injective v hv
  have hfin : Module.finrank ℝ (Fin n → ℝ) = Module.finrank ℝ (VFC.Rn n) := by
    rw [Module.finrank_fin_fun, finrank_euclideanSpace_fin]
  have hbij : Function.Bijective (orderLinMap v) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj⟩
  exact (LinearEquiv.ofBijective (orderLinMap v) hbij).toContinuousLinearEquiv

lemma orderLinEquiv_apply (v : Fin (n + 1) → VFC.Rn n) (hv : AffineIndependent ℝ v)
    (s : Fin n → ℝ) : orderLinEquiv v hv s = orderLinMap v s := rfl

lemma orderToStd_stdToOrder {w : Fin (n + 1) → ℝ} (hw : ∑ i, w i = 1) :
    orderToStd (stdToOrder w) = w := by
  funext i
  unfold orderToStd stdToOrder
  by_cases h1 : i.1 < n
  · by_cases h2 : 0 < i.1
    · simp only [h1, h2, ↓reduceDIte]
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i]
      · have : ¬(i.1 ≤ i.1 - 1) := by omega
        simp [this]
      · intro j _ hji
        by_cases hle : j.1 ≤ i.1
        · have hle' : j.1 ≤ i.1 - 1 := by
            have : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
            omega
          simp [hle, hle']
        · have hle' : ¬(j.1 ≤ i.1 - 1) := by omega
          simp [hle, hle']
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · simp only [h1, h2, ↓reduceDIte, sub_zero]
      have hi0 : i.1 = 0 := by omega
      rw [Finset.sum_eq_single i]
      · simp [hi0]
      · intro j _ hji
        have : ¬(j.1 ≤ i.1) := by
          have : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
          omega
        simp [this]
      · intro hi; exact absurd (Finset.mem_univ i) hi
  · by_cases h2 : 0 < i.1
    · simp only [h1, h2, ↓reduceDIte]
      have hin : i.1 = n := by omega
      rw [← hw, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i]
      · have : ¬(i.1 ≤ i.1 - 1) := by omega
        simp [this]
      · intro j _ hji
        have : j.1 ≤ i.1 - 1 := by
          have : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
          omega
        simp [this]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · simp only [h1, h2, ↓reduceDIte, sub_zero]
      have hn0 : n = 0 := by omega
      subst hn0
      rw [← hw]
      exact Finset.sum_eq_single (f := w) i (fun j _ hji => absurd (Fin.ext (by omega)) hji)
        (fun hi => absurd (Finset.mem_univ i) hi)

lemma stdToOrder_mem_orderSimplex {w : Fin (n + 1) → ℝ} (hw : w ∈ stdSimplex ℝ (Fin (n + 1))) :
    stdToOrder w ∈ orderSimplex n := by
  refine ⟨fun k => ?_, fun k => ?_, fun k₁ k₂ hk => ?_⟩
  · exact Finset.sum_nonneg fun i _ => by split_ifs <;> [exact hw.1 i; exact le_rfl]
  · calc stdToOrder w k ≤ ∑ i : Fin (n + 1), w i := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs
          · exact le_rfl
          · exact hw.1 i
      _ = 1 := hw.2
  · refine Finset.sum_le_sum fun i _ => ?_
    by_cases h1 : i.1 ≤ k₁.1
    · have h2 : i.1 ≤ k₂.1 := le_trans h1 hk
      simp [h1, h2]
    · by_cases h2 : i.1 ≤ k₂.1
      · simp [h1, h2, hw.1 i]
      · simp [h1, h2]

/-- The order simplex is compact. -/
lemma isCompact_orderSimplex (n : ℕ) : IsCompact (orderSimplex n) := by
  have hsub : orderSimplex n ⊆ Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1) := by
    intro s hs k _
    exact ⟨hs.1 k, hs.2.1 k⟩
  have hclosed : IsClosed (orderSimplex n) := by
    have heq : orderSimplex n =
        (⋂ k : Fin n, {s : Fin n → ℝ | 0 ≤ s k}) ∩
        (⋂ k : Fin n, {s : Fin n → ℝ | s k ≤ 1}) ∩
        (⋂ p : {p : Fin n × Fin n // p.1 ≤ p.2}, {s : Fin n → ℝ | s p.1.1 ≤ s p.1.2}) := by
      ext s
      simp only [orderSimplex, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter,
        Subtype.forall, Prod.forall, Monotone]
      tauto
    rw [heq]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · exact isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k)
    · exact isClosed_iInter fun k => isClosed_le (continuous_apply k) continuous_const
    · exact isClosed_iInter fun p => isClosed_le (continuous_apply p.1.1) (continuous_apply p.1.2)
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

/-- Homeomorphism from the order simplex to the closed affine simplex. -/
def orderHomeo (v : Fin (n + 1) → VFC.Rn n) (hv : AffineIndependent ℝ v) :
    ↥(orderSimplex n) ≃ₜ ↥(closedAffineSimplex v) := by
  haveI : CompactSpace ↥(orderSimplex n) :=
    isCompact_iff_compactSpace.mp (isCompact_orderSimplex n)
  let f : ↥(orderSimplex n) → ↥(closedAffineSimplex v) :=
    fun s => ⟨baryMap v (orderToStd s.1), ⟨orderToStd s.1, orderToStd_mem_stdSimplex s.2, rfl⟩⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro s₁ s₂ h
      have h' : baryMap v (orderToStd s₁.1) = baryMap v (orderToStd s₂.1) := congrArg Subtype.val h
      rw [baryMap_orderToStd, baryMap_orderToStd] at h'
      exact Subtype.ext (orderLinMap_injective v hv (add_left_cancel h'))
    · rintro ⟨x, w, hw, rfl⟩
      refine ⟨⟨stdToOrder w, stdToOrder_mem_orderSimplex hw⟩, ?_⟩
      apply Subtype.ext
      change baryMap v (orderToStd (stdToOrder w)) = baryMap v w
      rw [orderToStd_stdToOrder hw.2]
  have hcont : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    have : (fun s : ↥(orderSimplex n) => baryMap v (orderToStd s.1)) =
        fun s => v (Fin.last n) + orderLinEquiv v hv s.1 := by
      funext s
      exact baryMap_orderToStd v s.1
    rw [this]
    exact continuous_const.add ((orderLinEquiv v hv).continuous.comp continuous_subtype_val)
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) hcont

lemma coe_orderHomeo (v : Fin (n + 1) → VFC.Rn n) (hv : AffineIndependent ℝ v)
    (s : ↥(orderSimplex n)) :
    (orderHomeo v hv s : VFC.Rn n) = v (Fin.last n) + orderLinEquiv v hv s.1 := by
  change baryMap v (orderToStd s.1) = _
  exact baryMap_orderToStd v s.1

end OrderSimplex

section KuhnTriangulation

variable (n m : ℕ)

/-- Vertices of the Kuhn `m`-subdivision of the order `n`-simplex: monotone tuples in
`Fin n → Fin (m + 1)`. -/
def KuhnV (n m : ℕ) : Type := { p : Fin n → Fin (m + 1) // Monotone p }

instance : Fintype (KuhnV n m) := by unfold KuhnV; infer_instance
instance : DecidableEq (KuhnV n m) := by unfold KuhnV; infer_instance

/-- Faces of the Kuhn `m`-subdivision: chains of vertices with coordinatewise gap at most 1. -/
def KuhnF (n m : ℕ) : Finset (Finset (KuhnV n m)) :=
  Finset.univ.filter fun A =>
    (∀ p ∈ A, ∀ q ∈ A, p.1 ≤ q.1 ∨ q.1 ≤ p.1) ∧
    (∀ p ∈ A, ∀ q ∈ A, ∀ k : Fin n, (p.1 k : ℕ) ≤ (q.1 k : ℕ) + 1)

lemma KuhnF_down (n m : ℕ) : ∀ A ∈ KuhnF n m, ∀ B ⊆ A, B ∈ KuhnF n m := by
  intro A hA B hB
  rw [KuhnF, Finset.mem_filter] at hA ⊢
  refine ⟨Finset.mem_univ _, fun p hp q hq => hA.2.1 p (hB hp) q (hB hq),
    fun p hp q hq k => hA.2.2 p (hB hp) q (hB hq) k⟩

/-- Geometric position of a Kuhn vertex in the order `n`-simplex. -/
def kuhnOrderPos {n m : ℕ} (p : KuhnV n m) (k : Fin n) : ℝ :=
  (p.1 k : ℝ) / (m : ℝ)

/-- Geometric realization map from `realSet (KuhnF n m)` to `orderSimplex n`. -/
def kuhnOrderMap {n m : ℕ} (μ : KuhnV n m → ℝ) (k : Fin n) : ℝ :=
  ∑ p : KuhnV n m, μ p * kuhnOrderPos p k

lemma kuhnOrderPos_mem {n m : ℕ} (hm : 0 < m) (p : KuhnV n m) :
    kuhnOrderPos p ∈ orderSimplex n := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  refine ⟨fun k => div_nonneg (Nat.cast_nonneg _) hmpos.le,
    fun k => (div_le_one hmpos).2 (by exact_mod_cast Nat.le_of_lt_succ (p.1 k).isLt),
    fun k₁ k₂ hk => div_le_div_of_nonneg_right (by exact_mod_cast p.2 hk) hmpos.le⟩

lemma kuhnOrderMap_mem {n m : ℕ} (hm : 0 < m) {μ : KuhnV n m → ℝ}
    (hμ : μ ∈ realSet (KuhnF n m)) :
    kuhnOrderMap μ ∈ orderSimplex n := by
  refine ⟨fun k => Finset.sum_nonneg fun p _ =>
      mul_nonneg (hμ.1 p) ((kuhnOrderPos_mem hm p).1 k),
    fun k => ?_, fun k₁ k₂ hk => ?_⟩
  · calc kuhnOrderMap μ k ≤ ∑ p : KuhnV n m, μ p * 1 :=
          Finset.sum_le_sum fun p _ =>
            mul_le_mul_of_nonneg_left ((kuhnOrderPos_mem hm p).2.1 k) (hμ.1 p)
      _ = 1 := by simp [hμ.2.1]
  · exact Finset.sum_le_sum fun p _ =>
      mul_le_mul_of_nonneg_left ((kuhnOrderPos_mem hm p).2.2 hk) (hμ.1 p)

/-- Minimum element of a nonempty chain in `KuhnV n m`. -/
private lemma exists_min_of_chain {n m : ℕ} {A : Finset (KuhnV n m)} (hAne : A.Nonempty)
    (hchain : ∀ p ∈ A, ∀ q ∈ A, p.1 ≤ q.1 ∨ q.1 ≤ p.1) :
    ∃ p₀ ∈ A, ∀ p ∈ A, p₀.1 ≤ p.1 := by
  induction A using Finset.induction_on with
  | empty => exact absurd rfl (Finset.nonempty_iff_ne_empty.1 hAne)
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨p₀, hp₀, hmin⟩ := ih hs (fun p hp q hq =>
        hchain p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_of_mem hq))
      rcases hchain a (Finset.mem_insert_self a s) p₀ (Finset.mem_insert_of_mem hp₀) with h | h
      · refine ⟨a, Finset.mem_insert_self a s, fun p hp => ?_⟩
        rcases Finset.mem_insert.1 hp with rfl | hps
        · exact le_rfl
        · exact le_trans h (hmin p hps)
      · refine ⟨p₀, Finset.mem_insert_of_mem hp₀, fun p hp => ?_⟩
        rcases Finset.mem_insert.1 hp with rfl | hps
        · exact h
        · exact hmin p hps
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨a, Finset.mem_singleton_self a, fun p hp => by
        rw [Finset.mem_singleton.1 hp]⟩

/-- The realization map `realSet (KuhnF n m) → ↥(orderSimplex n)` is bijective for `m > 0`. -/
private lemma kuhnOrderMap_bijective {n m : ℕ} (hm : 0 < m) :
    Function.Bijective
      (fun μ : realSet (KuhnF n m) =>
        (⟨kuhnOrderMap μ.1, kuhnOrderMap_mem hm μ.2⟩ : ↥(orderSimplex n))) := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hmne : (m : ℝ) ≠ 0 := hmpos.ne'
  -- Helper: given a valid `μ ∈ realSet (KuhnF n m)`, recover `μ` uniquely from `y = m • kuhnOrderMap μ`.
  have hrec : ∀ (μ : KuhnV n m → ℝ) (hμ : μ ∈ realSet (KuhnF n m)),
      let y : Fin n → ℝ := fun k => (m : ℝ) * kuhnOrderMap μ k
      let a : Fin n → ℕ := fun k => Nat.floor (y k)
      let r : Fin n → ℝ := fun k => y k - (a k : ℝ)
      (∀ p : KuhnV n m, p.1 ≠ (fun k => ⟨a k, by
        have hy_le : y k ≤ m := by
          have := (kuhnOrderMap_mem hm hμ).2.1 k
          dsimp only [y]
          nlinarith
        have ha_le : a k ≤ m := Nat.floor_le_of_le (by exact_mod_cast hy_le)
        omega⟩) →
        μ p = if (∀ k, (p.1 k : ℕ) = a k ∨ (p.1 k : ℕ) = a k + 1) then
          lvl r (Finset.univ.filter fun k => (p.1 k : ℕ) = a k + 1)
        else 0) := by
    intro μ hμ y a r
    set A := supp μ with hAdef
    have hAF : A ∈ KuhnF n m := hμ.2.2
    rw [KuhnF, Finset.mem_filter] at hAF
    have hAne : A.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have h0 : ∀ p, μ p = 0 := fun p => by
        by_contra hp
        have : p ∈ A := mem_supp.2 hp
        rw [h] at this
        exact Finset.not_mem_empty p this
      have := hμ.2.1
      simp [h0] at this
    obtain ⟨p₀, hp₀A, hp₀min⟩ := exists_min_of_chain hAne hAF.2.1
    have hμ_zero : ∀ p ∉ A, μ p = 0 := fun p hp => by
      by_contra hnz
      exact hp (mem_supp.2 hnz)
    have hsumA : ∑ p ∈ A, μ p = 1 := by
      rw [← hμ.2.1]
      exact Finset.sum_subset (Finset.subset_univ _) fun p _ hp => hμ_zero p hp
    -- Step sets for `p ∈ A` relative to `p₀`
    let S : KuhnV n m → Finset (Fin n) := fun p =>
      Finset.univ.filter fun k => (p.1 k : ℕ) = (p₀.1 k : ℕ) + 1
    have hp_dich : ∀ p ∈ A, ∀ k : Fin n,
        (p.1 k : ℕ) = (p₀.1 k : ℕ) ∨ (p.1 k : ℕ) = (p₀.1 k : ℕ) + 1 := by
      intro p hp k
      have h1 : (p₀.1 k : ℕ) ≤ (p.1 k : ℕ) := hp₀min p hp k
      have h2 : (p.1 k : ℕ) ≤ (p₀.1 k : ℕ) + 1 := hAF.2.2 p hp p₀ hp₀A k
      omega
    have hy_eq : ∀ k : Fin n,
        y k = (p₀.1 k : ℝ) + ∑ p ∈ A, if k ∈ S p then μ p else 0 := by
      intro k
      have hmul : y k = ∑ p ∈ A, μ p * (p.1 k : ℝ) := by
        dsimp only [y, kuhnOrderMap, kuhnOrderPos]
        rw [Finset.mul_sum]
        rw [← Finset.sum_subset (Finset.subset_univ A) fun p _ hp => by rw [hμ_zero p hp, zero_mul, mul_zero]]
        refine Finset.sum_congr rfl fun p _ => ?_
        field_simp [hmne]
      rw [hmul]
      have hsplit : ∀ p ∈ A, μ p * (p.1 k : ℝ) =
          μ p * (p₀.1 k : ℝ) + if k ∈ S p then μ p else 0 := by
        intro p hp
        rcases hp_dich p hp k with h | h
        · have hkS : k ∉ S p := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          rw [if_neg hkS, add_zero, h]
        · have hkS : k ∈ S p := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact h
          rw [if_pos hkS, h]
          push_cast
          ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, hsumA, one_mul]
    have hfrac_lt : ∀ k : Fin n, (∑ p ∈ A, if k ∈ S p then μ p else 0) < 1 := by
      intro k
      have hμp₀ : 0 < μ p₀ := lt_of_le_of_ne (hμ.1 p₀) (Ne.symm (mem_supp.1 hp₀A))
      have hkS₀ : k ∉ S p₀ := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hle : (∑ p ∈ A, if k ∈ S p then μ p else 0) ≤ ∑ p ∈ A.erase p₀, μ p := by
        rw [← Finset.add_sum_erase _ _ hp₀A, if_neg hkS₀, zero_add]
        refine Finset.sum_le_sum fun p _ => ?_
        split_ifs
        · exact le_rfl
        · exact hμ.1 p
      have hsum_erase : ∑ p ∈ A.erase p₀, μ p = 1 - μ p₀ := by
        have := Finset.add_sum_erase A μ hp₀A
        linarith
      linarith
    have hfrac_nonneg : ∀ k : Fin n, 0 ≤ ∑ p ∈ A, if k ∈ S p then μ p else 0 := fun k =>
      Finset.sum_nonneg fun p _ => by split_ifs <;> [exact hμ.1 p; exact le_rfl]
    -- Therefore `a k = p₀.1 k` and `r k = ∑ p ∈ A, if k ∈ S p then μ p else 0`
    have ha_eq : ∀ k : Fin n, a k = (p₀.1 k : ℕ) := by
      intro k
      dsimp only [a]
      have hp0nn : (0 : ℝ) ≤ ((p₀.1 k : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [Nat.floor_eq_iff (by rw [hy_eq k]; linarith [hp0nn, hfrac_nonneg k])]
      constructor
      · rw [hy_eq k]; linarith [hfrac_nonneg k]
      · rw [hy_eq k]; linarith [hfrac_lt k]
    have hr_eq : ∀ k : Fin n, r k = ∑ p ∈ A, if k ∈ S p then μ p else 0 := by
      intro k
      dsimp only [r]
      rw [hy_eq k, ha_eq k]
      ring
    -- Define `c : Finset (Fin n) → ℝ` supported on `{S p | p ∈ A, p ≠ p₀}`
    let c : Finset (Fin n) → ℝ := fun B =>
      ∑ p ∈ A.erase p₀, if S p = B then μ p else 0
    have hc_nonneg : ∀ B, 0 ≤ c B := fun B =>
      Finset.sum_nonneg fun p _ => by split_ifs <;> [exact hμ.1 p; exact le_rfl]
    have hS_ne_empty : ∀ p ∈ A.erase p₀, S p ≠ ∅ := by
      intro p hp hemp
      have hpA : p ∈ A := Finset.mem_of_mem_erase hp
      have hpne : p ≠ p₀ := Finset.ne_of_mem_erase hp
      apply hpne
      apply Subtype.ext
      funext k
      apply Fin.ext
      rcases hp_dich p hpA k with h | h
      · exact h
      · exfalso
        have : k ∈ S p := by simp [S, h]
        rw [hemp] at this
        exact Finset.not_mem_empty k this
    have hc_empty : c ∅ = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [if_neg (hS_ne_empty p hp)]
    have hS_inj : ∀ p ∈ A, ∀ q ∈ A, S p = S q → p = q := by
      intro p hp q hq hSq
      apply Subtype.ext
      funext k
      apply Fin.ext
      have hk : k ∈ S p ↔ k ∈ S q := by rw [hSq]
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rcases hp_dich p hp k with h1 | h1 <;> rcases hp_dich q hq k with h2 | h2
      · rw [h1, h2]
      · exact absurd (hk.2 h2) (by omega)
      · exact absurd (hk.1 h1) (by omega)
      · rw [h1, h2]
    have hS_mono : ∀ p ∈ A, ∀ q ∈ A, p.1 ≤ q.1 → S p ⊆ S q := by
      intro p hp q hq hle k hk
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have h1 : (p.1 k : ℕ) ≤ (q.1 k : ℕ) := hle k
      rcases hp_dich q hq k with h2 | h2
      · omega
      · exact h2
    have hc_chain : ∀ B C, c B ≠ 0 → c C ≠ 0 → B ⊆ C ∨ C ⊆ B := by
      intro B C hB hC
      obtain ⟨p, hp, hpB⟩ := Finset.exists_ne_zero_of_sum_ne_zero hB
      obtain ⟨q, hq, hqC⟩ := Finset.exists_ne_zero_of_sum_ne_zero hC
      have hpB' : S p = B := by by_contra h; rw [if_neg h] at hpB; exact hpB rfl
      have hqC' : S q = C := by by_contra h; rw [if_neg h] at hqC; exact hqC rfl
      rw [← hpB', ← hqC']
      rcases hAF.2.1 p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq) with h | h
      · exact Or.inl (hS_mono p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq) h)
      · exact Or.inr (hS_mono q (Finset.mem_of_mem_erase hq) p (Finset.mem_of_mem_erase hp) h)
    have hr_sum_c : ∀ k : Fin n,
        ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => k ∈ B), c B = r k := by
      intro k
      rw [hr_eq k]
      have h0 : (∑ p ∈ A, if k ∈ S p then μ p else 0) =
          ∑ p ∈ A.erase p₀, if k ∈ S p then μ p else 0 := by
        rw [← Finset.add_sum_erase _ _ hp₀A]
        have hkS₀ : k ∉ S p₀ := by simp [S]
        rw [if_neg hkS₀, zero_add]
      rw [h0]
      dsimp only [c]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hk : k ∈ S p
      · rw [if_pos hk]
        rw [Finset.sum_eq_single (S p)]
        · simp
        · intro B _ hB; rw [if_neg hB.symm]
        · intro hmem; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ (S p), hk⟩) hmem
      · rw [if_neg hk]
        refine Finset.sum_eq_zero fun B hB => ?_
        have hkB : k ∈ B := (Finset.mem_filter.1 hB).2
        rw [if_neg (fun (h : S p = B) => hk (h.symm ▸ hkB))]
    have hlvl_c : ∀ B, lvl r B = c B := by
      intro B
      have hr' : r = fun k => ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => k ∈ B), c B := by
        funext k; exact (hr_sum_c k).symm
      rw [hr']
      exact lvl_unique c hc_nonneg hc_empty hc_chain B
    -- Now prove the formula for every `p ≠ p₀`
    intro p hpne
    have hpne₀ : p ≠ p₀ := by
      intro h
      apply hpne
      subst h
      funext k
      apply Fin.ext
      exact (ha_eq k).symm
    by_cases hcond : ∀ k, (p.1 k : ℕ) = a k ∨ (p.1 k : ℕ) = a k + 1
    · rw [if_pos hcond]
      set B := Finset.univ.filter fun k : Fin n => (p.1 k : ℕ) = a k + 1
      have hB_eq : B = S p := by
        ext k
        simp only [B, S, Finset.mem_filter, Finset.mem_univ, true_and, ha_eq k]
      rw [hlvl_c B]
      by_cases hpA : p ∈ A
      · have hp_er : p ∈ A.erase p₀ := Finset.mem_erase.2 ⟨hpne₀, hpA⟩
        dsimp only [c]
        rw [Finset.sum_eq_single p]
        · rw [if_pos hB_eq.symm]
        · intro q hq hqp
          rw [if_neg]
          intro hSq
          exact hqp (hS_inj q (Finset.mem_of_mem_erase hq) p hpA (hSq.trans hB_eq))
        · intro h; exact absurd hp_er h
      · rw [hμ_zero p hpA]
        symm
        refine Finset.sum_eq_zero fun q hq => ?_
        rw [if_neg]
        intro hSq
        have hqp : q = p := by
          apply Subtype.ext
          funext k
          apply Fin.ext
          have hk : k ∈ S q ↔ k ∈ B := by rw [hSq]
          simp only [S, B, Finset.mem_filter, Finset.mem_univ, true_and, ha_eq k] at hk
          rcases hp_dich q (Finset.mem_of_mem_erase hq) k with h1 | h1 <;>
            rcases hcond k with h2 | h2
          · rw [h1, h2, ha_eq k]
          · rw [ha_eq k] at h2; exact absurd (hk.2 h2) (by omega)
          · rw [ha_eq k] at h2; exact absurd (hk.1 h1) (by omega)
          · rw [h1, h2, ha_eq k]
        exact hpA (hqp ▸ Finset.mem_of_mem_erase hq)
    · rw [if_neg hcond]
      by_contra hnz
      have hpA : p ∈ A := mem_supp.2 hnz
      apply hcond
      intro k
      rw [ha_eq k]
      exact hp_dich p hpA k
  constructor
  · -- Injectivity
    intro μ₁ μ₂ heq
    have hmap : kuhnOrderMap μ₁.1 = kuhnOrderMap μ₂.1 := congrArg Subtype.val heq
    apply Subtype.ext
    set y : Fin n → ℝ := fun k => (m : ℝ) * kuhnOrderMap μ₁.1 k
    set a : Fin n → ℕ := fun k => Nat.floor (y k)
    have ha_le : ∀ k : Fin n, a k ≤ m := fun k => by
      have hy_le : y k ≤ m := by
        have := (kuhnOrderMap_mem hm μ₁.2).2.1 k
        dsimp only [y]
        nlinarith
      exact Nat.floor_le_of_le (by exact_mod_cast hy_le)
    have ha_mono : Monotone a := fun k₁ k₂ hk => by
      refine Nat.floor_mono ?_
      dsimp only [y]
      exact mul_le_mul_of_nonneg_left ((kuhnOrderMap_mem hm μ₁.2).2.2 hk) hmpos.le
    let p₀ : KuhnV n m := ⟨fun k => ⟨a k, Nat.lt_succ_of_le (ha_le k)⟩, fun k₁ k₂ hk => ha_mono hk⟩
    have hne : ∀ p : KuhnV n m, p ≠ p₀ → μ₁.1 p = μ₂.1 p := by
      intro p hp
      have hp' : p.1 ≠ p₀.1 := fun h => hp (Subtype.ext h)
      have h1 := hrec μ₁.1 μ₁.2 p hp'
      have h2 := hrec μ₂.1 μ₂.2 p (by simpa [y, a, hmap, p₀] using hp')
      rw [h1, h2]
      simp only [hmap]
    funext p
    by_cases hp : p = p₀
    · subst hp
      have hs1 := μ₁.2.2.1
      have hs2 := μ₂.2.2.1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)] at hs1 hs2
      have hser : ∑ q ∈ Finset.univ.erase p₀, μ₁.1 q = ∑ q ∈ Finset.univ.erase p₀, μ₂.1 q :=
        Finset.sum_congr rfl fun q hq => hne q (Finset.ne_of_mem_erase hq)
      linarith
    · exact hne p hp
  · -- Surjectivity
    rintro ⟨s, hs⟩
    let y : Fin n → ℝ := fun k => (m : ℝ) * s k
    have hy_nonneg : ∀ k, 0 ≤ y k := fun k => mul_nonneg hmpos.le (hs.1 k)
    have hy_le : ∀ k, y k ≤ m := fun k => by
      dsimp only [y]; nlinarith [hs.2.1 k]
    let a : Fin n → ℕ := fun k => Nat.floor (y k)
    let r : Fin n → ℝ := fun k => y k - (a k : ℝ)
    have ha_le : ∀ k, a k ≤ m := fun k => Nat.floor_le_of_le (by exact_mod_cast hy_le k)
    have hr_nonneg : ∀ k, 0 ≤ r k := fun k => sub_nonneg.2 (Nat.floor_le (hy_nonneg k))
    have hr_lt : ∀ k, r k < 1 := fun k => by
      have := Nat.lt_floor_add_one (y k)
      dsimp only [r, a]; linarith
    have ha_mono : Monotone a := fun k₁ k₂ hk =>
      Nat.floor_mono (mul_le_mul_of_nonneg_left (hs.2.2 hk) hmpos.le)
    let p₀ : KuhnV n m := ⟨fun k => ⟨a k, Nat.lt_succ_of_le (ha_le k)⟩, fun k₁ k₂ hk => ha_mono hk⟩
    -- For every `B` with `lvl r B ≠ 0`, `a + 1_B` is a valid `KuhnV n m`
    have hstep_valid : ∀ B : Finset (Fin n), lvl r B ≠ 0 →
        (∀ k ∈ B, a k + 1 ≤ m) ∧
        Monotone (fun k : Fin n => a k + if k ∈ B then 1 else 0) := by
      intro B hB
      have hBsub : B ⊆ supp r := lvl_subset_supp hr_nonneg hB
      constructor
      · intro k hk
        have hrk : r k ≠ 0 := mem_supp.1 (hBsub hk)
        have hrpos : 0 < r k := lt_of_le_of_ne (hr_nonneg k) (Ne.symm hrk)
        have hylt : (a k : ℝ) < m := by
          have := hy_le k
          dsimp only [r] at hrpos
          linarith
        have : a k < m := by exact_mod_cast hylt
        omega
      · intro k₁ k₂ hk
        have ha12 : a k₁ ≤ a k₂ := ha_mono hk
        by_cases h1 : k₁ ∈ B
        · by_cases h2 : k₂ ∈ B
          · simp [h1, h2, ha12]
          · simp only [h1, h2, ↓reduceIte, add_zero]
            by_cases heq : a k₁ = a k₂
            · exfalso
              have hr12 : r k₁ ≤ r k₂ := by
                have hy12 : y k₁ ≤ y k₂ := mul_le_mul_of_nonneg_left (hs.2.2 hk) hmpos.le
                dsimp only [r]; rw [heq]; linarith
              have hlt := (lvl_pos hB).2 k₁ h1 k₂ h2
              linarith
            · omega
        · by_cases h2 : k₂ ∈ B
          · simp [h1, h2]; omega
          · simp [h1, h2, ha12]
    -- Sum of `lvl r B` over all `B` is `< 1`
    have hsum_lvl_lt : ∑ B : Finset (Fin n), lvl r B < 1 := by
      set L := Finset.univ.filter fun B : Finset (Fin n) => lvl r B ≠ 0
      by_cases hL : L.Nonempty
      · obtain ⟨B₀, hB₀L, hB₀min⟩ := exists_min_image L Finset.card hL
        have hB₀nz : lvl r B₀ ≠ 0 := (Finset.mem_filter.1 hB₀L).2
        obtain ⟨k₀, hk₀⟩ := (lvl_pos hB₀nz).1
        have hsub : ∀ B ∈ L, k₀ ∈ B := by
          intro B hBL
          have hBnz : lvl r B ≠ 0 := (Finset.mem_filter.1 hBL).2
          rcases lvl_chain hB₀nz hBnz with h | h
          · exact h hk₀
          · have hcard : B₀.card ≤ B.card := hB₀min B hBL
            have heq := Finset.eq_of_subset_of_card_le h hcard
            rw [heq]
            exact hk₀
        have hle : ∑ B : Finset (Fin n), lvl r B ≤
            ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => k₀ ∈ B), lvl r B := by
          rw [← Finset.sum_subset (Finset.subset_univ L) fun B _ hB => by
            by_contra hnz; exact hB (Finset.mem_filter.2 ⟨Finset.mem_univ _, hnz⟩)]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun B hBL => Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub B hBL⟩)
            (fun B _ _ => lvl_nonneg r B)
        rw [sum_lvl r hr_nonneg k₀] at hle
        exact lt_of_le_of_lt hle (hr_lt k₀)
      · rw [Finset.not_nonempty_iff_eq_empty] at hL
        have h0 : ∑ B : Finset (Fin n), lvl r B = 0 := Finset.sum_eq_zero fun B _ => by
          by_contra hnz
          have : B ∈ L := Finset.mem_filter.2 ⟨Finset.mem_univ _, hnz⟩
          rw [hL] at this
          exact Finset.not_mem_empty B this
        rw [h0]; norm_num
    -- Define `μ : KuhnV n m → ℝ`
    let μ : KuhnV n m → ℝ := fun p =>
      if p = p₀ then 1 - ∑ B : Finset (Fin n), lvl r B
      else if (∀ k, (p.1 k : ℕ) = a k ∨ (p.1 k : ℕ) = a k + 1) then
        lvl r (Finset.univ.filter fun k => (p.1 k : ℕ) = a k + 1)
      else 0
    have hμ_nonneg : ∀ p, 0 ≤ μ p := by
      intro p
      dsimp only [μ]
      split_ifs
      · linarith
      · exact lvl_nonneg r _
      · exact le_rfl
    -- Map `B` (with `lvl r B ≠ 0`) to `p_B ∈ KuhnV n m`
    have hbij_B : ∀ B : Finset (Fin n), lvl r B ≠ 0 →
        ∃ p : KuhnV n m, p ≠ p₀ ∧
          (∀ k, (p.1 k : ℕ) = a k + if k ∈ B then 1 else 0) := by
      intro B hB
      obtain ⟨hbound, hmono⟩ := hstep_valid B hB
      let p : KuhnV n m :=
        ⟨fun k => ⟨a k + if k ∈ B then 1 else 0, by
          by_cases hk : k ∈ B
          · simp only [hk, ↓reduceIte]; exact Nat.lt_succ_of_le (hbound k hk)
          · simp only [hk, ↓reduceIte, add_zero]; exact Nat.lt_succ_of_le (ha_le k)⟩,
         fun k₁ k₂ hk => hmono hk⟩
      have hpne : p ≠ p₀ := by
        intro h
        obtain ⟨k, hk⟩ := (lvl_pos hB).1
        have hval := congrArg (fun q : KuhnV n m => (q.1 k : ℕ)) h
        simp only [p, p₀, hk, ↓reduceIte] at hval
        omega
      exact ⟨p, hpne, fun k => rfl⟩
    have hsum_nonbase : ∀ f : Finset (Fin n) → ℝ,
        (∑ p ∈ Finset.univ.erase p₀,
          μ p * f (Finset.univ.filter fun k => (p.1 k : ℕ) = a k + 1)) =
        ∑ B : Finset (Fin n), lvl r B * f B := by
      intro f
      -- Match each `p ≠ p₀` with `μ p ≠ 0` to its unique `B`
      have h1 : ∀ p ∈ Finset.univ.erase p₀,
          μ p * f (Finset.univ.filter fun k => (p.1 k : ℕ) = a k + 1) =
          ∑ B : Finset (Fin n),
            if (∀ k, (p.1 k : ℕ) = a k + if k ∈ B then 1 else 0) then lvl r B * f B else 0 := by
        intro p hp
        have hpne : p ≠ p₀ := Finset.ne_of_mem_erase hp
        set Bp := Finset.univ.filter fun k : Fin n => (p.1 k : ℕ) = a k + 1
        by_cases hcond : ∀ k, (p.1 k : ℕ) = a k ∨ (p.1 k : ℕ) = a k + 1
        · have hμp : μ p = lvl r Bp := by simp only [μ, if_neg hpne, if_pos hcond]; rfl
          rw [hμp, Finset.sum_eq_single Bp]
          · rw [if_pos]
            intro k
            by_cases hk : k ∈ Bp
            · simp only [hk, ↓reduceIte]
              exact (Finset.mem_filter.1 hk).2
            · simp only [hk, ↓reduceIte, add_zero]
              simp only [Bp, Finset.mem_filter, Finset.mem_univ, true_and] at hk
              exact (hcond k).resolve_right hk
          · intro B _ hB
            rw [if_neg]
            intro hmatch
            apply hB
            ext k
            simp only [Bp, Finset.mem_filter, Finset.mem_univ, true_and, hmatch k]
            by_cases hk : k ∈ B <;> simp [hk]
          · intro h; exact absurd (Finset.mem_univ Bp) h
        · have hμp : μ p = 0 := by simp only [μ, if_neg hpne, if_neg hcond]
          rw [hμp, zero_mul]
          symm
          refine Finset.sum_eq_zero fun B _ => ?_
          rw [if_neg]
          intro hmatch
          apply hcond
          intro k
          by_cases hk : k ∈ B
          · right; simpa [hk] using hmatch k
          · left; simpa [hk] using hmatch k
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun B _ => ?_
      by_cases hB : lvl r B = 0
      · rw [hB, zero_mul]
        refine Finset.sum_eq_zero fun p _ => by simp [hB]
      · obtain ⟨pB, hpBne, hpBmatch⟩ := hbij_B B hB
        rw [Finset.sum_eq_single pB]
        · rw [if_pos hpBmatch]
        · intro p _ hp
          rw [if_neg]
          intro hmatch
          apply hp
          apply Subtype.ext
          funext k
          apply Fin.ext
          exact (hmatch k).trans (hpBmatch k).symm
        · intro h; exact absurd (Finset.mem_erase.2 ⟨hpBne, Finset.mem_univ _⟩) h
    have hμ_sum : ∑ p : KuhnV n m, μ p = 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
      have hbase : μ p₀ = 1 - ∑ B : Finset (Fin n), lvl r B := by simp [μ]
      have hrest := hsum_nonbase (fun _ => 1)
      simp only [mul_one] at hrest
      rw [hbase, hrest]
      ring
    have hμ_supp : supp μ ∈ KuhnF n m := by
      rw [KuhnF, Finset.mem_filter]
      have hmem_prop : ∀ p ∈ supp μ,
          (∀ k, (p.1 k : ℕ) = a k ∨ (p.1 k : ℕ) = a k + 1) ∧
          (p = p₀ ∨ lvl r (Finset.univ.filter fun k => (p.1 k : ℕ) = a k + 1) ≠ 0) := by
        intro p hp
        have hnz : μ p ≠ 0 := mem_supp.1 hp
        by_cases hp0 : p = p₀
        · exact ⟨fun k => Or.inl (by subst hp0; rfl), Or.inl hp0⟩
        · by_cases hcond : ∀ k, (p.1 k : ℕ) = a k ∨ (p.1 k : ℕ) = a k + 1
          · refine ⟨hcond, Or.inr ?_⟩
            simpa only [μ, if_neg hp0, if_pos hcond] using hnz
          · simp only [μ, if_neg hp0, if_neg hcond, ne_eq, not_true_eq_false] at hnz
      refine ⟨Finset.mem_univ _, fun p hp q hq => ?_, fun p hp q hq k => ?_⟩
      · rcases (hmem_prop p hp).2 with rfl | hpB
        · left; intro k; change a k ≤ (q.1 k : ℕ); rcases (hmem_prop q hq).1 k with h | h <;> omega
        · rcases (hmem_prop q hq).2 with rfl | hqB
          · right; intro k; change a k ≤ (p.1 k : ℕ); rcases (hmem_prop p hp).1 k with h | h <;> omega
          · rcases lvl_chain hpB hqB with hsub | hsub
            · left; intro k
              rcases (hmem_prop p hp).1 k with h1 | h1 <;> rcases (hmem_prop q hq).1 k with h2 | h2
              · show (p.1 k : ℕ) ≤ (q.1 k : ℕ); omega
              · show (p.1 k : ℕ) ≤ (q.1 k : ℕ); omega
              · exfalso
                have hk : k ∈ Finset.univ.filter fun k => (q.1 k : ℕ) = a k + 1 :=
                  hsub (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
                omega
              · show (p.1 k : ℕ) ≤ (q.1 k : ℕ); omega
            · right; intro k
              rcases (hmem_prop p hp).1 k with h1 | h1 <;> rcases (hmem_prop q hq).1 k with h2 | h2
              · show (q.1 k : ℕ) ≤ (p.1 k : ℕ); omega
              · exfalso
                have hk : k ∈ Finset.univ.filter fun k => (p.1 k : ℕ) = a k + 1 :=
                  hsub (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩)
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
                omega
              · show (q.1 k : ℕ) ≤ (p.1 k : ℕ); omega
              · show (q.1 k : ℕ) ≤ (p.1 k : ℕ); omega
      · rcases (hmem_prop p hp).1 k with h1 | h1 <;> rcases (hmem_prop q hq).1 k with h2 | h2 <;> omega
    refine ⟨⟨μ, hμ_nonneg, hμ_sum, hμ_supp⟩, ?_⟩
    apply Subtype.ext
    funext k
    have hmul : (m : ℝ) * kuhnOrderMap μ k = y k := by
      dsimp only [kuhnOrderMap, kuhnOrderPos]
      rw [Finset.mul_sum]
      have hsimp : ∑ p : KuhnV n m, (m : ℝ) * (μ p * ((p.1 k : ℝ) / (m : ℝ))) =
          ∑ p : KuhnV n m, μ p * (p.1 k : ℝ) :=
        Finset.sum_congr rfl fun p _ => by field_simp [hmne]
      rw [hsimp, ← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
      have hterm : ∀ p ∈ Finset.univ.erase p₀,
          μ p * (p.1 k : ℝ) =
          μ p * (a k : ℝ) + μ p * (if k ∈ Finset.univ.filter (fun j => (p.1 j : ℕ) = a j + 1) then 1 else 0) := by
        intro p hp
        by_cases hcond : ∀ j, (p.1 j : ℕ) = a j ∨ (p.1 j : ℕ) = a j + 1
        · rcases hcond k with h | h
          · have hk : k ∉ Finset.univ.filter (fun j => (p.1 j : ℕ) = a j + 1) := by
              simp [h]
            rw [if_neg hk, h]; ring
          · have hk : k ∈ Finset.univ.filter (fun j => (p.1 j : ℕ) = a j + 1) := by
              simp [h]
            rw [if_pos hk, h]; push_cast; ring
        · have h0 : μ p = 0 := by simp [μ, Finset.ne_of_mem_erase hp, hcond]
          rw [h0]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hfirst : μ p₀ * (p₀.1 k : ℝ) + ∑ p ∈ Finset.univ.erase p₀, μ p * (a k : ℝ) = (a k : ℝ) := by
        have hp₀k : (p₀.1 k : ℝ) = (a k : ℝ) := rfl
        rw [hp₀k, ← Finset.sum_mul]
        have : μ p₀ + ∑ p ∈ Finset.univ.erase p₀, μ p = 1 := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ p₀), hμ_sum]
        calc μ p₀ * (a k : ℝ) + (∑ p ∈ Finset.univ.erase p₀, μ p) * (a k : ℝ)
            = (μ p₀ + ∑ p ∈ Finset.univ.erase p₀, μ p) * (a k : ℝ) := by ring
          _ = (a k : ℝ) := by rw [this, one_mul]
      have hsecond := hsum_nonbase (fun B => if k ∈ B then (1 : ℝ) else 0)
      rw [← add_assoc, hfirst, hsecond]
      have hsum_k : (∑ B : Finset (Fin n), lvl r B * if k ∈ B then (1 : ℝ) else 0) = r k := by
        rw [← sum_lvl r hr_nonneg k, Finset.sum_filter]
        refine Finset.sum_congr rfl fun B _ => by split_ifs <;> ring
      rw [hsum_k]
      dsimp only [r]; ring
    dsimp only [y] at hmul
    exact mul_left_cancel₀ hmne hmul

/-- Homeomorphism from `realSet (KuhnF n m)` to `↥(orderSimplex n)`. -/
def kuhnOrderHomeo {n m : ℕ} (hm : 0 < m) :
    realSet (KuhnF n m) ≃ₜ ↥(orderSimplex n) := by
  haveI : CompactSpace (realSet (KuhnF n m)) :=
    isCompact_iff_compactSpace.1 (isCompact_realSet (KuhnF n m) (KuhnF_down n m))
  let f : realSet (KuhnF n m) → ↥(orderSimplex n) :=
    fun μ => ⟨kuhnOrderMap μ.1, kuhnOrderMap_mem hm μ.2⟩
  have hcont : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun k => ?_
    unfold kuhnOrderMap
    exact continuous_finset_sum _ fun p _ =>
      ((continuous_apply p).comp continuous_subtype_val).mul continuous_const
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f (kuhnOrderMap_bijective hm)) hcont

/-- The Kuhn `m`-subdivision triangulation of `closedAffineSimplex v`. -/
def kuhnTri {n : ℕ} (v : Fin (n + 1) → VFC.Rn n) (hv : AffineIndependent ℝ v)
    (m : ℕ) (hm : 0 < m) : Tri ↥(closedAffineSimplex v) where
  V := KuhnV n m
  F := KuhnF n m
  down := KuhnF_down n m
  e := (orderHomeo v hv).symm.trans (kuhnOrderHomeo hm).symm

/-- Geometric vertex position of a Kuhn vertex in `closedAffineSimplex v`. -/
def kuhnVert {n : ℕ} (v : Fin (n + 1) → VFC.Rn n) {m : ℕ} (p : KuhnV n m) : VFC.Rn n :=
  v (Fin.last n) + orderLinMap v (kuhnOrderPos p)

lemma kuhnVert_mem {n : ℕ} (v : Fin (n + 1) → VFC.Rn n) {m : ℕ} (hm : 0 < m) (p : KuhnV n m) :
    kuhnVert v p ∈ closedAffineSimplex v := by
  unfold kuhnVert
  rw [← baryMap_orderToStd]
  exact ⟨orderToStd (kuhnOrderPos p), orderToStd_mem_stdSimplex (kuhnOrderPos_mem hm p), rfl⟩

lemma kuhn_rep {n : ℕ} (v : Fin (n + 1) → VFC.Rn n) (hv : AffineIndependent ℝ v)
    {m : ℕ} (hm : 0 < m) (x : ↥(closedAffineSimplex v)) :
    ∑ p : KuhnV n m, lam (kuhnTri v hv m hm) x p • kuhnVert v p = x.1 := by
  set T := kuhnTri v hv m hm
  have horder : kuhnOrderMap (lam T x) = ((orderHomeo v hv).symm x).1 := by
    have h1 : kuhnOrderHomeo hm (T.e x) = (orderHomeo v hv).symm x := by
      change kuhnOrderHomeo hm ((kuhnOrderHomeo hm).symm ((orderHomeo v hv).symm x)) = _
      exact (kuhnOrderHomeo hm).apply_symm_apply _
    exact congrArg Subtype.val h1
  have hx : x.1 = v (Fin.last n) + orderLinMap v ((orderHomeo v hv).symm x).1 := by
    have h2 := coe_orderHomeo v hv ((orderHomeo v hv).symm x)
    rw [(orderHomeo v hv).apply_symm_apply] at h2
    exact h2
  rw [hx, ← horder]
  unfold kuhnVert
  simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
  have hsum1 : (∑ p : KuhnV n m, lam T x p) = 1 := lam_sum T x
  rw [hsum1, one_smul]
  congr 1
  have hsum : (∑ p : KuhnV n m, lam T x p • kuhnOrderPos p) = kuhnOrderMap (lam T x) := by
    funext k
    simp [kuhnOrderMap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← hsum, map_sum (orderLinMap v)]
  exact Finset.sum_congr rfl fun p _ => (map_smul (orderLinMap v) _ _).symm

/-- Mesh bound for the Kuhn `m`-subdivision: vertices in a common face are at distance
at most `‖(orderLinEquiv v hv).toContinuousLinearMap‖ / m`. -/
lemma kuhn_mesh {n : ℕ} (v : Fin (n + 1) → VFC.Rn n) (hv : AffineIndependent ℝ v)
    {m : ℕ} (hm : 0 < m) {A : Finset (KuhnV n m)} (hA : A ∈ KuhnF n m)
    {p q : KuhnV n m} (hp : p ∈ A) (hq : q ∈ A) :
    dist (kuhnVert v p) (kuhnVert v q) ≤ ‖(orderLinEquiv v hv).toContinuousLinearMap‖ / (m : ℝ) := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [KuhnF, Finset.mem_filter] at hA
  rw [dist_eq_norm]
  have hdiff : kuhnVert v p - kuhnVert v q =
      orderLinEquiv v hv (kuhnOrderPos p - kuhnOrderPos q) := by
    unfold kuhnVert
    rw [orderLinEquiv_apply, map_sub]
    abel
  rw [hdiff]
  refine (ContinuousLinearMap.le_opNorm (orderLinEquiv v hv).toContinuousLinearMap _).trans ?_
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [pi_norm_le_iff_of_nonneg (inv_nonneg.2 hmpos.le)]
  intro k
  simp only [Pi.sub_apply, kuhnOrderPos, Real.norm_eq_abs, ← sub_div, abs_div,
    abs_of_pos hmpos]
  rw [div_le_iff₀ hmpos, inv_mul_cancel₀ hmpos.ne']
  have h1 : (p.1 k : ℕ) ≤ (q.1 k : ℕ) + 1 := hA.2.2 p hp q hq k
  have h2 : (q.1 k : ℕ) ≤ (p.1 k : ℕ) + 1 := hA.2.2 q hq p hp k
  have h1' : (p.1 k : ℝ) ≤ (q.1 k : ℝ) + 1 := by exact_mod_cast h1
  have h2' : (q.1 k : ℝ) ≤ (p.1 k : ℝ) + 1 := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

/-- **Key thickness / fullness inequality on a single Kuhn simplex.**
On any face `A ∈ KuhnF n m`, for any affine approximation `L : VFC.Rn n →L[ℝ] VFC.Rn N` of `F`
with error at most `η` on the edges of `A`, the secant map `x ↦ ∑ p, lam T x p • F (kuhnVert v p)`
satisfies `‖(S x₂ - S x₁) - L (x₂ - x₁)‖ ≤ η * K₀ * ‖x₂ - x₁‖` for all `x₁, x₂` in the simplex `A`,
where `K₀ = 2 * n * ‖(orderLinEquiv v hv).toContinuousLinearMap‖ * ‖(orderLinEquiv v hv).symm.toContinuousLinearMap‖` is independent of `m` and `A`. -/
lemma kuhn_simplex_secant_lip {n N : ℕ} (v : Fin (n + 1) → VFC.Rn n) (hv : AffineIndependent ℝ v)
    {m : ℕ} (hm : 0 < m) (F : VFC.Rn n → VFC.Rn N) (L : VFC.Rn n →L[ℝ] VFC.Rn N)
    {A : Finset (KuhnV n m)} (hA : A ∈ KuhnF n m) {η : ℝ} (hη : 0 ≤ η)
    (hF : ∀ p ∈ A, ∀ q ∈ A,
      ‖(F (kuhnVert v p) - F (kuhnVert v q)) - L (kuhnVert v p - kuhnVert v q)‖ ≤
        η * ‖kuhnVert v p - kuhnVert v q‖)
    {x₁ x₂ : ↥(closedAffineSimplex v)}
    (hx₁ : supp (lam (kuhnTri v hv m hm) x₁) ⊆ A)
    (hx₂ : supp (lam (kuhnTri v hv m hm) x₂) ⊆ A) :
    ‖((∑ p, lam (kuhnTri v hv m hm) x₂ p • F (kuhnVert v p)) -
      (∑ p, lam (kuhnTri v hv m hm) x₁ p • F (kuhnVert v p))) -
      L (x₂.1 - x₁.1)‖ ≤
      η * (2 * (n : ℝ) * ‖(orderLinEquiv v hv).toContinuousLinearMap‖ * ‖(orderLinEquiv v hv).symm.toContinuousLinearMap‖) * ‖x₂.1 - x₁.1‖ := by
  set T := kuhnTri v hv m hm
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hmne : (m : ℝ) ≠ 0 := hmpos.ne'
  have hAne : A.Nonempty := (lam_supp_nonempty T x₁).mono hx₁
  have hAF := hA
  rw [KuhnF, Finset.mem_filter] at hAF
  obtain ⟨p₀, hp₀A, hp₀min⟩ := exists_min_of_chain hAne hAF.2.1
  let u : KuhnV n m → ℝ := fun p => lam T x₂ p - lam T x₁ p
  have hu_zero : ∀ p ∉ A, u p = 0 := by
    intro p hp
    have h1 : lam T x₁ p = 0 := by by_contra h; exact hp (hx₁ (mem_supp.2 h))
    have h2 : lam T x₂ p = 0 := by by_contra h; exact hp (hx₂ (mem_supp.2 h))
    simp [u, h1, h2]
  have hu_sum : ∑ p ∈ A, u p = 0 := by
    have h1 : ∑ p ∈ A, lam T x₁ p = 1 := by
      rw [← lam_sum T x₁]
      exact Finset.sum_subset (Finset.subset_univ _) fun p _ hp => by
        by_contra h; exact hp (hx₁ (mem_supp.2 h))
    have h2 : ∑ p ∈ A, lam T x₂ p = 1 := by
      rw [← lam_sum T x₂]
      exact Finset.sum_subset (Finset.subset_univ _) fun p _ hp => by
        by_contra h; exact hp (hx₂ (mem_supp.2 h))
    simp only [u, Finset.sum_sub_distrib, h1, h2, sub_self]
  have hS_diff : (∑ p, lam T x₂ p • F (kuhnVert v p)) - (∑ p, lam T x₁ p • F (kuhnVert v p)) =
      ∑ p ∈ A.erase p₀, u p • (F (kuhnVert v p) - F (kuhnVert v p₀)) := by
    rw [← Finset.sum_sub_distrib]
    have hsub1 : (∑ p : KuhnV n m, (lam T x₂ p • F (kuhnVert v p) - lam T x₁ p • F (kuhnVert v p))) =
        ∑ p ∈ A, u p • F (kuhnVert v p) := by
      rw [← Finset.sum_subset (Finset.subset_univ A) fun p _ hp => by
        have h1 : lam T x₁ p = 0 := by by_contra h; exact hp (hx₁ (mem_supp.2 h))
        have h2 : lam T x₂ p = 0 := by by_contra h; exact hp (hx₂ (mem_supp.2 h))
        simp [h1, h2]]
      exact Finset.sum_congr rfl fun p _ => (sub_smul _ _ _).symm
    change (∑ p : KuhnV n m, (lam T x₂ p • F (kuhnVert v p) - lam T x₁ p • F (kuhnVert v p))) = _
    rw [hsub1]
    have hzero : (∑ p ∈ A, u p • F (kuhnVert v p₀)) = 0 := by
      rw [← Finset.sum_smul, hu_sum, zero_smul]
    rw [← sub_zero (∑ p ∈ A, u p • F (kuhnVert v p)), ← hzero, ← Finset.sum_sub_distrib]
    rw [← Finset.add_sum_erase _ _ hp₀A]
    simp only [sub_self, zero_add]
    exact Finset.sum_congr rfl fun p _ => (smul_sub _ _ _).symm
  have hx_diff : x₂.1 - x₁.1 =
      ∑ p ∈ A.erase p₀, u p • (kuhnVert v p - kuhnVert v p₀) := by
    rw [← kuhn_rep v hv hm x₂, ← kuhn_rep v hv hm x₁, ← Finset.sum_sub_distrib]
    have hsub1 : (∑ p : KuhnV n m, (lam T x₂ p • kuhnVert v p - lam T x₁ p • kuhnVert v p)) =
        ∑ p ∈ A, u p • kuhnVert v p := by
      rw [← Finset.sum_subset (Finset.subset_univ A) fun p _ hp => by
        have h1 : lam T x₁ p = 0 := by by_contra h; exact hp (hx₁ (mem_supp.2 h))
        have h2 : lam T x₂ p = 0 := by by_contra h; exact hp (hx₂ (mem_supp.2 h))
        simp [h1, h2]]
      exact Finset.sum_congr rfl fun p _ => (sub_smul _ _ _).symm
    rw [hsub1]
    have hzero : (∑ p ∈ A, u p • kuhnVert v p₀) = 0 := by
      rw [← Finset.sum_smul, hu_sum, zero_smul]
    rw [← sub_zero (∑ p ∈ A, u p • kuhnVert v p), ← hzero, ← Finset.sum_sub_distrib]
    rw [← Finset.add_sum_erase _ _ hp₀A]
    simp only [sub_self, zero_add]
    exact Finset.sum_congr rfl fun p _ => (smul_sub _ _ _).symm
  -- Rewrite the LHS as a sum over `A.erase p₀`
  have hLHS : ((∑ p, lam T x₂ p • F (kuhnVert v p)) - (∑ p, lam T x₁ p • F (kuhnVert v p))) -
      L (x₂.1 - x₁.1) =
      ∑ p ∈ A.erase p₀,
        u p • ((F (kuhnVert v p) - F (kuhnVert v p₀)) - L (kuhnVert v p - kuhnVert v p₀)) := by
    rw [hS_diff, hx_diff, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, ← smul_sub]
  rw [hLHS]
  -- Bound each summand using `hF` and `kuhn_mesh`
  have hbound1 : ‖∑ p ∈ A.erase p₀,
        u p • ((F (kuhnVert v p) - F (kuhnVert v p₀)) - L (kuhnVert v p - kuhnVert v p₀))‖ ≤
      η * (‖(orderLinEquiv v hv).toContinuousLinearMap‖ / (m : ℝ)) * ∑ p ∈ A.erase p₀, |u p| := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpA : p ∈ A := Finset.mem_of_mem_erase hp
    rw [norm_smul, Real.norm_eq_abs]
    have h1 := hF p hpA p₀ hp₀A
    have h2 : ‖kuhnVert v p - kuhnVert v p₀‖ ≤ ‖(orderLinEquiv v hv).toContinuousLinearMap‖ / (m : ℝ) := by
      rw [← dist_eq_norm]
      exact kuhn_mesh v hv hm hA hpA hp₀A
    have h3 : ‖(F (kuhnVert v p) - F (kuhnVert v p₀)) - L (kuhnVert v p - kuhnVert v p₀)‖ ≤
        η * (‖(orderLinEquiv v hv).toContinuousLinearMap‖ / (m : ℝ)) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 hη)
    calc |u p| * ‖(F (kuhnVert v p) - F (kuhnVert v p₀)) - L (kuhnVert v p - kuhnVert v p₀)‖
        ≤ |u p| * (η * (‖(orderLinEquiv v hv).toContinuousLinearMap‖ / (m : ℝ))) :=
          mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ = η * (‖(orderLinEquiv v hv).toContinuousLinearMap‖ / (m : ℝ)) * |u p| := by ring
  -- Now bound `∑ p ∈ A.erase p₀, |u p|` in terms of `m * ‖(orderLinEquiv v hv).symm (x₂.1 - x₁.1)‖`
  let h : Fin n → ℝ := fun k => (m : ℝ) * ((orderLinEquiv v hv).symm (x₂.1 - x₁.1) k)
  have h_eq : ∀ k : Fin n,
      h k = ∑ p ∈ A.erase p₀, if (p.1 k : ℕ) = (p₀.1 k : ℕ) + 1 then u p else 0 := by
    intro k
    have hx_E : (orderLinEquiv v hv).symm (x₂.1 - x₁.1) =
        ∑ p ∈ A.erase p₀, u p • (kuhnOrderPos p - kuhnOrderPos p₀) := by
      have : x₂.1 - x₁.1 = orderLinEquiv v hv (∑ p ∈ A.erase p₀, u p • (kuhnOrderPos p - kuhnOrderPos p₀)) := by
        rw [hx_diff, map_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [map_smul, orderLinEquiv_apply, map_sub]
        unfold kuhnVert; abel
      rw [this, ContinuousLinearEquiv.symm_apply_apply]
    dsimp only [h]
    rw [hx_E, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpA : p ∈ A := Finset.mem_of_mem_erase hp
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, kuhnOrderPos]
    have h1 : (p₀.1 k : ℕ) ≤ (p.1 k : ℕ) := hp₀min p hpA k
    have h2 : (p.1 k : ℕ) ≤ (p₀.1 k : ℕ) + 1 := hAF.2.2 p hpA p₀ hp₀A k
    by_cases hstep : (p.1 k : ℕ) = (p₀.1 k : ℕ) + 1
    · rw [if_pos hstep, hstep]
      push_cast
      field_simp [hmne]
    · have heq : (p.1 k : ℕ) = (p₀.1 k : ℕ) := by omega
      rw [if_neg hstep, heq]
      ring
  -- For each `p ∈ A.erase p₀`, bound `|u p| ≤ 2 * ‖h‖` using the chain structure
  have hu_le : ∀ p ∈ A.erase p₀, |u p| ≤ 2 * ‖h‖ := by
    intro p hp
    have hpA : p ∈ A := Finset.mem_of_mem_erase hp
    have hpne : p ≠ p₀ := Finset.ne_of_mem_erase hp
    -- Find `k₁` where `p` has jumped above `p₀` (and choose the largest `q < p` in `A`, if any)
    let below := A.filter fun q => q.1 ≤ p.1 ∧ q ≠ p
    have hbelow_ne : below.Nonempty := ⟨p₀, Finset.mem_filter.2 ⟨hp₀A, hp₀min p hpA, hpne.symm⟩⟩
    -- Pick a maximal element `q` of `below` (in fact, pick `p_prev` by cardinality of step set)
    let S : KuhnV n m → Finset (Fin n) := fun r =>
      Finset.univ.filter fun k => (r.1 k : ℕ) = (p₀.1 k : ℕ) + 1
    have hp_dich : ∀ r ∈ A, ∀ k : Fin n,
        (r.1 k : ℕ) = (p₀.1 k : ℕ) ∨ (r.1 k : ℕ) = (p₀.1 k : ℕ) + 1 := by
      intro r hr k
      have h1 : (p₀.1 k : ℕ) ≤ (r.1 k : ℕ) := hp₀min r hr k
      have h2 : (r.1 k : ℕ) ≤ (p₀.1 k : ℕ) + 1 := hAF.2.2 r hr p₀ hp₀A k
      omega
    have hS_sub_iff : ∀ r₁ ∈ A, ∀ r₂ ∈ A, r₁.1 ≤ r₂.1 ↔ S r₁ ⊆ S r₂ := by
      intro r₁ hr₁ r₂ hr₂
      constructor
      · intro hle k hk
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        have hle' : (r₁.1 k : ℕ) ≤ (r₂.1 k : ℕ) := hle k
        rcases hp_dich r₂ hr₂ k with h | h <;> omega
      · intro hsub k
        rcases hp_dich r₁ hr₁ k with h1 | h1 <;> rcases hp_dich r₂ hr₂ k with h2 | h2
        · show (r₁.1 k : ℕ) ≤ (r₂.1 k : ℕ); omega
        · show (r₁.1 k : ℕ) ≤ (r₂.1 k : ℕ); omega
        · exfalso
          have hk : k ∈ S r₂ := hsub (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          omega
        · show (r₁.1 k : ℕ) ≤ (r₂.1 k : ℕ); omega
    obtain ⟨q, hq_bel, hq_max⟩ := exists_max_image below (fun r => (S r).card) hbelow_ne
    have hqA : q ∈ A := (Finset.mem_filter.1 hq_bel).1
    have hqle : q.1 ≤ p.1 := (Finset.mem_filter.1 hq_bel).2.1
    have hqne : q ≠ p := (Finset.mem_filter.1 hq_bel).2.2
    have hSq_ssub : S q ⊂ S p := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨(hS_sub_iff q hqA p hpA).1 hqle, fun heq => hqne ?_⟩
      apply Subtype.ext; funext k; apply Fin.ext
      have h1 : q.1 ≤ p.1 := hqle
      have h2 : p.1 ≤ q.1 := (hS_sub_iff p hpA q hqA).2 (by rw [heq])
      exact le_antisymm (h1 k) (h2 k)
    obtain ⟨k₁, hk₁p, hk₁q⟩ := Finset.exists_of_ssubset hSq_ssub
    -- Check which `r ∈ A.erase p₀` have `k₁ ∈ S r`: precisely those with `p.1 ≤ r.1`!
    have hk₁_iff : ∀ r ∈ A.erase p₀, k₁ ∈ S r ↔ p.1 ≤ r.1 := by
      intro r hr
      have hrA : r ∈ A := Finset.mem_of_mem_erase hr
      constructor
      · intro hk₁r
        rcases hAF.2.1 p hpA r hrA with h | h
        · exact h
        · by_cases hrp : r = p
          · rw [hrp]
          · exfalso
            have hr_bel : r ∈ below := Finset.mem_filter.2 ⟨hrA, h, hrp⟩
            have hcard : (S r).card ≤ (S q).card := hq_max r hr_bel
            rcases hAF.2.1 r hrA q hqA with hrq | hqr
            · exact hk₁q ((hS_sub_iff r hrA q hqA).1 hrq hk₁r)
            · have hsub : S q ⊆ S r := (hS_sub_iff q hqA r hrA).1 hqr
              have heq := Finset.eq_of_subset_of_card_le hsub hcard
              exact hk₁q (heq ▸ hk₁r)
      · intro hpr
        exact (hS_sub_iff p hpA r hrA).1 hpr hk₁p
    have hk₁_val : h k₁ = ∑ r ∈ A.erase p₀, if p.1 ≤ r.1 then u r else 0 := by
      rw [h_eq k₁]
      refine Finset.sum_congr rfl fun r hr => ?_
      have : ((r.1 k₁ : ℕ) = (p₀.1 k₁ : ℕ) + 1) ↔ k₁ ∈ S r := by simp [S]
      rw [if_congr (this.trans (hk₁_iff r hr)) rfl rfl]
    -- Now look at `above := A.filter (p.1 ≤ · ∧ · ≠ p)`
    let above := A.filter fun r => p.1 ≤ r.1 ∧ r ≠ p
    by_cases hab : above.Nonempty
    · obtain ⟨w, hw_ab, hw_min⟩ := exists_min_image above (fun r => (S r).card) hab
      have hwA : w ∈ A := (Finset.mem_filter.1 hw_ab).1
      have hpw : p.1 ≤ w.1 := (Finset.mem_filter.1 hw_ab).2.1
      have hwne : w ≠ p := (Finset.mem_filter.1 hw_ab).2.2
      have hSp_ssub : S p ⊂ S w := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨(hS_sub_iff p hpA w hwA).1 hpw, fun heq => hwne ?_⟩
        apply Subtype.ext; funext k; apply Fin.ext
        have h2 : w.1 ≤ p.1 := (hS_sub_iff w hwA p hpA).2 (by rw [heq])
        exact le_antisymm (h2 k) (hpw k)
      obtain ⟨k₂, hk₂w, hk₂p⟩ := Finset.exists_of_ssubset hSp_ssub
      have hk₂_iff : ∀ r ∈ A.erase p₀, k₂ ∈ S r ↔ p.1 ≤ r.1 ∧ r ≠ p := by
        intro r hr
        have hrA : r ∈ A := Finset.mem_of_mem_erase hr
        constructor
        · intro hk₂r
          rcases hAF.2.1 p hpA r hrA with h | h
          · refine ⟨h, fun hrp => hk₂p (hrp ▸ hk₂r)⟩
          · exfalso
            exact hk₂p ((hS_sub_iff r hrA p hpA).1 h hk₂r)
        · rintro ⟨hpr, hrp⟩
          have hr_ab : r ∈ above := Finset.mem_filter.2 ⟨hrA, hpr, hrp⟩
          have hcard : (S w).card ≤ (S r).card := hw_min r hr_ab
          rcases hAF.2.1 w hwA r hrA with hwr | hrw
          · exact (hS_sub_iff w hwA r hrA).1 hwr hk₂w
          · have hsub : S r ⊆ S w := (hS_sub_iff r hrA w hwA).1 hrw
            have heq := Finset.eq_of_subset_of_card_le hsub hcard
            exact heq ▸ hk₂w
      have hk₂_val : h k₂ = ∑ r ∈ A.erase p₀, if p.1 ≤ r.1 ∧ r ≠ p then u r else 0 := by
        rw [h_eq k₂]
        refine Finset.sum_congr rfl fun r hr => ?_
        have : ((r.1 k₂ : ℕ) = (p₀.1 k₂ : ℕ) + 1) ↔ k₂ ∈ S r := by simp [S]
        rw [if_congr (this.trans (hk₂_iff r hr)) rfl rfl]
      have hup : u p = h k₁ - h k₂ := by
        rw [hk₁_val, hk₂_val, ← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single p]
        · simp
        · intro r _ hrp
          by_cases hpr : p.1 ≤ r.1 <;> simp [hpr, hrp]
        · intro hmem; exact absurd hp hmem
      rw [hup]
      calc |h k₁ - h k₂| ≤ |h k₁| + |h k₂| := abs_sub _ _
        _ ≤ ‖h‖ + ‖h‖ := add_le_add (norm_le_pi_norm h k₁) (norm_le_pi_norm h k₂)
        _ = 2 * ‖h‖ := by ring
    · -- `p` is the maximum element of `A`, so `h k₁ = u p`
      have hup : u p = h k₁ := by
        rw [hk₁_val, Finset.sum_eq_single p]
        · simp
        · intro r hr hrp
          rw [if_neg]
          intro hpr
          exact hab ⟨r, Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase hr, hpr, hrp⟩⟩
        · intro hmem; exact absurd hp hmem
      rw [hup]
      calc |h k₁| ≤ ‖h‖ := norm_le_pi_norm h k₁
        _ ≤ 2 * ‖h‖ := by linarith [norm_nonneg h]
  -- Card of `A.erase p₀` is at most `n` (since `S` injects `A.erase p₀` into a chain of nonempty subsets of `Fin n`)
  have hcard : (A.erase p₀).card ≤ n := by
    let S : KuhnV n m → Finset (Fin n) := fun r =>
      Finset.univ.filter fun k => (r.1 k : ℕ) = (p₀.1 k : ℕ) + 1
    have hcard_inj : Set.InjOn (fun r => (S r).card) (A.erase p₀) := by
      intro r₁ hr₁ r₂ hr₂ heq
      have hr₁A := Finset.mem_of_mem_erase hr₁
      have hr₂A := Finset.mem_of_mem_erase hr₂
      have hp_dich : ∀ r ∈ A, ∀ k : Fin n,
          (r.1 k : ℕ) = (p₀.1 k : ℕ) ∨ (r.1 k : ℕ) = (p₀.1 k : ℕ) + 1 := by
        intro r hr k
        have h1 : (p₀.1 k : ℕ) ≤ (r.1 k : ℕ) := hp₀min r hr k
        have h2 : (r.1 k : ℕ) ≤ (p₀.1 k : ℕ) + 1 := hAF.2.2 r hr p₀ hp₀A k
        omega
      have hSeq : S r₁ = S r₂ := by
        rcases hAF.2.1 r₁ hr₁A r₂ hr₂A with h | h
        · have hsub : S r₁ ⊆ S r₂ := fun k hk => by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            have h' : (r₁.1 k : ℕ) ≤ (r₂.1 k : ℕ) := h k
            rcases hp_dich r₂ hr₂A k with h'' | h'' <;> omega
          exact Finset.eq_of_subset_of_card_le hsub heq.ge
        · have hsub : S r₂ ⊆ S r₁ := fun k hk => by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            have h' : (r₂.1 k : ℕ) ≤ (r₁.1 k : ℕ) := h k
            rcases hp_dich r₁ hr₁A k with h'' | h'' <;> omega
          exact (Finset.eq_of_subset_of_card_le hsub heq.le).symm
      apply Subtype.ext; funext k; apply Fin.ext
      have hk : k ∈ S r₁ ↔ k ∈ S r₂ := by rw [hSeq]
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rcases hp_dich r₁ hr₁A k with h1 | h1 <;> rcases hp_dich r₂ hr₂A k with h2 | h2
      · rw [h1, h2]
      · exact absurd (hk.2 h2) (by omega)
      · exact absurd (hk.1 h1) (by omega)
      · rw [h1, h2]
    have hmem_Icc : ∀ r ∈ A.erase p₀, (S r).card ∈ Finset.Icc 1 n := by
      intro r hr
      rw [Finset.mem_Icc]
      constructor
      · refine Finset.card_pos.2 ?_
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply Finset.ne_of_mem_erase hr
        apply Subtype.ext; funext k; apply Fin.ext
        have h1 : (p₀.1 k : ℕ) ≤ (r.1 k : ℕ) := hp₀min r (Finset.mem_of_mem_erase hr) k
        have h2 : (r.1 k : ℕ) ≤ (p₀.1 k : ℕ) + 1 := hAF.2.2 r (Finset.mem_of_mem_erase hr) p₀ hp₀A k
        have hk : k ∉ S r := by rw [hemp]; exact Finset.not_mem_empty k
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        omega
      · exact le_trans (Finset.card_le_univ _) (by simp)
    calc (A.erase p₀).card = ((A.erase p₀).image (fun r => (S r).card)).card :=
          (Finset.card_image_of_injOn hcard_inj).symm
      _ ≤ (Finset.Icc 1 n).card := Finset.card_le_card (Finset.image_subset_iff.2 hmem_Icc)
      _ = n := by simp
  have hsum_u : ∑ p ∈ A.erase p₀, |u p| ≤ (n : ℝ) * (2 * ‖h‖) := by
    calc ∑ p ∈ A.erase p₀, |u p| ≤ ∑ _p ∈ A.erase p₀, (2 * ‖h‖) :=
          Finset.sum_le_sum hu_le
      _ = ((A.erase p₀).card : ℝ) * (2 * ‖h‖) := by simp
      _ ≤ (n : ℝ) * (2 * ‖h‖) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hh_norm : ‖h‖ ≤ (m : ℝ) * (‖(orderLinEquiv v hv).symm.toContinuousLinearMap‖ * ‖x₂.1 - x₁.1‖) := by
    have hh_eq : h = (m : ℝ) • ((orderLinEquiv v hv).symm (x₂.1 - x₁.1)) := by
      funext k; simp [h]
    rw [hh_eq, norm_smul, Real.norm_of_nonneg hmpos.le]
    exact mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.le_opNorm ((orderLinEquiv v hv).symm : VFC.Rn n →L[ℝ] (Fin n → ℝ)) _)
      hmpos.le
  -- Combine all bounds!
  refine hbound1.trans ?_
  calc η * (‖(orderLinEquiv v hv).toContinuousLinearMap‖ / (m : ℝ)) * ∑ p ∈ A.erase p₀, |u p|
      ≤ η * (‖(orderLinEquiv v hv).toContinuousLinearMap‖ / (m : ℝ)) * ((n : ℝ) * (2 * ‖h‖)) :=
        mul_le_mul_of_nonneg_left hsum_u (by positivity)
    _ ≤ η * (‖(orderLinEquiv v hv).toContinuousLinearMap‖ / (m : ℝ)) *
          ((n : ℝ) * (2 * ((m : ℝ) * (‖(orderLinEquiv v hv).symm.toContinuousLinearMap‖ * ‖x₂.1 - x₁.1‖)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh_norm (by norm_num)) (Nat.cast_nonneg n))
          (by positivity)
    _ = η * (2 * (n : ℝ) * ‖(orderLinEquiv v hv).toContinuousLinearMap‖ * ‖(orderLinEquiv v hv).symm.toContinuousLinearMap‖) * ‖x₂.1 - x₁.1‖ := by
        field_simp [hmne]; ring

end KuhnTriangulation

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Secant
end
