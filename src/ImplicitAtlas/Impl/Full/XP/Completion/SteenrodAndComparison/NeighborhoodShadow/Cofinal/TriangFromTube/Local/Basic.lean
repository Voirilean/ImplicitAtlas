import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# Finite Smooth Chart Affine Simplex Cover of a Compact Smooth Manifold

For any nonempty compact smooth `n`-manifold `B` (Hausdorff, second countable), we construct a
finite family of smooth chart affine `n`-simplices (`ChartSimplex B n`) whose relative interior
images cover `B`, yielding `Nonempty (LocalSimplexCover B n)`.

## Literature alignment
- Munkres, *Elementary Differential Topology*, §10 (chart-covering step in the proof of
  Theorem 10.6).
- Whitney, *Geometric Integration Theory*, Ch. IV §12.
-/

open scoped Classical Manifold ContDiff Topology BigOperators
open Metric Set Finset

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Local

/-- The open (relative interior) standard `n`-simplex in `ℝ^{n+1}`. -/
def openStdSimplex (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  { w | (∀ i, 0 < w i) ∧ ∑ i, w i = 1 }

/-- The barycentric affine combination map `w ↦ ∑ i, w i • v i` of `n + 1` vertices in `ℝ^n`. -/
def baryMap {n : ℕ} (v : Fin (n + 1) → VFC.Rn n) (w : Fin (n + 1) → ℝ) : VFC.Rn n :=
  ∑ i, w i • v i

/-- The closed affine `n`-simplex spanned by `v : Fin (n + 1) → VFC.Rn n`. -/
def closedAffineSimplex {n : ℕ} (v : Fin (n + 1) → VFC.Rn n) : Set (VFC.Rn n) :=
  baryMap v '' stdSimplex ℝ (Fin (n + 1))

/-- The open affine `n`-simplex (relative interior) spanned by `v : Fin (n + 1) → VFC.Rn n`. -/
def openAffineSimplex {n : ℕ} (v : Fin (n + 1) → VFC.Rn n) : Set (VFC.Rn n) :=
  baryMap v '' openStdSimplex n

lemma openStdSimplex_subset_stdSimplex (n : ℕ) :
    openStdSimplex n ⊆ stdSimplex ℝ (Fin (n + 1)) := by
  rintro w ⟨hpos, hsum⟩
  exact ⟨fun i => le_of_lt (hpos i), hsum⟩

lemma openAffineSimplex_subset_closedAffineSimplex {n : ℕ} (v : Fin (n + 1) → VFC.Rn n) :
    openAffineSimplex v ⊆ closedAffineSimplex v :=
  Set.image_subset _ (openStdSimplex_subset_stdSimplex n)

/-- A smooth chart affine `n`-simplex in a smooth `n`-manifold `B`: a chart in the atlas of `B`
together with `n + 1` affinely independent vertices in `ℝ^n` whose closed affine simplex lies
inside `chart.target`. -/
structure ChartSimplex (B : Type) [TopologicalSpace B] (n : ℕ) [ChartedSpace (VFC.Rn n) B] where
  /-- The coordinate chart in the atlas of `B`. -/
  chart : PartialHomeomorph B (VFC.Rn n)
  /-- Membership of `chart` in the atlas of `B`. -/
  chart_mem : chart ∈ atlas (VFC.Rn n) B
  /-- The `n + 1` vertices of the affine `n`-simplex in chart coordinates. -/
  vertices : Fin (n + 1) → VFC.Rn n
  /-- Affine independence of the vertices in `ℝ^n`. -/
  affineIndependent : AffineIndependent ℝ vertices
  /-- The closed affine simplex spanned by `vertices` is contained in `chart.target`. -/
  closed_subset_target : closedAffineSimplex vertices ⊆ chart.target

namespace ChartSimplex

variable {B : Type} [TopologicalSpace B] {n : ℕ} [ChartedSpace (VFC.Rn n) B]

/-- The closed image of a chart affine simplex in `B`. -/
def closedImage (s : ChartSimplex B n) : Set B :=
  s.chart.symm '' closedAffineSimplex s.vertices

/-- The relative interior image of a chart affine simplex in `B`. -/
def openImage (s : ChartSimplex B n) : Set B :=
  s.chart.symm '' openAffineSimplex s.vertices

/-- The barycentric parametrization of a chart affine simplex in `B`. -/
def map (s : ChartSimplex B n) (w : Fin (n + 1) → ℝ) : B :=
  s.chart.symm (baryMap s.vertices w)

lemma openImage_subset_closedImage (s : ChartSimplex B n) :
    s.openImage ⊆ s.closedImage :=
  Set.image_subset _ (openAffineSimplex_subset_closedAffineSimplex s.vertices)

lemma closedImage_subset_source (s : ChartSimplex B n) :
    s.closedImage ⊆ s.chart.source := by
  rintro _ ⟨y, hy, rfl⟩
  exact s.chart.map_target (s.closed_subset_target hy)

lemma openImage_eq_inter_preimage (s : ChartSimplex B n) :
    s.openImage = s.chart.source ∩ s.chart ⁻¹' openAffineSimplex s.vertices := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hyt : y ∈ s.chart.target :=
      s.closed_subset_target (openAffineSimplex_subset_closedAffineSimplex s.vertices hy)
    refine ⟨s.chart.map_target hyt, ?_⟩
    simpa [Set.mem_preimage, s.chart.right_inv hyt] using hy
  · rintro ⟨hx_src, hx_pre⟩
    exact ⟨s.chart x, hx_pre, s.chart.left_inv hx_src⟩

end ChartSimplex

/-- A finite cover of a manifold `B` by the relative interiors of smooth chart affine
`n`-simplices. -/
structure LocalSimplexCover (B : Type) [TopologicalSpace B] (n : ℕ)
    [ChartedSpace (VFC.Rn n) B] where
  /-- Number of chart simplices in the finite cover. -/
  card : ℕ
  /-- The finite family of chart affine `n`-simplices. -/
  simplices : Fin card → ChartSimplex B n
  /-- The relative interior images of the simplices cover `B`. -/
  cover : ∀ x : B, ∃ i : Fin card, x ∈ (simplices i).openImage

section LocalConstruction

private def centeredVertices (n : ℕ) (c : VFC.Rn n) (δ : ℝ) : Fin (n + 1) → VFC.Rn n :=
  let b : VFC.Rn n := ((n : ℝ) + 1)⁻¹ • ∑ k : Fin n, EuclideanSpace.single k (1 : ℝ)
  Fin.snoc (fun k : Fin n => c + δ • (EuclideanSpace.single k (1 : ℝ) - b)) (c - δ • b)

private lemma centeredVertices_vsub_last (n : ℕ) (c : VFC.Rn n) (δ : ℝ) (k : Fin n) :
    centeredVertices n c δ (Fin.castSucc k) - centeredVertices n c δ (Fin.last n) =
      δ • EuclideanSpace.single k (1 : ℝ) := by
  unfold centeredVertices
  rw [Fin.snoc_castSucc, Fin.snoc_last]
  simp only [smul_sub]
  abel

private lemma centeredVertices_baryMap_sub_last {n : ℕ} (c : VFC.Rn n) (δ : ℝ)
    {w : Fin (n + 1) → ℝ} (hw : ∑ i, w i = 1) :
    baryMap (centeredVertices n c δ) w - centeredVertices n c δ (Fin.last n) =
      ∑ k : Fin n, (w (Fin.castSucc k) * δ) • EuclideanSpace.single k (1 : ℝ) := by
  have h1 : centeredVertices n c δ (Fin.last n) =
      ∑ i : Fin (n + 1), w i • centeredVertices n c δ (Fin.last n) := by
    rw [← Finset.sum_smul, hw, one_smul]
  calc baryMap (centeredVertices n c δ) w - centeredVertices n c δ (Fin.last n)
      = ∑ i : Fin (n + 1), w i • centeredVertices n c δ i -
          ∑ i : Fin (n + 1), w i • centeredVertices n c δ (Fin.last n) := by
        unfold baryMap; congr 1
    _ = ∑ i : Fin (n + 1), w i • (centeredVertices n c δ i - centeredVertices n c δ (Fin.last n)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_sub]
    _ = (∑ k : Fin n, w (Fin.castSucc k) •
          (centeredVertices n c δ (Fin.castSucc k) - centeredVertices n c δ (Fin.last n))) +
          w (Fin.last n) • (centeredVertices n c δ (Fin.last n) - centeredVertices n c δ (Fin.last n)) := by
        rw [Fin.sum_univ_castSucc]
    _ = ∑ k : Fin n, (w (Fin.castSucc k) * δ) • EuclideanSpace.single k (1 : ℝ) := by
        simp only [sub_self, smul_zero, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [centeredVertices_vsub_last, smul_smul]

private lemma sum_smul_single_apply {n : ℕ} (a : Fin n → ℝ) (j : Fin n) :
    (∑ k : Fin n, a k • EuclideanSpace.single k (1 : ℝ)) j = a j := by
  classical
  have h : (∑ k : Fin n, a k • EuclideanSpace.single k (1 : ℝ)) j =
      ∑ k : Fin n, (a k • EuclideanSpace.single k (1 : ℝ)) j := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      simp [ih]
  rw [h]
  simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [Ne.symm hkj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma affineIndependent_centeredVertices (n : ℕ) (c : VFC.Rn n) {δ : ℝ} (hδ : δ ≠ 0) :
    AffineIndependent ℝ (centeredVertices n c δ) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ (centeredVertices n c δ) (Fin.last n)]
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.2 i.2
  have hsum_eq : (∑ x : {x : Fin (n + 1) // x ≠ Fin.last n},
      g x • (centeredVertices n c δ x.1 -ᵥ centeredVertices n c δ (Fin.last n))) =
      ∑ j : Fin n, (g ⟨Fin.castSucc j, (Fin.castSucc_lt_last j).ne⟩ * δ) •
        EuclideanSpace.single j (1 : ℝ) := by
    let e : Fin n ≃ {x : Fin (n + 1) // x ≠ Fin.last n} :=
      { toFun := fun j => ⟨Fin.castSucc j, (Fin.castSucc_lt_last j).ne⟩
        invFun := fun x => x.1.castPred x.2
        left_inv := fun j => by simp
        right_inv := fun x => Subtype.ext (by simp) }
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ => ?_
    change g ⟨Fin.castSucc j, (Fin.castSucc_lt_last j).ne⟩ •
        (centeredVertices n c δ (Fin.castSucc j) - centeredVertices n c δ (Fin.last n)) = _
    rw [centeredVertices_vsub_last, smul_smul]
  have hval := congr_arg (fun y : VFC.Rn n => y k) (hsum_eq.symm.trans hg)
  dsimp only at hval
  rw [sum_smul_single_apply] at hval
  simp only [PiLp.zero_apply] at hval
  have hgk : g ⟨Fin.castSucc k, (Fin.castSucc_lt_last k).ne⟩ = 0 :=
    (mul_eq_zero.1 hval).resolve_right hδ
  have hi : i = ⟨Fin.castSucc k, (Fin.castSucc_lt_last k).ne⟩ := Subtype.ext hk.symm
  rw [hi]
  exact hgk

private lemma center_mem_openAffineSimplex (n : ℕ) (c : VFC.Rn n) (δ : ℝ) :
    c ∈ openAffineSimplex (centeredVertices n c δ) := by
  refine ⟨fun _ => ((n : ℝ) + 1)⁻¹, ?_, ?_⟩
  · refine ⟨fun _ => by positivity, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
    exact mul_inv_cancel₀ hpos
  · unfold baryMap
    rw [← Finset.smul_sum]
    set b : VFC.Rn n := ((n : ℝ) + 1)⁻¹ • ∑ k : Fin n, EuclideanSpace.single k (1 : ℝ)
    have hsum : ∑ i : Fin (n + 1), centeredVertices n c δ i = ((n : ℝ) + 1) • c := by
      rw [Fin.sum_univ_castSucc]
      unfold centeredVertices
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin]
      have hnb : ((n : ℝ) + 1) • b = ∑ k : Fin n, EuclideanSpace.single k (1 : ℝ) := by
        dsimp only [b]
        rw [smul_smul, mul_inv_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0), one_smul]
      change n • c + δ • ((∑ k : Fin n, EuclideanSpace.single k (1 : ℝ)) - n • b) + (c - δ • b) =
        ((n : ℝ) + 1) • c
      calc n • c + δ • ((∑ k : Fin n, EuclideanSpace.single k (1 : ℝ)) - n • b) + (c - δ • b)
          = (n • c + c) + δ • ((∑ k : Fin n, EuclideanSpace.single k (1 : ℝ)) - (n • b + b)) := by
            simp only [smul_sub, smul_add]; abel
        _ = ((n : ℝ) + 1) • c + δ • ((∑ k : Fin n, EuclideanSpace.single k (1 : ℝ)) - ((n : ℝ) + 1) • b) := by
            rw [show (n : ℕ) • c + c = ((n : ℝ) + 1) • c by
              rw [add_smul, one_smul, Nat.cast_smul_eq_nsmul]]
            rw [show (n : ℕ) • b + b = ((n : ℝ) + 1) • b by
              rw [add_smul, one_smul, Nat.cast_smul_eq_nsmul]]
        _ = ((n : ℝ) + 1) • c := by
            rw [hnb, sub_self, smul_zero, add_zero]
    rw [hsum, smul_smul, inv_mul_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0), one_smul]

private lemma closedAffineSimplex_centeredVertices_subset_ball (n : ℕ) (c : VFC.Rn n)
    {r : ℝ} (hr : 0 < r) :
    closedAffineSimplex (centeredVertices n c (r / 4)) ⊆ Metric.ball c r := by
  set δ : ℝ := r / 4
  have hδ : 0 < δ := by positivity
  set b : VFC.Rn n := ((n : ℝ) + 1)⁻¹ • ∑ k : Fin n, EuclideanSpace.single k (1 : ℝ)
  have hb_norm : ‖b‖ ≤ 1 := by
    dsimp only [b]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hsum : ‖∑ k : Fin n, EuclideanSpace.single k (1 : ℝ)‖ ≤ (n : ℝ) := by
      calc ‖∑ k : Fin n, EuclideanSpace.single k (1 : ℝ)‖
          ≤ ∑ k : Fin n, ‖EuclideanSpace.single k (1 : ℝ)‖ := norm_sum_le _ _
        _ = ∑ _k : Fin n, (1 : ℝ) := by simp [EuclideanSpace.norm_single]
        _ = (n : ℝ) := by simp
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc ((n : ℝ) + 1)⁻¹ * ‖∑ k : Fin n, EuclideanSpace.single k (1 : ℝ)‖
        ≤ ((n : ℝ) + 1)⁻¹ * (n : ℝ) := by gcongr
      _ ≤ 1 := by
        rw [inv_mul_le_iff₀ hpos]
        linarith
  have hv_norm : ∀ i : Fin (n + 1), ‖centeredVertices n c δ i - c‖ ≤ 2 * δ := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · unfold centeredVertices
      rw [Fin.snoc_last]
      have hsub : c - δ • b - c = -(δ • b) := by abel
      rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
      nlinarith
    · intro k
      unfold centeredVertices
      rw [Fin.snoc_castSucc, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
      have h1 : ‖EuclideanSpace.single k (1 : ℝ) - b‖ ≤ 2 := by
        calc ‖EuclideanSpace.single k (1 : ℝ) - b‖
            ≤ ‖EuclideanSpace.single k (1 : ℝ)‖ + ‖b‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := by
            rw [EuclideanSpace.norm_single, norm_one]
            linarith
          _ = 2 := by norm_num
      nlinarith
  rintro _ ⟨w, ⟨hw_nonneg, hw_sum⟩, rfl⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hdiff : baryMap (centeredVertices n c δ) w - c =
      ∑ i : Fin (n + 1), w i • (centeredVertices n c δ i - c) := by
    have hc : c = ∑ i : Fin (n + 1), w i • c := by
      rw [← Finset.sum_smul, hw_sum, one_smul]
    unfold baryMap
    nth_rw 2 [hc]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => (smul_sub _ _ _).symm
  rw [hdiff]
  have hle : ‖∑ i : Fin (n + 1), w i • (centeredVertices n c δ i - c)‖ ≤ 2 * δ := by
    calc ‖∑ i : Fin (n + 1), w i • (centeredVertices n c δ i - c)‖
        ≤ ∑ i : Fin (n + 1), ‖w i • (centeredVertices n c δ i - c)‖ := norm_sum_le _ _
      _ = ∑ i : Fin (n + 1), w i * ‖centeredVertices n c δ i - c‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nonneg i)]
      _ ≤ ∑ i : Fin (n + 1), w i * (2 * δ) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv_norm i) (hw_nonneg i)
      _ = (∑ i : Fin (n + 1), w i) * (2 * δ) := (Finset.sum_mul _ _ _).symm
      _ = 2 * δ := by rw [hw_sum, one_mul]
  have h2δ : 2 * δ < r := by dsimp only [δ]; linarith
  exact lt_of_le_of_lt hle h2δ

private lemma isOpen_openAffineSimplex_centeredVertices (n : ℕ) (c : VFC.Rn n)
    {δ : ℝ} (hδ : 0 < δ) :
    IsOpen (openAffineSimplex (centeredVertices n c δ)) := by
  let v := centeredVertices n c δ
  have heq : openAffineSimplex v =
      (⋂ k : Fin n, { x : VFC.Rn n | 0 < (x - v (Fin.last n)) k / δ }) ∩
      { x : VFC.Rn n | ∑ k : Fin n, (x - v (Fin.last n)) k / δ < 1 } := by
    ext x
    constructor
    · rintro ⟨w, ⟨hw_pos, hw_sum⟩, rfl⟩
      have hcoord : ∀ k : Fin n, (baryMap v w - v (Fin.last n)) k / δ = w (Fin.castSucc k) := by
        intro k
        rw [centeredVertices_baryMap_sub_last c δ hw_sum, sum_smul_single_apply,
          mul_div_cancel_right₀ _ hδ.ne']
      refine ⟨Set.mem_iInter.2 fun k => ?_, ?_⟩
      · show 0 < (baryMap v w - v (Fin.last n)) k / δ
        rw [hcoord k]
        exact hw_pos (Fin.castSucc k)
      · simp only [Set.mem_setOf_eq, hcoord]
        have hlast := hw_pos (Fin.last n)
        rw [Fin.sum_univ_castSucc] at hw_sum
        linarith
    · rintro ⟨hx_pos, hx_sum⟩
      simp only [Set.mem_iInter, Set.mem_setOf_eq] at hx_pos hx_sum
      let w : Fin (n + 1) → ℝ :=
        Fin.snoc (fun k : Fin n => (x - v (Fin.last n)) k / δ)
          (1 - ∑ k : Fin n, (x - v (Fin.last n)) k / δ)
      have hw_pos : ∀ i : Fin (n + 1), 0 < w i := by
        intro i
        refine Fin.lastCases ?_ ?_ i
        · simp only [w, Fin.snoc_last]; linarith
        · intro k; simp only [w, Fin.snoc_castSucc]; exact hx_pos k
      have hw_sum : ∑ i : Fin (n + 1), w i = 1 := by
        rw [Fin.sum_univ_castSucc]
        simp only [w, Fin.snoc_castSucc, Fin.snoc_last]
        ring
      refine ⟨w, ⟨hw_pos, hw_sum⟩, ?_⟩
      have hdiff : baryMap v w - v (Fin.last n) = x - v (Fin.last n) := by
        ext j
        rw [centeredVertices_baryMap_sub_last c δ hw_sum, sum_smul_single_apply]
        simp only [w, Fin.snoc_castSucc, div_mul_cancel₀ _ hδ.ne']
      exact sub_left_inj.1 hdiff
  rw [heq]
  have hcont_coord : ∀ k : Fin n, Continuous fun x : VFC.Rn n => (x - v (Fin.last n)) k / δ := by
    intro k
    exact (((EuclideanSpace.proj k).continuous.comp
      (continuous_id.sub continuous_const)).div_const δ)
  refine IsOpen.inter ?_ ?_
  · exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (hcont_coord k)
  · exact isOpen_lt (continuous_finset_sum _ fun k _ => hcont_coord k) continuous_const

private lemma exists_chartSimplex_at {B : Type} [TopologicalSpace B] {n : ℕ}
    [ChartedSpace (VFC.Rn n) B] (p : B) :
    ∃ s : ChartSimplex B n, p ∈ s.openImage ∧ IsOpen s.openImage := by
  let e := chartAt (VFC.Rn n) p
  have hp_src : p ∈ e.source := mem_chart_source (VFC.Rn n) p
  have hp_tgt : e p ∈ e.target := e.map_source hp_src
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.open_target (e p) hp_tgt
  let δ : ℝ := r / 4
  have hδ : 0 < δ := by positivity
  let s : ChartSimplex B n :=
    { chart := e
      chart_mem := chart_mem_atlas (VFC.Rn n) p
      vertices := centeredVertices n (e p) δ
      affineIndependent := affineIndependent_centeredVertices n (e p) hδ.ne'
      closed_subset_target :=
        (closedAffineSimplex_centeredVertices_subset_ball n (e p) hr).trans hball }
  refine ⟨s, ?_, ?_⟩
  · refine ⟨e p, center_mem_openAffineSimplex n (e p) δ, e.left_inv hp_src⟩
  · rw [ChartSimplex.openImage_eq_inter_preimage]
    exact e.continuousOn_toFun.isOpen_inter_preimage e.open_source
      (isOpen_openAffineSimplex_centeredVertices n (e p) hδ)

end LocalConstruction

/-- Every nonempty compact smooth `n`-manifold admits a finite cover by the relative interiors
of smooth chart affine `n`-simplices. -/
theorem proved :
    ∀ (B : Type) [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
      [Nonempty B] (n : ℕ) [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B],
      Nonempty (LocalSimplexCover B n) := by
  intro B _ _ _ _ _ n _ _
  choose s hs_mem hs_open using fun p : B => exists_chartSimplex_at (B := B) (n := n) p
  have hcover : (Set.univ : Set B) ⊆ ⋃ p : B, (s p).openImage := by
    intro x _
    exact Set.mem_iUnion.2 ⟨x, hs_mem x⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun p : B => (s p).openImage) hs_open hcover
  let eqv := t.equivFin.symm
  refine ⟨{
    card := t.card
    simplices := fun i => s (eqv i).1
    cover := fun x => by
      have hx : x ∈ ⋃ p ∈ t, (s p).openImage := ht (Set.mem_univ x)
      rcases Set.mem_iUnion₂.1 hx with ⟨p, hp, hxp⟩
      refine ⟨t.equivFin ⟨p, hp⟩, ?_⟩
      simpa [eqv] using hxp
  }⟩

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Local
end
