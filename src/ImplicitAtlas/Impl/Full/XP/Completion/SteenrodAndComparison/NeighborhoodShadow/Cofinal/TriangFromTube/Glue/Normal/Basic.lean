import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Local.Basic

/-!
# Normal Refinement of a Finite Chart Affine Simplex Cover

Given a finite chart affine simplex cover `C : LocalSimplexCover B n` of a compact Hausdorff
space `B` modeled on `VFC.Rn n`, we construct a refined cover `C' : LocalSimplexCover B n`
such that the closed image of every simplex in `C'` is contained in the relative interior image
`openImage` of some simplex in `C`.

## Literature alignment
- Munkres, *Elementary Differential Topology*, §10 (normal cover refinement step in Theorem 10.6).
- Whitney, *Geometric Integration Theory*, Ch. IV §12.
-/

open scoped Classical Manifold ContDiff Topology BigOperators
open Metric Set Finset
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Local

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Normal

private lemma isOpen_openAffineSimplex {n : ℕ} (v : Fin (n + 1) → VFC.Rn n)
    (hv : AffineIndependent ℝ v) :
    IsOpen (openAffineSimplex v) := by
  let v0 : VFC.Rn n := v (Fin.last n)
  let L : (Fin n → ℝ) →ₗ[ℝ] VFC.Rn n :=
    { toFun := fun c => ∑ k : Fin n, c k • (v (Fin.castSucc k) - v0)
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hli := (affineIndependent_iff_linearIndependent_vsub ℝ v (Fin.last n)).1 hv
    rw [Fintype.linearIndependent_iff] at hli
    let eIdx : Fin n ≃ {x : Fin (n + 1) // x ≠ Fin.last n} :=
      { toFun := fun k => ⟨Fin.castSucc k, (Fin.castSucc_lt_last k).ne⟩
        invFun := fun x => x.1.castPred x.2
        left_inv := fun k => by simp
        right_inv := fun x => Subtype.ext (by simp) }
    have hsum : ∑ x : {x : Fin (n + 1) // x ≠ Fin.last n},
        c (eIdx.symm x) • (v x.1 -ᵥ v (Fin.last n)) = 0 := by
      rw [← Equiv.sum_comp eIdx]
      simpa [L, v0, vsub_eq_sub, eIdx] using hc
    funext k
    have hk := hli (fun x => c (eIdx.symm x)) hsum (eIdx k)
    simpa [eIdx] using hk
  have hfin : Module.finrank ℝ (Fin n → ℝ) = Module.finrank ℝ (VFC.Rn n) := by
    rw [Module.finrank_fin_fun, finrank_euclideanSpace_fin]
  have hL_bij : Function.Bijective L :=
    ⟨hL_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hL_inj⟩
  let e : (Fin n → ℝ) ≃ₗ[ℝ] VFC.Rn n := LinearEquiv.ofBijective L hL_bij
  have hbary : ∀ w : Fin (n + 1) → ℝ, ∑ i, w i = 1 →
      baryMap v w - v0 = e (fun k => w (Fin.castSucc k)) := by
    intro w hw
    have hv0 : v0 = ∑ i : Fin (n + 1), w i • v0 := by
      rw [← Finset.sum_smul, hw, one_smul]
    calc baryMap v w - v0
        = ∑ i : Fin (n + 1), w i • v i - ∑ i : Fin (n + 1), w i • v0 := by
          unfold baryMap; congr 1
      _ = ∑ i : Fin (n + 1), w i • (v i - v0) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => (smul_sub _ _ _).symm
      _ = (∑ k : Fin n, w (Fin.castSucc k) • (v (Fin.castSucc k) - v0)) +
            w (Fin.last n) • (v (Fin.last n) - v0) := by
          rw [Fin.sum_univ_castSucc]
      _ = e (fun k => w (Fin.castSucc k)) := by
          simp [e, L, v0]
  have heq : openAffineSimplex v =
      (⋂ k : Fin n, { x : VFC.Rn n | 0 < e.symm (x - v0) k }) ∩
      { x : VFC.Rn n | ∑ k : Fin n, e.symm (x - v0) k < 1 } := by
    ext x
    constructor
    · rintro ⟨w, ⟨hw_pos, hw_sum⟩, rfl⟩
      have hcoord : e.symm (baryMap v w - v0) = fun k => w (Fin.castSucc k) := by
        rw [hbary w hw_sum, LinearEquiv.symm_apply_apply]
      refine ⟨Set.mem_iInter.2 fun k => ?_, ?_⟩
      · show 0 < e.symm (baryMap v w - v0) k
        rw [hcoord]
        exact hw_pos (Fin.castSucc k)
      · simp only [Set.mem_setOf_eq, hcoord]
        have hlast := hw_pos (Fin.last n)
        rw [Fin.sum_univ_castSucc] at hw_sum
        linarith
    · rintro ⟨hx_pos, hx_sum⟩
      simp only [Set.mem_iInter, Set.mem_setOf_eq] at hx_pos hx_sum
      let c : Fin n → ℝ := e.symm (x - v0)
      let w : Fin (n + 1) → ℝ := Fin.snoc c (1 - ∑ k : Fin n, c k)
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
      have hdiff : baryMap v w - v0 = x - v0 := by
        rw [hbary w hw_sum]
        have hc : (fun k => w (Fin.castSucc k)) = c := by
          funext k; simp [w]
        rw [hc]
        exact e.apply_symm_apply (x - v0)
      exact sub_left_inj.1 hdiff
  rw [heq]
  have hcont_symm : Continuous fun x : VFC.Rn n => e.symm (x - v0) :=
    e.symm.toLinearMap.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
  have hcont_coord : ∀ k : Fin n, Continuous fun x : VFC.Rn n => e.symm (x - v0) k :=
    fun k => (continuous_apply k).comp hcont_symm
  refine IsOpen.inter ?_ ?_
  · exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (hcont_coord k)
  · exact isOpen_lt (continuous_finset_sum _ fun k _ => hcont_coord k) continuous_const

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

private lemma sum_smul_single_apply {n : ℕ} (a : Fin n → ℝ) (j : Fin n) :
    (∑ k : Fin n, a k • EuclideanSpace.single k (1 : ℝ)) j = a j := by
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
    exact mul_inv_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0)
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

private lemma exists_refined_simplex_at {B : Type} [TopologicalSpace B] {n : ℕ}
    [ChartedSpace (VFC.Rn n) B] (C : LocalSimplexCover B n) (p : B) :
    ∃ (s' : ChartSimplex B n) (j : Fin C.card),
      p ∈ s'.openImage ∧ IsOpen s'.openImage ∧ s'.closedImage ⊆ (C.simplices j).openImage := by
  obtain ⟨j, hp_open⟩ := C.cover p
  let s := C.simplices j
  have hp_inter : p ∈ s.chart.source ∧ s.chart p ∈ openAffineSimplex s.vertices := by
    rwa [ChartSimplex.openImage_eq_inter_preimage] at hp_open
  have hopen_aff : IsOpen (openAffineSimplex s.vertices) :=
    isOpen_openAffineSimplex s.vertices s.affineIndependent
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen_aff (s.chart p) hp_inter.2
  let δ : ℝ := r / 4
  have hδ : 0 < δ := by positivity
  have hsub_open : closedAffineSimplex (centeredVertices n (s.chart p) δ) ⊆
      openAffineSimplex s.vertices :=
    (closedAffineSimplex_centeredVertices_subset_ball n (s.chart p) hr).trans hball
  let s' : ChartSimplex B n :=
    { chart := s.chart
      chart_mem := s.chart_mem
      vertices := centeredVertices n (s.chart p) δ
      affineIndependent := affineIndependent_centeredVertices n (s.chart p) hδ.ne'
      closed_subset_target :=
        hsub_open.trans ((openAffineSimplex_subset_closedAffineSimplex s.vertices).trans
          s.closed_subset_target) }
  refine ⟨s', j, ?_, ?_, ?_⟩
  · refine ⟨s.chart p, center_mem_openAffineSimplex n (s.chart p) δ, s.chart.left_inv hp_inter.1⟩
  · rw [ChartSimplex.openImage_eq_inter_preimage]
    exact s.chart.continuousOn_toFun.isOpen_inter_preimage s.chart.open_source
      (isOpen_openAffineSimplex s'.vertices s'.affineIndependent)
  · exact Set.image_subset s.chart.symm hsub_open

theorem proved :
    ∀ (B : Type) [TopologicalSpace B] [T2Space B] [CompactSpace B] [Nonempty B]
      (n : ℕ) [ChartedSpace (VFC.Rn n) B] (C : LocalSimplexCover B n),
      ∃ C' : LocalSimplexCover B n,
        ∀ i : Fin C'.card, ∃ j : Fin C.card,
          (C'.simplices i).closedImage ⊆ (C.simplices j).openImage := by
  intro B _ _ _ _ n _ C
  choose s' j hs'_mem hs'_open hs'_sub using fun p : B => exists_refined_simplex_at C p
  have hcover : (Set.univ : Set B) ⊆ ⋃ p : B, (s' p).openImage := by
    intro x _
    exact Set.mem_iUnion.2 ⟨x, hs'_mem x⟩
  obtain ⟨t, ht⟩ :=
    isCompact_univ.elim_finite_subcover (fun p : B => (s' p).openImage) hs'_open hcover
  let eqv := t.equivFin.symm
  refine ⟨{
    card := t.card
    simplices := fun i => s' (eqv i).1
    cover := fun x => by
      have hx : x ∈ ⋃ p ∈ t, (s' p).openImage := ht (Set.mem_univ x)
      rcases Set.mem_iUnion₂.1 hx with ⟨p, hp, hxp⟩
      refine ⟨t.equivFin ⟨p, hp⟩, ?_⟩
      simpa [eqv] using hxp
  }, fun i => ⟨j (eqv i).1, hs'_sub (eqv i).1⟩⟩

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Normal
end
