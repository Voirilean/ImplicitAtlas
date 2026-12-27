/-
Pardon, *The implicit atlas theorem*, §5.3, first step of the proof of (5.3.3): a continuous
homotopy of sections with compact zero track is replaced by a smooth section over `B × [0,1]`
which is constant in time near both ends and has compact zero set near the track.
-/
import Mathlib
import ImplicitAtlas.Specs.Full.SA.SectionAtlas
import ImplicitAtlas.Specs.Full.SA.ThomEuler

open Set Function Bundle TopologicalSpace
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Smooth

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

/-! ### σ-compactness of connected components -/

theorem sigmaCompact_of_preconnected (X : Type) [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [ParacompactSpace X] [PreconnectedSpace X] : SigmaCompactSpace X := by
  rcases isEmpty_or_nonempty X with h | ⟨⟨x0⟩⟩
  · infer_instance
  have hV : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ IsCompact (closure V) := fun x => by
    obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds x
    exact ⟨interior K, isOpen_interior, mem_interior_iff_mem_nhds.2 hx,
      hK.closure_of_subset interior_subset⟩
  choose V hVo hVx hVc using hV
  obtain ⟨W, hWo, hWu, hWl, hWV⟩ :=
    precise_refinement V hVo (eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, hVx x⟩)
  have hWc : ∀ x, IsCompact (closure (W x)) := fun x =>
    (hVc x).of_isClosed_subset isClosed_closure (closure_mono (hWV x))
  have hfin : ∀ x, {y | (W x ∩ W y).Nonempty}.Finite := fun x =>
    (hWl.finite_nonempty_inter_compact (hWc x)).subset fun y hy => by
      obtain ⟨z, hzx, hzy⟩ := hy
      exact ⟨z, hzy, subset_closure hzx⟩
  have hcov : ∀ z : X, ∃ y, z ∈ W y := fun z => mem_iUnion.1 (hWu ▸ mem_univ z)
  obtain ⟨y0, hy0⟩ := hcov x0
  let N : ℕ → Set X := fun n =>
    Nat.rec {y0} (fun _ s => s ∪ ⋃ x ∈ s, {y | (W x ∩ W y).Nonempty}) n
  have hN : ∀ n, (N n).Finite := by
    intro n
    induction n with
    | zero => exact finite_singleton _
    | succ n ih => exact ih.union (ih.biUnion fun x _ => hfin x)
  set R : Set X := ⋃ n, N n with hRdef
  have hstep : ∀ x ∈ R, ∀ y, (W x ∩ W y).Nonempty → y ∈ R := by
    intro x hx y hy
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨n + 1, Or.inr (mem_biUnion hn hy)⟩
  set U : Set X := ⋃ y ∈ R, W y with hUdef
  have hUo : IsOpen U := isOpen_biUnion fun y _ => hWo y
  have hUc : IsClosed U := by
    rw [← isOpen_compl_iff]
    have : Uᶜ = ⋃ y ∈ Rᶜ, W y := by
      ext z
      constructor
      · intro hz
        obtain ⟨y, hy⟩ := hcov z
        exact mem_biUnion (fun hyR => hz (mem_biUnion hyR hy)) hy
      · intro hz hzU
        obtain ⟨y, hyR, hzy⟩ := mem_iUnion₂.1 hz
        obtain ⟨x, hxR, hzx⟩ := mem_iUnion₂.1 hzU
        exact hyR (hstep x hxR y ⟨z, hzx, hzy⟩)
    rw [this]
    exact isOpen_biUnion fun y _ => hWo y
  have hy0R : y0 ∈ R := mem_iUnion.2 ⟨0, rfl⟩
  have hU : U = univ := IsClopen.eq_univ ⟨hUc, hUo⟩ ⟨x0, mem_biUnion hy0R hy0⟩
  have hR : R.Countable := countable_iUnion fun n => (hN n).countable
  refine isSigmaCompact_univ_iff.1 ?_
  have hc : (univ : Set X) = ⋃ y : R, closure (W y.1) := by
    refine (eq_univ_of_univ_subset ?_).symm
    rw [← hU]
    intro z hz
    obtain ⟨y, hyR, hzy⟩ := mem_iUnion₂.1 hz
    exact mem_iUnion.2 ⟨⟨y, hyR⟩, subset_closure hzy⟩
  rw [hc]
  have := hR.to_subtype
  exact isSigmaCompact_iUnion _ fun y => (hWc y.1).isSigmaCompact

theorem isSigmaCompact_component {B : Type} [TopologicalSpace B] [T2Space B] [MetrizableSpace B]
    [LocallyCompactSpace B] [LocallyConnectedSpace B] (b : B) :
    IsSigmaCompact (connectedComponent b) := by
  have : LocallyCompactSpace (connectedComponent b) :=
    (isOpen_connectedComponent (x := b)).locallyCompactSpace
  have : ParacompactSpace (connectedComponent b) := by
    letI := TopologicalSpace.metrizableSpaceMetric (connectedComponent b)
    infer_instance
  have : PreconnectedSpace (connectedComponent b) :=
    Subtype.preconnectedSpace isPreconnected_connectedComponent
  exact isSigmaCompact_iff_sigmaCompactSpace.2 (sigmaCompact_of_preconnected _)

/-! ### Smoothness of the inclusion `[0,1] → ℝ` -/

theorem contMDiff_val_Icc :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (fun t : Icc (0 : ℝ) 1 => (t : ℝ)) := by
  intro t
  rw [contMDiffAt_iff]
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have hc : Continuous fun u : EuclideanSpace ℝ (Fin 1) => u 0 := continuous_apply 0
  have hs : ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin 1) => u 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hrange : ∀ u ∈ range (𝓡∂ 1), (0 : ℝ) ≤ u 0 := by
    intro u hu
    rw [range_modelWithCornersEuclideanHalfSpace] at hu
    exact hu
  have hsymm : ∀ u : EuclideanSpace ℝ (Fin 1), (0 : ℝ) ≤ u 0 →
      ((𝓡∂ 1).symm u).val 0 = u 0 := by
    intro u hu
    change (Function.update u 0 (max (u 0) 0)) 0 = u 0
    rw [Function.update_self, max_eq_left hu]
  by_cases ht : (t : ℝ) < 1
  · have hchart : chartAt (EuclideanHalfSpace 1) t = IccLeftChart 0 1 := if_pos ht
    have h0 : (extChartAt (𝓡∂ 1) t t) 0 = (t : ℝ) := by
      rw [extChartAt_coe, Function.comp_apply, hchart]
      change (t : ℝ) - 0 = (t : ℝ)
      ring
    have hmem : extChartAt (𝓡∂ 1) t t ∈ range (𝓡∂ 1) := by
      rw [extChartAt_coe]
      exact mem_range_self _
    refine (hs.contDiffWithinAt (s := range (𝓡∂ 1))).congr_of_eventuallyEq_of_mem ?_ hmem
    have hlt : ∀ᶠ u in 𝓝[range (𝓡∂ 1)] (extChartAt (𝓡∂ 1) t t), u 0 < 1 :=
      nhdsWithin_le_nhds (hc.continuousAt.eventually_lt continuousAt_const (by rw [h0]; exact ht))
    filter_upwards [hlt, self_mem_nhdsWithin] with u hu hur
    have hu0 := hrange u hur
    simp only [Function.comp_apply, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq,
      extChartAt_coe_symm, hchart]
    change min (((𝓡∂ 1).symm u).val 0 + 0) 1 = u 0
    rw [hsymm u hu0, add_zero, min_eq_left hu.le]
  · have ht1 : (t : ℝ) = 1 := le_antisymm t.2.2 (not_lt.1 ht)
    have hchart : chartAt (EuclideanHalfSpace 1) t = IccRightChart 0 1 := if_neg ht
    have h0 : (extChartAt (𝓡∂ 1) t t) 0 = 1 - (t : ℝ) := by
      rw [extChartAt_coe, Function.comp_apply, hchart]
      rfl
    have hmem : extChartAt (𝓡∂ 1) t t ∈ range (𝓡∂ 1) := by
      rw [extChartAt_coe]
      exact mem_range_self _
    refine ((contDiff_const.sub hs).contDiffWithinAt
      (s := range (𝓡∂ 1))).congr_of_eventuallyEq_of_mem (f := fun u => (1 : ℝ) - u 0) ?_ hmem
    have hlt : ∀ᶠ u in 𝓝[range (𝓡∂ 1)] (extChartAt (𝓡∂ 1) t t), u 0 < 1 :=
      nhdsWithin_le_nhds (hc.continuousAt.eventually_lt continuousAt_const
        (by rw [h0, ht1]; norm_num))
    filter_upwards [hlt, self_mem_nhdsWithin] with u hu hur
    have hu0 := hrange u hur
    simp only [Function.comp_apply, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq,
      extChartAt_coe_symm, hchart]
    change max (1 - ((𝓡∂ 1).symm u).val 0) 0 = 1 - u 0
    rw [hsymm u hu0, max_eq_left (by linarith)]

/-! ### Smooth partitions of unity on `B × [0,1]` without σ-compactness -/

section Partition

variable {B : Type} [TopologicalSpace B] [T2Space B] [MetrizableSpace B] {n : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]

theorem urysohn_cyl {s t : Set (B × Icc (0 : ℝ) 1)} (hs : IsClosed s) (ht : IsClosed t)
    (hd : Disjoint s t) :
    ∃ f : C(B × Icc (0 : ℝ) 1, ℝ),
      ContMDiff (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) 𝓘(ℝ) ∞ f ∧ EqOn f 0 s ∧ EqOn f 1 t ∧
        ∀ x, f x ∈ Icc (0 : ℝ) 1 := by
  classical
  have : LocallyCompactSpace B := ChartedSpace.locallyCompactSpace (VFC.Rn n) B
  have : LocallyConnectedSpace B := ChartedSpace.locallyConnectedSpace (VFC.Rn n) B
  let V : ConnectedComponents B → Opens (B × Icc (0 : ℝ) 1) := fun c =>
    ⟨Prod.fst ⁻¹' connectedComponent c.out, isOpen_connectedComponent.preimage continuous_fst⟩
  have hmk : ∀ c : ConnectedComponents B, ConnectedComponents.mk c.out = c := fun c =>
    Quotient.out_eq c
  have hmemV : ∀ q : B × Icc (0 : ℝ) 1, q ∈ V (ConnectedComponents.mk q.1) := by
    intro q
    have h := ConnectedComponents.coe_eq_coe.1 (hmk (ConnectedComponents.mk q.1))
    change q.1 ∈ connectedComponent (ConnectedComponents.mk q.1).out
    rw [h]
    exact mem_connectedComponent
  have hsig : ∀ c, SigmaCompactSpace (V c) := by
    intro c
    refine isSigmaCompact_iff_sigmaCompactSpace.1 ?_
    obtain ⟨K, hK, hKu⟩ := isSigmaCompact_component c.out
    refine ⟨fun m => K m ×ˢ univ, fun m => (hK m).prod isCompact_univ, ?_⟩
    rw [← iUnion_prod_const, hKu]
    ext q
    exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩
  have hex : ∀ c, ∃ f : C^∞⟮𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1), V c; 𝓘(ℝ), ℝ⟯,
      EqOn f 0 (Subtype.val ⁻¹' s) ∧ EqOn f 1 (Subtype.val ⁻¹' t) ∧
        ∀ x, f x ∈ Icc (0 : ℝ) 1 := by
    intro c
    have := hsig c
    exact exists_smooth_zero_one_of_isClosed _ (hs.preimage continuous_subtype_val)
      (ht.preimage continuous_subtype_val) (hd.preimage _)
  choose g hg0 hg1 hgI using hex
  let g' : ConnectedComponents B → B × Icc (0 : ℝ) 1 → ℝ := fun c q =>
    if h : q ∈ V c then g c ⟨q, h⟩ else 0
  let f : B × Icc (0 : ℝ) 1 → ℝ := fun q => g' (ConnectedComponents.mk q.1) q
  have hfg : ∀ q, f q = g (ConnectedComponents.mk q.1) ⟨q, hmemV q⟩ := fun q =>
    dif_pos (hmemV q)
  have hsm : ContMDiff (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) 𝓘(ℝ) ∞ f := by
    intro q0
    set c := ConnectedComponents.mk q0.1 with hc
    have h1 : ContMDiffAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) 𝓘(ℝ) ∞ (g' c) q0 := by
      refine (contMDiffAt_subtype_iff (U := V c) (x := ⟨q0, hmemV q0⟩)).1 ?_
      have e : (fun x : V c => g' c x) = g c := by
        funext x
        exact dif_pos x.2
      rw [e]
      exact (g c).contMDiff.contMDiffAt
    refine h1.congr_of_eventuallyEq ?_
    have hopen : IsOpen (Prod.fst ⁻¹' connectedComponent q0.1 : Set (B × Icc (0 : ℝ) 1)) :=
      isOpen_connectedComponent.preimage continuous_fst
    filter_upwards [hopen.mem_nhds (mem_connectedComponent (x := q0.1))] with q hq
    have : ConnectedComponents.mk q.1 = c :=
      ConnectedComponents.coe_eq_coe'.2 hq
    change g' (ConnectedComponents.mk q.1) q = g' c q
    rw [this]
  refine ⟨⟨f, hsm.continuous⟩, hsm, fun q hq => ?_, fun q hq => ?_, fun q => ?_⟩
  · change f q = 0
    rw [hfg]
    exact hg0 _ hq
  · change f q = 1
    rw [hfg]
    exact hg1 _ hq
  · change f q ∈ Icc (0 : ℝ) 1
    rw [hfg]
    exact hgI _ _

theorem exists_partition_cyl {κ : Type} (U : κ → Set (B × Icc (0 : ℝ) 1))
    (hU : ∀ i, IsOpen (U i)) (hc : univ ⊆ ⋃ i, U i) :
    ∃ f : SmoothPartitionOfUnity κ (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (B × Icc (0 : ℝ) 1) univ,
      f.IsSubordinate U := by
  have : ParacompactSpace (B × Icc (0 : ℝ) 1) := by
    letI := TopologicalSpace.metrizableSpaceMetric (B × Icc (0 : ℝ) 1)
    infer_instance
  have : NormalSpace (B × Icc (0 : ℝ) 1) := by
    letI := TopologicalSpace.metrizableSpaceMetric (B × Icc (0 : ℝ) 1)
    infer_instance
  obtain ⟨f, hf, hfU⟩ := BumpCovering.exists_isSubordinate_of_prop
    (ContMDiff (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) 𝓘(ℝ) ∞)
    (fun s t hs ht hd => urysohn_cyl (n := n) hs ht hd) isClosed_univ U hU hc
  exact ⟨f.toSmoothPartitionOfUnity hf, hfU.toSmoothPartitionOfUnity hf⟩

end Partition

/-! ### A fibre inner product -/

section Inner

variable {B : Type} [TopologicalSpace B] {r : ℕ} {E : B → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  (ρ : PartitionOfUnity B B univ)

variable (r E) in
/-- The fibre coordinate in the trivialization centred at `x`. -/
def coord (x b : B) : E b →L[ℝ] VFC.Rn r :=
  (trivializationAt (VFC.Rn r) E x).continuousLinearMapAt ℝ b

theorem coord_eq {x b : B} (hb : b ∈ (trivializationAt (VFC.Rn r) E x).baseSet) (v : E b) :
    coord r E x b v = (trivializationAt (VFC.Rn r) E x ⟨b, v⟩).2 := by
  unfold coord
  rw [Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply, if_pos hb]

variable (r) in
/-- The bilinear form obtained by averaging the Euclidean form of the trivializations. -/
def bil (b : B) (v w : E b) : ℝ := ∑ᶠ x, ρ x b * ⟪coord r E x b v, coord r E x b w⟫_ℝ

theorem bil_eq_sum (b : B) (v w : E b) :
    bil r ρ b v w = ∑ x ∈ (ρ.locallyFinite.point_finite b).toFinset,
      ρ x b * ⟪coord r E x b v, coord r E x b w⟫_ℝ := by
  refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
  rw [Finite.coe_toFinset]
  exact left_ne_zero_of_mul hx

theorem bil_add (b : B) (v v' w : E b) : bil r ρ b (v + v') w = bil r ρ b v w + bil r ρ b v' w := by
  simp only [bil_eq_sum, map_add, inner_add_left, mul_add, Finset.sum_add_distrib]

theorem bil_smul (b : B) (a : ℝ) (v w : E b) : bil r ρ b (a • v) w = a * bil r ρ b v w := by
  simp only [bil_eq_sum, map_smul, real_inner_smul_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem bil_zero (b : B) (w : E b) : bil r ρ b 0 w = 0 := by
  have := bil_smul (r := r) ρ b 0 0 w
  rwa [zero_smul, zero_mul] at this

theorem bil_finsum {κ : Type} (b : B) (w : E b) (v : κ → E b) (a : κ → ℝ)
    (s : Finset κ) : bil r ρ b (∑ i ∈ s, a i • v i) w = ∑ i ∈ s, a i * bil r ρ b (v i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bil_zero]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, bil_add, bil_smul, ih]

theorem bil_self_pos (hρ : ρ.IsSubordinate fun x => (trivializationAt (VFC.Rn r) E x).baseSet)
    (b : B) (v : E b) (hv : v ≠ 0) : 0 < bil r ρ b v v := by
  obtain ⟨x, hx⟩ := ρ.exists_pos (mem_univ b)
  have hb : b ∈ (trivializationAt (VFC.Rn r) E x).baseSet :=
    hρ x (subset_tsupport _ hx.ne')
  have hcx : coord r E x b v ≠ 0 := by
    have h : coord r E x b v =
        (trivializationAt (VFC.Rn r) E x).continuousLinearEquivAt ℝ b hb v := by
      rw [coord_eq hb]
      rfl
    rw [h]
    exact fun h0 => hv
      (((trivializationAt (VFC.Rn r) E x).continuousLinearEquivAt ℝ b hb).map_eq_zero_iff.1 h0)
  rw [bil_eq_sum]
  refine Finset.sum_pos' (fun y _ => mul_nonneg (ρ.nonneg y b) real_inner_self_nonneg)
    ⟨x, ?_, mul_pos hx (lt_of_le_of_ne real_inner_self_nonneg
      (Ne.symm (inner_self_ne_zero.2 hcx)))⟩
  rw [Finite.mem_toFinset]
  exact hx.ne'

theorem continuous_bil (hρ : ρ.IsSubordinate fun x => (trivializationAt (VFC.Rn r) E x).baseSet)
    {N : Type} [TopologicalSpace N] (p : N → B) (hp : Continuous p)
    (σ τ : ∀ q, E (p q))
    (hσ : Continuous fun q => (⟨p q, σ q⟩ : TotalSpace (VFC.Rn r) E))
    (hτ : Continuous fun q => (⟨p q, τ q⟩ : TotalSpace (VFC.Rn r) E)) :
    Continuous fun q => bil r ρ (p q) (σ q) (τ q) := by
  refine continuous_finsum (fun x => ?_)
    ((ρ.locallyFinite.preimage_continuous hp).subset fun x q hq => left_ne_zero_of_mul hq)
  rw [continuous_iff_continuousAt]
  intro q0
  by_cases hq : p q0 ∈ (trivializationAt (VFC.Rn r) E x).baseSet
  · have hO : p ⁻¹' (trivializationAt (VFC.Rn r) E x).baseSet ∈ 𝓝 q0 :=
      ((trivializationAt (VFC.Rn r) E x).open_baseSet.preimage hp).mem_nhds hq
    have key : ∀ (μ : ∀ q, E (p q)),
        Continuous (fun q => (⟨p q, μ q⟩ : TotalSpace (VFC.Rn r) E)) →
        ContinuousAt (fun q => coord r E x (p q) (μ q)) q0 := by
      intro μ hμ
      have h1 : ContinuousAt
          (fun q => (trivializationAt (VFC.Rn r) E x ⟨p q, μ q⟩).2) q0 := by
        refine continuousAt_snd.comp (ContinuousAt.comp ?_ hμ.continuousAt)
        exact (trivializationAt (VFC.Rn r) E x).toPartialHomeomorph.continuousAt
          ((trivializationAt (VFC.Rn r) E x).mem_source.2 hq)
      refine h1.congr ?_
      filter_upwards [hO] with q hq'
      exact (coord_eq hq' _).symm
    exact ((ρ x).continuous.comp hp).continuousAt.mul ((key σ hσ).inner (key τ hτ))
  · have hns : p q0 ∉ tsupport (ρ x) := fun h => hq (hρ x h)
    have h0 : ∀ᶠ q in 𝓝 q0, ρ x (p q) = 0 :=
      hp.continuousAt.eventually (not_mem_tsupport_iff_eventuallyEq.1 hns)
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [h0] with q hq'
    rw [hq', zero_mul]

end Inner

/-! ### The smooth section -/

theorem proved :
    ∀ (B : Type) [TopologicalSpace B] [T2Space B] [MetrizableSpace B] (n r : ℕ)
      [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
      (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
      [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
      [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
      [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
      (s s' : VFC.Sec n r E) (H : SectionHomotopy r E),
      (∀ b, H.val (b, 0) = s b) → (∀ b, H.val (b, 1) = s' b) →
      compactZeroTrack (zeroSectionSet r (E := E)) (H.toMap r) →
    ∀ U : Opens B,
      (∀ (b : B) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → H.val (b, t) = 0 → b ∈ U) →
    ∃ S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
        (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)),
      (∀ (x : B) (t : Set.Icc (0 : ℝ) 1), t.val ≤ 1 / 3 → S (x, t) = s x) ∧
      (∀ (x : B) (t : Set.Icc (0 : ℝ) 1), 2 / 3 ≤ t.val → S (x, t) = s' x) ∧
      (∀ q : B × Set.Icc (0 : ℝ) 1, S q = 0 → q.1 ∈ U) ∧
      IsCompact {q : B × Set.Icc (0 : ℝ) 1 | S q = 0} := by
  intro B _ _ _ n r _ _ E _ _ _ _ _ _ _ s s' H h0 h1 hZ U hU
  have : LocallyCompactSpace B := ChartedSpace.locallyCompactSpace (VFC.Rn n) B
  have : ParacompactSpace B := by
    letI := TopologicalSpace.metrizableSpaceMetric B
    infer_instance
  have : NormalSpace B := by
    letI := TopologicalSpace.metrizableSpaceMetric B
    infer_instance
  -- the compact projection of the zero track
  set K : Set B := Prod.fst '' {y : B × ℝ | y.2 ∈ Set.Icc (0 : ℝ) 1 ∧
    H.toMap r y ∈ zeroSectionSet r (E := E)} with hKdef
  have hK : IsCompact K := hZ.image continuous_fst
  have hKU : K ⊆ U := by
    rintro b ⟨⟨b', t⟩, ⟨ht, hz⟩, rfl⟩
    exact hU b' t ht hz
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK U.isOpen hKU
  set W : Set B := interior L with hWdef
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (s := (univ : Set B)) isClosed_univ
    (fun x => (trivializationAt (VFC.Rn r) E x).baseSet)
    (fun x => (trivializationAt (VFC.Rn r) E x).open_baseSet)
    (fun x _ => mem_iUnion.2 ⟨x, FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E x⟩)
  -- time cut-offs
  set ψ : ℝ → ℝ := fun t => Real.smoothTransition (9 * t - 4) with hψdef
  set χ : ℝ → ℝ := fun t =>
    Real.smoothTransition (9 * t - 3) * Real.smoothTransition (6 - 9 * t) with hχdef
  have hψI : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχ0 : ∀ t, 0 ≤ χ t := fun t =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hχ1 : ∀ t, χ t ≤ 1 := fun t =>
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  have hψc : Continuous ψ :=
    Real.smoothTransition.continuous.comp ((continuous_const.mul continuous_id).sub
      continuous_const)
  -- the reparametrised homotopy
  let G : ∀ q : B × Set.Icc (0 : ℝ) 1, E q.1 := fun q => H.val (q.1, ψ q.2.1)
  have hGc : Continuous fun q : B × Set.Icc (0 : ℝ) 1 =>
      (⟨q.1, G q⟩ : TotalSpace (VFC.Rn r) E) :=
    H.continuous_total.comp (continuous_fst.prod_mk
      (hψc.comp (continuous_subtype_val.comp continuous_snd)))
  have hG0 : ∀ q : B × Set.Icc (0 : ℝ) 1, q.1 ∉ W → G q ≠ 0 := by
    intro q hq h
    exact hq (hKL ⟨(q.1, ψ q.2.1), ⟨hψI _, h⟩, rfl⟩)
  -- local smooth sections in the half spaces
  have hloc : ∀ q0 : B × Set.Icc (0 : ℝ) 1, ∃ (V : Set (B × Set.Icc (0 : ℝ) 1))
      (σ : ∀ q : B × Set.Icc (0 : ℝ) 1, E q.1), IsOpen V ∧ q0 ∈ V ∧
      ContMDiffOn (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
        (𝓘(ℝ, VFC.Rn n).prod 𝓘(ℝ, VFC.Rn r)) ∞
        (fun q => (⟨q.1, σ q⟩ : TotalSpace (VFC.Rn r) E)) V ∧
      ∀ q ∈ V, q.1 ∉ W → 0 < bil r ρ q.1 (σ q) (G q) := by
    intro q0
    by_cases hW : q0.1 ∈ W
    · refine ⟨Prod.fst ⁻¹' W, fun _ => 0, isOpen_interior.preimage continuous_fst, hW, ?_,
        fun q hq hn => (hn hq).elim⟩
      have h : ContMDiff (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
          (𝓘(ℝ, VFC.Rn n).prod 𝓘(ℝ, VFC.Rn r)) ∞
          (fun q : B × Set.Icc (0 : ℝ) 1 => (⟨q.1, 0⟩ : TotalSpace (VFC.Rn r) E)) :=
        (Bundle.contMDiff_zeroSection ℝ (n := ∞) (IB := 𝓘(ℝ, VFC.Rn n)) (F := VFC.Rn r)
          E).comp contMDiff_fst
      exact h.contMDiffOn
    · set e := trivializationAt (VFC.Rn r) E q0.1 with he
      set c : VFC.Rn r := (e ⟨q0.1, G q0⟩).2 with hcdef
      have hq0 : q0.1 ∈ e.baseSet :=
        FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E q0.1
      let σ : ∀ q : B × Set.Icc (0 : ℝ) 1, E q.1 := fun q => e.symm q.1 c
      have hOo : IsOpen (Prod.fst ⁻¹' e.baseSet : Set (B × Set.Icc (0 : ℝ) 1)) :=
        e.open_baseSet.preimage continuous_fst
      have hσ : ContMDiffOn (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
          (𝓘(ℝ, VFC.Rn n).prod 𝓘(ℝ, VFC.Rn r)) ∞
          (fun q => (⟨q.1, σ q⟩ : TotalSpace (VFC.Rn r) E)) (Prod.fst ⁻¹' e.baseSet) := by
        have h1 : ContMDiffOn (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
            (𝓘(ℝ, VFC.Rn n).prod 𝓘(ℝ, VFC.Rn r)) ∞
            (fun q : B × Set.Icc (0 : ℝ) 1 => (q.1, c)) (Prod.fst ⁻¹' e.baseSet) :=
          (contMDiff_fst.prod_mk contMDiff_const).contMDiffOn
        have h2 := (Trivialization.contMDiffOn_symm (IB := 𝓘(ℝ, VFC.Rn n)) (n := ∞) e).comp h1
          (fun q hq => e.mem_target.2 hq)
        refine h2.congr fun q hq => ?_
        exact e.mk_symm hq c
      have hσc := hσ.continuousOn
      have hpos : ContinuousOn (fun q => bil r ρ q.1 (σ q) (G q)) (Prod.fst ⁻¹' e.baseSet) := by
        rw [continuousOn_iff_continuous_restrict]
        exact continuous_bil ρ hρ (N := (Prod.fst ⁻¹' e.baseSet : Set (B × Set.Icc (0 : ℝ) 1)))
          (fun q => q.1.1) (continuous_fst.comp continuous_subtype_val) (fun q => σ q.1)
          (fun q => G q.1) (continuousOn_iff_continuous_restrict.1 hσc)
          (hGc.comp continuous_subtype_val)
      have hσ0 : σ q0 = G q0 := by
        have h := e.symm_apply_apply_mk hq0 (G q0)
        exact h
      refine ⟨Prod.fst ⁻¹' e.baseSet ∩ (fun q => bil r ρ q.1 (σ q) (G q)) ⁻¹' Ioi 0, σ,
        hpos.isOpen_inter_preimage hOo isOpen_Ioi, ⟨hq0, ?_⟩, hσ.mono inter_subset_left,
        fun q hq _ => hq.2⟩
      change 0 < bil r ρ q0.1 (σ q0) (G q0)
      rw [hσ0]
      exact bil_self_pos ρ hρ _ _ (hG0 q0 hW)
  choose V σ hVo hVm hVs hVp using hloc
  obtain ⟨f, hf⟩ := exists_partition_cyl (n := n) V hVo
    (fun q _ => mem_iUnion.2 ⟨q, hVm q⟩)
  have hfin : ∀ q, (support fun i => f i q).Finite := fun q => f.locallyFinite.point_finite q
  let M : ∀ q : B × Set.Icc (0 : ℝ) 1, E q.1 := fun q => ∑ᶠ i, f i q • σ i q
  have hMsum : ∀ q, M q = ∑ i ∈ (hfin q).toFinset, f i q • σ i q := by
    intro q
    refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
    rw [Finite.coe_toFinset]
    intro h
    exact hi (by change f i q • σ i q = 0; rw [show f i q = 0 from h, zero_smul])
  have hMpos : ∀ q : B × Set.Icc (0 : ℝ) 1, q.1 ∉ W → 0 < bil r ρ q.1 (M q) (G q) := by
    intro q hq
    rw [hMsum, bil_finsum]
    have hterm : ∀ i, f i q ≠ 0 → 0 < bil r ρ q.1 (σ i q) (G q) := fun i hi =>
      hVp i q (hf i (subset_tsupport _ hi)) hq
    obtain ⟨i, hi⟩ := f.toPartitionOfUnity.exists_pos (mem_univ q)
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i, ?_, mul_pos hi (hterm i hi.ne')⟩
    · rcases eq_or_ne (f j q) 0 with h | h
      · rw [h, zero_mul]
      · exact mul_nonneg (f.nonneg j q) (hterm j h).le
    · rw [Finite.mem_toFinset]
      exact hi.ne'
  -- the section
  let S : ∀ q : B × Set.Icc (0 : ℝ) 1, E q.1 := fun q =>
    (1 - χ q.2.1) • ((1 - ψ q.2.1) • s q.1 + ψ q.2.1 • s' q.1) + χ q.2.1 • M q
  have hSsmooth : ContMDiff (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
      ((𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)).prod 𝓘(ℝ, VFC.Rn r)) ∞
      (fun q => TotalSpace.mk' (VFC.Rn r)
        (E := CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)) q (S q)) ∧
      ContMDiff (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (𝓘(ℝ, VFC.Rn n).prod 𝓘(ℝ, VFC.Rn r)) ∞
        (fun q => (⟨q.1, S q⟩ : TotalSpace (VFC.Rn r) E)) := by
    have hcoord : ∀ q0 : B × Set.Icc (0 : ℝ) 1,
        ContMDiffAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) 𝓘(ℝ, VFC.Rn r) ∞
          (fun q => (trivializationAt (VFC.Rn r) E q0.1 ⟨q.1, S q⟩).2) q0 := by
      intro q0
      set e := trivializationAt (VFC.Rn r) E q0.1 with he
      have hq0 : q0.1 ∈ e.baseSet :=
        FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E q0.1
      have ht : ContMDiffAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
          (fun q : B × Set.Icc (0 : ℝ) 1 => q.2.1) q0 :=
        (contMDiff_val_Icc.comp contMDiff_snd).contMDiffAt
      have hψm : ContMDiffAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
          (fun q : B × Set.Icc (0 : ℝ) 1 => ψ q.2.1) q0 := by
        have h : ContDiff ℝ ∞ ψ :=
          Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
        exact h.contMDiff.contMDiffAt.comp q0 ht
      have hχm : ContMDiffAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
          (fun q : B × Set.Icc (0 : ℝ) 1 => χ q.2.1) q0 := by
        have h : ContDiff ℝ ∞ χ :=
          (Real.smoothTransition.contDiff.comp
            ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
          (Real.smoothTransition.contDiff.comp
            (contDiff_const.sub (contDiff_const.mul contDiff_id)))
        exact h.contMDiff.contMDiffAt.comp q0 ht
      have hsec : ∀ (w : VFC.Sec n r E),
          ContMDiffAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) 𝓘(ℝ, VFC.Rn r) ∞
            (fun q : B × Set.Icc (0 : ℝ) 1 => (e ⟨q.1, w q.1⟩).2) q0 := by
        intro w
        have h : ContMDiffAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
            (𝓘(ℝ, VFC.Rn n).prod 𝓘(ℝ, VFC.Rn r)) ∞
            (fun q : B × Set.Icc (0 : ℝ) 1 => (⟨q.1, w q.1⟩ : TotalSpace (VFC.Rn r) E)) q0 :=
          (w.contMDiff.comp contMDiff_fst).contMDiffAt
        exact ((Bundle.contMDiffAt_totalSpace _ _).1 h).2
      have hM : ContMDiffAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) 𝓘(ℝ, VFC.Rn r) ∞
          (fun q => ∑ᶠ i, f i q • (e ⟨q.1, σ i q⟩).2) q0 := by
        refine contMDiffAt_finsum (f.locallyFinite.subset fun i q hq h => hq (by
          change f i q • _ = 0
          rw [show f i q = 0 from h, zero_smul])) fun i => ?_
        by_cases hi : q0 ∈ tsupport (f i)
        · have hσi := (hVs i).contMDiffAt ((hVo i).mem_nhds (hf i hi))
          exact ((f i).contMDiff.contMDiffAt).smul ((Bundle.contMDiffAt_totalSpace _ _).1 hσi).2
        · refine (contMDiffAt_const (c := (0 : VFC.Rn r))).congr_of_eventuallyEq ?_
          filter_upwards [not_mem_tsupport_iff_eventuallyEq.1 hi] with q hq
          rw [hq]
          exact zero_smul ℝ _
      have hsum : ContMDiffAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) 𝓘(ℝ, VFC.Rn r) ∞
          (fun q => (1 - χ q.2.1) • ((1 - ψ q.2.1) • (e ⟨q.1, s q.1⟩).2 +
              ψ q.2.1 • (e ⟨q.1, s' q.1⟩).2) +
            χ q.2.1 • ∑ᶠ i, f i q • (e ⟨q.1, σ i q⟩).2) q0 :=
        ((contMDiffAt_const.sub hχm).smul (((contMDiffAt_const.sub hψm).smul (hsec s)).add
          (hψm.smul (hsec s')))).add (hχm.smul hM)
      refine hsum.congr_of_eventuallyEq ?_
      have hO : (Prod.fst ⁻¹' e.baseSet : Set (B × Set.Icc (0 : ℝ) 1)) ∈ 𝓝 q0 :=
        (e.open_baseSet.preimage continuous_fst).mem_nhds hq0
      filter_upwards [hO] with q hq
      have hc : ∀ v : E q.1, (e ⟨q.1, v⟩).2 = coord r E q0.1 q.1 v := fun v =>
        (coord_eq hq v).symm
      simp only [hc]
      have hMc : coord r E q0.1 q.1 (M q) = ∑ᶠ i, f i q • coord r E q0.1 q.1 (σ i q) := by
        have hsub : (support fun i => f i q • coord r E q0.1 q.1 (σ i q)) ⊆
            ((hfin q).toFinset : Set (B × Set.Icc (0 : ℝ) 1)) := by
          intro i hi
          rw [Finite.coe_toFinset]
          intro h
          exact hi (by change f i q • coord r E q0.1 q.1 (σ i q) = 0; rw [show f i q = 0 from h, zero_smul])
        rw [hMsum, finsum_eq_sum_of_support_subset _ hsub, map_sum]
        exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
      change coord r E q0.1 q.1 ((1 - χ q.2.1) • ((1 - ψ q.2.1) • s q.1 + ψ q.2.1 • s' q.1) +
        χ q.2.1 • M q) = _
      simp only [map_add, map_smul, hMc]
    constructor
    · intro q0
      rw [Bundle.contMDiffAt_section]
      exact hcoord q0
    · intro q0
      rw [Bundle.contMDiffAt_totalSpace]
      exact ⟨contMDiff_fst.contMDiffAt, hcoord q0⟩
  refine ⟨⟨S, hSsmooth.1⟩, fun x t ht => ?_, fun x t ht => ?_, ?_⟩
  · have e1 : χ t.1 = 0 := by
      change Real.smoothTransition (9 * t.1 - 3) * _ = 0
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    have e2 : ψ t.1 = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    change (1 - χ t.1) • ((1 - ψ t.1) • s x + ψ t.1 • s' x) + χ t.1 • M (x, t) = s x
    rw [e1, e2]
    simp
  · have e1 : χ t.1 = 0 := by
      change _ * Real.smoothTransition (6 - 9 * t.1) = 0
      rw [Real.smoothTransition.zero_of_nonpos (x := 6 - 9 * t.1) (by linarith), mul_zero]
    have e2 : ψ t.1 = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    change (1 - χ t.1) • ((1 - ψ t.1) • s x + ψ t.1 • s' x) + χ t.1 • M (x, t) = s' x
    rw [e1, e2]
    simp
  · have hne : ∀ q : B × Set.Icc (0 : ℝ) 1, q.1 ∉ W → S q ≠ 0 := by
      intro q hq h
      have hpos : 0 < bil r ρ q.1 (S q) (G q) := by
        have hM := hMpos q hq
        have hGG := bil_self_pos ρ hρ _ _ (hG0 q hq)
        change 0 < bil r ρ q.1
          ((1 - χ q.2.1) • ((1 - ψ q.2.1) • s q.1 + ψ q.2.1 • s' q.1) + χ q.2.1 • M q) (G q)
        by_cases hmid : 4 / 9 < q.2.1 ∧ q.2.1 < 5 / 9
        · have e1 : χ q.2.1 = 1 := by
            change Real.smoothTransition (9 * q.2.1 - 3) *
              Real.smoothTransition (6 - 9 * q.2.1) = 1
            rw [Real.smoothTransition.one_of_one_le (by linarith [hmid.1]),
              Real.smoothTransition.one_of_one_le (by linarith [hmid.2]), one_mul]
          rw [e1, sub_self, zero_smul, zero_add, one_smul]
          exact hM
        · have hG : (1 - ψ q.2.1) • s q.1 + ψ q.2.1 • s' q.1 = G q := by
            change _ = H.val (q.1, ψ q.2.1)
            rcases not_and_or.1 hmid with h4 | h5
            · have e2 : ψ q.2.1 = 0 :=
                Real.smoothTransition.zero_of_nonpos (by linarith [not_lt.1 h4])
              rw [e2, h0]
              simp
            · have e2 : ψ q.2.1 = 1 :=
                Real.smoothTransition.one_of_one_le (by linarith [not_lt.1 h5])
              rw [e2, h1]
              simp
          rw [hG, bil_add, bil_smul, bil_smul]
          rcases eq_or_lt_of_le (hχ1 q.2.1) with h | h
          · rw [h]
            simpa using hM
          · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) hGG)
              (mul_nonneg (hχ0 _) hM.le)
      rw [h, bil_zero] at hpos
      exact lt_irrefl _ hpos
    have hsub : {q : B × Set.Icc (0 : ℝ) 1 | S q = 0} ⊆ W ×ˢ univ := fun q hq =>
      ⟨by_contra fun h => hne q h hq, mem_univ _⟩
    have hcl : IsClosed {q : B × Set.Icc (0 : ℝ) 1 | S q = 0} := by
      have h : IsClosed (zeroSectionSet r (E := E)) :=
        isOpen_compl_iff.1 (isOpen_compl_zeroSectionSet r (E := E))
      exact h.preimage hSsmooth.2.continuous
    refine ⟨fun q hq => hLU (interior_subset (hsub hq).1), ?_⟩
    exact (hL.prod isCompact_univ).of_isClosed_subset hcl
      (hsub.trans (prod_mono interior_subset Subset.rfl))

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Smooth
end
