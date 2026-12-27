import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseRetract.SmoothChart
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseRetract.NodeRetract
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseRetract.Glue

/-! Neighborhood retraction from nearby fibres of a holomorphic nodal curve patch onto the
central fibre, given by a biholomorphism near finitely many non-branch points. -/
noncomputable section
open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseRetract.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseRetract

/-- Any finite set in a Hausdorff space admits pairwise disjoint open neighborhoods. -/
private lemma exists_pairwise_disjoint_open {X : Type*} [TopologicalSpace X] [T2Space X]
    (s : Finset X) :
    ∃ G : X → Set X, (∀ x ∈ s, IsOpen (G x) ∧ x ∈ G x) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → Disjoint (G x) (G y)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => Set.univ, by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨G, hG_open, hG_disj⟩ := ih
    have hsep : ∀ x ∈ s, ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ x ∈ V ∧ Disjoint U V := by
      intro x hx
      exact t2_separation (show a ≠ x from fun h => ha (h ▸ hx))
    choose U V hUo hVo haU hxV hUV using hsep
    let G' : X → Set X := fun z =>
      if hz : z = a then ⋂ x : s, U x.1 x.2
      else if hzs : z ∈ s then G z ∩ V z hzs
      else Set.univ
    refine ⟨G', ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hxs
      · simp only [G', dif_pos rfl]
        refine ⟨isOpen_iInter_of_finite (fun y => hUo y.1 y.2),
          Set.mem_iInter.mpr (fun y => haU y.1 y.2)⟩
      · have hne : x ≠ a := fun h => ha (h ▸ hxs)
        simp only [G', dif_neg hne, dif_pos hxs]
        exact ⟨(hG_open x hxs).1.inter (hVo x hxs), (hG_open x hxs).2, hxV x hxs⟩
    · intro x hx y hy hxy
      rw [Finset.mem_insert] at hx hy
      rcases hx with rfl | hxs <;> rcases hy with rfl | hys
      · exact absurd rfl hxy
      · have hne : y ≠ x := hxy.symm
        simp only [G', dif_pos rfl, dif_neg hne, dif_pos hys]
        exact (hUV y hys).mono (Set.iInter_subset (fun z : s => U z.1 z.2) ⟨y, hys⟩)
          Set.inter_subset_right
      · have hne : x ≠ y := hxy
        simp only [G', dif_neg hne, dif_pos hxs, dif_pos rfl]
        exact (hUV x hxs).symm.mono Set.inter_subset_right
          (Set.iInter_subset (fun z : s => U z.1 z.2) ⟨x, hxs⟩)
      · have hxa : x ≠ a := fun h => ha (h ▸ hxs)
        have hya : y ≠ a := fun h => ha (h ▸ hys)
        simp only [G', dif_neg hxa, dif_pos hxs, dif_neg hya, dif_pos hys]
        exact (hG_disj x hxs y hys hxy).mono Set.inter_subset_left Set.inter_subset_left

/-- Shrink a `SmoothChart` `C` centered at `c = C.Φ b₀ 0 ∈ G` (`G` open) so that `C'.W ⊆ G`. -/
private lemma shrink_smoothChart_into {g m : ℕ} (P : DM.CurvePatch g m) (b₀ : P.B)
    (C : SmoothChart P b₀) (G : Set P.T) (hG : IsOpen G) (hcG : C.Φ b₀ 0 ∈ G) :
    ∃ C' : SmoothChart P b₀, C'.W ⊆ G ∧ C'.Φ = C.Φ ∧ C'.τ = C.τ := by
  have hcont : ContinuousAt (fun q : P.B × ℂ => C.Φ q.1 q.2) (b₀, (0 : ℂ)) :=
    C.hΦ_cont.continuousAt ((C.hB0.prod Metric.isOpen_ball).mem_nhds
      ⟨C.hb₀, Metric.mem_ball_self C.hr⟩)
  have hnhds : (fun q : P.B × ℂ => C.Φ q.1 q.2) ⁻¹' G ∈ 𝓝 (b₀, (0 : ℂ)) :=
    hcont.preimage_mem_nhds (hG.mem_nhds hcG)
  rw [nhds_prod_eq] at hnhds
  obtain ⟨B1_raw, hB1_nhds, I_raw, hI_nhds, hsub⟩ := Filter.mem_prod_iff.mp hnhds
  obtain ⟨B1, hB1_sub, hB1, hb1⟩ := mem_nhds_iff.mp hB1_nhds
  obtain ⟨r1, hr1, hr1I⟩ := Metric.mem_nhds_iff.mp hI_nhds
  let B2 : Set P.B := B1 ∩ C.B0
  have hB2 : IsOpen B2 := hB1.inter C.hB0
  have hb2 : b₀ ∈ B2 := ⟨hb1, C.hb₀⟩
  let r2 : ℝ := min r1 C.r
  have hr2 : 0 < r2 := lt_min hr1 C.hr
  let C' := C.shrink B2 hB2 hb2 Set.inter_subset_right r2 hr2 (min_le_right _ _)
  refine ⟨C', ?_, rfl, rfl⟩
  intro y hy
  have hproj : P.F.proj y ∈ B1_raw := hB1_sub (C'.hW_proj y hy).1
  have hτ : C.τ y ∈ I_raw :=
    hr1I (Metric.ball_subset_ball (min_le_left _ _) (C'.hW_τ y hy))
  have hmem' : C.Φ (P.F.proj y) (C.τ y) ∈ G := hsub (Set.mk_mem_prod hproj hτ)
  have hinv : C.Φ (P.F.proj y) (C.τ y) = y := C'.hW_inv y hy
  rwa [hinv] at hmem'

/-- Inductively glue a finite list of `SmoothChart`s onto an initial partial retraction `(Ω₀, r₀)`. -/
private lemma glue_smoothChart_list {g m : ℕ} (P : DM.CurvePatch g m) (b₀ : P.B)
    (Ω₀ : Set P.T) (hΩ₀ : IsOpen Ω₀) (r₀ : P.T → P.T)
    (hr₀_cont : ContinuousOn r₀ Ω₀)
    (hr₀_fib : ∀ y ∈ Ω₀, P.F.proj (r₀ y) = b₀)
    (hr₀_id : ∀ x ∈ Ω₀, P.F.proj x = b₀ → r₀ x = x)
    (charts : List (SmoothChart P b₀)) :
    ∃ (Ω : Set P.T) (r : P.T → P.T),
      IsOpen Ω ∧
      (Ω₀ ∩ P.F.fibre b₀) ∪ (⋃ C ∈ charts, C.Φ b₀ '' Metric.closedBall 0 (C.r / 2)) ⊆ Ω ∧
      ContinuousOn r Ω ∧
      (∀ y ∈ Ω, P.F.proj (r y) = b₀) ∧
      (∀ x ∈ Ω, P.F.proj x = b₀ → r x = x) ∧
      (∀ y ∈ Ω, (∀ C ∈ charts, y ∉ C.W) → y ∈ Ω₀ ∧ r y = r₀ y) ∧
      (∀ y ∈ Ω, (∀ C ∈ charts, r y ∉ C.W) → y ∈ Ω₀ ∧ r y = r₀ y) := by
  induction charts with
  | nil =>
    refine ⟨Ω₀, r₀, hΩ₀, ?_, hr₀_cont, hr₀_fib, hr₀_id,
      fun _ hy _ => ⟨hy, rfl⟩, fun _ hy _ => ⟨hy, rfl⟩⟩
    simp [Set.inter_subset_left]
  | cons C cs ih =>
    obtain ⟨Ω1, r1, hΩ1, hcov1, hr1_cont, hr1_fib, hr1_id, hpre_y1, hpre_r1⟩ := ih
    obtain ⟨Ω2, r2, hΩ2, hcov2, hr2_cont, hr2_fib, hr2_id, hpre_y2, hpre_r2⟩ :=
      glue_smooth_chart P b₀ Ω1 hΩ1 r1 hr1_cont hr1_fib hr1_id C
    refine ⟨Ω2, r2, hΩ2, ?_, hr2_cont, hr2_fib, hr2_id, ?_, ?_⟩
    · intro p hp
      rcases hp with hp0 | hpU
      · exact hcov2 (Or.inl ⟨hcov1 (Or.inl hp0), hp0.2⟩)
      · rw [Set.mem_iUnion₂] at hpU
        obtain ⟨C', hC'_mem, hpC'⟩ := hpU
        rw [List.mem_cons] at hC'_mem
        rcases hC'_mem with rfl | hC'_cs
        · exact hcov2 (Or.inr hpC')
        · have hpF : p ∈ P.F.fibre b₀ := by
            rcases hpC' with ⟨t, ht, rfl⟩
            exact C'.hΦ_proj b₀ C'.hb₀ t (Metric.closedBall_subset_ball (half_lt_self C'.hr) ht)
          exact hcov2 (Or.inl ⟨hcov1 (Or.inr (Set.mem_biUnion hC'_cs hpC')), hpF⟩)
    · intro y hy hnot
      obtain ⟨hy1, heq2⟩ := hpre_y2 y hy (hnot C (List.mem_cons_self _ _))
      obtain ⟨hy0, heq1⟩ := hpre_y1 y hy1 (fun C' hC' => hnot C' (List.mem_cons_of_mem _ hC'))
      exact ⟨hy0, heq2.trans heq1⟩
    · intro y hy hnot
      obtain ⟨hy1, heq2⟩ := hpre_r2 y hy (hnot C (List.mem_cons_self _ _))
      obtain ⟨hy0, heq1⟩ := hpre_r1 y hy1 (fun C' hC' => by
        rw [← heq2]; exact hnot C' (List.mem_cons_of_mem _ hC'))
      exact ⟨hy0, heq2.trans heq1⟩

theorem proved :
    ∀ {g m : ℕ} (P : DM.CurvePatch g m), CurvePatchHolomorphic P →
    ∀ (b₀ : P.B) (Q : Set (P.obj b₀).val.curve.N), Q.Finite →
      Disjoint Q (P.obj b₀).val.curve.branchPoints →
    ∀ (U : Set (P.T × P.T)), IsOpen U → Set.diagonal P.T ⊆ U →
    ∃ V : Set P.B, IsOpen V ∧ b₀ ∈ V ∧
      ∀ b ∈ V, ∃ φ : C((P.obj b).val.curve.C, (P.obj b₀).val.curve.C),
        (∀ z : (P.obj b).val.curve.C, ((P.realise b z).val, (P.realise b₀ (φ z)).val) ∈ U) ∧
        ∀ q ∈ Q, ∃ h : PartialHomeomorph (P.obj b).val.curve.N (P.obj b₀).val.curve.N,
          ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h h.source ∧
          ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h.symm h.target ∧
          q ∈ h.target ∧
          (∀ y ∈ h.source, φ ((P.obj b).val.curve.ν y) = (P.obj b₀).val.curve.ν (h y)) ∧
          (∀ y, φ ((P.obj b).val.curve.ν y) = (P.obj b₀).val.curve.ν q → y ∈ h.source) := by
  classical
  intro g m P hP b₀ Q hQ hQ_disj U hU hdiag
  haveI : T2Space P.T := P.geom.total_hausdorff
  haveI : T2Space P.B := P.geom.base_hausdorff
  let emb₀ : (P.obj b₀).val.curve.N → P.T :=
    fun q => (P.realise b₀ ((P.obj b₀).val.curve.ν q)).val
  have hemb₀_fib : ∀ q, P.F.proj (emb₀ q) = b₀ := fun q => (P.realise b₀ _).property
  have hemb₀_sm : ∀ q ∈ Q, emb₀ q ∈ NodalSmooth P := fun q hq =>
    smooth_of_not_branchPoint P b₀ (Set.disjoint_left.mp hQ_disj hq)
  -- Finite sets of nodal points and marked smooth points on the central fibre
  let S_node : Set P.T := P.F.fibre b₀ \ NodalSmooth P
  have hS_node_fin : S_node.Finite := finite_fibre_nodes P b₀
  let P_Q : Set P.T := emb₀ '' Q
  have hP_Q_fin : P_Q.Finite := hQ.image emb₀
  have hP_Q_sm : ∀ p ∈ P_Q, p ∈ NodalSmooth P := by
    rintro _ ⟨q, hq, rfl⟩; exact hemb₀_sm q hq
  have hP_Q_fib : ∀ p ∈ P_Q, P.F.proj p = b₀ := by
    rintro _ ⟨q, _, rfl⟩; exact hemb₀_fib q
  have hdisj_NP : Disjoint S_node P_Q := by
    rw [Set.disjoint_left]
    intro p hpN hpQ
    exact hpN.2 (hP_Q_sm p hpQ)
  let s_node : Finset P.T := hS_node_fin.toFinset
  let s_Q : Finset P.T := hP_Q_fin.toFinset
  let s_init : Finset P.T := s_node ∪ s_Q
  -- Step 1: Pairwise disjoint open neighborhoods `G x` for all `x ∈ s_init`
  obtain ⟨G, hG_open, hG_disj⟩ := exists_pairwise_disjoint_open s_init
  -- Step 2: Explicit node retractions `(D_x, r_node x)` inside `G x` for each `x ∈ s_node`
  have hnode_ex : ∀ x : P.T, x ∈ s_node →
      ∃ (D : Set P.T) (r : P.T → P.T),
        IsOpen D ∧ x ∈ D ∧ D ⊆ G x ∧ ContinuousOn r D ∧
        (∀ y ∈ D, r y ∈ D ∧ P.F.proj (r y) = b₀) ∧
        (∀ y ∈ D, P.F.proj y = b₀ → r y = y) := by
    intro x hx
    have hxS : x ∈ S_node := hS_node_fin.mem_toFinset.mp hx
    exact exists_node_retract P b₀ x hxS.1 hxS.2 (G x)
      (hG_open x (Finset.mem_union_left _ hx)).1 (hG_open x (Finset.mem_union_left _ hx)).2
  choose D_node r_node hD_open hxD hDG hrn_cont hrn_maps hrn_id using hnode_ex
  -- Step 3: Smooth charts `C_Q x` inside `G x` and compact-closure subcharts `C_Qs x` for `x ∈ s_Q`
  have hQ_ex : ∀ x : P.T, x ∈ s_Q →
      ∃ (C_big C_small : SmoothChart P b₀) (K : Set P.T),
        C_big.Φ b₀ 0 = x ∧ C_big.W ⊆ G x ∧
        C_small.Φ = C_big.Φ ∧ C_small.τ = C_big.τ ∧
        C_small.r = C_big.r / 2 ∧ C_small.B0 ⊆ C_big.B0 ∧
        C_small.W ⊆ K ∧ IsCompact K ∧ K ⊆ C_big.W ∧ x ∈ K ∧
        (∀ y ∈ C_big.W, P.F.proj y ∈ C_small.B0 → C_big.τ y ∈ Metric.ball 0 (C_big.r / 2) →
          y ∈ C_small.W) := by
    intro x hx
    have hxP : x ∈ P_Q := hP_Q_fin.mem_toFinset.mp hx
    obtain ⟨C0, hC0⟩ := exists_smooth_chart P b₀ x (hP_Q_fib x hxP) (hP_Q_sm x hxP)
    obtain ⟨C_big, hC_big_G, hΦ_eq, hτ_eq⟩ := shrink_smoothChart_into P b₀ C0 (G x)
      (hG_open x (Finset.mem_union_right _ hx)).1
      (by rw [hC0]; exact (hG_open x (Finset.mem_union_right _ hx)).2)
    have hC_big_0 : C_big.Φ b₀ 0 = x := by rw [hΦ_eq, hC0]
    obtain ⟨B1, hB1_open, hb1, hKB_comp, hKB_sub⟩ :=
      exists_compact_base_nhds P b₀ C_big.B0 C_big.hB0 C_big.hb₀
    let C_small := C_big.shrink B1 hB1_open hb1 (subset_closure.trans hKB_sub)
      (C_big.r / 2) (half_pos C_big.hr) (half_le_self C_big.hr.le)
    let K : Set P.T := (fun q : P.B × ℂ => C_big.Φ q.1 q.2) ''
      (closure B1 ×ˢ Metric.closedBall 0 (C_big.r / 2))
    have hK_comp : IsCompact K :=
      (hKB_comp.prod (isCompact_closedBall (0 : ℂ) (C_big.r / 2))).image_of_continuousOn
        (C_big.hΦ_cont.mono (Set.prod_mono hKB_sub (Metric.closedBall_subset_ball (half_lt_self C_big.hr))))
    have hK_sub : K ⊆ C_big.W := by
      rintro _ ⟨⟨b, t⟩, ⟨hb, ht⟩, rfl⟩
      exact C_big.hΦ_mem b (hKB_sub hb) t (Metric.closedBall_subset_ball (half_lt_self C_big.hr) ht)
    have hCs_K : C_small.W ⊆ K := by
      intro y hy
      refine ⟨(P.F.proj y, C_big.τ y),
        ⟨subset_closure (C_small.hW_proj y hy), Metric.ball_subset_closedBall (C_small.hW_τ y hy)⟩,
        C_big.hW_inv y hy.1.1⟩
    have hxK : x ∈ K := by
      refine ⟨(b₀, 0), ⟨subset_closure hb1, Metric.mem_closedBall_self (half_pos C_big.hr).le⟩,
        hC_big_0⟩
    refine ⟨C_big, C_small, K, hC_big_0, hC_big_G, rfl, rfl, rfl,
      subset_closure.trans hKB_sub, hCs_K, hK_comp, hK_sub, hxK, ?_⟩
    intro y hy hyB hyτ
    exact ⟨⟨hy, hyB⟩, hyτ⟩
  choose C_big C_small K_Q hCb_0 hCb_G hCs_Φ hCs_τ hCs_r hCs_B0 hCs_K hK_comp hK_sub hxK hCs_mem
    using hQ_ex
  -- Step 4: Assemble initial partial retraction `(Ω₀, r₀)` on the pairwise disjoint union
  let Ω₀ : Set P.T := (⋃ (x : P.T) (hx : x ∈ s_node), D_node x hx) ∪
    (⋃ (x : P.T) (hx : x ∈ s_Q), (C_big x hx).W)
  have hΩ₀_open : IsOpen Ω₀ :=
    (isOpen_iUnion (fun x => isOpen_iUnion (fun hx => hD_open x hx))).union
      (isOpen_iUnion (fun x => isOpen_iUnion (fun hx => (C_big x hx).hW)))
  let r₀ : P.T → P.T := fun y =>
    if h1 : ∃ x, ∃ hx : x ∈ s_node, y ∈ D_node x hx then
      r_node h1.choose h1.choose_spec.choose y
    else if h2 : ∃ x, ∃ hx : x ∈ s_Q, y ∈ (C_big x hx).W then
      (C_big h2.choose h2.choose_spec.choose).Φ b₀ ((C_big h2.choose h2.choose_spec.choose).τ y)
    else y
  have hr₀_eq_node : ∀ x (hx : x ∈ s_node), ∀ y ∈ D_node x hx, r₀ y = r_node x hx y := by
    intro x hx y hy
    have h1 : ∃ x', ∃ hx' : x' ∈ s_node, y ∈ D_node x' hx' := ⟨x, hx, hy⟩
    simp only [r₀, dif_pos h1]
    have hxeq : h1.choose = x := by
      by_contra hne
      exact Set.disjoint_left.mp
        (hG_disj _ (Finset.mem_union_left _ h1.choose_spec.choose)
          _ (Finset.mem_union_left _ hx) hne)
        (hDG _ _ h1.choose_spec.choose_spec) (hDG x hx hy)
    subst hxeq
    rfl
  have hr₀_eq_Q : ∀ x (hx : x ∈ s_Q), ∀ y ∈ (C_big x hx).W,
      r₀ y = (C_big x hx).Φ b₀ ((C_big x hx).τ y) := by
    intro x hx y hy
    have hnot1 : ¬ ∃ x', ∃ hx' : x' ∈ s_node, y ∈ D_node x' hx' := by
      rintro ⟨x', hx', hy'⟩
      have hne : x' ≠ x := fun h => Set.disjoint_left.mp hdisj_NP
        (hS_node_fin.mem_toFinset.mp hx') (h ▸ hP_Q_fin.mem_toFinset.mp hx)
      exact Set.disjoint_left.mp
        (hG_disj _ (Finset.mem_union_left _ hx') _ (Finset.mem_union_right _ hx) hne)
        (hDG x' hx' hy') (hCb_G x hx hy)
    have h2 : ∃ x', ∃ hx' : x' ∈ s_Q, y ∈ (C_big x' hx').W := ⟨x, hx, hy⟩
    simp only [r₀, dif_neg hnot1, dif_pos h2]
    have hxeq : h2.choose = x := by
      by_contra hne
      exact Set.disjoint_left.mp
        (hG_disj _ (Finset.mem_union_right _ h2.choose_spec.choose)
          _ (Finset.mem_union_right _ hx) hne)
        (hCb_G _ _ h2.choose_spec.choose_spec) (hCb_G x hx hy)
    subst hxeq
    rfl
  have hr₀_cont : ContinuousOn r₀ Ω₀ := by
    intro y hy
    rcases hy with hy1 | hy2
    · rw [Set.mem_iUnion₂] at hy1
      obtain ⟨x, hx, hyD⟩ := hy1
      have hc : ContinuousOn r₀ (D_node x hx) := (hrn_cont x hx).congr (hr₀_eq_node x hx)
      exact (hc.continuousAt ((hD_open x hx).mem_nhds hyD)).continuousWithinAt
    · rw [Set.mem_iUnion₂] at hy2
      obtain ⟨x, hx, hyW⟩ := hy2
      have h1 : ContinuousOn (fun z => (C_big x hx).Φ b₀ ((C_big x hx).τ z)) (C_big x hx).W :=
        (C_big x hx).hΦ_cont.comp (continuousOn_const.prod (C_big x hx).hτ_hol.continuousOn)
          (fun z hz => ⟨(C_big x hx).hb₀, (C_big x hx).hW_τ z hz⟩)
      have hc : ContinuousOn r₀ (C_big x hx).W := h1.congr (hr₀_eq_Q x hx)
      exact (hc.continuousAt ((C_big x hx).hW.mem_nhds hyW)).continuousWithinAt
  have hr₀_fib : ∀ y ∈ Ω₀, P.F.proj (r₀ y) = b₀ := by
    intro y hy
    rcases hy with hy1 | hy2
    · rw [Set.mem_iUnion₂] at hy1
      obtain ⟨x, hx, hyD⟩ := hy1
      rw [hr₀_eq_node x hx y hyD]; exact (hrn_maps x hx y hyD).2
    · rw [Set.mem_iUnion₂] at hy2
      obtain ⟨x, hx, hyW⟩ := hy2
      rw [hr₀_eq_Q x hx y hyW]
      exact (C_big x hx).hΦ_proj b₀ (C_big x hx).hb₀ _ ((C_big x hx).hW_τ y hyW)
  have hr₀_id : ∀ y ∈ Ω₀, P.F.proj y = b₀ → r₀ y = y := by
    intro y hy hyF
    rcases hy with hy1 | hy2
    · rw [Set.mem_iUnion₂] at hy1
      obtain ⟨x, hx, hyD⟩ := hy1
      rw [hr₀_eq_node x hx y hyD]; exact hrn_id x hx y hyD hyF
    · rw [Set.mem_iUnion₂] at hy2
      obtain ⟨x, hx, hyW⟩ := hy2
      rw [hr₀_eq_Q x hx y hyW]
      have hinv := (C_big x hx).hW_inv y hyW
      rwa [hyF] at hinv
  have hr₀_pre_Q : ∀ x (hx : x ∈ s_Q), ∀ y ∈ Ω₀, r₀ y = x →
      y ∈ (C_big x hx).W ∧ (C_big x hx).τ y = 0 := by
    intro x hx y hy hry
    rcases hy with hy1 | hy2
    · rw [Set.mem_iUnion₂] at hy1
      obtain ⟨x', hx', hyD⟩ := hy1
      have hne : x' ≠ x := fun h => Set.disjoint_left.mp hdisj_NP
        (hS_node_fin.mem_toFinset.mp hx') (h ▸ hP_Q_fin.mem_toFinset.mp hx)
      have hmem1 : r₀ y ∈ G x' := by
        rw [hr₀_eq_node x' hx' y hyD]
        exact hDG x' hx' (hrn_maps x' hx' y hyD).1
      rw [hry] at hmem1
      exact absurd (hG_open x (Finset.mem_union_right _ hx)).2
        (Set.disjoint_left.mp
          (hG_disj _ (Finset.mem_union_left _ hx') _ (Finset.mem_union_right _ hx) hne)
          hmem1)
    · rw [Set.mem_iUnion₂] at hy2
      obtain ⟨x', hx', hyW⟩ := hy2
      have hxeq : x' = x := by
        by_contra hne
        have hmem1 : r₀ y ∈ G x' := by
          rw [hr₀_eq_Q x' hx' y hyW]
          exact hCb_G x' hx' ((C_big x' hx').hΦ_mem b₀ (C_big x' hx').hb₀ _
            ((C_big x' hx').hW_τ y hyW))
        rw [hry] at hmem1
        exact Set.disjoint_left.mp
          (hG_disj _ (Finset.mem_union_right _ hx') _ (Finset.mem_union_right _ hx) hne)
          hmem1 (hG_open x (Finset.mem_union_right _ hx)).2
      rcases hxeq with rfl
      refine ⟨hyW, ?_⟩
      rw [hr₀_eq_Q x' hx y hyW] at hry
      exact (C_big x' hx).hΦ_inj b₀ (C_big x' hx).hb₀
        ((C_big x' hx).hW_τ y hyW) (Metric.mem_ball_self (C_big x' hx).hr)
        (hry.trans (hCb_0 x' hx).symm)
  -- Step 5: Cover the compact remainder `R = F_{b₀} \ Ω₀` by finitely many smooth charts disjoint from `K_all`
  let K_all : Set P.T := ⋃ x : s_Q, K_Q x.1 x.2
  have hK_all_closed : IsClosed K_all :=
    (isCompact_iUnion (fun x : s_Q => hK_comp x.1 x.2)).isClosed
  have hK_all_sub_Ω₀ : K_all ⊆ Ω₀ := by
    intro y hy
    rw [Set.mem_iUnion] at hy
    obtain ⟨⟨x, hx⟩, hyK⟩ := hy
    exact Or.inr (Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx, hK_sub x hx hyK⟩⟩)
  let R : Set P.T := P.F.fibre b₀ \ Ω₀
  have hF0_comp : IsCompact (P.F.fibre b₀) := P.proper {b₀} isCompact_singleton
  have hR_comp : IsCompact R := hF0_comp.diff hΩ₀_open
  have hR_chart : ∀ p ∈ R, ∃ C : SmoothChart P b₀, C.Φ b₀ 0 = p ∧ Disjoint C.W K_all := by
    intro p ⟨hpF, hpΩ⟩
    have hp_sm : p ∈ NodalSmooth P := by
      by_contra hpns
      have hpS : p ∈ s_node := hS_node_fin.mem_toFinset.mpr ⟨hpF, hpns⟩
      exact hpΩ (Or.inl (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hpS, hxD p hpS⟩⟩))
    have hp_notK : p ∉ K_all := fun h => hpΩ (hK_all_sub_Ω₀ h)
    obtain ⟨C0, hC0⟩ := exists_smooth_chart P b₀ p hpF hp_sm
    obtain ⟨C', hC'_sub, hΦ_eq, _⟩ := shrink_smoothChart_into P b₀ C0 K_allᶜ
      hK_all_closed.isOpen_compl (by rw [hC0]; exact hp_notK)
    exact ⟨C', by rw [hΦ_eq, hC0], Set.disjoint_left.mpr (fun y hy => hC'_sub hy)⟩
  choose C_rem hC_rem_0 hC_rem_disj using hR_chart
  let W_half : ∀ p, p ∈ R → Set P.T := fun p hp =>
    (C_rem p hp).W ∩ (C_rem p hp).τ ⁻¹' Metric.ball 0 ((C_rem p hp).r / 2)
  have hW_half_open : ∀ p (hp : p ∈ R), IsOpen (W_half p hp) := fun p hp =>
    (C_rem p hp).hτ_hol.continuousOn.isOpen_inter_preimage (C_rem p hp).hW Metric.isOpen_ball
  have hR_cov : R ⊆ ⋃ p : R, W_half p.1 p.2 := by
    intro p hp
    refine Set.mem_iUnion.mpr ⟨⟨p, hp⟩, ?_⟩
    have h0 : (C_rem p hp).Φ b₀ 0 = p := hC_rem_0 p hp
    have hm : (C_rem p hp).Φ b₀ 0 ∈ (C_rem p hp).W :=
      (C_rem p hp).hΦ_mem b₀ (C_rem p hp).hb₀ 0 (Metric.mem_ball_self (C_rem p hp).hr)
    rw [h0] at hm
    have hτ : (C_rem p hp).τ ((C_rem p hp).Φ b₀ 0) = 0 :=
      (C_rem p hp).hΦ_τ b₀ (C_rem p hp).hb₀ 0 (Metric.mem_ball_self (C_rem p hp).hr)
    rw [h0] at hτ
    refine ⟨hm, ?_⟩
    show (C_rem p hp).τ p ∈ Metric.ball 0 ((C_rem p hp).r / 2)
    rw [hτ]
    exact Metric.mem_ball_self (half_pos (C_rem p hp).hr)
  obtain ⟨t_fin, ht_cov⟩ := hR_comp.elim_finite_subcover (fun p : R => W_half p.1 p.2)
    (fun p => hW_half_open p.1 p.2) hR_cov
  let charts : List (SmoothChart P b₀) := t_fin.toList.map (fun p : R => C_rem p.1 p.2)
  -- Step 6: Glue all remainder charts onto `(Ω₀, r₀)`
  obtain ⟨Ω_fin, r_fin, hΩ_fin_open, hcov_fin, hr_fin_cont, hr_fin_fib, hr_fin_id,
      hpre_y_fin, hpre_r_fin⟩ :=
    glue_smoothChart_list P b₀ Ω₀ hΩ₀_open r₀ hr₀_cont hr₀_fib hr₀_id charts
  have hF0_sub : P.F.fibre b₀ ⊆ Ω_fin := by
    intro p hpF
    by_cases hpΩ : p ∈ Ω₀
    · exact hcov_fin (Or.inl ⟨hpΩ, hpF⟩)
    · have hpR : p ∈ R := ⟨hpF, hpΩ⟩
      have hpU := ht_cov hpR
      rw [Set.mem_iUnion₂] at hpU
      obtain ⟨q, hq_mem, hpW⟩ := hpU
      have hC_mem : C_rem q.1 q.2 ∈ charts :=
        List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hq_mem, rfl⟩
      refine hcov_fin (Or.inr (Set.mem_biUnion hC_mem ?_))
      refine ⟨(C_rem q.1 q.2).τ p, Metric.ball_subset_closedBall hpW.2, ?_⟩
      have hinv := (C_rem q.1 q.2).hW_inv p hpW.1
      rwa [hpF] at hinv
  have hcharts_disj_K : ∀ C ∈ charts, Disjoint C.W K_all := by
    intro C hC
    rw [List.mem_map] at hC
    obtain ⟨q, _, rfl⟩ := hC
    exact hC_rem_disj q.1 q.2
  -- Step 7: Restrict to `{ y ∈ Ω_fin | (y, r_fin y) ∈ U }` and apply properness
  let Ω_U : Set P.T := Ω_fin ∩ (fun y => (y, r_fin y)) ⁻¹' U
  have hΩ_U_open : IsOpen Ω_U :=
    (continuousOn_id.prod hr_fin_cont).isOpen_inter_preimage hΩ_fin_open hU
  have hF0_sub_U : P.F.fibre b₀ ⊆ Ω_U := by
    intro p hpF
    have hpΩ := hF0_sub hpF
    refine ⟨hpΩ, ?_⟩
    show (p, r_fin p) ∈ U
    rw [hr_fin_id p hpΩ hpF]
    exact hdiag rfl
  obtain ⟨V₀, hV₀_open, hb₀V₀, hV₀_sub⟩ := proper_fibre_nhds P b₀ Ω_U hΩ_U_open hF0_sub_U
  let V : Set P.B := V₀ ∩ ⋂ x : s_Q, (C_small x.1 x.2).B0
  have hV_open : IsOpen V :=
    hV₀_open.inter (isOpen_iInter_of_finite (fun x : s_Q => (C_small x.1 x.2).hB0))
  have hb₀V : b₀ ∈ V := ⟨hb₀V₀, Set.mem_iInter.mpr (fun x => (C_small x.1 x.2).hb₀)⟩
  -- Step 8: Build `φ` and biholomorphisms `h` for every `b ∈ V`
  refine ⟨V, hV_open, hb₀V, ?_⟩
  intro b hb
  have hfib_sub_U : ∀ z : (P.obj b).val.curve.C, (P.realise b z).val ∈ Ω_U := fun z =>
    hV₀_sub (show P.F.proj (P.realise b z).val ∈ V₀ by rw [(P.realise b z).property]; exact hb.1)
  have hrf_cont : Continuous (fun z : (P.obj b).val.curve.C =>
      (⟨r_fin (P.realise b z).val, hr_fin_fib _ (hfib_sub_U z).1⟩ : P.F.fibre b₀)) := by
    refine Continuous.subtype_mk ?_ _
    exact hr_fin_cont.comp_continuous (continuous_subtype_val.comp (P.realise b).continuous)
      (fun z => (hfib_sub_U z).1)
  let φ : C((P.obj b).val.curve.C, (P.obj b₀).val.curve.C) :=
    ⟨fun z => (P.realise b₀).symm ⟨r_fin (P.realise b z).val, hr_fin_fib _ (hfib_sub_U z).1⟩,
      (P.realise b₀).symm.continuous.comp hrf_cont⟩
  have hφ_realise : ∀ z : (P.obj b).val.curve.C,
      (P.realise b₀ (φ z)).val = r_fin (P.realise b z).val := fun z =>
    congrArg Subtype.val ((P.realise b₀).apply_symm_apply _)
  refine ⟨φ, fun z => by rw [hφ_realise z]; exact (hfib_sub_U z).2, ?_⟩
  intro q hq
  let x : P.T := emb₀ q
  have hxQ : x ∈ s_Q := hP_Q_fin.mem_toFinset.mpr ⟨q, hq, rfl⟩
  have hb_Cs : b ∈ (C_small x hxQ).B0 := Set.mem_iInter.mp hb.2 ⟨x, hxQ⟩
  have hCs_0 : (C_small x hxQ).Φ b₀ 0 = emb₀ q := by
    rw [hCs_Φ x hxQ, hCb_0 x hxQ]
  obtain ⟨h, hh_src, hh_hol, hh_inv, hq_tgt, hh_eq⟩ :=
    smoothChart_biholo_lift P hP b₀ (C_small x hxQ) q hCs_0 b hb_Cs
  refine ⟨h, hh_hol, hh_inv, hq_tgt, ?_, ?_⟩
  · intro y hy
    have hyW : (P.realise b ((P.obj b).val.curve.ν y)).val ∈ (C_small x hxQ).W := by
      rwa [hh_src] at hy
    have hyK : (P.realise b ((P.obj b).val.curve.ν y)).val ∈ K_all :=
      Set.mem_iUnion.mpr ⟨⟨x, hxQ⟩, hCs_K x hxQ hyW⟩
    have hnot : ∀ C ∈ charts, (P.realise b ((P.obj b).val.curve.ν y)).val ∉ C.W :=
      fun C hC => Set.disjoint_right.mp (hcharts_disj_K C hC) hyK
    have hr_eq := (hpre_y_fin _ (hfib_sub_U ((P.obj b).val.curve.ν y)).1 hnot).2
    apply (P.realise b₀).injective
    apply Subtype.ext
    rw [hφ_realise, hr_eq, hr₀_eq_Q x hxQ _ (hK_sub x hxQ (hCs_K x hxQ hyW)),
      ← hCs_Φ x hxQ, ← hCs_τ x hxQ, ← hh_eq y hy]
  · intro y hy_eq
    have hr_val : r_fin (P.realise b ((P.obj b).val.curve.ν y)).val = x := by
      rw [← hφ_realise, hy_eq]
    have hxK_all : x ∈ K_all := Set.mem_iUnion.mpr ⟨⟨x, hxQ⟩, hxK x hxQ⟩
    have hnot : ∀ C ∈ charts, r_fin (P.realise b ((P.obj b).val.curve.ν y)).val ∉ C.W := by
      intro C hC
      rw [hr_val]
      exact Set.disjoint_right.mp (hcharts_disj_K C hC) hxK_all
    obtain ⟨hyΩ₀, hr_eq⟩ := hpre_r_fin _ (hfib_sub_U ((P.obj b).val.curve.ν y)).1 hnot
    obtain ⟨hyW_big, hτ0⟩ := hr₀_pre_Q x hxQ _ hyΩ₀ (hr_eq.symm.trans hr_val)
    rw [hh_src]
    refine hCs_mem x hxQ _ hyW_big ?_ ?_
    · rw [(P.realise b _).property]; exact hb_Cs
    · rw [hτ0]; exact Metric.mem_ball_self (half_pos (C_big x hxQ).hr)

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseRetract.Basic
end
