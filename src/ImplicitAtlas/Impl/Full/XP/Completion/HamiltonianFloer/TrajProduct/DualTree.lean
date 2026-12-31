import ImplicitAtlas.Specs.Full.DM.GromovBasis
import ImplicitAtlas.Impl.Full.GW.MarkedNodes.Topology

/-!
# Dual graph and tree structure of genus-0 nodal curves (`DualTree`)
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.DualTree

/-- The dual graph of a nodal curve on `ConnectedComponents Γ.N`. -/
def dualGraph (Γ : NodalCurve) : SimpleGraph (ConnectedComponents Γ.N) :=
  SimpleGraph.fromRel fun K₁ K₂ =>
    ∃ a b : Γ.N, Γ.Paired a b ∧ ConnectedComponents.mk a = K₁ ∧ ConnectedComponents.mk b = K₂

theorem dualGraph_adj_iff (Γ : NodalCurve) (K₁ K₂ : ConnectedComponents Γ.N) :
    (dualGraph Γ).Adj K₁ K₂ ↔
      K₁ ≠ K₂ ∧ ∃ a b : Γ.N, Γ.Paired a b ∧
        ConnectedComponents.mk a = K₁ ∧ ConnectedComponents.mk b = K₂ := by
  unfold dualGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, ⟨a, b, hp, ha, hb⟩ | ⟨a, b, hp, ha, hb⟩⟩
    · exact ⟨hne, a, b, hp, ha, hb⟩
    · exact ⟨hne, b, a, hp.symm, hb, ha⟩
  · rintro ⟨hne, a, b, hp, ha, hb⟩
    exact ⟨hne, Or.inl ⟨a, b, hp, ha, hb⟩⟩

/-- Every connected component fibre `ConnectedComponents.mk ⁻¹' {K}` is clopen in `Γ.N`. -/
theorem isClopen_componentFibre (Γ : NodalCurve) (K : ConnectedComponents Γ.N) :
    IsClopen (ConnectedComponents.mk ⁻¹' {K} : Set Γ.N) := by
  have hopen_cc : ∀ x : Γ.N, IsOpen (connectedComponent x) := fun x => by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    let e := chartAt ℂ y
    have hy_src : y ∈ e.source := mem_chart_source ℂ y
    have hy_tgt : e y ∈ e.target := e.map_source hy_src
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 e.open_target (e y) hy_tgt
    let U : Set Γ.N := e.source ∩ e ⁻¹' Metric.ball (e y) r
    have hU_open : IsOpen U :=
      e.continuousOn_toFun.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    have hyU : y ∈ U := ⟨hy_src, Metric.mem_ball_self hr_pos⟩
    have hU_eq : U = e.symm '' Metric.ball (e y) r := by
      ext z
      constructor
      · rintro ⟨hz_src, hz_ball⟩; exact ⟨e z, hz_ball, e.left_inv hz_src⟩
      · rintro ⟨w, hw_ball, rfl⟩
        have hw_tgt : w ∈ e.target := hr_sub hw_ball
        exact ⟨e.map_target hw_tgt, Set.mem_preimage.2 (by rwa [e.right_inv hw_tgt])⟩
    have hU_conn : IsPreconnected U := by
      rw [hU_eq]
      exact (convex_ball (e y) r).isPreconnected.image e.symm (e.continuousOn_invFun.mono hr_sub)
    have hU_sub : U ⊆ connectedComponent x := by
      have h1 : U ⊆ connectedComponent y := hU_conn.subset_connectedComponent hyU
      have h2 : connectedComponent x = connectedComponent y := connectedComponent_eq hy
      rwa [← h2] at h1
    exact Filter.mem_of_superset (hU_open.mem_nhds hyU) hU_sub
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
  have hpre : (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} : Set Γ.N) =
      connectedComponent x := by
    ext y; simp [ConnectedComponents.coe_eq_coe, connectedComponent_eq_iff_mem]
  rw [hpre]
  exact ⟨isClosed_connectedComponent, hopen_cc x⟩

theorem finite_connectedComponents_N (Γ : NodalCurve) :
    Finite (ConnectedComponents Γ.N) := by
  have hcov : (Set.univ : Set Γ.N) ⊆ ⋃ K : ConnectedComponents Γ.N,
      (ConnectedComponents.mk ⁻¹' {K} : Set Γ.N) := fun x _ =>
    Set.mem_iUnion.2 ⟨ConnectedComponents.mk x, rfl⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ (fun K => (isClopen_componentFibre Γ K).2) hcov
  have hall : ∀ K : ConnectedComponents Γ.N, K ∈ t := by
    intro K
    obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe K
    obtain ⟨K', hK't, hK'x⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    exact (hx.symm.trans hK'x) ▸ hK't
  exact @Finite.of_fintype _ ⟨t, hall⟩

/-- Every nonempty proper cut of `ConnectedComponents Γ.N` is crossed by an edge of `dualGraph Γ`. -/
theorem dualGraph_cut (Γ : NodalCurve) [Fintype (ConnectedComponents Γ.N)]
    (S : Finset (ConnectedComponents Γ.N)) (hSne : S.Nonempty) (hScne : Sᶜ.Nonempty) :
    ∃ K₁ ∈ S, ∃ K₂ ∉ S, (dualGraph Γ).Adj K₁ K₂ := by
  let A0 : Set Γ.N := ⋃ K ∈ S, (ConnectedComponents.mk ⁻¹' {K} : Set Γ.N)
  let B0 : Set Γ.N := ⋃ K ∈ Sᶜ, (ConnectedComponents.mk ⁻¹' {K} : Set Γ.N)
  have hbiUnion_closed : ∀ T : Finset (ConnectedComponents Γ.N),
      IsClosed (⋃ K ∈ T, (ConnectedComponents.mk ⁻¹' {K} : Set Γ.N)) := fun T =>
    T.finite_toSet.isClosed_biUnion fun K _ => (isClopen_componentFibre Γ K).1
  have hA_closed : IsClosed (Γ.ν '' A0) := Γ.isClosedMap_ν A0 (hbiUnion_closed S)
  have hB_closed : IsClosed (Γ.ν '' B0) := Γ.isClosedMap_ν B0 (hbiUnion_closed Sᶜ)
  have hA_ne : (Γ.ν '' A0).Nonempty := by
    obtain ⟨K, hKS⟩ := hSne; obtain ⟨a, ha⟩ := ConnectedComponents.surjective_coe K
    exact ⟨Γ.ν a, a, Set.mem_iUnion₂.2 ⟨K, hKS, ha⟩, rfl⟩
  have hB_ne : (Γ.ν '' B0).Nonempty := by
    obtain ⟨K, hKSc⟩ := hScne; obtain ⟨b, hb⟩ := ConnectedComponents.surjective_coe K
    exact ⟨Γ.ν b, b, Set.mem_iUnion₂.2 ⟨K, hKSc, hb⟩, rfl⟩
  have hAB_univ : (Set.univ : Set Γ.C) ⊆ Γ.ν '' A0 ∪ Γ.ν '' B0 := by
    intro c _; obtain ⟨x, rfl⟩ := Γ.ν_surjective c
    by_cases hx : ConnectedComponents.mk x ∈ S
    · exact Or.inl ⟨x, Set.mem_iUnion₂.2 ⟨ConnectedComponents.mk x, hx, rfl⟩, rfl⟩
    · exact Or.inr ⟨x, Set.mem_iUnion₂.2 ⟨ConnectedComponents.mk x, Finset.mem_compl.2 hx, rfl⟩, rfl⟩
  have hAB_inter : (Γ.ν '' A0 ∩ Γ.ν '' B0).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hcov : (Set.univ : Set Γ.C) ⊆ (Γ.ν '' A0)ᶜ ∪ (Γ.ν '' B0)ᶜ := fun c _ => by
      by_contra hc
      rw [Set.mem_union, not_or, Set.mem_compl_iff, Set.mem_compl_iff, not_not, not_not] at hc
      exact (hemp ▸ hc : c ∈ (∅ : Set Γ.C))
    obtain ⟨b, hb⟩ := hB_ne; obtain ⟨a, ha⟩ := hA_ne
    have hAc : (Set.univ ∩ (Γ.ν '' A0)ᶜ).Nonempty :=
      ⟨b, trivial, fun h => Set.not_mem_empty b (hemp ▸ (⟨h, hb⟩ : b ∈ Γ.ν '' A0 ∩ Γ.ν '' B0))⟩
    have hBc : (Set.univ ∩ (Γ.ν '' B0)ᶜ).Nonempty :=
      ⟨a, trivial, fun h => Set.not_mem_empty a (hemp ▸ (⟨ha, h⟩ : a ∈ Γ.ν '' A0 ∩ Γ.ν '' B0))⟩
    obtain ⟨c, _, hcA, hcB⟩ := Γ.connected.isPreconnected_univ _ _
      hA_closed.isOpen_compl hB_closed.isOpen_compl hcov hAc hBc
    rcases hAB_univ (Set.mem_univ c) with hA | hB
    · exact hcA hA
    · exact hcB hB
  obtain ⟨_, ⟨a, haA0, rfl⟩, ⟨b, hbB0, hba⟩⟩ := hAB_inter
  obtain ⟨Ka, hKaS, haKa⟩ := Set.mem_iUnion₂.1 haA0
  obtain ⟨Kb, hKbSc, hbKb⟩ := Set.mem_iUnion₂.1 hbB0
  have haS : ConnectedComponents.mk a ∈ S := by rwa [show ConnectedComponents.mk a = Ka from haKa]
  have hbS : ConnectedComponents.mk b ∉ S := by
    rw [show ConnectedComponents.mk b = Kb from hbKb]; exact Finset.mem_compl.1 hKbSc
  have hneK : ConnectedComponents.mk a ≠ ConnectedComponents.mk b := fun h => hbS (h ▸ haS)
  have hab : a ≠ b := fun h => hneK (congrArg ConnectedComponents.mk h)
  refine ⟨ConnectedComponents.mk a, haS, ConnectedComponents.mk b, hbS,
    (dualGraph_adj_iff Γ _ _).mpr ⟨hneK, a, b, ⟨hab, hba.symm⟩, rfl, rfl⟩⟩

theorem dualGraph_connected (Γ : NodalCurve) : (dualGraph Γ).Connected := by
  haveI : Finite (ConnectedComponents Γ.N) := finite_connectedComponents_N Γ
  letI : Fintype (ConnectedComponents Γ.N) := Fintype.ofFinite _
  haveI : Nonempty Γ.C := Γ.connected.toNonempty
  haveI : Nonempty (ConnectedComponents Γ.N) := by
    obtain ⟨c⟩ := ‹Nonempty Γ.C›; obtain ⟨a, _⟩ := Γ.ν_surjective c
    exact ⟨ConnectedComponents.mk a⟩
  refine (SimpleGraph.connected_iff _).mpr ⟨fun u v => ?_, inferInstance⟩
  let S : Finset (ConnectedComponents Γ.N) := Finset.univ.filter fun w => (dualGraph Γ).Reachable u w
  by_contra hnv
  have hSne : S.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl u⟩⟩
  have hScne : Sᶜ.Nonempty := ⟨v, Finset.mem_compl.mpr fun hv => hnv (Finset.mem_filter.mp hv).2⟩
  obtain ⟨K₁, hK₁S, K₂, hK₂S, hadj⟩ := dualGraph_cut Γ S hSne hScne
  have hr1 : (dualGraph Γ).Reachable u K₁ := (Finset.mem_filter.mp hK₁S).2
  exact hK₂S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1.trans hadj.reachable⟩)

/-- Prim spanning-tree bound for any finite connected simple graph: `|V| ≤ |E| + 1`. -/
theorem card_vert_le_edgeFinset_add_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) :
    Fintype.card V ≤ G.edgeFinset.card + 1 := by
  haveI : Nonempty V := hG.nonempty
  have hcut : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty →
      ∃ e ∈ G.edgeFinset, ∃ u v : V, e = s(u, v) ∧ u ∈ S ∧ v ∉ S := by
    intro S ⟨u, hu⟩ ⟨v, hv⟩
    have hv' : v ∉ S := Finset.mem_compl.mp hv
    obtain ⟨p⟩ := hG u v
    have hstep : ∀ {a b : V} (w : G.Walk a b), a ∈ S → b ∉ S →
        ∃ x y : V, G.Adj x y ∧ x ∈ S ∧ y ∉ S := by
      intro a b w; induction w with
      | nil => intro ha hna; exact absurd ha hna
      | @cons a c b hac w' ih =>
        intro ha hnb
        by_cases hc : c ∈ S
        · exact ih hc hnb
        · exact ⟨a, c, hac, ha, hc⟩
    obtain ⟨x, y, hxy, hx, hy⟩ := hstep p hu hv'
    exact ⟨s(x, y), SimpleGraph.mem_edgeFinset.mpr hxy, x, y, rfl, hx, hy⟩
  have hgrow : ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card V →
      ∃ (S : Finset V) (F : Finset (Sym2 V)),
        S.card = k ∧ F ⊆ G.edgeFinset ∧ F.card + 1 = k ∧ ∀ e ∈ F, ∀ x ∈ e, x ∈ S := by
    intro k hk1 hkle; induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; obtain ⟨v0⟩ := ‹Nonempty V›
        exact ⟨{v0}, ∅, Finset.card_singleton v0, Finset.empty_subset _, rfl,
          fun _ h => False.elim (Finset.not_mem_empty _ h)⟩
      · obtain ⟨S, F, hSc, hFsub, hFc, hFinv⟩ := ih (by omega) (by omega)
        have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
        have hScne : Sᶜ.Nonempty := by rw [← Finset.card_pos, Finset.card_compl]; omega
        obtain ⟨e, heG, x, y, rfl, hxS, hyS⟩ := hcut S hSne hScne
        have heF : s(x, y) ∉ F := fun h => hyS (hFinv s(x, y) h y (by simp))
        refine ⟨insert y S, insert s(x, y) F, ?_, Finset.insert_subset heG hFsub, ?_, ?_⟩
        · rw [Finset.card_insert_of_not_mem hyS, hSc]
        · rw [Finset.card_insert_of_not_mem heF]; omega
        · intro e' he' z hz
          rcases Finset.mem_insert.mp he' with rfl | he'F
          · rcases Sym2.mem_iff.mp hz with rfl | rfl
            · exact Finset.mem_insert_of_mem hxS
            · exact Finset.mem_insert_self z S
          · exact Finset.mem_insert_of_mem (hFinv e' he'F z hz)
  obtain ⟨_, F, _, hFsub, hFc, _⟩ := hgrow (Fintype.card V) Fintype.card_pos le_rfl
  have hle := Finset.card_le_card hFsub; omega

/-- Map a node `c ∈ Γ.nodes` to the unordered pair of components of its two branches. -/
def nodeEdge (Γ : NodalCurve) (c : Γ.C) : Sym2 (ConnectedComponents Γ.N) :=
  if h : c ∈ Γ.nodes then
    s(ConnectedComponents.mk (Classical.choose h),
      ConnectedComponents.mk (Classical.choose (Classical.choose_spec h)))
  else s(ConnectedComponents.mk (Classical.choose (Γ.ν_surjective c)),
         ConnectedComponents.mk (Classical.choose (Γ.ν_surjective c)))

theorem nodeEdge_eq_of_paired (Γ : NodalCurve) {a b : Γ.N} (h : Γ.Paired a b) :
    nodeEdge Γ (Γ.ν a) = s(ConnectedComponents.mk a, ConnectedComponents.mk b) := by
  have hnode : Γ.ν a ∈ Γ.nodes := ⟨a, b, h.1, rfl, h.2.symm⟩
  unfold nodeEdge; rw [dif_pos hnode]
  set a0 := Classical.choose hnode
  set b0 := Classical.choose (Classical.choose_spec hnode)
  have hspec : a0 ≠ b0 ∧ Γ.ν a0 = Γ.ν a ∧ Γ.ν b0 = Γ.ν a :=
    Classical.choose_spec (Classical.choose_spec hnode)
  change s(ConnectedComponents.mk a0, ConnectedComponents.mk b0) =
    s(ConnectedComponents.mk a, ConnectedComponents.mk b)
  rcases Γ.fibre_le_two a0 b0 a (hspec.2.1.trans hspec.2.2.symm) hspec.2.1 with h1 | h2 | h3
  · exact absurd h1 hspec.1
  · rcases Γ.fibre_le_two a0 b0 b (hspec.2.1.trans hspec.2.2.symm) (hspec.2.1.trans h.2) with h4 | h5 | h6
    · exact absurd h4 hspec.1
    · exact absurd (h2.symm.trans h5) h.1
    · rw [h2, h6]
  · rcases Γ.fibre_le_two a0 b0 b (hspec.2.1.trans hspec.2.2.symm) (hspec.2.1.trans h.2) with h4 | h5 | h6
    · exact absurd h4 hspec.1
    · rw [h3, h5, Sym2.eq_swap]
    · exact absurd (h3.symm.trans h6) h.1

/-- Complete tree characterization of a genus-0 nodal curve. -/
theorem genusZero_tree_facts (Γ : NodalCurve) (h0 : Γ.arithmeticGenus = 0) :
    (∀ K : ConnectedComponents Γ.N, Γ.componentGenus K = 0) ∧
    Γ.numComponents = Γ.numNodes + 1 ∧
    (∀ a b : Γ.N, Γ.Paired a b → ConnectedComponents.mk a ≠ ConnectedComponents.mk b) ∧
    (∀ c₁ ∈ Γ.nodes, ∀ c₂ ∈ Γ.nodes, nodeEdge Γ c₁ = nodeEdge Γ c₂ → c₁ = c₂) ∧
    (dualGraph Γ).IsTree := by
  haveI : Finite (ConnectedComponents Γ.N) := finite_connectedComponents_N Γ
  letI : Fintype (ConnectedComponents Γ.N) := Fintype.ofFinite _
  let edges : Finset Γ.C := Γ.nodes_finite.toFinset
  let good : Finset Γ.C := edges.filter fun c => ¬ (nodeEdge Γ c).IsDiag
  have hsub : (dualGraph Γ).edgeFinset ⊆ good.image (nodeEdge Γ) := by
    intro e he; rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ K₁ K₂ =>
      obtain ⟨hne, a, b, hp, rfl, rfl⟩ := (dualGraph_adj_iff Γ K₁ K₂).mp he
      refine Finset.mem_image.mpr ⟨Γ.ν a, ?_, nodeEdge_eq_of_paired Γ hp⟩
      refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset Γ.nodes_finite).mpr
        ⟨a, b, hp.1, rfl, hp.2.symm⟩, ?_⟩
      rw [nodeEdge_eq_of_paired Γ hp]; simpa [Sym2.isDiag_iff_proj_eq] using hne
  have hconn := dualGraph_connected Γ
  have h1 := card_vert_le_edgeFinset_add_one (dualGraph Γ) hconn
  have h2 := Finset.card_le_card hsub
  have h3 : (good.image (nodeEdge Γ)).card ≤ good.card := Finset.card_image_le
  have h4 : good.card ≤ edges.card := Finset.card_filter_le _ _
  have hcomp : Γ.numComponents = Fintype.card (ConnectedComponents Γ.N) := Nat.card_eq_fintype_card
  have hnodes : Γ.numNodes = edges.card := Set.ncard_eq_toFinset_card Γ.nodes Γ.nodes_finite
  have hsum_nonneg : (0 : ℤ) ≤ ∑ᶠ K : ConnectedComponents Γ.N, (Γ.componentGenus K : ℤ) :=
    finsum_nonneg fun K => Int.natCast_nonneg _
  have hle_int : (Γ.numComponents : ℤ) ≤ (Γ.numNodes : ℤ) + 1 := by rw [hcomp, hnodes]; omega
  unfold NodalCurve.arithmeticGenus at h0
  have hsum_zero : (∑ᶠ K : ConnectedComponents Γ.N, (Γ.componentGenus K : ℤ)) = 0 := by omega
  have hcard_eq : Γ.numComponents = Γ.numNodes + 1 := by omega
  have hcard_eq' : Fintype.card (ConnectedComponents Γ.N) = edges.card + 1 := by
    rw [← hcomp, ← hnodes]; exact hcard_eq
  have hgen0 : ∀ K : ConnectedComponents Γ.N, Γ.componentGenus K = 0 := by
    intro K; rw [finsum_eq_sum_of_fintype] at hsum_zero
    exact Int.ofNat.inj (Finset.sum_eq_zero_iff_of_nonneg
      (fun L _ => Int.natCast_nonneg (Γ.componentGenus L)) |>.mp hsum_zero K (Finset.mem_univ K))
  have hgood_eq : good = edges :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  have hnoself : ∀ a b : Γ.N, Γ.Paired a b → ConnectedComponents.mk a ≠ ConnectedComponents.mk b := by
    intro a b hp heq
    have hmem : Γ.ν a ∈ good := by
      rw [hgood_eq]; exact (Set.Finite.mem_toFinset Γ.nodes_finite).mpr ⟨a, b, hp.1, rfl, hp.2.symm⟩
    have hnd := (Finset.mem_filter.mp hmem).2
    rw [nodeEdge_eq_of_paired Γ hp] at hnd; exact hnd (by simpa [Sym2.isDiag_iff_proj_eq] using heq)
  have hinj : ∀ c₁ ∈ Γ.nodes, ∀ c₂ ∈ Γ.nodes, nodeEdge Γ c₁ = nodeEdge Γ c₂ → c₁ = c₂ := by
    have himg_card : (edges.image (nodeEdge Γ)).card = edges.card := by rw [← hgood_eq]; omega
    intro c₁ hc₁ c₂ hc₂ heq
    exact Finset.injOn_of_card_image_eq himg_card
      ((Set.Finite.mem_toFinset Γ.nodes_finite).mpr hc₁)
      ((Set.Finite.mem_toFinset Γ.nodes_finite).mpr hc₂) heq
  have hedge_card : (dualGraph Γ).edgeFinset.card + 1 = Fintype.card (ConnectedComponents Γ.N) := by omega
  have htree : (dualGraph Γ).IsTree := by
    refine ⟨hconn, fun v c hc => ?_⟩
    cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ w _ hvw p =>
      have hne_e : s(v, w) ∉ p.edges := by
        have hnd := hc.edges_nodup; rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd; exact hnd.1
      let G' : SimpleGraph (ConnectedComponents Γ.N) := (dualGraph Γ).deleteEdges {s(v, w)}
      have hreach_p : ∀ {a b : ConnectedComponents Γ.N} (q : (dualGraph Γ).Walk a b),
          s(v, w) ∉ q.edges → G'.Reachable a b := by
        intro a b q hq; induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a₁ a₂ a₃ ha₁₂ q' ih =>
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hq
          have hadj' : G'.Adj a₁ a₂ := by
            simp only [G', SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]; exact ⟨ha₁₂, Ne.symm hq.1⟩
          exact hadj'.reachable.trans (ih hq.2)
      have hvw' : G'.Reachable v w := (hreach_p p hne_e).symm
      have hconn' : G'.Connected := by
        haveI : Nonempty (ConnectedComponents Γ.N) := hconn.nonempty
        refine (SimpleGraph.connected_iff _).mpr ⟨fun a b => ?_, inferInstance⟩
        obtain ⟨q⟩ := hconn a b; induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a₁ a₂ a₃ ha₁₂ q' ih =>
          by_cases he : s(a₁, a₂) = s(v, w)
          · rw [Sym2.eq_iff] at he; rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hvw'.trans ih
            · exact hvw'.symm.trans ih
          · have hadj' : G'.Adj a₁ a₂ := by
              simp only [G', SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]; exact ⟨ha₁₂, he⟩
            exact hadj'.reachable.trans ih
      have hsub' : G'.edgeFinset ⊆ (dualGraph Γ).edgeFinset.erase s(v, w) := by
        intro e he; rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ x y =>
          change G'.Adj x y at he
          simp only [G', SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at he
          rw [Finset.mem_erase, SimpleGraph.mem_edgeFinset]; exact ⟨he.2, he.1⟩
      have hmem_vw : s(v, w) ∈ (dualGraph Γ).edgeFinset := SimpleGraph.mem_edgeFinset.mpr hvw
      have hcard_lt : G'.edgeFinset.card < (dualGraph Γ).edgeFinset.card := by
        have hpos : 0 < (dualGraph Γ).edgeFinset.card := Finset.card_pos.mpr ⟨_, hmem_vw⟩
        calc G'.edgeFinset.card ≤ ((dualGraph Γ).edgeFinset.erase s(v, w)).card := Finset.card_le_card hsub'
          _ = (dualGraph Γ).edgeFinset.card - 1 := Finset.card_erase_of_mem hmem_vw
          _ < (dualGraph Γ).edgeFinset.card := by omega
      have hbound := card_vert_le_edgeFinset_add_one G' hconn'; omega
  exact ⟨hgen0, hcard_eq, hnoself, hinj, htree⟩

theorem genusZero_componentGenus_eq_zero {Γ : NodalCurve} (h0 : Γ.arithmeticGenus = 0)
    (K : ConnectedComponents Γ.N) : Γ.componentGenus K = 0 := (genusZero_tree_facts Γ h0).1 K

theorem genusZero_numComponents_eq {Γ : NodalCurve} (h0 : Γ.arithmeticGenus = 0) :
    Γ.numComponents = Γ.numNodes + 1 := (genusZero_tree_facts Γ h0).2.1

theorem genusZero_no_self_node {Γ : NodalCurve} (h0 : Γ.arithmeticGenus = 0)
    {a b : Γ.N} (hp : Γ.Paired a b) : ConnectedComponents.mk a ≠ ConnectedComponents.mk b :=
  (genusZero_tree_facts Γ h0).2.2.1 a b hp

theorem genusZero_unique_node_between {Γ : NodalCurve} (h0 : Γ.arithmeticGenus = 0)
    {a₁ b₁ a₂ b₂ : Γ.N} (hp₁ : Γ.Paired a₁ b₁) (hp₂ : Γ.Paired a₂ b₂)
    (ha : ConnectedComponents.mk a₁ = ConnectedComponents.mk a₂)
    (hb : ConnectedComponents.mk b₁ = ConnectedComponents.mk b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hne := genusZero_no_self_node h0 hp₁
  have hedge : nodeEdge Γ (Γ.ν a₁) = nodeEdge Γ (Γ.ν a₂) := by
    rw [nodeEdge_eq_of_paired Γ hp₁, nodeEdge_eq_of_paired Γ hp₂, ha, hb]
  have hc : Γ.ν a₁ = Γ.ν a₂ := (genusZero_tree_facts Γ h0).2.2.2.1
    (Γ.ν a₁) ⟨a₁, b₁, hp₁.1, rfl, hp₁.2.symm⟩ (Γ.ν a₂) ⟨a₂, b₂, hp₂.1, rfl, hp₂.2.symm⟩ hedge
  rcases Γ.fibre_le_two a₁ b₁ a₂ hp₁.2 hc with h | h | h
  · exact absurd h hp₁.1
  · subst h; exact ⟨rfl, hp₁.unique hp₂⟩
  · exfalso; exact hne (ha.trans (congrArg ConnectedComponents.mk h.symm))

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.DualTree
end
