import ImplicitAtlas.Specs.Full.DM.GromovBasis
import ImplicitAtlas.Impl.Full.DM.StableComponents.Basic
import ImplicitAtlas.Impl.Full.DM.ForgetReduction.Basic
import ImplicitAtlas.Impl.Full.DM.Uniformization.Basic
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereRigidity.Basic
import ImplicitAtlas.Impl.Full.GW.MarkedNodes.Topology

/-!
# Structural lemmas for stable genus-0 marked nodal curves (`ProductMapStep`, Part 2)

Proves:
1. For any `Γ : GW.NodalCurve` with `Γ.arithmeticGenus = 0`:
   - every component has genus `0`,
   - `Γ.numComponents = Γ.numNodes + 1`,
   - no self-nodes and no parallel edges between distinct components,
   - the dual graph on `ConnectedComponents Γ.N` is a tree (`SimpleGraph.IsTree`).
2. `stableMarked_three_subsingleton`: `Subsingleton (DM.StableClasses 0 3)`.
3. `genusZero_aut_subsingleton_of_noUnstable` & `genusZero_isStable_of_noUnstable`:
   every genus-0 marked nodal curve without unstable rational components has trivial automorphism
   group (and hence is stable and rigid).
4. `exists_forget_separating`: for `k ≥ 4`, `B : DM.StableMarked 0 k`, and `x ≠ y` in `B.val.curve.C`,
   there is a mark `j : Fin k` whose 1-step forgetful stabilization keeps `x` and `y` distinct.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
open ImplicitAtlas.Full.DM.Impl.StableComponents
open ImplicitAtlas.Full.DM.Impl.ForgetReduction
open ImplicitAtlas.Full.DM.Impl.Uniformization
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct

/-! ### Dual graph and tree structure of a genus-0 nodal curve -/

section DualTree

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
      · rintro ⟨hz_src, hz_ball⟩
        exact ⟨e z, hz_ball, e.left_inv hz_src⟩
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
    ext y
    simp [ConnectedComponents.coe_eq_coe, connectedComponent_eq_iff_mem]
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
    obtain ⟨K, hKS⟩ := hSne
    obtain ⟨a, ha⟩ := ConnectedComponents.surjective_coe K
    exact ⟨Γ.ν a, a, Set.mem_iUnion₂.2 ⟨K, hKS, ha⟩, rfl⟩
  have hB_ne : (Γ.ν '' B0).Nonempty := by
    obtain ⟨K, hKSc⟩ := hScne
    obtain ⟨b, hb⟩ := ConnectedComponents.surjective_coe K
    exact ⟨Γ.ν b, b, Set.mem_iUnion₂.2 ⟨K, hKSc, hb⟩, rfl⟩
  have hAB_univ : (Set.univ : Set Γ.C) ⊆ Γ.ν '' A0 ∪ Γ.ν '' B0 := by
    intro c _
    obtain ⟨x, rfl⟩ := Γ.ν_surjective c
    by_cases hx : ConnectedComponents.mk x ∈ S
    · exact Or.inl ⟨x, Set.mem_iUnion₂.2 ⟨ConnectedComponents.mk x, hx, rfl⟩, rfl⟩
    · exact Or.inr ⟨x, Set.mem_iUnion₂.2 ⟨ConnectedComponents.mk x, Finset.mem_compl.2 hx, rfl⟩, rfl⟩
  have hAB_inter : (Γ.ν '' A0 ∩ Γ.ν '' B0).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hcov : (Set.univ : Set Γ.C) ⊆ (Γ.ν '' A0)ᶜ ∪ (Γ.ν '' B0)ᶜ := fun c _ => by
      by_contra hc
      rw [Set.mem_union, not_or, Set.mem_compl_iff, Set.mem_compl_iff, not_not, not_not] at hc
      have : c ∈ (∅ : Set Γ.C) := hemp ▸ hc
      exact this
    obtain ⟨b, hb⟩ := hB_ne
    obtain ⟨a, ha⟩ := hA_ne
    have hAc : (Set.univ ∩ (Γ.ν '' A0)ᶜ).Nonempty := ⟨b, trivial, fun h => by
      have : b ∈ (∅ : Set Γ.C) := hemp ▸ ⟨h, hb⟩; exact this⟩
    have hBc : (Set.univ ∩ (Γ.ν '' B0)ᶜ).Nonempty := ⟨a, trivial, fun h => by
      have : a ∈ (∅ : Set Γ.C) := hemp ▸ ⟨ha, h⟩; exact this⟩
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
    obtain ⟨c⟩ := ‹Nonempty Γ.C›
    obtain ⟨a, _⟩ := Γ.ν_surjective c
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
      intro a b w
      induction w with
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
        S.card = k ∧ F ⊆ G.edgeFinset ∧ F.card + 1 = k ∧
        ∀ e ∈ F, ∀ x ∈ e, x ∈ S := by
    intro k hk1 hkle
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm
        obtain ⟨v0⟩ := ‹Nonempty V›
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
  have hle := Finset.card_le_card hFsub
  omega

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
  unfold nodeEdge
  rw [dif_pos hnode]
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
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ K₁ K₂ =>
      obtain ⟨hne, a, b, hp, rfl, rfl⟩ := (dualGraph_adj_iff Γ K₁ K₂).mp he
      refine Finset.mem_image.mpr ⟨Γ.ν a, ?_, nodeEdge_eq_of_paired Γ hp⟩
      refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset Γ.nodes_finite).mpr
        ⟨a, b, hp.1, rfl, hp.2.symm⟩, ?_⟩
      rw [nodeEdge_eq_of_paired Γ hp]
      simpa [Sym2.isDiag_iff_proj_eq] using hne
  have hconn := dualGraph_connected Γ
  have h1 : Fintype.card (ConnectedComponents Γ.N) ≤ (dualGraph Γ).edgeFinset.card + 1 :=
    card_vert_le_edgeFinset_add_one (dualGraph Γ) hconn
  have h2 : (dualGraph Γ).edgeFinset.card ≤ (good.image (nodeEdge Γ)).card :=
    Finset.card_le_card hsub
  have h3 : (good.image (nodeEdge Γ)).card ≤ good.card := Finset.card_image_le
  have h4 : good.card ≤ edges.card := Finset.card_filter_le _ _
  have hcomp : Γ.numComponents = Fintype.card (ConnectedComponents Γ.N) := Nat.card_eq_fintype_card
  have hnodes : Γ.numNodes = edges.card := Set.ncard_eq_toFinset_card Γ.nodes Γ.nodes_finite
  have hsum_nonneg : (0 : ℤ) ≤ ∑ᶠ K : ConnectedComponents Γ.N, (Γ.componentGenus K : ℤ) :=
    finsum_nonneg fun K => Int.natCast_nonneg _
  have hle_int : (Γ.numComponents : ℤ) ≤ (Γ.numNodes : ℤ) + 1 := by
    rw [hcomp, hnodes]; omega
  unfold NodalCurve.arithmeticGenus at h0
  have hsum_zero : (∑ᶠ K : ConnectedComponents Γ.N, (Γ.componentGenus K : ℤ)) = 0 := by omega
  have hcard_eq : Γ.numComponents = Γ.numNodes + 1 := by omega
  have hcard_eq' : Fintype.card (ConnectedComponents Γ.N) = edges.card + 1 := by
    rw [← hcomp, ← hnodes]; exact hcard_eq
  have hgen0 : ∀ K : ConnectedComponents Γ.N, Γ.componentGenus K = 0 := by
    intro K
    rw [finsum_eq_sum_of_fintype] at hsum_zero
    have hK := Finset.sum_eq_zero_iff_of_nonneg (fun L _ => Int.natCast_nonneg (Γ.componentGenus L))
      |>.mp hsum_zero K (Finset.mem_univ K)
    exact Int.ofNat.inj hK
  have hgood_eq : good = edges :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  have hnoself : ∀ a b : Γ.N, Γ.Paired a b → ConnectedComponents.mk a ≠ ConnectedComponents.mk b := by
    intro a b hp heq
    have hmem : Γ.ν a ∈ good := by
      rw [hgood_eq]
      exact (Set.Finite.mem_toFinset Γ.nodes_finite).mpr ⟨a, b, hp.1, rfl, hp.2.symm⟩
    have hnd := (Finset.mem_filter.mp hmem).2
    rw [nodeEdge_eq_of_paired Γ hp] at hnd
    exact hnd (by simpa [Sym2.isDiag_iff_proj_eq] using heq)
  have hinj : ∀ c₁ ∈ Γ.nodes, ∀ c₂ ∈ Γ.nodes, nodeEdge Γ c₁ = nodeEdge Γ c₂ → c₁ = c₂ := by
    have himg_card : (edges.image (nodeEdge Γ)).card = edges.card := by
      rw [← hgood_eq]; omega
    have hinj_on := Finset.injOn_of_card_image_eq himg_card
    intro c₁ hc₁ c₂ hc₂ heq
    exact hinj_on ((Set.Finite.mem_toFinset Γ.nodes_finite).mpr hc₁)
      ((Set.Finite.mem_toFinset Γ.nodes_finite).mpr hc₂) heq
  have hedge_card : (dualGraph Γ).edgeFinset.card + 1 = Fintype.card (ConnectedComponents Γ.N) := by
    omega
  have htree : (dualGraph Γ).IsTree := by
    refine ⟨hconn, fun v c hc => ?_⟩
    cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ w _ hvw p =>
      have hne_e : s(v, w) ∉ p.edges := by
        have hnd := hc.edges_nodup
        rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
        exact hnd.1
      let G' : SimpleGraph (ConnectedComponents Γ.N) := (dualGraph Γ).deleteEdges {s(v, w)}
      have hreach_p : ∀ {a b : ConnectedComponents Γ.N} (q : (dualGraph Γ).Walk a b),
          s(v, w) ∉ q.edges → G'.Reachable a b := by
        intro a b q hq
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a₁ a₂ a₃ ha₁₂ q' ih =>
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hq
          have hadj' : G'.Adj a₁ a₂ := by
            simp only [G', SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
            exact ⟨ha₁₂, Ne.symm hq.1⟩
          exact hadj'.reachable.trans (ih hq.2)
      have hvw' : G'.Reachable v w := (hreach_p p hne_e).symm
      have hconn' : G'.Connected := by
        haveI : Nonempty (ConnectedComponents Γ.N) := hconn.nonempty
        refine (SimpleGraph.connected_iff _).mpr ⟨fun a b => ?_, inferInstance⟩
        obtain ⟨q⟩ := hconn a b
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a₁ a₂ a₃ ha₁₂ q' ih =>
          by_cases he : s(a₁, a₂) = s(v, w)
          · rw [Sym2.eq_iff] at he
            rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hvw'.trans ih
            · exact hvw'.symm.trans ih
          · have hadj' : G'.Adj a₁ a₂ := by
              simp only [G', SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
              exact ⟨ha₁₂, he⟩
            exact hadj'.reachable.trans ih
      have hsub' : G'.edgeFinset ⊆ (dualGraph Γ).edgeFinset.erase s(v, w) := by
        intro e he
        rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ x y =>
          change G'.Adj x y at he
          simp only [G', SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at he
          rw [Finset.mem_erase, SimpleGraph.mem_edgeFinset]
          exact ⟨he.2, he.1⟩
      have hmem_vw : s(v, w) ∈ (dualGraph Γ).edgeFinset := SimpleGraph.mem_edgeFinset.mpr hvw
      have hcard_lt : G'.edgeFinset.card < (dualGraph Γ).edgeFinset.card := by
        calc G'.edgeFinset.card ≤ ((dualGraph Γ).edgeFinset.erase s(v, w)).card :=
              Finset.card_le_card hsub'
          _ = (dualGraph Γ).edgeFinset.card - 1 := Finset.card_erase_of_mem hmem_vw
          _ < (dualGraph Γ).edgeFinset.card := by
              have hpos : 0 < (dualGraph Γ).edgeFinset.card := Finset.card_pos.mpr ⟨_, hmem_vw⟩
              omega
      have hbound := card_vert_le_edgeFinset_add_one G' hconn'
      omega
  exact ⟨hgen0, hcard_eq, hnoself, hinj, htree⟩

theorem genusZero_componentGenus_eq_zero {Γ : NodalCurve} (h0 : Γ.arithmeticGenus = 0)
    (K : ConnectedComponents Γ.N) : Γ.componentGenus K = 0 :=
  (genusZero_tree_facts Γ h0).1 K

theorem genusZero_numComponents_eq {Γ : NodalCurve} (h0 : Γ.arithmeticGenus = 0) :
    Γ.numComponents = Γ.numNodes + 1 :=
  (genusZero_tree_facts Γ h0).2.1

theorem genusZero_no_self_node {Γ : NodalCurve} (h0 : Γ.arithmeticGenus = 0)
    {a b : Γ.N} (hp : Γ.Paired a b) : ConnectedComponents.mk a ≠ ConnectedComponents.mk b :=
  (genusZero_tree_facts Γ h0).2.2.1 a b hp

theorem genusZero_unique_node_between {Γ : NodalCurve} (h0 : Γ.arithmeticGenus = 0)
    {a₁ b₁ a₂ b₂ : Γ.N} (hp₁ : Γ.Paired a₁ b₁) (hp₂ : Γ.Paired a₂ b₂)
    (ha : ConnectedComponents.mk a₁ = ConnectedComponents.mk a₂)
    (hb : ConnectedComponents.mk b₁ = ConnectedComponents.mk b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hne := genusZero_no_self_node h0 hp₁
  have hedge : nodeEdge Γ (Γ.ν a₁) = nodeEdge Γ (Γ.ν a₂) := by
    rw [nodeEdge_eq_of_paired Γ hp₁, nodeEdge_eq_of_paired Γ hp₂, ha, hb]
  have hc : Γ.ν a₁ = Γ.ν a₂ := (genusZero_tree_facts Γ h0).2.2.2.1
    (Γ.ν a₁) ⟨a₁, b₁, hp₁.1, rfl, hp₁.2.symm⟩
    (Γ.ν a₂) ⟨a₂, b₂, hp₂.1, rfl, hp₂.2.symm⟩ hedge
  rcases Γ.fibre_le_two a₁ b₁ a₂ hp₁.2 hc with h | h | h
  · exact absurd h hp₁.1
  · subst h
    exact ⟨rfl, hp₁.unique hp₂⟩
  · exfalso
    exact hne (ha.trans (congrArg ConnectedComponents.mk h.symm))

end DualTree

/-! ### Counting special points & `Subsingleton (StableClasses 0 3)` -/

section SpecialCount

/-- Sum of `(specialOn A K).ncard` over all components equals `2 * numNodes + n`. -/
theorem sum_specialOn_ncard {g n : ℕ} (A : MarkedCurve g n) [Fintype (ConnectedComponents A.curve.N)] :
    ∑ K : ConnectedComponents A.curve.N, (specialOn A K).ncard =
      2 * A.curve.numNodes + n := by
  let S : Set A.curve.N := A.curve.branchPoints ∪ A.curve.ν ⁻¹' Set.range A.mark
  have hbr_fin : A.curve.branchPoints.Finite := A.curve.branchPoints_finite
  have hmk_fin : (A.curve.ν ⁻¹' Set.range A.mark).Finite := by
    have heq : A.curve.ν ⁻¹' Set.range A.mark = ⋃ i : Fin n, A.curve.ν ⁻¹' {A.mark i} := by
      ext x; simp [eq_comm]
    rw [heq]
    exact Set.finite_iUnion fun i =>
      Set.finite_of_ncard_ne_zero (by rw [A.mark_fibre_ncard i]; decide)
  have hS_fin : S.Finite := hbr_fin.union hmk_fin
  have hpart : ∑ K : ConnectedComponents A.curve.N, (specialOn A K).ncard = S.ncard := by
    have hKfin : ∀ K, (specialOn A K).Finite := fun K => hS_fin.subset fun x hx => hx.2
    have hcard_K : ∀ K, (specialOn A K).ncard =
        (hS_fin.toFinset.filter fun x => ConnectedComponents.mk x = K).card := by
      intro K
      rw [Set.ncard_eq_toFinset_card _ (hKfin K)]
      congr 1; ext x
      simp [specialOn, S, and_comm]
    simp_rw [hcard_K]
    rw [← Finset.card_eq_sum_card_fiberwise (f := ConnectedComponents.mk) (fun _ _ => Finset.mem_univ _)]
    exact (Set.ncard_eq_toFinset_card S hS_fin).symm
  have hdisj : Disjoint A.curve.branchPoints (A.curve.ν ⁻¹' Set.range A.mark) := by
    rw [Set.disjoint_left]
    rintro x ⟨y, hne, hy⟩ ⟨i, hi⟩
    exact A.legal.2 i ⟨x, y, hne, hi.symm, hy.symm.trans hi.symm⟩
  have hbr_card : A.curve.branchPoints.ncard = 2 * A.curve.numNodes := by
    unfold NodalCurve.numNodes
    letI : Fintype A.curve.nodes := A.curve.nodes_finite.fintype
    have hcov : A.curve.branchPoints = ⋃ c ∈ A.curve.nodes, A.curve.ν ⁻¹' {c} := by
      ext x
      simp only [NodalCurve.branchPoints, NodalCurve.nodes, Set.mem_setOf_eq, Set.mem_iUnion,
        Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, hne, hxy⟩
        exact ⟨A.curve.ν x, ⟨x, y, hne, rfl, hxy.symm⟩, rfl⟩
      · rintro ⟨c, ⟨a, b, hne, ha, hb⟩, hx⟩
        rcases A.curve.fibre_le_two a b x (ha.trans hb.symm) (ha.trans hx.symm) with h | h | h
        · exact absurd h hne
        · exact ⟨b, h ▸ hne, hx.trans hb.symm⟩
        · exact ⟨a, h ▸ hne.symm, hx.trans ha.symm⟩
    have hcard_br : A.curve.branchPoints.ncard =
        ∑ c ∈ A.curve.nodes_finite.toFinset, (A.curve.ν ⁻¹' {c}).ncard := by
      have h1 : ∀ c ∈ A.curve.nodes_finite.toFinset, (A.curve.ν ⁻¹' {c}).ncard =
          (hbr_fin.toFinset.filter fun x => A.curve.ν x = c).card := by
        intro c hc
        have hc' : c ∈ A.curve.nodes := (Set.Finite.mem_toFinset A.curve.nodes_finite).mp hc
        have hfin : (A.curve.ν ⁻¹' {c}).Finite :=
          Set.finite_of_ncard_ne_zero (by rw [A.curve.fibre_ncard_of_mem_nodes hc']; decide)
        rw [Set.ncard_eq_toFinset_card _ hfin]
        congr 1; ext x
        simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
          Finset.mem_filter]
        exact ⟨fun hxc => ⟨by rw [hcov]; exact Set.mem_biUnion hc' hxc, hxc⟩, fun h => h.2⟩
      rw [Set.ncard_eq_toFinset_card _ hbr_fin]
      rw [Finset.sum_congr rfl h1]
      rw [← Finset.card_eq_sum_card_fiberwise (f := A.curve.ν) (by
        intro x hx
        have hx' : x ∈ A.curve.branchPoints := (Set.Finite.mem_toFinset hbr_fin).mp hx
        obtain ⟨y, hne, hxy⟩ := hx'
        exact (Set.Finite.mem_toFinset A.curve.nodes_finite).mpr ⟨x, y, hne, rfl, hxy.symm⟩)]
    rw [hcard_br]
    have h2 : ∑ c ∈ A.curve.nodes_finite.toFinset, (A.curve.ν ⁻¹' {c}).ncard =
        ∑ _c ∈ A.curve.nodes_finite.toFinset, 2 :=
      Finset.sum_congr rfl fun c hc =>
        A.curve.fibre_ncard_of_mem_nodes ((Set.Finite.mem_toFinset A.curve.nodes_finite).mp hc)
    rw [h2, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    exact (Set.ncard_eq_toFinset_card A.curve.nodes A.curve.nodes_finite).symm
  have hmk_card : (A.curve.ν ⁻¹' Set.range A.mark).ncard = n := by
    let f : Fin n → A.curve.N := fun i => Classical.choose (A.curve.ν_surjective (A.mark i))
    have hfν : ∀ i, A.curve.ν (f i) = A.mark i := fun i =>
      Classical.choose_spec (A.curve.ν_surjective (A.mark i))
    have hfinj : Function.Injective f := fun i j h =>
      A.legal.1 ((hfν i).symm.trans ((congrArg A.curve.ν h).trans (hfν j)))
    have hrange : Set.range f = A.curve.ν ⁻¹' Set.range A.mark := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨i, (hfν i).symm⟩
      · rintro ⟨i, hi⟩
        refine ⟨i, ?_⟩
        by_contra hne
        exact A.legal.2 i ⟨f i, x, hne, hfν i, hi.symm⟩
    rw [← hrange, ← Set.image_univ, Set.ncard_image_of_injective _ hfinj, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hpart, Set.ncard_union_eq hdisj hbr_fin hmk_fin, hbr_card, hmk_card]

/-- Map any three distinct points of `RiemannSphere` to `(∞, 0, 1)` by a biholomorphism. -/
theorem exists_mobius_three (p q r : AN.RiemannSphere) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∃ ψ : AN.RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ AN.RiemannSphere,
      ψ p = OnePoint.infty ∧ ψ q = OnePoint.some 0 ∧ ψ r = OnePoint.some 1 := by
  obtain ⟨χ, hp, hq⟩ := exists_normalize p q hpq
  have hr_inf : χ r ≠ OnePoint.infty := fun h => hpr (χ.toEquiv.injective (hp.trans h.symm))
  have hr_zero : χ r ≠ OnePoint.some 0 := fun h => hqr (χ.toEquiv.injective (hq.trans h.symm))
  obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.1 hr_inf
  have hc0 : c ≠ 0 := fun h => hr_zero (hc.symm.trans (congrArg OnePoint.some h))
  refine ⟨χ.trans (scaleDiffeo c⁻¹ (inv_ne_zero hc0)), ?_, ?_, ?_⟩
  · show scaleDiffeo c⁻¹ (inv_ne_zero hc0) (χ p) = OnePoint.infty
    rw [hp]; rfl
  · show scaleDiffeo c⁻¹ (inv_ne_zero hc0) (χ q) = OnePoint.some 0
    rw [hq]; show OnePoint.some (c⁻¹ * 0) = OnePoint.some 0; rw [mul_zero]
  · show scaleDiffeo c⁻¹ (inv_ne_zero hc0) (χ r) = OnePoint.some 1
    rw [← hc]; show OnePoint.some (c⁻¹ * c) = OnePoint.some 1; rw [inv_mul_cancel₀ hc0]

/-- Every two stable 3-pointed genus-0 curves are isomorphic: `StableClasses 0 3` is a subsingleton. -/
theorem stableMarked_three_subsingleton : Subsingleton (DM.StableClasses 0 3) := by
  have hiso_sphere : ∀ A : DM.StableMarked 0 3,
      ∃ (eN : A.val.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ AN.RiemannSphere)
        (eC : A.val.curve.C ≃ AN.RiemannSphere),
        (∀ x, eC (A.val.curve.ν x) = eN x) ∧
        eC (A.val.mark 0) = OnePoint.infty ∧
        eC (A.val.mark 1) = OnePoint.some 0 ∧
        eC (A.val.mark 2) = OnePoint.some 1 := by
    intro A
    haveI : Finite (ConnectedComponents A.val.curve.N) := finite_connectedComponents_N A.val.curve
    letI : Fintype (ConnectedComponents A.val.curve.N) := Fintype.ofFinite _
    have hsum := sum_specialOn_ncard A.val
    have h3 : ∀ K : ConnectedComponents A.val.curve.N, 3 ≤ (specialOn A.val K).ncard := by
      intro K
      have hnu := noUnstableRational_of_isStable 0 3 A.val A.property K
      have hgen := genusZero_componentGenus_eq_zero A.val.genus_eq K
      have hfin : (specialOn A.val K).Finite := by
        have hbr := A.val.curve.branchPoints_finite
        have hmk : (A.val.curve.ν ⁻¹' Set.range A.val.mark).Finite := by
          have heq : A.val.curve.ν ⁻¹' Set.range A.val.mark =
              ⋃ i : Fin 3, A.val.curve.ν ⁻¹' {A.val.mark i} := by ext x; simp [eq_comm]
          rw [heq]
          exact Set.finite_iUnion fun i =>
            Set.finite_of_ncard_ne_zero (by rw [A.val.mark_fibre_ncard i]; decide)
        exact (hbr.union hmk).subset fun x hx => hx.2
      by_contra hlt
      exact hnu ⟨hgen, hfin, by omega⟩
    have hge : 3 * Fintype.card (ConnectedComponents A.val.curve.N) ≤
        ∑ K : ConnectedComponents A.val.curve.N, (specialOn A.val K).ncard := by
      calc 3 * Fintype.card (ConnectedComponents A.val.curve.N)
          = ∑ _K : ConnectedComponents A.val.curve.N, 3 := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
        _ ≤ ∑ K : ConnectedComponents A.val.curve.N, (specialOn A.val K).ncard :=
            Finset.sum_le_sum fun K _ => h3 K
    have hcomp_eq : A.val.curve.numComponents = Fintype.card (ConnectedComponents A.val.curve.N) :=
      Nat.card_eq_fintype_card
    have htree := genusZero_numComponents_eq A.val.genus_eq
    have hnodes0 : A.val.curve.numNodes = 0 := by omega
    have hcomp1 : Fintype.card (ConnectedComponents A.val.curve.N) = 1 := by omega
    haveI : Subsingleton (ConnectedComponents A.val.curve.N) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    haveI : Nonempty A.val.curve.N := by
      obtain ⟨c⟩ := A.val.curve.connected.toNonempty
      obtain ⟨a, _⟩ := A.val.curve.ν_surjective c
      exact ⟨a⟩
    haveI : ConnectedSpace A.val.curve.N := by
      refine connectedSpace_iff_univ.mpr ?_
      obtain ⟨x₀⟩ := ‹Nonempty A.val.curve.N›
      have heq : connectedComponent x₀ = Set.univ := by
        ext y
        simp only [Set.mem_univ, iff_true]
        exact ConnectedComponents.coe_eq_coe'.mp (Subsingleton.elim _ _)
      rw [← heq]
      exact isConnected_connectedComponent
    have hν_inj : Function.Injective A.val.curve.ν := by
      intro x y hxy
      by_contra hne
      have hne_nodes : A.val.curve.nodes.Nonempty := ⟨A.val.curve.ν x, x, y, hne, rfl, hxy.symm⟩
      have hpos : 0 < A.val.curve.numNodes := (Set.ncard_pos A.val.curve.nodes_finite).mpr hne_nodes
      omega
    let eν : A.val.curve.N ≃ A.val.curve.C := Equiv.ofBijective A.val.curve.ν ⟨hν_inj, A.val.curve.ν_surjective⟩
    have hg0 : Module.finrank ℚ (VFC.HQ 1 A.val.curve.N) / 2 = 0 := by
      obtain ⟨x₀⟩ := ‹Nonempty A.val.curve.N›
      have hK := genusZero_componentGenus_eq_zero A.val.genus_eq (ConnectedComponents.mk x₀)
      unfold NodalCurve.componentGenus at hK
      let hhomeo : (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x₀} : Set A.val.curve.N) ≃ₜ A.val.curve.N :=
        { toFun := Subtype.val
          invFun := fun y => ⟨y, Subsingleton.elim _ _⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := continuous_subtype_val
          continuous_invFun := continuous_id.subtype_mk _ }
      have hfin : Module.finrank ℚ (VFC.HQ 1 A.val.curve.N) =
          Module.finrank ℚ (VFC.HQ 1 ↥(ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x₀} : Set A.val.curve.N)) :=
        ((VFC.rationalH 1).mapIso (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) hhomeo.symm)).toLinearEquiv.finrank_eq
      rw [hfin]
      exact hK
    obtain ⟨φ⟩ := genusZeroUniformization A.val.curve.N hg0
    let p0 := φ (eν.symm (A.val.mark 0))
    let p1 := φ (eν.symm (A.val.mark 1))
    let p2 := φ (eν.symm (A.val.mark 2))
    have h01 : p0 ≠ p1 := fun h => by
      have := A.val.legal.1 (eν.symm.injective (φ.toEquiv.injective h)); exact absurd this (by decide)
    have h02 : p0 ≠ p2 := fun h => by
      have := A.val.legal.1 (eν.symm.injective (φ.toEquiv.injective h)); exact absurd this (by decide)
    have h12 : p1 ≠ p2 := fun h => by
      have := A.val.legal.1 (eν.symm.injective (φ.toEquiv.injective h)); exact absurd this (by decide)
    obtain ⟨ψ, hψ0, hψ1, hψ2⟩ := exists_mobius_three p0 p1 p2 h01 h02 h12
    refine ⟨φ.trans ψ, eν.symm.trans (φ.toEquiv.trans ψ.toEquiv), fun x => ?_, hψ0, hψ1, hψ2⟩
    change ψ (φ (eν.symm (eν x))) = ψ (φ x)
    rw [eν.symm_apply_apply]
  refine ⟨fun x y => ?_⟩
  obtain ⟨A, rfl⟩ := Quotient.exists_rep x
  obtain ⟨B, rfl⟩ := Quotient.exists_rep y
  obtain ⟨eNA, eCA, hνA, hA0, hA1, hA2⟩ := hiso_sphere A
  obtain ⟨eNB, eCB, hνB, hB0, hB1, hB2⟩ := hiso_sphere B
  apply (DMcoarsePoint_eq _ A B).mpr
  apply markedIso_iff_nonemptyIso.mpr
  refine ⟨⟨eNA.trans eNB.symm, eCA.trans eCB.symm, fun a => ?_, fun i => ?_⟩⟩
  · change eCB.symm (eCA (A.val.curve.ν a)) = B.val.curve.ν (eNB.symm (eNA a))
    apply eCB.injective
    rw [eCB.apply_symm_apply, hνA, hνB, eNB.apply_symm_apply]
  · change eCB.symm (eCA (A.val.mark i)) = B.val.mark i
    apply eCB.injective
    rw [eCB.apply_symm_apply]
    fin_cases i
    · exact hA0.trans hB0.symm
    · exact hA1.trans hB1.symm
    · exact hA2.trans hB2.symm

end SpecialCount

/-! ### Trivial automorphism group for stable genus-0 curves -/

section Genus0Rigidity

/-- Every vertex of a finite tree lies on a simple path whose endpoints have degree `≤ 1`. -/
private theorem exists_path_leaves_of_tree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) (v : V) :
    ∃ (u w : V) (p : G.Walk u w), p.IsPath ∧ v ∈ p.support ∧ G.degree u ≤ 1 ∧ G.degree w ≤ 1 := by
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun m =>
    ∃ (u w : V) (p : G.Walk u w), p.IsPath ∧ v ∈ p.support ∧ p.length = m
  have hS0 : 0 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), v, v, SimpleGraph.Walk.nil,
      SimpleGraph.Walk.IsPath.nil, by simp, rfl⟩
  let m := S.max' ⟨0, hS0⟩
  have hm_mem : m ∈ S := Finset.max'_mem S ⟨0, hS0⟩
  obtain ⟨u, w, p, hp, hv, hplen⟩ := (Finset.mem_filter.mp hm_mem).2
  have hlen_le : ∀ (u' w' : V) (q : G.Walk u' w'), q.IsPath → v ∈ q.support → q.length ≤ m := by
    intro u' w' q hq hvq
    have hlt : q.length < Fintype.card V + 1 := by
      have hnd := hq.support_nodup
      have hcard := List.Nodup.length_le_card hnd
      rw [SimpleGraph.Walk.length_support] at hcard
      omega
    exact Finset.le_max' S q.length (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, u', w', q, hq, hvq, rfl⟩)
  have hdeg_end : ∀ (a b : V) (q : G.Walk a b), q.IsPath → v ∈ q.support → q.length = m →
      G.degree a ≤ 1 := by
    intro a b q hq hvq hqlen
    by_contra hgt
    push_neg at hgt
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hgt
    cases q with
    | nil =>
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset a).card)
      have hadj : G.Adj x a := ((SimpleGraph.mem_neighborFinset G a x).mp hx).symm
      let q' : G.Walk x a := SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil
      have hq' : q'.IsPath := SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by
        simp [hadj.ne])
      have hvq' : v ∈ q'.support := List.mem_cons_of_mem x hvq
      have hle := hlen_le x a q' hq' hvq'
      simp only [q', SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle
      simp only [SimpleGraph.Walk.length_nil] at hqlen
      omega
    | @cons _ c _ hac q' =>
      have hmem_c : c ∈ G.neighborFinset a := (SimpleGraph.mem_neighborFinset G a c).mpr hac
      have hpos : 0 < ((G.neighborFinset a).erase c).card := by
        rw [Finset.card_erase_of_mem hmem_c]; omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      have hxc : x ≠ c := (Finset.mem_erase.mp hx).1
      have hax : G.Adj a x := (SimpleGraph.mem_neighborFinset G a x).mp (Finset.mem_erase.mp hx).2
      have hx_not_mem : x ∉ (SimpleGraph.Walk.cons hac q').support := by
        intro hxmem
        rcases List.mem_cons.mp hxmem with rfl | hx_q'
        · exact hax.ne rfl
        · let hsub := q'.takeUntil x hx_q'
          have hsub_path : hsub.IsPath := (hq.of_cons).takeUntil hx_q'
          let cyc := SimpleGraph.Walk.cons hax.symm (SimpleGraph.Walk.cons hac hsub)
          have hcyc : cyc.IsCycle := by
            have h1 : (SimpleGraph.Walk.cons hac hsub).IsPath := by
              refine SimpleGraph.Walk.IsPath.cons hsub_path ?_
              intro ha_sub
              have ha_q' : a ∈ q'.support := SimpleGraph.Walk.support_takeUntil_subset q' hx_q' ha_sub
              exact (SimpleGraph.Walk.cons_isPath_iff _ _).mp hq |>.2 ha_q'
            have hne_edge : s(x, a) ∉ (SimpleGraph.Walk.cons hac hsub).edges := by
              intro hmem_e
              simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem_e
              rcases hmem_e with heq | hmem_sub
              · rw [Sym2.eq_iff] at heq
                rcases heq with ⟨hx1, _⟩ | ⟨hx1, _⟩
                · exact hax.ne hx1.symm
                · exact hxc hx1
              · have ha_hsub : a ∈ hsub.support :=
                  SimpleGraph.Walk.snd_mem_support_of_mem_edges hsub hmem_sub
                exact ((SimpleGraph.Walk.cons_isPath_iff _ _).mp hq).2
                  (SimpleGraph.Walk.support_takeUntil_subset q' hx_q' ha_hsub)
            exact {
              edges_nodup := by
                rw [show cyc.edges = s(x, a) :: (SimpleGraph.Walk.cons hac hsub).edges from rfl,
                  List.nodup_cons]
                exact ⟨hne_edge, h1.isTrail.edges_nodup⟩
              ne_nil := by simp [cyc]
              support_nodup := by simpa [cyc] using h1.support_nodup }
          exact hT.IsAcyclic cyc hcyc
      let q_ext := SimpleGraph.Walk.cons hax.symm (SimpleGraph.Walk.cons hac q')
      have hq_ext : q_ext.IsPath := SimpleGraph.Walk.IsPath.cons hq hx_not_mem
      have hv_ext : v ∈ q_ext.support := List.mem_cons_of_mem x hvq
      have hle := hlen_le x b q_ext hq_ext hv_ext
      simp only [q_ext, SimpleGraph.Walk.length_cons] at hle
      simp only [SimpleGraph.Walk.length_cons] at hqlen
      omega
  refine ⟨u, w, p, hp, hv, hdeg_end u w p hp hv hplen, ?_⟩
  exact hdeg_end w u p.reverse hp.reverse (by simpa using hv) (by simpa using hplen)

/-- A tree automorphism fixing every vertex of degree `≤ 1` is the identity. -/
private theorem tree_aut_fix_of_fix_leaves {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (f : G ≃g G) (hfix : ∀ u, G.degree u ≤ 1 → f u = u) (v : V) : f v = v := by
  obtain ⟨u, w, p, hp, hv, hdu, hdw⟩ := exists_path_leaves_of_tree G hT v
  have hfu : f u = u := hfix u hdu
  have hfw : f w = w := hfix w hdw
  let q : G.Walk u w := (p.map f.toHom).copy hfu hfw
  have hq : q.IsPath := by
    rw [SimpleGraph.Walk.isPath_copy, SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
    exact hp.support_nodup.map f.injective
  have heq : q = p := (hT.existsUnique_path u w).unique hq hp
  have hsupp : q.support = p.support.map f := by
    simp [q, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map]
  have hmap : p.support.map f = p.support := hsupp.symm.trans (congrArg SimpleGraph.Walk.support heq)
  -- Since `p.support` is fixed as a list under `f`, every element of `p.support` is fixed!
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have hget := congrArg (fun l : List V => l[i]?) hmap
  dsimp only at hget
  rw [List.getElem?_map, List.getElem?_eq_getElem hi] at hget
  exact Option.some.inj hget

/-- Every genus-0 marked nodal curve without unstable rational components has a trivial
automorphism group (`Subsingleton (MarkedCurve.Aut A)`). -/
theorem genusZero_aut_subsingleton_of_noUnstable {k : ℕ} (A : MarkedCurve 0 k)
    (hnu : ∀ K : ConnectedComponents A.curve.N, ¬ unstableRational A K) :
    Subsingleton (MarkedCurve.Aut A) := by
  haveI : Finite (ConnectedComponents A.curve.N) := finite_connectedComponents_N A.curve
  letI : Fintype (ConnectedComponents A.curve.N) := Fintype.ofFinite _
  obtain ⟨hgen, _, hnoself, _, htree⟩ := genusZero_tree_facts A.curve A.genus_eq
  have hid : ∀ φ : MarkedCurve.Aut A, φ = MarkedCurve.Iso.refl A := by
    intro φ
    -- Induced graph automorphism on `ConnectedComponents A.curve.N`
    let fFun : ConnectedComponents A.curve.N → ConnectedComponents A.curve.N :=
      Quotient.lift (fun x => ConnectedComponents.mk (φ.lift x)) fun x y hxy =>
        ConnectedComponents.coe_eq_coe'.mpr
          (φ.lift.continuous.mapsTo_connectedComponent y (hxy ▸ mem_connectedComponent))
    let fInv : ConnectedComponents A.curve.N → ConnectedComponents A.curve.N :=
      Quotient.lift (fun x => ConnectedComponents.mk (φ.lift.symm x)) fun x y hxy =>
        ConnectedComponents.coe_eq_coe'.mpr
          (φ.lift.symm.continuous.mapsTo_connectedComponent y (hxy ▸ mem_connectedComponent))
    have hf_mk : ∀ x, fFun (ConnectedComponents.mk x) = ConnectedComponents.mk (φ.lift x) := fun _ => rfl
    have hfinv_mk : ∀ x, fInv (ConnectedComponents.mk x) = ConnectedComponents.mk (φ.lift.symm x) := fun _ => rfl
    let fEquiv : ConnectedComponents A.curve.N ≃ ConnectedComponents A.curve.N :=
      { toFun := fFun
        invFun := fInv
        left_inv := fun K => by
          obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
          rw [hf_mk, hfinv_mk, φ.lift.symm_apply_apply]
        right_inv := fun K => by
          obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
          rw [hfinv_mk, hf_mk, φ.lift.apply_symm_apply] }
    have hpaired : ∀ a b : A.curve.N, A.curve.Paired a b → A.curve.Paired (φ.lift a) (φ.lift b) := by
      intro a b ⟨hne, hν⟩
      refine ⟨fun h => hne (φ.lift.toEquiv.injective h), ?_⟩
      apply φ.hom.symm.injective
      rw [← φ.hom_ν, ← φ.hom_ν, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hν]
    let fGraph : dualGraph A.curve ≃g dualGraph A.curve :=
      { toEquiv := fEquiv
        map_rel_iff' := by
          intro K₁ K₂
          rw [dualGraph_adj_iff, dualGraph_adj_iff]
          constructor
          · rintro ⟨hne, a, b, hp, ha, hb⟩
            refine ⟨fun h => hne (by rw [h]), φ.lift.symm a, φ.lift.symm b, ?_, ?_, ?_⟩
            · refine ⟨fun h => hp.1 (φ.lift.symm.toEquiv.injective h), ?_⟩
              apply φ.hom.injective
              rw [φ.hom_ν, φ.hom_ν, φ.lift.apply_symm_apply, φ.lift.apply_symm_apply, hp.2]
            · apply fEquiv.injective
              change fFun (ConnectedComponents.mk (φ.lift.symm a)) = _
              rw [hf_mk, φ.lift.apply_symm_apply, ha]
            · apply fEquiv.injective
              change fFun (ConnectedComponents.mk (φ.lift.symm b)) = _
              rw [hf_mk, φ.lift.apply_symm_apply, hb]
          · rintro ⟨hne, a, b, hp, ha, hb⟩
            refine ⟨fun h => hne (fEquiv.injective h), φ.lift a, φ.lift b, hpaired a b hp, ?_, ?_⟩
            · rw [← ha]; rfl
            · rw [← hb]; rfl }
    have hfix_leaves : ∀ K, (dualGraph A.curve).degree K ≤ 1 → fGraph K = K := by
      intro K hdeg
      -- Count branch points on `K`: each branch point on `K` maps injectively to a neighbor of `K`!
      let brK : Set A.curve.N := {x | ConnectedComponents.mk x = K ∧ x ∈ A.curve.branchPoints}
      have hbr_fin : brK.Finite := A.curve.branchPoints_finite.subset fun _ h => h.2
      have hbr_le : brK.ncard ≤ (dualGraph A.curve).degree K := by
        let g : A.curve.N → ConnectedComponents A.curve.N := fun x =>
          ConnectedComponents.mk (A.curve.partner x)
        have hmaps : Set.MapsTo g brK ((dualGraph A.curve).neighborFinset K : Set _) := by
          intro x ⟨hxK, hxbr⟩
          have hp := A.curve.paired_partner hxbr
          have hne := hnoself x (A.curve.partner x) hp
          rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset, dualGraph_adj_iff]
          exact ⟨hxK ▸ hne, x, A.curve.partner x, hp, hxK, rfl⟩
        have hinj : Set.InjOn g brK := by
          intro x₁ ⟨hx₁K, hx₁br⟩ x₂ ⟨hx₂K, hx₂br⟩ hg
          have hp₁ := A.curve.paired_partner hx₁br
          have hp₂ := A.curve.paired_partner hx₂br
          exact (genusZero_unique_node_between A.genus_eq hp₁ hp₂ (hx₁K.trans hx₂K.symm) hg).1
        have hle := Set.ncard_le_ncard_of_injOn g hmaps hinj ((dualGraph A.curve).neighborFinset K).finite_toSet
        rwa [Set.ncard_coe_Finset] at hle
      have hsp_ge : 3 ≤ (specialOn A K).ncard := by
        have hfin : (specialOn A K).Finite := by
          have hmk : (A.curve.ν ⁻¹' Set.range A.mark).Finite := by
            have heq : A.curve.ν ⁻¹' Set.range A.mark = ⋃ i : Fin k, A.curve.ν ⁻¹' {A.mark i} := by
              ext x; simp [eq_comm]
            rw [heq]
            exact Set.finite_iUnion fun i =>
              Set.finite_of_ncard_ne_zero (by rw [A.mark_fibre_ncard i]; decide)
          exact (A.curve.branchPoints_finite.union hmk).subset fun _ h => h.2
        by_contra hlt
        exact hnu K ⟨hgen K, hfin, by omega⟩
      have hex_mark : ∃ x : A.curve.N, ConnectedComponents.mk x = K ∧ A.curve.ν x ∈ Set.range A.mark := by
        by_contra hnone
        push_neg at hnone
        have hsub : specialOn A K ⊆ brK := fun x ⟨hxK, hsp⟩ =>
          ⟨hxK, hsp.resolve_right (hnone x hxK)⟩
        have hle := (Set.ncard_le_ncard hsub hbr_fin).trans hbr_le
        omega
      obtain ⟨x, hxK, i, hi⟩ := hex_mark
      have hfix_x : φ.lift x = x := by
        by_contra hne
        exact A.legal.2 i ⟨φ.lift x, x, hne, by rw [← φ.hom_ν, ← hi, φ.hom_mark], hi.symm⟩
      calc fGraph K = fGraph (ConnectedComponents.mk x) := by rw [← hxK]
        _ = fFun (ConnectedComponents.mk x) := rfl
        _ = ConnectedComponents.mk (φ.lift x) := rfl
        _ = K := by rw [hfix_x, hxK]
    have hfix_all : ∀ K, fGraph K = K :=
      tree_aut_fix_of_fix_leaves (dualGraph A.curve) htree fGraph hfix_leaves
    -- Now `φ.lift` maps each component `K` to itself and fixes all `≥ 3` special points of `K`!
    apply MarkedCurve.Iso.ext
    intro x
    let K := ConnectedComponents.mk x
    let U : TopologicalSpace.Opens A.curve.N := ⟨E A K, (isClopen_E A K).2⟩
    haveI : CompactSpace U := isCompact_iff_compactSpace.1 (isClopen_E A K).1.isCompact
    haveI : ConnectedSpace U := by
      have h : IsConnected (E A K) := by
        rw [E_eq_component A K rfl]
        exact isConnected_connectedComponent
      exact isConnected_iff_connectedSpace.1 h
    have hmaps : ∀ u : U, φ.lift u.val ∈ U := fun u => by
      have h1 : ConnectedComponents.mk (φ.lift u.val) = fGraph (ConnectedComponents.mk u.val) := rfl
      change ConnectedComponents.mk (φ.lift u.val) = K
      rw [h1, hfix_all, u.2]
    have hmaps_inv : ∀ u : U, φ.lift.symm u.val ∈ U := fun u => by
      have h1 : ConnectedComponents.mk (φ.lift.symm u.val) = fGraph.symm (ConnectedComponents.mk u.val) := rfl
      have h2 : fGraph.symm (ConnectedComponents.mk u.val) = ConnectedComponents.mk u.val := by
        apply fGraph.injective
        rw [fGraph.apply_symm_apply, hfix_all]
      change ConnectedComponents.mk (φ.lift.symm u.val) = K
      rw [h1, h2, u.2]
    let res : U ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ U :=
      { toFun := fun u => ⟨φ.lift u.val, hmaps u⟩
        invFun := fun u => ⟨φ.lift.symm u.val, hmaps_inv u⟩
        left_inv := fun u => Subtype.ext (φ.lift.symm_apply_apply u.val)
        right_inv := fun u => Subtype.ext (φ.lift.apply_symm_apply u.val)
        contMDiff_toFun := fun u => by
          have hcont : Continuous (fun w : U => (⟨φ.lift w.val, hmaps w⟩ : U)) :=
            (φ.lift.continuous.comp continuous_subtype_val).subtype_mk hmaps
          rw [contMDiffAt_iff_target]
          exact ⟨hcont.continuousAt,
            (contMDiffAt_iff_target.mp ((φ.lift.contMDiff.comp contMDiff_subtype_val) u)).2⟩
        contMDiff_invFun := fun u => by
          have hcont : Continuous (fun w : U => (⟨φ.lift.symm w.val, hmaps_inv w⟩ : U)) :=
            (φ.lift.symm.continuous.comp continuous_subtype_val).subtype_mk hmaps_inv
          rw [contMDiffAt_iff_target]
          exact ⟨hcont.continuousAt,
            (contMDiffAt_iff_target.mp ((φ.lift.symm.contMDiff.comp contMDiff_subtype_val) u)).2⟩ }
    have hfix_sp : ∀ u : U, u.val ∈ specialOn A K → res u = u := by
      intro u ⟨huK, hsp⟩
      apply Subtype.ext
      rcases hsp with hubr | ⟨i, hi⟩
      · have hp := A.curve.paired_partner hubr
        have hp' := hpaired u.val (A.curve.partner u.val) hp
        have ha : ConnectedComponents.mk (φ.lift u.val) = ConnectedComponents.mk u.val :=
          hfix_all (ConnectedComponents.mk u.val)
        have hb : ConnectedComponents.mk (φ.lift (A.curve.partner u.val)) =
            ConnectedComponents.mk (A.curve.partner u.val) :=
          hfix_all (ConnectedComponents.mk (A.curve.partner u.val))
        exact (genusZero_unique_node_between A.genus_eq hp' hp ha hb).1
      · by_contra hne
        exact A.legal.2 i ⟨φ.lift u.val, u.val, hne, by rw [← φ.hom_ν, ← hi, φ.hom_mark], hi.symm⟩
    have hsp_fin : (specialOn A K).Finite := by
      have hmk : (A.curve.ν ⁻¹' Set.range A.mark).Finite := by
        have heq : A.curve.ν ⁻¹' Set.range A.mark = ⋃ i : Fin k, A.curve.ν ⁻¹' {A.mark i} := by
          ext y; simp [eq_comm]
        rw [heq]
        exact Set.finite_iUnion fun i =>
          Set.finite_of_ncard_ne_zero (by rw [A.mark_fibre_ncard i]; decide)
      exact (A.curve.branchPoints_finite.union hmk).subset fun _ h => h.2
    have hsp_ge : 2 < (specialOn A K).ncard := by
      by_contra hle
      exact hnu K ⟨hgen K, hsp_fin, by omega⟩
    obtain ⟨s₁, hs₁, s₂, hs₂, s₃, hs₃, h12, h13, h23⟩ := (Set.two_lt_ncard hsp_fin).mp hsp_ge
    obtain ⟨ψ⟩ := genusZeroUniformization U (hgen K)
    let aut : AN.RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ AN.RiemannSphere :=
      (ψ.symm.trans res).trans ψ
    have hfix_aut : ∀ u : U, u.val ∈ specialOn A K → aut (ψ u) = ψ u := fun u hu => by
      change ψ (res (ψ.symm (ψ u))) = ψ u
      rw [ψ.symm_apply_apply, hfix_sp u hu]
    let u₁ : U := ⟨s₁, hs₁.1⟩
    let u₂ : U := ⟨s₂, hs₂.1⟩
    let u₃ : U := ⟨s₃, hs₃.1⟩
    have h12' : ψ u₁ ≠ ψ u₂ := fun h => h12 (congrArg Subtype.val (ψ.toEquiv.injective h))
    have h23' : ψ u₂ ≠ ψ u₃ := fun h => h23 (congrArg Subtype.val (ψ.toEquiv.injective h))
    have h13' : ψ u₁ ≠ ψ u₃ := fun h => h13 (congrArg Subtype.val (ψ.toEquiv.injective h))
    have hid_aut := riemannSphere_aut_fix_three aut (ψ u₁) (ψ u₂) (ψ u₃) h12' h23' h13'
      (hfix_aut u₁ hs₁) (hfix_aut u₂ hs₂) (hfix_aut u₃ hs₃) (ψ ⟨x, rfl⟩)
    have hres_x : res ⟨x, rfl⟩ = ⟨x, rfl⟩ := by
      apply ψ.toEquiv.injective
      change ψ (res ⟨x, rfl⟩) = ψ ⟨x, rfl⟩
      have : aut (ψ ⟨x, rfl⟩) = ψ (res ⟨x, rfl⟩) := by
        change ψ (res (ψ.symm (ψ ⟨x, rfl⟩))) = _; rw [ψ.symm_apply_apply]
      rw [← this, hid_aut]
    exact congrArg Subtype.val hres_x
  exact ⟨fun φ₁ φ₂ => (hid φ₁).trans (hid φ₂).symm⟩

theorem genusZero_autGroup_subsingleton_of_noUnstable {k : ℕ} (A : MarkedCurve 0 k)
    (hnu : ∀ K : ConnectedComponents A.curve.N, ¬ unstableRational A K) :
    Subsingleton (DM.automorphismGroup (DM.markedRelation 0 k) A) := by
  have hsub := genusZero_aut_subsingleton_of_noUnstable A hnu
  refine ⟨fun σ τ => ?_⟩
  obtain ⟨e₁, he₁⟩ := Set.mem_range.1 σ.2.1
  obtain ⟨e₂, he₂⟩ := Set.mem_range.1 τ.2.1
  have h12 : e₁ = e₂ := @Subsingleton.elim (MarkedCurve.Aut A) hsub e₁ e₂
  exact Subtype.ext (he₁.symm.trans ((congrArg MarkedCurve.Iso.hom h12).trans he₂))

theorem genusZero_isStable_of_noUnstable {k : ℕ} (A : MarkedCurve 0 k)
    (hnu : ∀ K : ConnectedComponents A.curve.N, ¬ unstableRational A K) :
    DM.IsStable (DM.markedRelation 0 k) A :=
  @Finite.of_subsingleton _ (genusZero_autGroup_subsingleton_of_noUnstable A hnu)

theorem genusZero_aut_subsingleton {k : ℕ} (A : DM.StableMarked 0 k) :
    Subsingleton (MarkedCurve.Aut A.val) :=
  genusZero_aut_subsingleton_of_noUnstable A.val (noUnstableRational_of_isStable 0 k A.val A.property)

theorem genusZero_autGroup_subsingleton {k : ℕ} (A : DM.StableMarked 0 k) :
    Subsingleton (DM.automorphismGroup (DM.markedRelation 0 k) A.val) :=
  genusZero_autGroup_subsingleton_of_noUnstable A.val
    (noUnstableRational_of_isStable 0 k A.val A.property)

end Genus0Rigidity

/-! ### Separating two points by a 1-step forgetful stabilization -/

section SeparatingForget

/-- Reindex all marks of a marked curve by an arbitrary permutation `σ : Equiv.Perm (Fin n)`. -/
def reindexAll {g n : ℕ} (A : MarkedCurve g n) (σ : Equiv.Perm (Fin n)) : MarkedCurve g n where
  curve := A.curve
  mark := A.mark ∘ σ
  legal := ⟨A.legal.1.comp σ.injective, fun i => A.legal.2 (σ i)⟩
  genus_eq := A.genus_eq

theorem isStable_reindexAll {g n : ℕ} (A : MarkedCurve g n) (σ : Equiv.Perm (Fin n))
    (hA : DM.IsStable (DM.markedRelation g n) A) :
    DM.IsStable (DM.markedRelation g n) (reindexAll A σ) := by
  let f : DM.automorphismGroup (DM.markedRelation g n) (reindexAll A σ) →
      DM.automorphismGroup (DM.markedRelation g n) A := fun e =>
    let hm : ∀ i, e.val (A.mark i) = A.mark i := fun i => by
      obtain ⟨j, rfl⟩ := σ.surjective i
      exact e.2.2 j
    ⟨e.val, iso_mem_iff.mpr (by
      obtain ⟨u, hu⟩ := iso_mem_iff.mp e.2.1
      exact ⟨⟨u.lift, e.val, fun a => by rw [← hu]; exact u.hom_ν a, hm⟩, rfl⟩), hm⟩
  haveI : Finite (DM.automorphismGroup (DM.markedRelation g n) A) := hA
  exact Finite.of_injective f fun a b h =>
    Subtype.ext (congrArg (fun g : DM.automorphismGroup (DM.markedRelation g n) A => g.val) h)

def reindexAllStable {g n : ℕ} (A : DM.StableMarked g n) (σ : Equiv.Perm (Fin n)) :
    DM.StableMarked g n :=
  ⟨reindexAll A.val σ, isStable_reindexAll A.val σ A.property⟩

/-- At most one irreducible component of a genus-0 nodal curve can contain two given distinct
points `x ≠ y` of `Γ.C`. -/
theorem at_most_one_component_contains_pair {Γ : NodalCurve} (h0 : Γ.arithmeticGenus = 0)
    {x y : Γ.C} (hxy : x ≠ y) {K₁ K₂ : ConnectedComponents Γ.N}
    (hx₁ : x ∈ Γ.ν '' (ConnectedComponents.mk ⁻¹' {K₁}))
    (hy₁ : y ∈ Γ.ν '' (ConnectedComponents.mk ⁻¹' {K₁}))
    (hx₂ : x ∈ Γ.ν '' (ConnectedComponents.mk ⁻¹' {K₂}))
    (hy₂ : y ∈ Γ.ν '' (ConnectedComponents.mk ⁻¹' {K₂})) :
    K₁ = K₂ := by
  by_contra hne
  obtain ⟨ax₁, hax₁, hνx₁⟩ := hx₁
  obtain ⟨ay₁, hay₁, hνy₁⟩ := hy₁
  obtain ⟨ax₂, hax₂, hνx₂⟩ := hx₂
  obtain ⟨ay₂, hay₂, hνy₂⟩ := hy₂
  have hax_ne : ax₁ ≠ ax₂ := fun h => hne ((hax₁.symm.trans (congrArg ConnectedComponents.mk h)).trans hax₂)
  have hay_ne : ay₁ ≠ ay₂ := fun h => hne ((hay₁.symm.trans (congrArg ConnectedComponents.mk h)).trans hay₂)
  have hpx : Γ.Paired ax₁ ax₂ := ⟨hax_ne, hνx₁.trans hνx₂.symm⟩
  have hpy : Γ.Paired ay₁ ay₂ := ⟨hay_ne, hνy₁.trans hνy₂.symm⟩
  have heq := genusZero_unique_node_between h0 hpx hpy (hax₁.trans hay₁.symm) (hax₂.trans hay₂.symm)
  exact hxy (hνx₁.symm.trans ((congrArg Γ.ν heq.1).trans hνy₁))

/-- For any `k ≥ 4`, any stable genus-0 curve `B : StableMarked 0 (k + 1)` (wait: `3 ≤ k`),
and any two distinct points `x ≠ y` in `B.val.curve.C`, there is a mark `j : Fin (k + 1)` such
that swapping `j` to `Fin.last k` and taking ANY 1-step stabilization keeps `x` and `y` distinct. -/
theorem exists_forget_separating {k : ℕ} (hk : 3 ≤ k) (B : DM.StableMarked 0 (k + 1))
    {x y : B.val.curve.C} (hxy : x ≠ y) :
    ∃ j : Fin (k + 1),
      let B' := reindexAllStable B (Equiv.swap j (Fin.last k))
      ∀ s : DM.Stabilization (n := k) (r := 1) B'.val, s.contract x ≠ s.contract y := by
  have hsr : DM.stableRange 0 k := by unfold DM.stableRange; omega
  have hred := singleForgetReduction_of_noUnstable noUnstableRational_of_isStable
  by_cases hex : ∃ j : Fin (k + 1),
      let B' := reindexAllStable B (Equiv.swap j (Fin.last k))
      ¬ (x ∈ B'.val.curve.ν '' lastBranch B' ∧ y ∈ B'.val.curve.ν '' lastBranch B')
  · obtain ⟨j, hj⟩ := hex
    refine ⟨j, fun s hEq => ?_⟩
    let B' := reindexAllStable B (Equiv.swap j (Fin.last k))
    by_cases hst : DM.IsStable (DM.markedRelation 0 k) (dropAux B'.val)
    · obtain ⟨e, he⟩ := (hred 0 k hsr B' s).1 hst
      exact hxy (e.hom.injective ((he x).trans (hEq.trans (he y).symm)))
    · have hcol := (hred 0 k hsr B' s).2 hst
      rcases (hcol.1 x y).mp hEq with rfl | hboth
      · exact hxy rfl
      · exact hj hboth
  · -- Every mark `j : Fin (k + 1)` lies on a component containing both `x` and `y`!
    -- By uniqueness of that component (`at_most_one_component_contains_pair`), all `k + 1 ≥ 4` marks
    -- lie on the SAME component `K₀`, so dropping mark `0` leaves `K₀` with `≥ 3` special points!
    have hex' : ∀ j : Fin (k + 1),
        let Bj := reindexAllStable B (Equiv.swap j (Fin.last k))
        x ∈ Bj.val.curve.ν '' lastBranch Bj ∧ y ∈ Bj.val.curve.ν '' lastBranch Bj := fun j =>
      by_contra fun h => hex ⟨j, h⟩
    refine ⟨0, fun s hEq => ?_⟩
    let B' := reindexAllStable B (Equiv.swap 0 (Fin.last k))
    have hst : DM.IsStable (DM.markedRelation 0 k) (dropAux B'.val) := by
      apply genusZero_isStable_of_noUnstable
      intro K hK
      have hnuB' := noUnstableRational_of_isStable 0 (k + 1) B'.val B'.property K
      by_cases hKL : K = ConnectedComponents.mk (lastLift B')
      · -- All `k` remaining marks of `dropAux B'` lie on `K`, so `(specialOn (dropAux B') K).ncard ≥ k ≥ 3`!
        let f : Fin k → B'.val.curve.N := fun i =>
          Classical.choose (B'.val.curve.ν_surjective ((dropAux B'.val).mark i))
        have hfν : ∀ i, B'.val.curve.ν (f i) = (dropAux B'.val).mark i := fun i =>
          Classical.choose_spec (B'.val.curve.ν_surjective _)
        have hfinj : Function.Injective f := fun i₁ i₂ h =>
          (dropAux B'.val).legal.1 ((hfν i₁).symm.trans ((congrArg B'.val.curve.ν h).trans (hfν i₂)))
        have hf_mem : ∀ i : Fin k, f i ∈ specialOn (dropAux B'.val) K := by
          intro i
          refine ⟨?_, Or.inr ⟨i, (hfν i).symm⟩⟩
          -- `f i` is the unique lift of `B.mark j` for `j = swap 0 (last k) (castSucc i)`
          let j : Fin (k + 1) := Equiv.swap 0 (Fin.last k) i.castSucc
          let Bj := reindexAllStable B (Equiv.swap j (Fin.last k))
          have hlift : lastLift Bj = f i := by
            by_contra hne
            have h1 : B.val.curve.ν (lastLift Bj) = B.val.mark j := by
              have := lastLift_ν Bj
              simpa [Bj, reindexAllStable, reindexAll] using this
            have h2 : B.val.curve.ν (f i) = B.val.mark j := hfν i
            exact B.val.legal.2 j ⟨lastLift Bj, f i, hne, h1, h2⟩
          have hx_i : x ∈ B.val.curve.ν '' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk (f i)}) := by
            obtain ⟨z, hz, hzx⟩ := (hex' j).1
            refine ⟨z, ?_, hzx⟩
            change ConnectedComponents.mk z = ConnectedComponents.mk (f i)
            rw [← hlift]
            exact ConnectedComponents.coe_eq_coe'.mpr hz
          have hy_i : y ∈ B.val.curve.ν '' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk (f i)}) := by
            obtain ⟨z, hz, hzy⟩ := (hex' j).2
            refine ⟨z, ?_, hzy⟩
            change ConnectedComponents.mk z = ConnectedComponents.mk (f i)
            rw [← hlift]
            exact ConnectedComponents.coe_eq_coe'.mpr hz
          have hx_0 : x ∈ B.val.curve.ν '' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk (lastLift B')}) := by
            obtain ⟨z, hz, hzx⟩ := (hex' 0).1
            exact ⟨z, ConnectedComponents.coe_eq_coe'.mpr hz, hzx⟩
          have hy_0 : y ∈ B.val.curve.ν '' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk (lastLift B')}) := by
            obtain ⟨z, hz, hzy⟩ := (hex' 0).2
            exact ⟨z, ConnectedComponents.coe_eq_coe'.mpr hz, hzy⟩
          rw [hKL]
          exact at_most_one_component_contains_pair B.val.genus_eq hxy hx_i hy_i hx_0 hy_0
        have hle : k ≤ (specialOn (dropAux B'.val) K).ncard := by
          have h1 := Set.ncard_le_ncard_of_injOn (s := (Set.univ : Set (Fin k)))
            f (fun i _ => hf_mem i) hfinj.injOn hK.2.1
          rwa [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
        have := hK.2.2
        omega
      · -- `K` does not contain `lastLift B'`, so `specialOn B'.val K ⊆ specialOn (dropAux B'.val) K`
        have hsub : specialOn B'.val K ⊆ specialOn (dropAux B'.val) K := fun w hw => by
          rcases special_dropAux B'.val K (lastLift B') (lastLift_ν B') w hw with rfl | h
          · exact absurd hw.1.symm hKL
          · exact h
        exact hnuB' ⟨hK.1, hK.2.1.subset hsub, (Set.ncard_le_ncard hsub hK.2.1).trans hK.2.2⟩
    obtain ⟨e, he⟩ := (hred 0 k hsr B' s).1 hst
    exact hxy (e.hom.injective ((he x).trans (hEq.trans (he y).symm)))

end SeparatingForget

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct
end
