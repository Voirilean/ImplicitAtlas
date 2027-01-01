import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff.Limit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.SphereModel

/-! A homeomorphism of normalizations which respects the gluing respects the chain structure of
the cylinder trees: the lengths agree, and branches, main branches, ends, pieces and nodes
correspond. -/

noncomputable section

set_option maxHeartbeats 1000000

open scoped Manifold ContDiff Topology Classical
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff

open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.HF ImplicitAtlas.Full.GW

variable {k : ℕ} (T : FloerCylinderTree k)

/-! ### The partner of a preimage -/

/-- The two sides of a node, in either order. -/
def Linked (x y : T.Preimage) : Prop := T.GlueRel x y ∨ T.GlueRel y x

theorem Linked.swap {x y : T.Preimage} (h : Linked T x y) : Linked T y x := Or.symm h

theorem linked_cases {x y : T.Preimage} (h : Linked T x y) :
    (∃ n s, x = T.bubbleNode n s ∧ y = T.bubbleNode n (Fin.rev s)) ∨
    (∃ (i : Fin k) (h : i.val + 1 < k), x = T.posPoint i ∧ y = T.negPoint ⟨i.val + 1, h⟩) ∨
    (∃ (i : Fin k) (h : i.val + 1 < k), x = T.negPoint ⟨i.val + 1, h⟩ ∧ y = T.posPoint i) := by
  rcases h with (⟨n, hx, hy⟩ | ⟨i, h, hx, hy⟩) | (⟨n, hy, hx⟩ | ⟨i, h, hy, hx⟩)
  · exact Or.inl ⟨n, 0, hx, hy⟩
  · exact Or.inr (Or.inl ⟨i, h, hx, hy⟩)
  · exact Or.inl ⟨n, 1, hx, hy⟩
  · exact Or.inr (Or.inr ⟨i, h, hx, hy⟩)

theorem negPoint_ne_bubble (i : Fin k) (n : Fin T.nBubble) (s : Fin 2) :
    T.negPoint i ≠ T.bubbleNode n s := (T.ends_ne_bubbleNode i n s).1

theorem posPoint_ne_bubble (i : Fin k) (n : Fin T.nBubble) (s : Fin 2) :
    T.posPoint i ≠ T.bubbleNode n s := (T.ends_ne_bubbleNode i n s).2

theorem negPoint_inj {i j : Fin k} (h : T.negPoint i = T.negPoint j) : i = j :=
  T.main_injective (congrArg Prod.fst h)

theorem posPoint_inj {i j : Fin k} (h : T.posPoint i = T.posPoint j) : i = j :=
  T.main_injective (congrArg Prod.fst h)

theorem posPoint_ne_negPoint (i j : Fin k) : T.posPoint i ≠ T.negPoint j := by
  intro h
  have hij : i = j := T.main_injective (congrArg Prod.fst h)
  subst hij
  exact T.negEnd_ne_posEnd i (congrArg Prod.snd h).symm

theorem bubbleNode_inj {n m : Fin T.nBubble} {s t : Fin 2} (h : T.bubbleNode n s = T.bubbleNode m t) :
    n = m ∧ s = t := by
  have := @T.bubbleNode_injective (n, s) (m, t) h
  rwa [Prod.mk.injEq] at this

theorem linked_unique {x y z : T.Preimage} (h : Linked T x y) (h' : Linked T x z) : y = z := by
  rcases linked_cases T h with ⟨n, s, hx, hy⟩ | ⟨i, hi, hx, hy⟩ | ⟨i, hi, hx, hy⟩ <;>
    rcases linked_cases T h' with ⟨m, t, hx', hz⟩ | ⟨j, hj, hx', hz⟩ | ⟨j, hj, hx', hz⟩
  · obtain ⟨rfl, rfl⟩ := bubbleNode_inj T (hx.symm.trans hx')
    rw [hy, hz]
  · exact absurd (hx'.symm.trans hx) (posPoint_ne_bubble T j n s)
  · exact absurd (hx'.symm.trans hx) (negPoint_ne_bubble T _ n s)
  · exact absurd (hx.symm.trans hx') (posPoint_ne_bubble T i m t)
  · have := posPoint_inj T (hx.symm.trans hx')
    subst this
    rw [hy, hz]
  · exact absurd (hx.symm.trans hx') (posPoint_ne_negPoint T i _)
  · exact absurd (hx.symm.trans hx') (negPoint_ne_bubble T _ m t)
  · exact absurd (hx'.symm.trans hx) (posPoint_ne_negPoint T j _)
  · have h2 := congrArg Fin.val (negPoint_inj T (hx.symm.trans hx'))
    have : i = j := Fin.ext (Nat.succ_injective h2)
    subst this
    rw [hy, hz]

theorem linked_ne {x y : T.Preimage} (h : Linked T x y) : x ≠ y := by
  intro e
  rcases linked_cases T h with ⟨n, s, hx, hy⟩ | ⟨i, hi, hx, hy⟩ | ⟨i, hi, hx, hy⟩
  · have h2 := (bubbleNode_inj T (hx.symm.trans (e.trans hy))).2
    have h3 : ∀ s : Fin 2, s ≠ Fin.rev s := by decide
    exact h3 s h2
  · exact posPoint_ne_negPoint T _ _ (hx.symm.trans (e.trans hy))
  · exact posPoint_ne_negPoint T _ _ (hy.symm.trans (e.symm.trans hx))

theorem curveMk_linked {x y : T.Preimage} (h : Linked T x y) : T.curveMk x = T.curveMk y := by
  rcases h with h | h
  · exact Quotient.sound (Relation.EqvGen.rel _ _ h)
  · exact (show T.curveMk y = T.curveMk x from
      Quotient.sound (Relation.EqvGen.rel _ _ h)).symm

theorem curveMk_eq_iff {x y : T.Preimage} : T.curveMk x = T.curveMk y ↔ x = y ∨ Linked T x y := by
  constructor
  · intro h
    have h0 : (Quotient.mk T.glueSetoid x) = Quotient.mk T.glueSetoid y := h
    have h1 : Relation.EqvGen T.GlueRel x y := Quotient.exact h0
    clear h h0
    induction h1 with
    | rel _ _ h => exact Or.inr (Or.inl h)
    | refl _ => exact Or.inl rfl
    | symm _ _ _ ih =>
      rcases ih with e | l
      · exact Or.inl e.symm
      · exact Or.inr (Linked.swap T l)
    | trans _ _ _ _ _ ih ih' =>
      rcases ih with e | l
      · rw [e]
        exact ih'
      · rcases ih' with e' | l'
        · rw [← e']
          exact Or.inr l
        · exact Or.inl (linked_unique T (Linked.swap T l) l')
  · rintro (rfl | h)
    · rfl
    · exact curveMk_linked T h

/-! ### The dual graph is a tree -/

/-- Branches joined by a node. -/
def dual : SimpleGraph T.Branch :=
  SimpleGraph.fromRel fun c d => ∃ x y : T.Preimage, Linked T x y ∧ x.1 = c ∧ y.1 = d

theorem dual_adj {c d : T.Branch} :
    (dual T).Adj c d ↔ c ≠ d ∧ ∃ x y : T.Preimage, Linked T x y ∧ x.1 = c ∧ y.1 = d := by
  unfold dual
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | ⟨x, y, l, hx, hy⟩⟩
    · exact ⟨hne, h⟩
    · exact ⟨hne, y, x, Linked.swap T l, hy, hx⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩

theorem main_adj (i : Fin k) (h : i.val + 1 < k) :
    (dual T).Adj (T.main i) (T.main ⟨i.val + 1, h⟩) := by
  refine (dual_adj T).2 ⟨fun e => ?_, T.posPoint i, T.negPoint ⟨i.val + 1, h⟩,
    Or.inl (Or.inr ⟨i, h, rfl, rfl⟩), rfl, rfl⟩
  have h2 : i.val = i.val + 1 := congrArg Fin.val (T.main_injective e)
  omega

theorem nodeAdjacency_le : nodeAdjacency T.bubbleNode ≤ dual T := by
  intro c d h
  unfold nodeAdjacency at h
  rw [SimpleGraph.fromRel_adj] at h
  obtain ⟨hne, h⟩ := h
  rw [dual_adj]
  refine ⟨hne, ?_⟩
  rcases h with ⟨n, h0, h1⟩ | ⟨n, h0, h1⟩
  · exact ⟨T.bubbleNode n 0, T.bubbleNode n 1, Or.inl (Or.inl ⟨n, rfl, rfl⟩), h0, h1⟩
  · exact ⟨T.bubbleNode n 1, T.bubbleNode n 0, Or.inr (Or.inl ⟨n, rfl, rfl⟩), h1, h0⟩

theorem piece_reachable (c : T.Branch) : (dual T).Reachable (T.main (T.pieceOf c)) c := by
  have h := (T.piece_connected (T.pieceOf c)).preconnected
    ⟨T.main (T.pieceOf c), T.main_piece _⟩ ⟨c, rfl⟩
  exact h.map (G' := dual T) ⟨Subtype.val, fun h => nodeAdjacency_le T h⟩

theorem main_reachable : ∀ (m : ℕ) (h : m < k),
    (dual T).Reachable (T.main ⟨0, T.one_le⟩) (T.main ⟨m, h⟩)
  | 0, _ => SimpleGraph.Reachable.refl _
  | m + 1, h => (main_reachable m (Nat.lt_of_succ_lt h)).trans
      (main_adj T ⟨m, Nat.lt_of_succ_lt h⟩ h).reachable

theorem dual_connected : (dual T).Connected := by
  have hr : ∀ c, (dual T).Reachable (T.main ⟨0, T.one_le⟩) c := fun c =>
    (main_reachable T _ (T.pieceOf c).isLt).trans (piece_reachable T c)
  exact (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨_, hr⟩

theorem card_bubble : T.nBubble + k = T.nBranch := by
  have h1 : (Finset.univ : Finset (Fin T.nBubble)).card =
      ∑ i : Fin k, (Finset.univ.filter fun n : Fin T.nBubble =>
        T.pieceOf (T.bubbleNode n 0).1 = i).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have h2 : (Finset.univ : Finset (Fin T.nBranch)).card =
      ∑ i : Fin k, (Finset.univ.filter fun c : Fin T.nBranch => T.pieceOf c = i).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at h1 h2
  have h3 : ∀ i : Fin k, (Finset.univ.filter fun n : Fin T.nBubble =>
        T.pieceOf (T.bubbleNode n 0).1 = i).card + 1 =
      (Finset.univ.filter fun c : Fin T.nBranch => T.pieceOf c = i).card := fun i => by
    convert T.piece_card i
  have h4 := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin k))) rfl fun i _ => h3 i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, ← h1, ← h2] at h4
  exact h4

theorem card_edges_le : (dual T).edgeFinset.card ≤ T.nBubble + (k - 1) := by
  have hk := T.one_le
  let f : Fin T.nBubble ⊕ Fin (k - 1) → Sym2 T.Branch := Sum.elim
    (fun n => s((T.bubbleNode n 0).1, (T.bubbleNode n 1).1))
    (fun i => s(T.main ⟨i.val, by omega⟩, T.main ⟨i.val + 1, by omega⟩))
  have h : (dual T).edgeFinset ⊆ Finset.univ.image f := by
    intro e
    induction e using Sym2.ind with
    | _ c d =>
      intro he
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, dual_adj] at he
      obtain ⟨-, x, y, l, rfl, rfl⟩ := he
      rw [Finset.mem_image]
      rcases linked_cases T l with ⟨n, s, hx, hy⟩ | ⟨i, hi, hx, hy⟩ | ⟨i, hi, hx, hy⟩
      · refine ⟨Sum.inl n, Finset.mem_univ _, ?_⟩
        rw [hx, hy]
        fin_cases s
        · rfl
        · exact Sym2.eq_swap
      · refine ⟨Sum.inr ⟨i.val, by omega⟩, Finset.mem_univ _, ?_⟩
        rw [hx, hy]
        rfl
      · refine ⟨Sum.inr ⟨i.val, by omega⟩, Finset.mem_univ _, ?_⟩
        rw [hx, hy]
        exact Sym2.eq_swap
  refine (Finset.card_le_card h).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

theorem reachable_of_delete {V : Type*} (G : SimpleGraph V) (u v : V)
    (huv : (G \ SimpleGraph.fromEdgeSet {s(u, v)}).Reachable u v) {a b : V}
    (h : G.Reachable a b) : (G \ SimpleGraph.fromEdgeSet {s(u, v)}).Reachable a b := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy p ih =>
    refine SimpleGraph.Reachable.trans ?_ ih
    by_cases he : s(x, y) = s(u, v)
    · rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact huv
      · rw [h1, h2]; exact huv.symm
    · exact SimpleGraph.Adj.reachable (by
        rw [SimpleGraph.sdiff_adj, SimpleGraph.fromEdgeSet_adj]
        exact ⟨hxy, fun h => he h.1⟩)

theorem exists_spanningTree {V : Type*} [Finite V] (G : SimpleGraph V) (hG : G.Connected) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsTree := by
  have hex : ∃ n, ∃ H : SimpleGraph V, H ≤ G ∧ H.Connected ∧ H.edgeSet.ncard = n :=
    ⟨_, G, le_rfl, hG, rfl⟩
  obtain ⟨H, hle, hH, hn⟩ := Nat.find_spec hex
  refine ⟨H, hle, hH, ?_⟩
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro u v huv
  rw [SimpleGraph.isBridge_iff]
  refine ⟨huv, fun hr => ?_⟩
  have hle' : H \ SimpleGraph.fromEdgeSet {s(u, v)} ≤ H := sdiff_le
  have hc : (H \ SimpleGraph.fromEdgeSet {s(u, v)}).Connected :=
    { preconnected := fun a b => reachable_of_delete H u v hr (hH.preconnected a b)
      nonempty := hH.nonempty }
  have hlt : (H \ SimpleGraph.fromEdgeSet {s(u, v)}).edgeSet.ncard < H.edgeSet.ncard := by
    refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
    refine ⟨SimpleGraph.edgeSet_mono hle', fun h => ?_⟩
    have h' : s(u, v) ∈ (H \ SimpleGraph.fromEdgeSet {s(u, v)}).edgeSet :=
      h (show s(u, v) ∈ H.edgeSet from huv)
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.sdiff_adj, SimpleGraph.fromEdgeSet_adj] at h'
    exact h'.2 ⟨rfl, huv.ne⟩
  exact Nat.find_min hex (hn ▸ hlt) ⟨_, hle'.trans hle, hc, rfl⟩

theorem dual_isTree : (dual T).IsTree := by
  obtain ⟨H, hle, hH⟩ := exists_spanningTree (dual T) (dual_connected T)
  have h1 := hH.card_edgeFinset
  have h2 : H.edgeFinset ⊆ (dual T).edgeFinset := SimpleGraph.edgeFinset_mono hle
  have h3 := card_edges_le T
  have h4 := card_bubble T
  have h5 : H.edgeFinset = (dual T).edgeFinset := Finset.eq_of_subset_of_card_le h2 (by
    rw [Fintype.card_fin] at h1
    have := T.one_le
    omega)
  rwa [SimpleGraph.edgeFinset_inj.1 h5] at hH

/-! ### The main chain as a path -/

/-- The walk along the first `m` junctions. -/
def mainWalk : ∀ (m : ℕ) (h : m < k),
    (dual T).Walk (T.main ⟨0, T.one_le⟩) (T.main ⟨m, h⟩)
  | 0, _ => SimpleGraph.Walk.nil
  | m + 1, h => (mainWalk m (Nat.lt_of_succ_lt h)).concat
      (main_adj T ⟨m, Nat.lt_of_succ_lt h⟩ h)

theorem mainWalk_support : ∀ (m : ℕ) (h : m < k),
    (mainWalk T m h).support = List.ofFn fun i : Fin (m + 1) => T.main ⟨i.val, by omega⟩
  | 0, _ => by simp [mainWalk, List.ofFn_succ]
  | m + 1, h => by
    rw [mainWalk, SimpleGraph.Walk.support_concat, mainWalk_support m, List.ofFn_succ' (n := m + 1),
      List.concat_eq_append, List.concat_eq_append]
    rfl

theorem mainWalk_isPath (m : ℕ) (h : m < k) : (mainWalk T m h).IsPath := by
  refine SimpleGraph.Walk.IsPath.mk' ?_
  rw [mainWalk_support]
  refine List.nodup_ofFn.2 fun i j e => Fin.ext ?_
  exact congrArg (fun a : Fin k => a.val) (T.main_injective e)

/-! ### Transport -/

variable {k' : ℕ} (T' : FloerCylinderTree k') (Φ : T.Preimage ≃ₜ T'.Preimage)

/-- The gluing is respected in both directions. -/
def Respects : Prop := ∀ x y, T.curveMk x = T.curveMk y ↔ T'.curveMk (Φ x) = T'.curveMk (Φ y)

theorem linked_map_iff (hΦ : Respects T T' Φ) (x y : T.Preimage) :
    Linked T x y ↔ Linked T' (Φ x) (Φ y) := by
  constructor
  · intro h
    rcases (curveMk_eq_iff T').1 ((hΦ x y).1 (curveMk_linked T h)) with e | l
    · exact absurd (Φ.injective e) (linked_ne T h)
    · exact l
  · intro h
    rcases (curveMk_eq_iff T).1 ((hΦ x y).2 (curveMk_linked T' h)) with e | l
    · exact absurd (congrArg Φ e) (linked_ne T' h)
    · exact l

theorem fst_const (c : T.Branch) (x y : RiemannSphere) : (Φ (c, x)).1 = (Φ (c, y)).1 := by
  haveI := TrajCompactCapHomology.SphereModel.riemannSphere_connected
  have hc : Continuous fun z : RiemannSphere => (Φ (c, z)).1 :=
    continuous_fst.comp (Φ.continuous.comp (Continuous.prod_mk continuous_const continuous_id))
  exact isPreconnected_univ.constant hc.continuousOn (mem_univ x) (mem_univ y)

/-- The induced bijection of branches. -/
def branchEquiv : T.Branch ≃ T'.Branch where
  toFun c := (Φ (c, OnePoint.infty)).1
  invFun d := (Φ.symm (d, OnePoint.infty)).1
  left_inv c := by
    have h : Φ.symm ((Φ (c, OnePoint.infty)).1, (Φ (c, OnePoint.infty)).2) =
        (c, OnePoint.infty) := Φ.symm_apply_apply _
    show (Φ.symm ((Φ (c, OnePoint.infty)).1, OnePoint.infty)).1 = c
    rw [fst_const T' T Φ.symm _ OnePoint.infty (Φ (c, OnePoint.infty)).2, h]
  right_inv d := by
    have h : Φ ((Φ.symm (d, OnePoint.infty)).1, (Φ.symm (d, OnePoint.infty)).2) =
        (d, OnePoint.infty) := Φ.apply_symm_apply _
    show (Φ ((Φ.symm (d, OnePoint.infty)).1, OnePoint.infty)).1 = d
    rw [fst_const T T' Φ _ OnePoint.infty (Φ.symm (d, OnePoint.infty)).2, h]

theorem branchEquiv_spec (x : T.Preimage) : (Φ x).1 = branchEquiv T T' Φ x.1 :=
  fst_const T T' Φ x.1 x.2 OnePoint.infty

/-- The induced morphism of dual graphs. -/
def dualHom (hΦ : Respects T T' Φ) : dual T →g dual T' where
  toFun := branchEquiv T T' Φ
  map_rel' := by
    intro c d h
    obtain ⟨hne, x, y, l, rfl, rfl⟩ := (dual_adj T).1 h
    exact (dual_adj T').2 ⟨fun e => hne ((branchEquiv T T' Φ).injective e), Φ x, Φ y,
      (linked_map_iff T T' Φ hΦ x y).1 l, branchEquiv_spec T T' Φ x, branchEquiv_spec T T' Φ y⟩

/-- The two ends of the chain are respected. -/
structure EndsFixed : Prop where
  neg : Φ (T.negPoint ⟨0, T.one_le⟩) = T'.negPoint ⟨0, T'.one_le⟩
  pos : Φ (T.posPoint ⟨k - 1, Nat.sub_lt T.one_le Nat.one_pos⟩) =
    T'.posPoint ⟨k' - 1, Nat.sub_lt T'.one_le Nat.one_pos⟩

theorem mainChain_map (hΦ : Respects T T' Φ) (he : EndsFixed T T' Φ) :
    (List.ofFn fun i : Fin (k - 1 + 1) =>
        branchEquiv T T' Φ (T.main ⟨i.val, by have := T.one_le; omega⟩)) =
      List.ofFn fun i : Fin (k' - 1 + 1) => T'.main ⟨i.val, by have := T'.one_le; omega⟩ := by
  have h0 : branchEquiv T T' Φ (T.main ⟨0, T.one_le⟩) = T'.main ⟨0, T'.one_le⟩ :=
    (branchEquiv_spec T T' Φ (T.negPoint ⟨0, T.one_le⟩)).symm.trans (congrArg Prod.fst he.neg)
  have h1 : branchEquiv T T' Φ (T.main ⟨k - 1, Nat.sub_lt T.one_le Nat.one_pos⟩) =
      T'.main ⟨k' - 1, Nat.sub_lt T'.one_le Nat.one_pos⟩ :=
    (branchEquiv_spec T T' Φ (T.posPoint _)).symm.trans (congrArg Prod.fst he.pos)
  let p := mainWalk T (k - 1) (Nat.sub_lt T.one_le Nat.one_pos)
  let q := mainWalk T' (k' - 1) (Nat.sub_lt T'.one_le Nat.one_pos)
  let p' := (p.map (dualHom T T' Φ hΦ)).copy h0 h1
  have hp : p'.IsPath := by
    rw [SimpleGraph.Walk.isPath_copy]
    exact SimpleGraph.Walk.map_isPath_of_injective (f := dualHom T T' Φ hΦ)
      (branchEquiv T T' Φ).injective (mainWalk_isPath T _ _)
  have hq : q.IsPath := mainWalk_isPath T' _ _
  have h := (dual_isTree T').IsAcyclic.path_unique ⟨p', hp⟩ ⟨q, hq⟩
  have h2 : p'.support = q.support := congrArg (fun w => w.1.support) h
  rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, mainWalk_support,
    mainWalk_support, List.map_ofFn] at h2
  exact h2

theorem length_eq (hΦ : Respects T T' Φ) (he : EndsFixed T T' Φ) : k = k' := by
  have h := congrArg List.length (mainChain_map T T' Φ hΦ he)
  rw [List.length_ofFn, List.length_ofFn] at h
  have := T.one_le
  have := T'.one_le
  omega

/-! ### Trees of the same length -/

section Same

variable (S : FloerCylinderTree k) (Ψ : T.Preimage ≃ₜ S.Preimage)
  (hΨ : Respects T S Ψ) (he : EndsFixed T S Ψ)
include hΨ he

theorem branch_main (i : Fin k) : branchEquiv T S Ψ (T.main i) = S.main i := by
  have hk := T.one_le
  have h := congrArg (fun l => l[i.val]?) (mainChain_map T S Ψ hΨ he)
  have hi : i.val < k - 1 + 1 := by omega
  simp only [List.getElem?_ofFn, List.ofFnNthVal, hi, dif_pos, Option.some.injEq] at h
  exact h

theorem main_linked {u v : S.Preimage} {i j : Fin k} (hu : u.1 = S.main i) (hv : v.1 = S.main j)
    (hij : j.val = i.val + 1) (l : Linked S u v) : u = S.posPoint i ∧ v = S.negPoint j := by
  rcases linked_cases S l with ⟨n, s, hx, hy⟩ | ⟨a, ha, hx, hy⟩ | ⟨a, ha, hx, hy⟩
  · exfalso
    have h1 : S.pieceOf u.1 = i := by rw [hu, S.main_piece]
    have h2 : S.pieceOf v.1 = j := by rw [hv, S.main_piece]
    have h3 : S.pieceOf u.1 = S.pieceOf v.1 := by
      rw [hx, hy]
      fin_cases s
      · exact S.bubbleNode_piece n
      · exact (S.bubbleNode_piece n).symm
    rw [h1, h2] at h3
    rw [h3] at hij
    omega
  · have h1 : a = i := S.main_injective ((congrArg Prod.fst hx).symm.trans hu)
    subst h1
    refine ⟨hx, ?_⟩
    rw [hy]
    congr 1
    exact Fin.ext hij.symm
  · exfalso
    have h1 : a = j := S.main_injective ((congrArg Prod.fst hy).symm.trans hv)
    have h2 := congrArg (fun a : Fin k => a.val)
      (S.main_injective ((congrArg Prod.fst hx).symm.trans hu))
    simp only at h2
    rw [h1] at h2
    omega

theorem junction_map (i j : Fin k) (hij : j.val = i.val + 1) :
    Ψ (T.posPoint i) = S.posPoint i ∧ Ψ (T.negPoint j) = S.negPoint j := by
  have hj : i.val + 1 < k := hij ▸ j.isLt
  have hj' : (⟨i.val + 1, hj⟩ : Fin k) = j := Fin.ext hij.symm
  have l : Linked T (T.posPoint i) (T.negPoint j) :=
    Or.inl (Or.inr ⟨i, hj, rfl, by rw [hj']⟩)
  refine main_linked T S Ψ hΨ he ?_ ?_ hij ((linked_map_iff T S Ψ hΨ _ _).1 l)
  · exact (branchEquiv_spec T S Ψ _).trans (branch_main T S Ψ hΨ he i)
  · exact (branchEquiv_spec T S Ψ _).trans (branch_main T S Ψ hΨ he j)

theorem map_negPoint (i : Fin k) : Ψ (T.negPoint i) = S.negPoint i := by
  by_cases h : i.val = 0
  · have : i = ⟨0, T.one_le⟩ := Fin.ext h
    subst this
    exact he.neg
  · have hi := i.isLt
    exact (junction_map T S Ψ hΨ he ⟨i.val - 1, by omega⟩ i (by simp; omega)).2

theorem map_posPoint (i : Fin k) : Ψ (T.posPoint i) = S.posPoint i := by
  by_cases h : i.val + 1 < k
  · exact (junction_map T S Ψ hΨ he i ⟨i.val + 1, h⟩ rfl).1
  · have hi := i.isLt
    have : i = ⟨k - 1, Nat.sub_lt T.one_le Nat.one_pos⟩ := Fin.ext (by simp; omega)
    subst this
    exact he.pos

theorem pieceOf_step {x y : T.Preimage} (l : Linked T x y) (h : T.pieceOf x.1 = T.pieceOf y.1) :
    S.pieceOf (branchEquiv T S Ψ x.1) = S.pieceOf (branchEquiv T S Ψ y.1) := by
  have l' := (linked_map_iff T S Ψ hΨ x y).1 l
  have key : ∀ (u : T.Preimage) (a : Fin k), (Ψ u).1 = S.main a → u.1 = T.main a := by
    intro u a hu
    apply (branchEquiv T S Ψ).injective
    rw [← branchEquiv_spec, hu, branch_main T S Ψ hΨ he]
  rw [← branchEquiv_spec, ← branchEquiv_spec]
  rcases linked_cases S l' with ⟨n, s, hx, hy⟩ | ⟨a, ha, hx, hy⟩ | ⟨a, ha, hx, hy⟩
  · rw [hx, hy]
    fin_cases s
    · exact S.bubbleNode_piece n
    · exact (S.bubbleNode_piece n).symm
  · exfalso
    have h1 := key x a (congrArg Prod.fst hx)
    have h2 := key y ⟨a.val + 1, ha⟩ (congrArg Prod.fst hy)
    rw [h1, h2, T.main_piece, T.main_piece] at h
    have h3 : a.val = a.val + 1 := congrArg (fun a : Fin k => a.val) h
    omega
  · exfalso
    have h1 := key x ⟨a.val + 1, ha⟩ (congrArg Prod.fst hx)
    have h2 := key y a (congrArg Prod.fst hy)
    rw [h1, h2, T.main_piece, T.main_piece] at h
    have h3 : a.val + 1 = a.val := congrArg (fun a : Fin k => a.val) h
    omega

theorem pieceOf_branch (c : T.Branch) : S.pieceOf (branchEquiv T S Ψ c) = T.pieceOf c := by
  have key : ∀ u v : {d | T.pieceOf d = T.pieceOf c},
      Relation.ReflTransGen ((nodeAdjacency T.bubbleNode).induce _).Adj u v →
      S.pieceOf (branchEquiv T S Ψ u.1) = S.pieceOf (branchEquiv T S Ψ v.1) := by
    intro u v h
    induction h with
    | refl => rfl
    | @tail v w _ hvw ih =>
      refine ih.trans ?_
      have hadj : (nodeAdjacency T.bubbleNode).Adj v.1 w.1 := hvw
      unfold nodeAdjacency at hadj
      rw [SimpleGraph.fromRel_adj] at hadj
      have hp : T.pieceOf v.1 = T.pieceOf w.1 := v.2.trans w.2.symm
      rcases hadj.2 with ⟨n, h0, h1⟩ | ⟨n, h0, h1⟩
      · have := pieceOf_step T S Ψ hΨ he (x := T.bubbleNode n 0) (y := T.bubbleNode n 1)
          (Or.inl (Or.inl ⟨n, rfl, rfl⟩)) (by rw [h0, h1]; exact hp)
        rwa [h0, h1] at this
      · have := pieceOf_step T S Ψ hΨ he (x := T.bubbleNode n 1) (y := T.bubbleNode n 0)
          (Or.inr (Or.inl ⟨n, rfl, rfl⟩)) (by rw [h0, h1]; exact hp)
        rwa [h0, h1] at this
  have h := (T.piece_connected (T.pieceOf c)).preconnected
    ⟨T.main (T.pieceOf c), T.main_piece _⟩ ⟨c, rfl⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  have h2 := key _ _ h
  rw [← h2]
  change S.pieceOf (branchEquiv T S Ψ (T.main (T.pieceOf c))) = T.pieceOf c
  rw [branch_main T S Ψ hΨ he, S.main_piece]

/-- The punctured domains correspond. -/
theorem mem_domain_map (q : T.Preimage) :
    (Ψ q).2 ∈ cylinderDomain S.main S.negEnd S.posEnd (S.pieceOf (Ψ q).1) (Ψ q).1 ↔
      q.2 ∈ cylinderDomain T.main T.negEnd T.posEnd (T.pieceOf q.1) q.1 := by
  have hp : S.pieceOf (Ψ q).1 = T.pieceOf q.1 := by
    rw [branchEquiv_spec T S Ψ q, pieceOf_branch T S Ψ hΨ he]
  rw [S.mem_cylinderDomain_iff _ _ rfl, T.mem_cylinderDomain_iff _ _ rfl]
  change (S.pieceOf (Ψ q).1 = S.pieceOf (Ψ q).1 ∧ Ψ q ∉ ({S.negPoint (S.pieceOf (Ψ q).1),
      S.posPoint (S.pieceOf (Ψ q).1)} : Set S.Preimage)) ↔
    (T.pieceOf q.1 = T.pieceOf q.1 ∧ q ∉ ({T.negPoint (T.pieceOf q.1),
      T.posPoint (T.pieceOf q.1)} : Set T.Preimage))
  rw [hp, ← map_negPoint T S Ψ hΨ he, ← map_posPoint T S Ψ hΨ he]
  simp only [true_and, mem_insert_iff, mem_singleton_iff, Ψ.injective.eq_iff]

end Same

/-! ### The case of presented curves -/

theorem not_linked_first (y : T.Preimage) : ¬ Linked T (T.negPoint ⟨0, T.one_le⟩) y := by
  intro l
  rcases linked_cases T l with ⟨n, s, hx, -⟩ | ⟨a, ha, hx, -⟩ | ⟨a, ha, hx, -⟩
  · exact negPoint_ne_bubble T _ n s hx
  · exact posPoint_ne_negPoint T _ _ hx.symm
  · have h := congrArg (fun a : Fin k => a.val) (negPoint_inj T hx)
    simp at h

theorem not_linked_last (y : T.Preimage) :
    ¬ Linked T (T.posPoint ⟨k - 1, Nat.sub_lt T.one_le Nat.one_pos⟩) y := by
  intro l
  rcases linked_cases T l with ⟨n, s, hx, -⟩ | ⟨a, ha, hx, -⟩ | ⟨a, ha, hx, -⟩
  · exact posPoint_ne_bubble T _ n s hx
  · have h := congrArg (fun a : Fin k => a.val) (posPoint_inj T hx)
    simp only at h
    omega
  · exact posPoint_ne_negPoint T _ _ hx

theorem markPoint_zero : T.markPoint 0 = T.curveMk (T.negPoint ⟨0, T.one_le⟩) := by
  unfold FloerCylinderTree.markPoint
  rw [dif_pos (show (0 : Fin (k + 1)).val < k from T.one_le)]
  rfl

theorem markPoint_last : T.markPoint (Fin.last k) =
    T.curveMk (T.posPoint ⟨k - 1, Nat.sub_lt T.one_le Nat.one_pos⟩) := by
  unfold FloerCylinderTree.markPoint
  rw [dif_neg (show ¬ (Fin.last k).val < k from lt_irrefl k)]

section Presented

variable {T T'} (P : FloerCurvePresentation T) (Q : FloerCurvePresentation T')
  (e : MarkedCurve.Iso P.marked Q.marked)

theorem respects_domMap : Respects T T' (domMap P Q e) := by
  intro x y
  rw [curveMk_domMap, curveMk_domMap, Q.curve.injective.eq_iff, e.hom.injective.eq_iff,
    P.curve.symm.injective.eq_iff]

theorem endsFixed_domMap : EndsFixed T T' (domMap P Q e) := by
  have key : ∀ (q : T.Preimage) (q' : T'.Preimage) (i : Fin 2),
      T.curveMk q = P.curve (P.marked.mark i) → T'.curveMk q' = Q.curve (Q.marked.mark i) →
      (∀ y, ¬ Linked T' q' y) → domMap P Q e q = q' := by
    intro q q' i h h' hn
    have h2 : T'.curveMk (domMap P Q e q) = T'.curveMk q' := by
      rw [curveMk_domMap, h, P.curve.symm_apply_apply, e.hom_mark, h']
    rcases (curveMk_eq_iff T').1 h2 with h3 | h3
    · exact h3
    · exact absurd (Linked.swap T' h3) (hn _)
  refine ⟨key _ _ 0 ?_ ?_ (not_linked_first T'), key _ _ 1 ?_ ?_ (not_linked_last T')⟩
  · rw [P.minus, markPoint_zero]
  · rw [Q.minus, markPoint_zero]
  · rw [P.plus, markPoint_last]
  · rw [Q.plus, markPoint_last]

end Presented

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff
end
