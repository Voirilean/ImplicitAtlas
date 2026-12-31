import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingSplitFour

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 400000

/-!
# Converse Splitting from 4-Point Stabilizations (`ClutchingSplit`)
Proves `exists_split_of_four_delta`: if every 4-point stabilization `(0, 1, 2 + i, 2 + r_a + j)`
of `W : StableMarked 0 (2 + (r_a + r_b))` (`1 ≤ r_a`, `1 ≤ r_b`) contracts to `delta02_13`, then
`W` admits a `NodeSplitData W`.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Set
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.StableComponents
open ImplicitAtlas.Impl.Full.GW.GromovSeparated
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.DualTree
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutching
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutchingMap
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveSplitIso
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.Genus0ThreePoint
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingContr
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingForwardBase
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingSplitTree
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingSplitFour

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingSplit

/-- A downward-closed subset `T ⊆ Fin n` equals `{t | t.val < T.card}`. -/
private theorem finset_eq_lt_card_of_downward {n : ℕ} (T : Finset (Fin n))
    (hdown : ∀ a b : Fin n, a.val < b.val → b ∈ T → a ∈ T) :
    ∀ t : Fin n, t ∈ T ↔ t.val < T.card := by
  have hT_eq : T = Finset.univ.filter (fun idx : Fin n => idx.val < T.card) := by
    apply Finset.eq_of_subset_of_card_le
    · intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsub : (Finset.univ.filter fun a : Fin n => a.val ≤ b.val) ⊆ T := by
        intro a ha; rcases Nat.lt_or_eq_of_le (Finset.mem_filter.mp ha).2 with hlt | heq
        · exact hdown a b hlt hb
        · exact Fin.ext heq ▸ hb
      have hcard_le := Finset.card_le_card hsub
      have hcard_eq : (Finset.univ.filter fun a : Fin n => a.val ≤ b.val).card = b.val + 1 := by
        have h : (Finset.univ.filter fun a : Fin n => a.val ≤ b.val) =
            (Finset.range (b.val + 1)).attach.image
              (fun k => ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩) := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
          exact ⟨fun h => ⟨a.val, by omega, Fin.ext rfl⟩,
            fun ⟨k, hk, heq⟩ => by have := congrArg Fin.val heq; dsimp only at this; omega⟩
        rw [h, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Finset.card_range]
      omega
    · have hle : T.card ≤ n := by simpa using Finset.card_le_univ T
      have hcard_rhs : (Finset.univ.filter (fun idx : Fin n => idx.val < T.card)).card = T.card := by
        have h : (Finset.univ.filter (fun idx : Fin n => idx.val < T.card)) =
            (Finset.range T.card).attach.image
              (fun k => ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩) := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
          exact ⟨fun h => ⟨a.val, h, Fin.ext rfl⟩,
            fun ⟨k, hk, heq⟩ => by have := congrArg Fin.val heq; dsimp only at this; omega⟩
        rw [h, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Finset.card_range]
      omega
  intro t
  constructor
  · intro h; rw [hT_eq] at h; exact (Finset.mem_filter.mp h).2
  · intro h; rw [hT_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

private theorem list_get_mem_left_of_append {α : Type*} {l l₁ l₂ : List α} (h : l = l₁ ++ l₂)
    (i : Fin l.length) (hlt : i.val < l₁.length) : l.get i ∈ l₁ := by
  subst h
  rw [List.get_eq_getElem, List.getElem_append_left hlt]
  exact List.getElem_mem hlt

private theorem list_get_mem_tail_right_of_append {α : Type*} {l l₁ l₂ : List α} (h : l = l₁ ++ l₂)
    (i : Fin l.length) (hgt : l₁.length < i.val) : l.get i ∈ l₂.tail := by
  subst h
  have h1 : i.val - l₁.length < l₂.length := by
    have hi := i.isLt; have hlen := List.length_append (as := l₁) (bs := l₂); omega
  rw [List.get_eq_getElem, List.getElem_append_right (le_of_lt hgt)]
  cases l₂ with
  | nil => simp at h1
  | cons hd tl =>
    simp only [List.tail_cons]
    have hpos : 0 < i.val - l₁.length := by omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    have hk_lt : k < tl.length := by simp [hk] at h1; omega
    have hget : (hd :: tl)[i.val - l₁.length]'h1 = tl[k]'hk_lt := by simp [hk]
    rw [hget]
    exact List.getElem_mem hk_lt

private theorem treePath_prefix_downward {V : Type*} {G : SimpleGraph V} (hTree : G.IsTree)
    (K0 K1 K : V) (idx₁ idx₂ : Fin (treePath hTree K0 K1).1.edges.length)
    (hlt : idx₁.val < idx₂.val)
    (h2' : (treePath hTree K0 K1).1.edges.get idx₂ ∈ (treePath hTree K0 K).1.edges) :
    (treePath hTree K0 K1).1.edges.get idx₁ ∈ (treePath hTree K0 K).1.edges := by
  let P := (treePath hTree K0 K1).1
  have h2_mem : P.edges.get idx₂ ∈ P.edges := List.get_mem _ idx₂
  obtain ⟨u₂, v₂, he₂, _⟩ := exists_adj_of_mem_edges h2_mem
  have hu₂_sup : u₂ ∈ (treePath hTree K0 K).1.support :=
    SimpleGraph.Walk.fst_mem_support_of_mem_edges _ (he₂ ▸ h2')
  have heq_u₂ := treePath_unique hTree (treePath hTree K0 u₂).2
    ((treePath hTree K0 K).2.takeUntil hu₂_sup)
  have hu₂_P : u₂ ∈ P.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges _ (he₂ ▸ h2_mem)
  have heq_P := treePath_unique hTree (treePath hTree K0 u₂).2
    ((treePath hTree K0 K1).2.takeUntil hu₂_P)
  have hsp : P.edges = (P.takeUntil u₂ hu₂_P).edges ++ (P.dropUntil u₂ hu₂_P).edges := by
    rw [← SimpleGraph.Walk.edges_append, SimpleGraph.Walk.take_spec]
  have he₁_in_take : P.edges.get idx₁ ∈ (P.takeUntil u₂ hu₂_P).edges := by
    by_contra hnot
    have hlen_lt : (P.takeUntil u₂ hu₂_P).edges.length ≤ idx₁.val := by
      by_contra hlt'; push_neg at hlt'
      exact hnot (list_get_mem_left_of_append hsp idx₁ hlt')
    have hidx2_gt : (P.takeUntil u₂ hu₂_P).edges.length < idx₂.val := lt_of_le_of_lt hlen_lt hlt
    have hidx2_in_tail : P.edges.get idx₂ ∈ (P.dropUntil u₂ hu₂_P).edges.tail :=
      list_get_mem_tail_right_of_append hsp idx₂ hidx2_gt
    cases hd_w : P.dropUntil u₂ hu₂_P with
    | nil => rw [hd_w] at hidx2_in_tail; simp at hidx2_in_tail
    | @cons _ w _ hadj_w r_w =>
      rw [hd_w, SimpleGraph.Walk.edges_cons, List.tail_cons] at hidx2_in_tail
      have hu₂_in_r : u₂ ∈ r_w.support :=
        SimpleGraph.Walk.fst_mem_support_of_mem_edges r_w (he₂ ▸ hidx2_in_tail)
      have hp_drop : (P.dropUntil u₂ hu₂_P).IsPath := (treePath hTree K0 K1).2.dropUntil hu₂_P
      rw [hd_w] at hp_drop
      exact (List.nodup_cons.mp hp_drop.support_nodup).1 hu₂_in_r
  rw [← heq_P, heq_u₂] at he₁_in_take
  exact SimpleGraph.Walk.edges_takeUntil_subset _ hu₂_sup he₁_in_take

set_option maxHeartbeats 800000 in
/-- Main converse splitting theorem: if every 4-point stabilization `(0, 1, 2 + i, 2 + r_a + j)`
of `W` contracts to `delta02_13`, then `W` admits a `NodeSplitData W`. -/
theorem exists_split_of_four_delta {r_a r_b : ℕ} (hr_a : 1 ≤ r_a) (hr_b : 1 ≤ r_b)
    (W : StableMarked 0 (2 + (r_a + r_b)))
    (h4 : ∀ (i : Fin r_a) (j : Fin r_b),
      ∃ p : W.val.curve.C → delta02_13.val.curve.C,
        Contraction (ClutchingContr.restrictMarks W.val (fourMarkEmb r_a r_b i j)) delta02_13.val p) :
    Nonempty (NodeSplitData W) := by
  have hTree : (dualGraph W.val.curve).IsTree := (genusZero_tree_facts W.val.curve W.val.genus_eq).2.2.2.2
  let xM : Fin (2 + (r_a + r_b)) → W.val.curve.N := fun k =>
    (W.val.curve.ν_surjective (W.val.mark k)).choose
  have hxM : ∀ k, W.val.curve.ν (xM k) = W.val.mark k := fun k =>
    (W.val.curve.ν_surjective (W.val.mark k)).choose_spec
  let K0 := ConnectedComponents.mk (xM ⟨0, by omega⟩)
  let K1 := ConnectedComponents.mk (xM ⟨1, by omega⟩)
  let P := (treePath hTree K0 K1).1
  let S : ConnectedComponents W.val.curve.N → Finset (Fin P.edges.length) :=
    fun K => Finset.univ.filter (fun idx => P.edges.get idx ∈ (treePath hTree K0 K).1.edges)
  have hS_iff : ∀ K (t : Fin P.edges.length), t ∈ S K ↔ t.val < (S K).card :=
    fun K => finset_eq_lt_card_of_downward (S K) fun idx₁ idx₂ hlt h2 =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        treePath_prefix_downward hTree K0 K1 K idx₁ idx₂ hlt (Finset.mem_filter.mp h2).2⟩
  have hlt_ij : ∀ (i : Fin r_a) (j : Fin r_b),
      (S (ConnectedComponents.mk (xM ⟨2 + i.val, by omega⟩))).card <
      (S (ConnectedComponents.mk (xM ⟨2 + r_a + j.val, by omega⟩))).card := by
    intro i j
    obtain ⟨p, hp⟩ := h4 i j
    obtain ⟨hsub, e, heP, henotA, heB⟩ := four_delta_edge_sep W i j hp (hxM _) (hxM _) (hxM _) (hxM _)
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp heP
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun t ht => ?_, fun heq => ?_⟩)
    · rw [Finset.mem_filter] at ht ⊢
      exact ⟨Finset.mem_univ _, hsub _ (List.get_mem _ t) ht.2⟩
    · have hmemB : idx ∈ S (ConnectedComponents.mk (xM ⟨2 + r_a + j.val, by omega⟩)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx.symm ▸ heB⟩
      rw [← heq, Finset.mem_filter] at hmemB
      exact henotA (hidx ▸ hmemB.2)
  haveI : Nonempty (Fin r_a) := ⟨⟨0, by omega⟩⟩
  haveI : Nonempty (Fin r_b) := ⟨⟨0, by omega⟩⟩
  let fA : Fin r_a → ℕ := fun i => (S (ConnectedComponents.mk (xM ⟨2 + i.val, by omega⟩))).card
  let fB : Fin r_b → ℕ := fun j => (S (ConnectedComponents.mk (xM ⟨2 + r_a + j.val, by omega⟩))).card
  let aStar := Finset.univ.sup' Finset.univ_nonempty fA
  let bStar := Finset.univ.inf' Finset.univ_nonempty fB
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fA
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fB
  have haStar_lt_bStar : aStar < bStar := by
    change Finset.univ.sup' Finset.univ_nonempty fA < Finset.univ.inf' Finset.univ_nonempty fB
    rw [hi₀, hj₀]; exact hlt_ij i₀ j₀
  have hbStar_le : bStar ≤ P.edges.length := by
    change Finset.univ.inf' Finset.univ_nonempty fB ≤ P.edges.length
    rw [hj₀]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin P.edges.length)
  have haStar_lt : aStar < P.edges.length := lt_of_lt_of_le haStar_lt_bStar hbStar_le
  let eCut := P.edges.get ⟨aStar, haStar_lt⟩
  obtain ⟨u0, v0, heCut, hadj0⟩ := exists_adj_of_mem_edges (List.get_mem _ ⟨aStar, haStar_lt⟩)
  have horient : ∃ uStar vStar, s(uStar, vStar) = eCut ∧
      ∃ h : (dualGraph W.val.curve).Adj uStar vStar, cutLeft hTree h K0 = true := by
    cases h0 : cutLeft hTree hadj0 K0
    · refine ⟨v0, u0, by rw [Sym2.eq_swap, ← heCut], hadj0.symm, ?_⟩
      by_contra hF
      have hF' : cutLeft hTree hadj0.symm K0 = false := Bool.eq_false_iff.mpr hF
      have h2 : s(v0, u0) ∈ (treePath hTree v0 K0).1.edges := by simpa [cutLeft] using hF'
      have hnot : cutLeft hTree hadj0 v0 = cutLeft hTree hadj0 K0 := by rw [cutLeft_other, h0]
      have h2' : s(u0, v0) ∈ (treePath hTree v0 K0).1.edges := by rwa [Sym2.eq_swap] at h2
      exact (cutLeft_ne_iff_mem_edges hTree hadj0 _ (treePath hTree v0 K0).2.edges_nodup).mpr h2' hnot
    · exact ⟨u0, v0, heCut.symm, hadj0, h0⟩
  obtain ⟨uStar, vStar, hsym, hadjStar, hK0_true⟩ := horient
  obtain ⟨_, aL, aR, hpair, haL_mk, haR_mk⟩ := (dualGraph_adj_iff W.val.curve uStar vStar).mp hadjStar
  let isL := cutLeft hTree hadjStar
  have haL : isL (ConnectedComponents.mk aL) = true := by rw [haL_mk]; exact cutLeft_self hTree hadjStar
  have haR : isL (ConnectedComponents.mk aR) = false := by rw [haR_mk]; exact cutLeft_other hTree hadjStar
  have hcross : ∀ x y : W.val.curve.N, isL (ConnectedComponents.mk x) = true →
      isL (ConnectedComponents.mk y) = false → W.val.curve.ν x = W.val.curve.ν y →
      x = aL ∧ y = aR := fun x y hx hy hxy => by
    have hne_mk : ConnectedComponents.mk x ≠ ConnectedComponents.mk y := fun h => by
      rw [h, hy] at hx; exact absurd hx (by decide)
    have hne_xy : x ≠ y := fun h => hne_mk (congrArg ConnectedComponents.mk h)
    have hadj_xy : (dualGraph W.val.curve).Adj (ConnectedComponents.mk x) (ConnectedComponents.mk y) :=
      (dualGraph_adj_iff W.val.curve _ _).mpr ⟨hne_mk, x, y, ⟨hne_xy, hxy⟩, rfl, rfl⟩
    obtain ⟨hxu, hyv⟩ := cutLeft_unique_cross hTree hadjStar hadj_xy hx hy
    exact genusZero_unique_node_between W.val.genus_eq
      ⟨hne_xy, hxy⟩ hpair (hxu.trans haL_mk.symm) (hyv.trans haR_mk.symm)
  have hisL_iff : ∀ K, isL K = false ↔ eCut ∈ (treePath hTree K0 K).1.edges := fun K => by
    have h1 := cutLeft_ne_iff_mem_edges hTree hadjStar (treePath hTree K0 K).1 (treePath hTree K0 K).2.edges_nodup
    rw [hsym] at h1; rw [← h1, hK0_true]
    change cutLeft hTree hadjStar K = false ↔ true ≠ cutLeft hTree hadjStar K
    cases cutLeft hTree hadjStar K <;> simp
  have hisL_A : ∀ i : Fin r_a, isL (ConnectedComponents.mk (xM ⟨2 + i.val, by omega⟩)) = true := by
    intro i
    have hle : fA i ≤ aStar := Finset.le_sup' fA (Finset.mem_univ i)
    have hnot : eCut ∉ (treePath hTree K0 (ConnectedComponents.mk (xM ⟨2 + i.val, by omega⟩))).1.edges := fun h => by
      have hmem : (⟨aStar, haStar_lt⟩ : Fin P.edges.length) ∈
          S (ConnectedComponents.mk (xM ⟨2 + i.val, by omega⟩)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      have hlt : aStar < fA i := (hS_iff _ ⟨aStar, haStar_lt⟩).mp hmem
      omega
    cases h : isL (ConnectedComponents.mk (xM ⟨2 + i.val, by omega⟩))
    · exact absurd ((hisL_iff _).mp h) hnot
    · rfl
  have hisL_B : ∀ j : Fin r_b, isL (ConnectedComponents.mk (xM ⟨2 + r_a + j.val, by omega⟩)) = false := by
    intro j
    rw [hisL_iff]
    have hge : bStar ≤ fB j := Finset.inf'_le fB (Finset.mem_univ j)
    have hlt : aStar < fB j := lt_of_lt_of_le haStar_lt_bStar hge
    have hmem : (⟨aStar, haStar_lt⟩ : Fin P.edges.length) ∈
        S (ConnectedComponents.mk (xM ⟨2 + r_a + j.val, by omega⟩)) :=
      (hS_iff _ ⟨aStar, haStar_lt⟩).mpr hlt
    exact (Finset.mem_filter.mp hmem).2
  have hisL_K1 : isL K1 = false := by
    rw [hisL_iff]; exact List.get_mem _ ⟨aStar, haStar_lt⟩
  exact ⟨{
    isLeft := isL, aL := aL, aR := aR, haL := haL, haR := haR, hν_eq := hpair.2
    hcross := hcross
    hconnL := preconnected_side_of_unique_crossing W.val.genus_eq isL aL aR haL haR hcross true
    hconnR := preconnected_side_of_unique_crossing W.val.genus_eq isL aL aR haL haR hcross false
    hmarkL := fun k hk => by
      by_cases hk0 : k.val = 0
      · refine ⟨xM ⟨0, by omega⟩, hK0_true, ?_⟩
        have hidx : (⟨k.val, by omega⟩ : Fin (2 + (r_a + r_b))) = ⟨0, by omega⟩ := Fin.ext hk0
        rw [hidx]; exact hxM _
      · have hi : k.val - 2 < r_a := by omega
        refine ⟨xM ⟨2 + (k.val - 2), by omega⟩, hisL_A ⟨k.val - 2, hi⟩, ?_⟩
        have hidx : (⟨k.val, by omega⟩ : Fin (2 + (r_a + r_b))) = ⟨2 + (k.val - 2), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx]; exact hxM _
    hmarkR := fun k hk => by
      by_cases hk1 : k.val = 1
      · refine ⟨xM ⟨1, by omega⟩, hisL_K1, ?_⟩
        have hidx : (⟨if k.val = 1 then 1 else k.val + r_a, by split_ifs <;> omega⟩ :
            Fin (2 + (r_a + r_b))) = ⟨1, by omega⟩ := Fin.ext (by simp [hk1])
        rw [hidx]; exact hxM _
      · have hj : k.val - 2 < r_b := by omega
        refine ⟨xM ⟨2 + r_a + (k.val - 2), by omega⟩, hisL_B ⟨k.val - 2, hj⟩, ?_⟩
        have hidx : (⟨if k.val = 1 then 1 else k.val + r_a, by split_ifs <;> omega⟩ :
            Fin (2 + (r_a + r_b))) = ⟨2 + r_a + (k.val - 2), by omega⟩ :=
          Fin.ext (by simp [hk1]; omega)
        rw [hidx]; exact hxM _ }⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingSplit
end
