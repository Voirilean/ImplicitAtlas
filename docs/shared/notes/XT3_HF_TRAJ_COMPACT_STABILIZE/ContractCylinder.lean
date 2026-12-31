import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize.ContractBubble

/-!
# Contracting trivial constant-Morse cylinders of a Floer trajectory

Provides:
1. `specialOn_trivialMain_ncard_le`: if piece `i₀` has no bubble branches, `DM.specialOn` on
   `T.main i₀` has cardinality `≤ 2` (only `negEnd i₀` and `posEnd i₀`).
2. `contractOneTrivialPiece`: when `2 ≤ st.k` and piece `i₀` is trivial (constant Morse vertices,
   `s`-independent `mainCylinderMap`, no bubble branches), contracts piece `i₀` to a trajectory of
   length `st.k - 1` with a `DM.ContractsOne` step and updated `ContractionState`.
3. `contractAllTrivialPieces`: strong induction on `st.k` eliminating all trivial pieces while
   preserving the no-unstable-constant-bubble invariant.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

open scoped Classical Manifold Topology ContDiff
open Filter Set

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit

section CylinderContraction

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

/-- On a piece `i₀` with no bubble branches, `specialOn` on `T.main i₀` is contained in
`{negEnd i₀, posEnd i₀}`, hence has cardinality `≤ 2`. -/
theorem specialOn_trivialMain_ncard_le {k : ℕ} {T : AN.FloerCylinderTree k}
    (P : FloerCurvePresentation T) (i₀ : Fin k)
    (hnobub : ∀ c : T.Branch, T.pieceOf c = i₀ → c = T.main i₀) :
    (DM.specialOn P.marked
      (ConnectedComponents.mk (P.normal.symm (T.main i₀, OnePoint.infty)))).ncard ≤ 2 := by
  obtain ⟨hE, _⟩ := presentation_component_of_branch P (T.main i₀)
  let S : Finset P.marked.curve.N :=
    {P.normal.symm (T.main i₀, T.negEnd i₀), P.normal.symm (T.main i₀, T.posEnd i₀)}
  have hno_nd : ∀ nd : Fin T.nBubble, ∀ s : Fin 2, (T.bubbleNode nd s).1 ≠ T.main i₀ := by
    intro nd s h
    have hp0 : T.pieceOf (T.bubbleNode nd 0).1 = i₀ := by
      fin_cases s
      · exact (congrArg T.pieceOf h).trans (T.main_piece i₀)
      · exact (T.bubbleNode_piece nd).trans ((congrArg T.pieceOf h).trans (T.main_piece i₀))
    have hp1 : T.pieceOf (T.bubbleNode nd 1).1 = i₀ := (T.bubbleNode_piece nd).symm.trans hp0
    exact bubbleNode_sides_ne T nd ((hnobub _ hp0).trans (hnobub _ hp1).symm)
  have hsub : DM.specialOn P.marked
      (ConnectedComponents.mk (P.normal.symm (T.main i₀, OnePoint.infty))) ⊆
      (S : Set P.marked.curve.N) := by
    intro x hx
    have hx_br : (P.normal x).1 = T.main i₀ := by
      have hmem : x ∈ {y : P.marked.curve.N | ConnectedComponents.mk y =
          ConnectedComponents.mk (P.normal.symm (T.main i₀, OnePoint.infty))} := hx.1
      rw [hE] at hmem; exact hmem
    have hmem_S : (P.normal x).2 = T.negEnd i₀ ∨ (P.normal x).2 = T.posEnd i₀ → x ∈ (S : Set _) := by
      rintro (h | h)
      · refine Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inl ?_))
        have hpair : P.normal x = (T.main i₀, T.negEnd i₀) := Prod.ext hx_br h
        rw [← hpair, P.normal.symm_apply_apply]
      · refine Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ?_)))
        have hpair : P.normal x = (T.main i₀, T.posEnd i₀) := Prod.ext hx_br h
        rw [← hpair, P.normal.symm_apply_apply]
    rcases hx.2 with ⟨y, hyne, hν⟩ | ⟨j, hj⟩
    · have hceq : T.curveMk (P.normal x) = T.curveMk (P.normal y) := by
        rw [← P.commute x, ← P.commute y, hν]
      have hne_p : P.normal x ≠ P.normal y := fun h => hyne (P.normal.injective h)
      rw [curveMk_eq_iff] at hceq
      rcases hceq with h | h | h
      · exact absurd h hne_p
      · rcases h with ⟨nd, h0, _⟩ | ⟨i, _, hp, _⟩
        · exact absurd (hx_br.symm.trans (congrArg Prod.fst h0)).symm (hno_nd nd 0)
        · have hi : i = i₀ := T.main_injective ((congrArg Prod.fst hp).symm.trans hx_br)
          subst hi; exact hmem_S (Or.inr (congrArg Prod.snd hp))
      · rcases h with ⟨nd, _, h1⟩ | ⟨i, hi, _, hn⟩
        · exact absurd (hx_br.symm.trans (congrArg Prod.fst h1)).symm (hno_nd nd 1)
        · have hi' : (⟨i.val + 1, hi⟩ : Fin k) = i₀ :=
            T.main_injective ((congrArg Prod.fst hn).symm.trans hx_br)
          rw [hi'] at hn; exact hmem_S (Or.inl (congrArg Prod.snd hn))
    · have hceq : T.curveMk (P.normal x) = P.curve (P.marked.mark j) := by
        rw [← P.commute x, hj]
      fin_cases j
      · change T.curveMk (P.normal x) = P.curve (P.marked.mark 0) at hceq
        rw [P.minus] at hceq
        have hk0 : 0 < k := by have := T.one_le; omega
        have hmp : T.markPoint 0 = T.curveMk (T.negPoint ⟨0, hk0⟩) := by
          unfold AN.FloerCylinderTree.markPoint
          change (if h : (0 : ℕ) < k then T.curveMk (T.negPoint ⟨0, h⟩)
            else T.curveMk (T.posPoint ⟨k - 1, _⟩)) = _
          rw [dif_pos hk0]
        rw [hmp, curveMk_eq_iff] at hceq
        rcases hceq with h | h | h
        · have hi : (⟨0, hk0⟩ : Fin k) = i₀ :=
            T.main_injective ((congrArg Prod.fst h).symm.trans hx_br)
          rw [hi] at h; exact hmem_S (Or.inl (congrArg Prod.snd h))
        · rcases h with ⟨nd, _, h1⟩ | ⟨i, hi, _, hn⟩
          · exact ((T.ends_ne_bubbleNode ⟨0, hk0⟩ nd 1).1 h1).elim
          · have h0 := T.main_injective (congrArg Prod.fst hn)
            have hval := congrArg Fin.val h0; dsimp at hval; omega
        · rcases h with ⟨nd, h0, _⟩ | ⟨i, _, hp, _⟩
          · exact ((T.ends_ne_bubbleNode ⟨0, hk0⟩ nd 0).1 h0).elim
          · have h0 := T.main_injective (congrArg Prod.fst hp)
            subst h0; exact absurd (congrArg Prod.snd hp) (T.negEnd_ne_posEnd _)
      · change T.curveMk (P.normal x) = P.curve (P.marked.mark 1) at hceq
        rw [P.plus] at hceq
        have hkm1 : k - 1 < k := by have := T.one_le; omega
        have hmp : T.markPoint (Fin.last k) = T.curveMk (T.posPoint ⟨k - 1, hkm1⟩) := by
          unfold AN.FloerCylinderTree.markPoint
          change (if h : k < k then T.curveMk (T.negPoint ⟨k, h⟩)
            else T.curveMk (T.posPoint ⟨k - 1, _⟩)) = _
          rw [dif_neg (lt_irrefl k)]
        rw [hmp, curveMk_eq_iff] at hceq
        rcases hceq with h | h | h
        · have hi : (⟨k - 1, hkm1⟩ : Fin k) = i₀ :=
            T.main_injective ((congrArg Prod.fst h).symm.trans hx_br)
          rw [hi] at h; exact hmem_S (Or.inr (congrArg Prod.snd h))
        · rcases h with ⟨nd, _, h1⟩ | ⟨i, _, _, hn⟩
          · exact ((T.ends_ne_bubbleNode ⟨k - 1, hkm1⟩ nd 1).2 h1).elim
          · have h0 := T.main_injective (congrArg Prod.fst hn)
            rw [h0] at hn; exact absurd (congrArg Prod.snd hn) (T.negEnd_ne_posEnd _).symm
        · rcases h with ⟨nd, h0, _⟩ | ⟨i, hi, hp, _⟩
          · exact ((T.ends_ne_bubbleNode ⟨k - 1, hkm1⟩ nd 0).2 h0).elim
          · have h0 := T.main_injective (congrArg Prod.fst hp)
            have hval := congrArg Fin.val h0; dsimp at hval; omega
  calc
    (DM.specialOn P.marked
        (ConnectedComponents.mk (P.normal.symm (T.main i₀, OnePoint.infty)))).ncard
        ≤ (S : Set P.marked.curve.N).ncard := Set.ncard_le_ncard hsub S.finite_toSet
    _ = S.card := Set.ncard_coe_Finset S
    _ ≤ 2 := Finset.card_le_two

omit [FiniteDimensional ℝ E] in
private lemma orbit_props_of_heq {v₁ v₂ : Fin (n + 1)} (hv' : v₁ = v₂)
    (o₁ : σ.Orbit v₁) (o₂ : σ.Orbit v₂) (h : HEq o₁ o₂) :
    o₁.loop = o₂.loop ∧ o₁.angleLoop = o₂.angleLoop ∧ HEq o₁.cap o₂.cap := by
  subst hv'
  cases eq_of_heq h
  exact ⟨rfl, rfl, HEq.rfl⟩

private lemma floerCap_cast_props {γ₀ γ₁ : AN.FloerTime → X}
    (h : γ₀ = γ₁) (D : AN.FloerCap γ₀) :
    (h ▸ D : AN.FloerCap γ₁).chain = D.chain ∧
    HEq (h ▸ D : AN.FloerCap γ₁).toClass D.toClass := by
  subst h
  exact ⟨rfl, HEq.rfl⟩

/-- Top-level construction of the Floer cylinder tree obtained by erasing a bubble-free
trivial piece `i₀` (making `T'` opaque to `whnf` inside `contractOneTrivialPiece`). -/
def eraseTrivialPieceTree {k k' nB' : ℕ} (T : AN.FloerCylinderTree k) (hk'_pos : 1 ≤ k')
    (i₀ : Fin k) (embK : Fin k' ↪ Fin k)
    (hembK_ne : ∀ j : Fin k', embK j ≠ i₀)
    (hembK_surj : ∀ i : Fin k, i ≠ i₀ → ∃ j : Fin k', embK j = i)
    (hpiece_iff : ∀ c : T.Branch, T.pieceOf c = i₀ ↔ c = T.main i₀)
    (hno_nd : ∀ nd : Fin T.nBubble, ∀ s : Fin 2, (T.bubbleNode nd s).1 ≠ T.main i₀)
    (eBr : {c : T.Branch // c ≠ T.main i₀} ≃ Fin nB') : AN.FloerCylinderTree k' :=
  let c₀ : T.Branch := T.main i₀
  let pieceOf' : Fin nB' → Fin k' := fun c' =>
    (hembK_surj (T.pieceOf (eBr.symm c').1) (mt (hpiece_iff _).mp (eBr.symm c').2)).choose
  let hpieceOf'_spec : ∀ c' : Fin nB', embK (pieceOf' c') = T.pieceOf (eBr.symm c').1 := fun c' =>
    (hembK_surj (T.pieceOf (eBr.symm c').1) (mt (hpiece_iff _).mp (eBr.symm c').2)).choose_spec
  let main' : Fin k' → Fin nB' := fun j =>
    eBr ⟨T.main (embK j), fun h => hembK_ne j (T.main_injective h)⟩
  let bubbleNode' : Fin T.nBubble → Fin 2 → Fin nB' × AN.RiemannSphere :=
    fun nd s => (eBr ⟨(T.bubbleNode nd s).1, hno_nd nd s⟩, (T.bubbleNode nd s).2)
  { one_le := hk'_pos
    nBranch := nB'
    nBubble := T.nBubble
    pieceOf := pieceOf'
    main := main'
    main_piece := fun j => by
      apply embK.injective
      rw [hpieceOf'_spec]
      dsimp only [main']; rw [Equiv.symm_apply_apply, T.main_piece]
    negEnd := fun j => T.negEnd (embK j)
    posEnd := fun j => T.posEnd (embK j)
    negEnd_ne_posEnd := fun j => T.negEnd_ne_posEnd (embK j)
    bubbleNode := bubbleNode'
    bubbleNode_piece := fun nd => by
      apply embK.injective
      rw [hpieceOf'_spec, hpieceOf'_spec]
      dsimp only [bubbleNode']; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact T.bubbleNode_piece nd
    bubbleNode_injective := by
      rintro ⟨nd₁, s₁⟩ ⟨nd₂, s₂⟩ heq
      dsimp only [bubbleNode'] at heq
      have h12 := Prod.mk.inj heq
      exact T.bubbleNode_injective
        (Prod.ext (congrArg Subtype.val (eBr.injective h12.1)) h12.2)
    ends_ne_bubbleNode := fun j nd s => by
      dsimp only [main', bubbleNode']
      constructor <;> intro heq
      · have h12 := Prod.mk.inj heq
        exact (T.ends_ne_bubbleNode (embK j) nd s).1
          (Prod.ext (congrArg Subtype.val (eBr.injective h12.1)) h12.2)
      · have h12 := Prod.mk.inj heq
        exact (T.ends_ne_bubbleNode (embK j) nd s).2
          (Prod.ext (congrArg Subtype.val (eBr.injective h12.1)) h12.2)
    piece_connected := by
      intro j
      let V := {c : T.Branch | T.pieceOf c = embK j}
      let V' := {c' : Fin nB' | pieceOf' c' = j}
      let isoV : V' ≃ V :=
        { toFun := fun c' => ⟨(eBr.symm c'.1).1, by
            show T.pieceOf (eBr.symm c'.1).1 = embK j
            rw [← hpieceOf'_spec, c'.2]⟩
          invFun := fun c => ⟨eBr ⟨c.1, fun h => hembK_ne j (c.2.symm.trans (h ▸ T.main_piece i₀))⟩, by
            show pieceOf' _ = j
            apply embK.injective; rw [hpieceOf'_spec, Equiv.symm_apply_apply]; exact c.2⟩
          left_inv := fun c' => Subtype.ext (by simp)
          right_inv := fun c => Subtype.ext (by simp) }
      have hadj : ∀ a b : V',
          ((AN.nodeAdjacency bubbleNode').induce V').Adj a b ↔
            ((AN.nodeAdjacency T.bubbleNode).induce V).Adj (isoV a) (isoV b) := by
        intro a b
        change (AN.nodeAdjacency bubbleNode').Adj a.1 b.1 ↔
          (AN.nodeAdjacency T.bubbleNode).Adj (isoV a).1 (isoV b).1
        simp only [AN.nodeAdjacency, SimpleGraph.fromRel_adj, bubbleNode']
        constructor
        · rintro ⟨hab, (⟨nd, h0, h1⟩ | ⟨nd, h0, h1⟩)⟩
          · refine ⟨fun h => hab (congrArg Subtype.val (isoV.injective (Subtype.ext h))), Or.inl ⟨nd, ?_, ?_⟩⟩
            · exact (congrArg Subtype.val (eBr.symm_apply_apply _)).symm.trans
                (congrArg (fun x => (eBr.symm x).1) h0)
            · exact (congrArg Subtype.val (eBr.symm_apply_apply _)).symm.trans
                (congrArg (fun x => (eBr.symm x).1) h1)
          · refine ⟨fun h => hab (congrArg Subtype.val (isoV.injective (Subtype.ext h))), Or.inr ⟨nd, ?_, ?_⟩⟩
            · exact (congrArg Subtype.val (eBr.symm_apply_apply _)).symm.trans
                (congrArg (fun x => (eBr.symm x).1) h0)
            · exact (congrArg Subtype.val (eBr.symm_apply_apply _)).symm.trans
                (congrArg (fun x => (eBr.symm x).1) h1)
        · rintro ⟨hab, (⟨nd, h0, h1⟩ | ⟨nd, h0, h1⟩)⟩
          · refine ⟨fun h => hab (congrArg Subtype.val (congrArg isoV (Subtype.ext h))),
              Or.inl ⟨nd, ?_, ?_⟩⟩
            · apply eBr.symm.injective; exact Subtype.ext (by simpa [isoV] using h0)
            · apply eBr.symm.injective; exact Subtype.ext (by simpa [isoV] using h1)
          · refine ⟨fun h => hab (congrArg Subtype.val (congrArg isoV (Subtype.ext h))),
              Or.inr ⟨nd, ?_, ?_⟩⟩
            · apply eBr.symm.injective; exact Subtype.ext (by simpa [isoV] using h0)
            · apply eBr.symm.injective; exact Subtype.ext (by simpa [isoV] using h1)
      let gIso : ((AN.nodeAdjacency bubbleNode').induce V') ≃g
          ((AN.nodeAdjacency T.bubbleNode).induce V) :=
        { toEquiv := isoV
          map_rel_iff' := fun {a b} => (hadj a b).symm }
      exact gIso.symm.connected_iff.mp (T.piece_connected (embK j))
    piece_card := by
      intro j
      have hcard_old := T.piece_card (embK j)
      have hnd_eq : (Finset.univ.filter fun nd : Fin T.nBubble => pieceOf' (bubbleNode' nd 0).1 = j) =
          (Finset.univ.filter fun nd : Fin T.nBubble => T.pieceOf (T.bubbleNode nd 0).1 = embK j) := by
        ext nd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← embK.injective.eq_iff, hpieceOf'_spec]
        dsimp only [bubbleNode']; rw [Equiv.symm_apply_apply]
      have hbr_card : (Finset.univ.filter fun c' : Fin nB' => pieceOf' c' = j).card =
          (Finset.univ.filter fun c : T.Branch => T.pieceOf c = embK j).card := by
        refine Finset.card_bij (fun c' _ => (eBr.symm c').1) ?_ ?_ ?_
        · intro c' hc'
          rw [Finset.mem_filter] at hc' ⊢
          exact ⟨Finset.mem_univ _, by rw [← hpieceOf'_spec, hc'.2]⟩
        · intro c₁ _ c₂ _ heq; exact eBr.symm.injective (Subtype.ext heq)
        · intro c hc
          rw [Finset.mem_filter] at hc
          have hne : c ≠ c₀ := fun h => hembK_ne j (hc.2.symm.trans (h ▸ T.main_piece i₀))
          refine ⟨eBr ⟨c, hne⟩, ?_, by simp⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          apply embK.injective; rw [hpieceOf'_spec, Equiv.symm_apply_apply]; exact hc.2
      rw [hnd_eq, hbr_card]
      exact hcard_old
    cylinder := fun j c' x => T.cylinder (embK j) (eBr.symm c').1 x
    cylinder_holomorphic := fun j c' hc' => by
      have hdom : AN.cylinderDomain main' (fun l => T.negEnd (embK l))
          (fun l => T.posEnd (embK l)) j c' =
          AN.cylinderDomain T.main T.negEnd T.posEnd (embK j) (eBr.symm c').1 := by
        unfold AN.cylinderDomain
        have hiff : c' = main' j ↔ (eBr.symm c').1 = T.main (embK j) := by
          constructor
          · intro h; rw [h]; simp [main']
          · intro h; apply eBr.symm.injective; exact Subtype.ext (by simp [main', h])
        by_cases h : c' = main' j
        · rw [if_pos h, if_pos (hiff.mp h)]
        · rw [if_neg h, if_neg (mt hiff.mpr h)]
      rw [hdom]
      exact T.cylinder_holomorphic (embK j) (eBr.symm c').1 (by rw [← hpieceOf'_spec, hc'])
    cylinder_node := fun nd => by
      dsimp only [bubbleNode']
      rw [hpieceOf'_spec, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact T.cylinder_node nd
    cylinder_main_bijective := fun j => by
      have h1 : (eBr.symm (main' j)).1 = T.main (embK j) := by simp [main']
      have hfun : (fun x : {x : AN.RiemannSphere // x ≠ T.negEnd (embK j) ∧ x ≠ T.posEnd (embK j)} =>
            T.cylinder (embK j) (eBr.symm (main' j)).1 x.1) =
          (fun x => T.cylinder (embK j) (T.main (embK j)) x.1) := by
        funext x; rw [h1]
      rw [hfun]; exact T.cylinder_main_bijective (embK j)
    cylinder_tendsto_neg := fun j => by
      have h1 : (eBr.symm (main' j)).1 = T.main (embK j) := by simp [main']
      have hfun : (fun x : AN.RiemannSphere => (T.cylinder (embK j) (eBr.symm (main' j)).1 x).2) =
          (fun x => (T.cylinder (embK j) (T.main (embK j)) x).2) := by
        funext x; rw [h1]
      rw [hfun]; exact T.cylinder_tendsto_neg (embK j)
    cylinder_tendsto_pos := fun j => by
      have h1 : (eBr.symm (main' j)).1 = T.main (embK j) := by simp [main']
      have hfun : (fun x : AN.RiemannSphere => (T.cylinder (embK j) (eBr.symm (main' j)).1 x).2) =
          (fun x => (T.cylinder (embK j) (T.main (embK j)) x).2) := by
        funext x; rw [h1]
      rw [hfun]; exact T.cylinder_tendsto_pos (embK j) }

private lemma eraseTrivialPiece_curve_map {k k' nB' : ℕ} (T : AN.FloerCylinderTree k)
    (hk' : k = k' + 1) (hk'_pos : 1 ≤ k') (i₀ : Fin k) (embK : Fin k' ↪ Fin k)
    (hembK_val : ∀ j : Fin k', (embK j).val = if j.val < i₀.val then j.val else j.val + 1)
    (hembK_ne : ∀ j : Fin k', embK j ≠ i₀)
    (hembK_surj : ∀ i : Fin k, i ≠ i₀ → ∃ j : Fin k', embK j = i)
    (hpiece_iff : ∀ c : T.Branch, T.pieceOf c = i₀ ↔ c = T.main i₀)
    (hno_nd : ∀ nd : Fin T.nBubble, ∀ s : Fin 2, (T.bubbleNode nd s).1 ≠ T.main i₀)
    (eBr : {c : T.Branch // c ≠ T.main i₀} ≃ Fin nB') :
    let T' := eraseTrivialPieceTree T hk'_pos i₀ embK hembK_ne hembK_surj hpiece_iff hno_nd eBr
    let j₀ : Fin (k' + 1) := ⟨i₀.val, by omega⟩
    ∃ p_tree : T.Curve → T'.Curve,
      Continuous p_tree ∧
      (∀ (c : T.Branch) (hc : c ≠ T.main i₀) (z : AN.RiemannSphere),
        p_tree (T.curveMk (c, z)) = T'.curveMk (eBr ⟨c, hc⟩, z)) ∧
      (∀ (q : T.Preimage), q.1 = T.main i₀ → p_tree (T.curveMk q) = T'.markPoint j₀) ∧
      (∀ x y : T.Curve, p_tree x = p_tree y ↔
        x = y ∨ (x ∈ T.curveMk '' {q : T.Preimage | q.1 = T.main i₀} ∧
                 y ∈ T.curveMk '' {q : T.Preimage | q.1 = T.main i₀})) ∧
      p_tree (T.markPoint 0) = T'.markPoint 0 ∧
      p_tree (T.markPoint (Fin.last k)) = T'.markPoint (Fin.last k') := by
  classical
  let c₀ : T.Branch := T.main i₀
  let T' : AN.FloerCylinderTree k' :=
    eraseTrivialPieceTree T hk'_pos i₀ embK hembK_ne hembK_surj hpiece_iff hno_nd eBr
  have hT'_main : ∀ j : Fin k',
      T'.main j = eBr ⟨T.main (embK j), fun h => hembK_ne j (T.main_injective h)⟩ := fun _ => rfl
  have hT'_negEnd : ∀ j : Fin k', T'.negEnd j = T.negEnd (embK j) := fun _ => rfl
  have hT'_posEnd : ∀ j : Fin k', T'.posEnd j = T.posEnd (embK j) := fun _ => rfl
  have hT'_bubble : ∀ (nd : Fin T'.nBubble) (s : Fin 2),
      T'.bubbleNode nd s = (eBr ⟨(T.bubbleNode nd s).1, hno_nd nd s⟩, (T.bubbleNode nd s).2) :=
    fun _ _ => rfl
  have hT'_neg : ∀ j : Fin k',
      T'.negPoint j = (eBr ⟨T.main (embK j), fun h => hembK_ne j (T.main_injective h)⟩, T.negEnd (embK j)) :=
    fun _ => rfl
  have hT'_pos : ∀ j : Fin k',
      T'.posPoint j = (eBr ⟨T.main (embK j), fun h => hembK_ne j (T.main_injective h)⟩, T.posEnd (embK j)) :=
    fun _ => rfl
  -- Build the tree contraction map `p_tree : T.Curve → T'.Curve` collapsing `c₀ = T.main i₀` to `T'.markPoint j₀`.
  let j₀ : Fin (k' + 1) := ⟨i₀.val, by omega⟩
  let att' : T'.Preimage :=
    if h : i₀.val < k' then T'.negPoint ⟨i₀.val, h⟩
    else T'.posPoint ⟨k' - 1, by omega⟩
  have hatt'_mk : T'.curveMk att' = T'.markPoint j₀ := by
    dsimp only [att', j₀, AN.FloerCylinderTree.markPoint]
    split_ifs with h <;> rfl
  let mapPre : T.Preimage → T'.Preimage := fun q =>
    if h : q.1 = c₀ then att' else (eBr ⟨q.1, h⟩, q.2)
  have hembK_lt : ∀ (m : ℕ) (hm : m < i₀.val), embK ⟨m, by omega⟩ = ⟨m, by omega⟩ := by
    intro m hm; apply Fin.ext; rw [hembK_val]; simp [hm]
  have hembK_ge : ∀ (m : ℕ) (hm : i₀.val ≤ m) (hmk : m < k'), embK ⟨m, hmk⟩ = ⟨m + 1, by omega⟩ := by
    intro m hm hmk; apply Fin.ext; rw [hembK_val]; simp [Nat.not_lt.mpr hm]
  have hpos_j₀ : ∀ (h0 : 0 < i₀.val),
      T'.curveMk (T'.posPoint ⟨i₀.val - 1, by omega⟩) = T'.markPoint j₀ := by
    intro h0
    by_cases hlt : i₀.val < k'
    · have h1 := T'.curveMk_posPoint_eq_negPoint ⟨i₀.val - 1, by omega⟩ (by dsimp; omega)
      have heq_idx : (⟨(⟨i₀.val - 1, by omega⟩ : Fin k').val + 1, by dsimp; omega⟩ : Fin k') =
          ⟨i₀.val, hlt⟩ := by apply Fin.ext; dsimp; omega
      rw [h1, heq_idx]
      unfold AN.FloerCylinderTree.markPoint
      rw [dif_pos hlt]
    · have hlast : i₀.val = k' := by omega
      have heq_idx : (⟨i₀.val - 1, by omega⟩ : Fin k') = ⟨k' - 1, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      rw [heq_idx]
      unfold AN.FloerCylinderTree.markPoint
      rw [dif_neg (by dsimp [j₀]; omega)]
  have hneg_j₀ : ∀ (hlt : i₀.val < k'),
      T'.curveMk (T'.negPoint ⟨i₀.val, hlt⟩) = T'.markPoint j₀ := by
    intro hlt
    unfold AN.FloerCylinderTree.markPoint
    rw [dif_pos hlt]
  have hmapPre_glue : ∀ p q : T.Preimage, T.GlueRel p q →
      T'.curveMk (mapPre p) = T'.curveMk (mapPre q) := by
    intro p q hrel
    rcases hrel with ⟨nd, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
    · dsimp only [mapPre]
      rw [dif_neg (hno_nd nd 0), dif_neg (hno_nd nd 1)]
      have hb0 : (eBr ⟨(T.bubbleNode nd 0).1, hno_nd nd 0⟩, (T.bubbleNode nd 0).2) = T'.bubbleNode nd 0 :=
        (hT'_bubble nd 0).symm
      have hb1 : (eBr ⟨(T.bubbleNode nd 1).1, hno_nd nd 1⟩, (T.bubbleNode nd 1).2) = T'.bubbleNode nd 1 :=
        (hT'_bubble nd 1).symm
      rw [hb0, hb1]
      exact (T'.curveMk_bubbleNode nd 1).symm
    · by_cases hi0 : i = i₀
      · have hlt : i₀.val < k' := by omega
        have hi_i0 : i.val = i₀.val := congrArg Fin.val hi0
        have hi' : i₀.val + 1 < k := by omega
        have hne : T.main ⟨i.val + 1, hi⟩ ≠ c₀ := fun h => by
          have := congrArg Fin.val (T.main_injective h); dsimp at this; omega
        dsimp only [mapPre, AN.FloerCylinderTree.posPoint, AN.FloerCylinderTree.negPoint]
        rw [dif_pos (congrArg T.main hi0), dif_neg hne, hatt'_mk]
        have heq_pt : (eBr ⟨T.main ⟨i.val + 1, hi⟩, hne⟩, T.negEnd ⟨i.val + 1, hi⟩) =
            T'.negPoint ⟨i₀.val, hlt⟩ := by
          have h1 : embK ⟨i₀.val, hlt⟩ = ⟨i.val + 1, hi⟩ :=
            (hembK_ge i₀.val le_rfl hlt).trans (Fin.ext (by dsimp; omega))
          rw [hT'_neg]
          exact Prod.ext (congrArg eBr (Subtype.ext (congrArg T.main h1.symm)))
            (congrArg T.negEnd h1.symm)
        rw [heq_pt, hneg_j₀ hlt]
      · by_cases hi1 : (⟨i.val + 1, hi⟩ : Fin k) = i₀
        · have h0 : 0 < i₀.val := by have := congrArg Fin.val hi1; dsimp at this; omega
          have hival : i.val = i₀.val - 1 := by have := congrArg Fin.val hi1; dsimp at this; omega
          have hne : T.main i ≠ c₀ := fun h => hi0 (T.main_injective h)
          dsimp only [mapPre, AN.FloerCylinderTree.posPoint, AN.FloerCylinderTree.negPoint]
          rw [dif_neg hne, dif_pos (by simp [c₀, hi1]), hatt'_mk]
          have heq_pt : (eBr ⟨T.main i, hne⟩, T.posEnd i) =
              T'.posPoint ⟨i₀.val - 1, by omega⟩ := by
            have h1 : embK ⟨i₀.val - 1, by omega⟩ = i := by
              rw [hembK_lt (i₀.val - 1) (by omega)]; apply Fin.ext; dsimp; omega
            rw [hT'_pos]
            exact Prod.ext (congrArg eBr (Subtype.ext (congrArg T.main h1.symm)))
              (congrArg T.posEnd h1.symm)
          rw [heq_pt, hpos_j₀ h0]
        · have hne0 : T.main i ≠ c₀ := fun h => hi0 (T.main_injective h)
          have hne1 : T.main ⟨i.val + 1, hi⟩ ≠ c₀ := fun h => hi1 (T.main_injective h)
          dsimp only [mapPre, AN.FloerCylinderTree.posPoint, AN.FloerCylinderTree.negPoint]
          rw [dif_neg hne0, dif_neg hne1]
          by_cases hlt : i.val + 1 < i₀.val
          · have h0 : embK ⟨i.val, by omega⟩ = i := by
              rw [hembK_lt i.val (by omega)]
            have h1 : embK ⟨i.val + 1, by omega⟩ = ⟨i.val + 1, hi⟩ := by
              rw [hembK_lt (i.val + 1) hlt]
            have hp0 : (eBr ⟨T.main i, hne0⟩, T.posEnd i) = T'.posPoint ⟨i.val, by omega⟩ := by
              rw [hT'_pos]
              exact Prod.ext (congrArg eBr (Subtype.ext (congrArg T.main h0.symm)))
                (congrArg T.posEnd h0.symm)
            have hp1 : (eBr ⟨T.main ⟨i.val + 1, hi⟩, hne1⟩, T.negEnd ⟨i.val + 1, hi⟩) =
                T'.negPoint ⟨i.val + 1, by omega⟩ := by
              rw [hT'_neg]
              exact Prod.ext (congrArg eBr (Subtype.ext (congrArg T.main h1.symm)))
                (congrArg T.negEnd h1.symm)
            exact (congrArg T'.curveMk hp0).trans
              ((T'.curveMk_posPoint_eq_negPoint ⟨i.val, by omega⟩ (by dsimp; omega)).trans
                (congrArg T'.curveMk hp1).symm)
          · have hgt : i₀.val < i.val := by
              have hne_a : i.val ≠ i₀.val := fun h => hi0 (Fin.ext h)
              have hne_b : i.val + 1 ≠ i₀.val := fun h => hi1 (Fin.ext h)
              omega
            have h0 : embK ⟨i.val - 1, by omega⟩ = i := by
              rw [hembK_ge (i.val - 1) (by omega) (by omega)]
              apply Fin.ext; dsimp; omega
            have h1 : embK ⟨i.val, by omega⟩ = ⟨i.val + 1, hi⟩ := by
              rw [hembK_ge i.val (by omega) (by omega)]
            have hp0 : (eBr ⟨T.main i, hne0⟩, T.posEnd i) = T'.posPoint ⟨i.val - 1, by omega⟩ := by
              rw [hT'_pos]
              exact Prod.ext (congrArg eBr (Subtype.ext (congrArg T.main h0.symm)))
                (congrArg T.posEnd h0.symm)
            have hp1 : (eBr ⟨T.main ⟨i.val + 1, hi⟩, hne1⟩, T.negEnd ⟨i.val + 1, hi⟩) =
                T'.negPoint ⟨(⟨i.val - 1, by omega⟩ : Fin k').val + 1, by dsimp; omega⟩ := by
              have heq_idx : (⟨(⟨i.val - 1, by omega⟩ : Fin k').val + 1, by dsimp; omega⟩ : Fin k') =
                  ⟨i.val, by omega⟩ := by apply Fin.ext; dsimp; omega
              rw [heq_idx, hT'_neg]
              exact Prod.ext (congrArg eBr (Subtype.ext (congrArg T.main h1.symm)))
                (congrArg T.negEnd h1.symm)
            exact (congrArg T'.curveMk hp0).trans
              ((T'.curveMk_posPoint_eq_negPoint ⟨i.val - 1, by omega⟩ (by dsimp; omega)).trans
                (congrArg T'.curveMk hp1).symm)
  let p_tree : T.Curve → T'.Curve :=
    Quotient.lift (fun q : T.Preimage => T'.curveMk (mapPre q)) (by
      intro p q h
      have hgen : Relation.EqvGen T.GlueRel p q := h
      clear h
      induction hgen with
      | rel a b hab => exact hmapPre_glue a b hab
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2)
  have hp_cont : Continuous p_tree := by
    refine continuous_quot_lift _ ?_
    have hmapPre_cont : Continuous mapPre := by
      rw [continuous_iff_continuousAt]
      intro q
      have hU : IsOpen ({q.1} ×ˢ (Set.univ : Set AN.RiemannSphere)) :=
        (isOpen_discrete _).prod isOpen_univ
      by_cases hq : q.1 = c₀
      · have hev : mapPre =ᶠ[𝓝 q] fun _ => att' := by
          filter_upwards [hU.mem_nhds ⟨rfl, trivial⟩] with r hr
          simp only [mapPre, dif_pos (hr.1.trans hq)]
        exact continuousAt_const.congr hev.symm
      · have hev : mapPre =ᶠ[𝓝 q] fun r => (eBr ⟨q.1, hq⟩, r.2) := by
          filter_upwards [hU.mem_nhds ⟨rfl, trivial⟩] with r hr
          have hr1 : r.1 = q.1 := hr.1
          have hrne : r.1 ≠ c₀ := hr1.symm ▸ hq
          simp only [mapPre, dif_neg hrne]
          congr 2; exact Subtype.ext hr1
        exact (continuous_const.prod_mk continuous_snd).continuousAt.congr hev.symm
    exact continuous_quot_mk.comp hmapPre_cont
  have hp_comm : ∀ (c : T.Branch) (hc : c ≠ c₀) (z : AN.RiemannSphere),
      p_tree (T.curveMk (c, z)) = T'.curveMk (eBr ⟨c, hc⟩, z) := fun c hc z => by
    change T'.curveMk (mapPre (c, z)) = _
    simp only [mapPre, dif_neg hc]
  -- Helper: any `q : T.Preimage` with `q.1 ≠ c₀` whose `mapPre q` has `T'.curveMk (mapPre q) = T'.markPoint j₀`
  -- has `T.curveMk q ∈ T.curveMk '' {r | r.1 = c₀}`.
  have hpre_at_j₀ : ∀ (q : T.Preimage) (hq : q.1 ≠ c₀),
      T'.curveMk (eBr ⟨q.1, hq⟩, q.2) = T'.markPoint j₀ →
      T.curveMk q ∈ T.curveMk '' {r : T.Preimage | r.1 = c₀} := by
    intro q hq hmk
    rw [← hatt'_mk, curveMk_eq_iff] at hmk
    rcases hmk with heq | hrel | hrel
    · dsimp only [att'] at heq
      split_ifs at heq with hlt
      · rw [hT'_neg] at heq
        have h12 := Prod.mk.inj heq
        have hbr : q.1 = T.main (embK ⟨i₀.val, hlt⟩) :=
          congrArg Subtype.val (eBr.injective h12.1)
        have h1 : embK ⟨i₀.val, hlt⟩ = ⟨i₀.val + 1, by omega⟩ := hembK_ge i₀.val le_rfl hlt
        have hqeq : q = T.negPoint ⟨i₀.val + 1, by omega⟩ :=
          Prod.ext (hbr.trans (congrArg T.main h1)) (h12.2.trans (congrArg T.negEnd h1))
        refine ⟨T.posPoint i₀, rfl, ?_⟩
        rw [hqeq]; exact T.curveMk_posPoint_eq_negPoint i₀ (by omega)
      · have hlast : i₀.val = k' := by omega
        rw [hT'_pos] at heq
        have h12 := Prod.mk.inj heq
        have hbr : q.1 = T.main (embK ⟨k' - 1, by omega⟩) :=
          congrArg Subtype.val (eBr.injective h12.1)
        have h1 : embK ⟨k' - 1, by omega⟩ = ⟨k' - 1, by omega⟩ :=
          hembK_lt (k' - 1) (by omega)
        have hqeq : q = T.posPoint ⟨k' - 1, by omega⟩ :=
          Prod.ext (hbr.trans (congrArg T.main h1)) (h12.2.trans (congrArg T.posEnd h1))
        refine ⟨T.negPoint i₀, rfl, ?_⟩
        have h2 := T.curveMk_posPoint_eq_negPoint ⟨k' - 1, by omega⟩ (by dsimp; omega)
        have h3 : (⟨(⟨k' - 1, by omega⟩ : Fin k).val + 1, by dsimp; omega⟩ : Fin k) = i₀ := by
          apply Fin.ext; dsimp; omega
        exact (congrArg (fun idx => T.curveMk (T.negPoint idx)) h3.symm).trans (h2.symm.trans (congrArg T.curveMk hqeq.symm))
    · rcases hrel with ⟨nd, _, h1⟩ | ⟨j, hj, hp', hn'⟩
      · exfalso
        dsimp only [att'] at h1
        split_ifs at h1 with hlt
        · exact (T'.ends_ne_bubbleNode ⟨i₀.val, hlt⟩ nd 1).1 h1
        · exact (T'.ends_ne_bubbleNode ⟨k' - 1, by omega⟩ nd 1).2 h1
      · dsimp only [att'] at hn'
        split_ifs at hn' with hlt
        · have hj1 : j.val + 1 = i₀.val := by
            have := T'.main_injective (congrArg Prod.fst hn')
            exact (congrArg Fin.val this).symm
          rw [hT'_pos] at hp'
          have h12 := Prod.mk.inj hp'
          have hbr : q.1 = T.main (embK j) :=
            congrArg Subtype.val (eBr.injective h12.1)
          have h1 : embK j = ⟨j.val, by omega⟩ := hembK_lt j.val (by omega)
          have hqeq : q = T.posPoint ⟨j.val, by omega⟩ :=
            Prod.ext (hbr.trans (congrArg T.main h1)) (h12.2.trans (congrArg T.posEnd h1))
          refine ⟨T.negPoint i₀, rfl, ?_⟩
          have h2 := T.curveMk_posPoint_eq_negPoint ⟨j.val, by omega⟩ (by dsimp; omega)
          have h3 : (⟨(⟨j.val, by omega⟩ : Fin k).val + 1, by dsimp; omega⟩ : Fin k) = i₀ := by
            apply Fin.ext; dsimp; omega
          exact (congrArg (fun idx => T.curveMk (T.negPoint idx)) h3.symm).trans (h2.symm.trans (congrArg T.curveMk hqeq.symm))
        · exfalso
          have hbr := T'.main_injective (congrArg Prod.fst hn')
          have hsnd := congrArg Prod.snd hn'
          dsimp only [AN.FloerCylinderTree.negPoint, AN.FloerCylinderTree.posPoint] at hsnd
          rw [hbr] at hsnd
          exact T'.negEnd_ne_posEnd _ hsnd.symm
    · rcases hrel with ⟨nd, h0, _⟩ | ⟨j, hj, hp', _⟩
      · exfalso
        dsimp only [att'] at h0
        split_ifs at h0 with hlt
        · exact (T'.ends_ne_bubbleNode ⟨i₀.val, hlt⟩ nd 0).1 h0
        · exact (T'.ends_ne_bubbleNode ⟨k' - 1, by omega⟩ nd 0).2 h0
      · exfalso
        dsimp only [att'] at hp'
        split_ifs at hp' with hlt
        · have hbr := T'.main_injective (congrArg Prod.fst hp')
          have hsnd := congrArg Prod.snd hp'
          dsimp only [AN.FloerCylinderTree.negPoint, AN.FloerCylinderTree.posPoint] at hsnd
          rw [hbr] at hsnd
          exact T'.negEnd_ne_posEnd _ hsnd
        · have hbr := congrArg Fin.val (T'.main_injective (congrArg Prod.fst hp'))
          dsimp at hbr; omega
  -- Fibre characterization of `p_tree`.
  have hp_fib : ∀ x y : T.Curve, p_tree x = p_tree y ↔
      x = y ∨ (x ∈ T.curveMk '' {q : T.Preimage | q.1 = c₀} ∧
               y ∈ T.curveMk '' {q : T.Preimage | q.1 = c₀}) := by
    intro x y
    constructor
    · intro hxy
      obtain ⟨p, rfl⟩ := Quotient.exists_rep x
      obtain ⟨q, rfl⟩ := Quotient.exists_rep y
      change T'.curveMk (mapPre p) = T'.curveMk (mapPre q) at hxy
      by_cases hp : p.1 = c₀
      · by_cases hq : q.1 = c₀
        · exact Or.inr ⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩⟩
        · dsimp only [mapPre] at hxy
          rw [dif_pos hp, dif_neg hq, hatt'_mk] at hxy
          exact Or.inr ⟨⟨p, hp, rfl⟩, hpre_at_j₀ q hq hxy.symm⟩
      · by_cases hq : q.1 = c₀
        · dsimp only [mapPre] at hxy
          rw [dif_neg hp, dif_pos hq, hatt'_mk] at hxy
          exact Or.inr ⟨hpre_at_j₀ p hp hxy, ⟨q, hq, rfl⟩⟩
        · dsimp only [mapPre] at hxy
          rw [dif_neg hp, dif_neg hq, curveMk_eq_iff] at hxy
          rcases hxy with heq | hrel | hrel
          · left; congr 1
            have h12 := Prod.mk.inj heq
            exact Prod.ext (congrArg Subtype.val (eBr.injective h12.1)) h12.2
          · rcases hrel with ⟨nd, hp0, hq1⟩ | ⟨j, hj, hp', hq'⟩
            · left
              rw [hT'_bubble] at hp0 hq1
              have hp0' := Prod.mk.inj hp0; have hq1' := Prod.mk.inj hq1
              have hp_eq : p = T.bubbleNode nd 0 :=
                Prod.ext (congrArg Subtype.val (eBr.injective hp0'.1)) hp0'.2
              have hq_eq : q = T.bubbleNode nd 1 :=
                Prod.ext (congrArg Subtype.val (eBr.injective hq1'.1)) hq1'.2
              rw [hp_eq, hq_eq]; exact (T.curveMk_bubbleNode nd 1).symm
            · rw [hT'_pos] at hp'; rw [hT'_neg] at hq'
              have hp12 := Prod.mk.inj hp'; have hq12 := Prod.mk.inj hq'
              have hp_eq : p = T.posPoint (embK j) :=
                Prod.ext (congrArg Subtype.val (eBr.injective hp12.1)) hp12.2
              have hq_eq : q = T.negPoint (embK ⟨j.val + 1, hj⟩) :=
                Prod.ext (congrArg Subtype.val (eBr.injective hq12.1)) hq12.2
              by_cases hgap : j.val + 1 = i₀.val
              · right
                have h0 : embK j = ⟨j.val, by omega⟩ := hembK_lt j.val (by omega)
                have h1 : embK ⟨j.val + 1, hj⟩ = ⟨i₀.val + 1, by omega⟩ :=
                  (hembK_ge (j.val + 1) (by omega) hj).trans (Fin.ext (by dsimp; omega))
                refine ⟨⟨T.negPoint i₀, rfl, ?_⟩, ⟨T.posPoint i₀, rfl, ?_⟩⟩
                · have h2 := T.curveMk_posPoint_eq_negPoint ⟨j.val, by omega⟩ (by dsimp; omega)
                  have h3 : (⟨(⟨j.val, by omega⟩ : Fin k).val + 1, by dsimp; omega⟩ : Fin k) = i₀ := by
                    apply Fin.ext; dsimp; omega
                  exact (congrArg (fun idx => T.curveMk (T.negPoint idx)) h3.symm).trans
                    (h2.symm.trans ((congrArg (fun idx => T.curveMk (T.posPoint idx)) h0.symm).trans
                      (congrArg T.curveMk hp_eq.symm)))
                · exact (T.curveMk_posPoint_eq_negPoint i₀ (by omega)).trans
                    ((congrArg (fun idx => T.curveMk (T.negPoint idx)) h1.symm).trans
                      (congrArg T.curveMk hq_eq.symm))
              · left
                have hstep : (embK ⟨j.val + 1, hj⟩).val = (embK j).val + 1 := by
                  rw [hembK_val, hembK_val]; dsimp; split_ifs <;> omega
                have h2 := T.curveMk_posPoint_eq_negPoint (embK j) (by omega)
                have h3 : (⟨(embK j).val + 1, by omega⟩ : Fin k) = embK ⟨j.val + 1, hj⟩ :=
                  Fin.ext hstep.symm
                rw [hp_eq, hq_eq, ← h3]; exact h2
          · rcases hrel with ⟨nd, hq0, hp1⟩ | ⟨j, hj, hq', hp'⟩
            · left
              rw [hT'_bubble] at hq0 hp1
              have hq0' := Prod.mk.inj hq0; have hp1' := Prod.mk.inj hp1
              have hq_eq : q = T.bubbleNode nd 0 :=
                Prod.ext (congrArg Subtype.val (eBr.injective hq0'.1)) hq0'.2
              have hp_eq : p = T.bubbleNode nd 1 :=
                Prod.ext (congrArg Subtype.val (eBr.injective hp1'.1)) hp1'.2
              rw [hp_eq, hq_eq]; exact T.curveMk_bubbleNode nd 1
            · rw [hT'_pos] at hq'; rw [hT'_neg] at hp'
              have hq12 := Prod.mk.inj hq'; have hp12 := Prod.mk.inj hp'
              have hq_eq : q = T.posPoint (embK j) :=
                Prod.ext (congrArg Subtype.val (eBr.injective hq12.1)) hq12.2
              have hp_eq : p = T.negPoint (embK ⟨j.val + 1, hj⟩) :=
                Prod.ext (congrArg Subtype.val (eBr.injective hp12.1)) hp12.2
              by_cases hgap : j.val + 1 = i₀.val
              · right
                have h0 : embK j = ⟨j.val, by omega⟩ := hembK_lt j.val (by omega)
                have h1 : embK ⟨j.val + 1, hj⟩ = ⟨i₀.val + 1, by omega⟩ :=
                  (hembK_ge (j.val + 1) (by omega) hj).trans (Fin.ext (by dsimp; omega))
                refine ⟨⟨T.posPoint i₀, rfl, ?_⟩, ⟨T.negPoint i₀, rfl, ?_⟩⟩
                · exact (T.curveMk_posPoint_eq_negPoint i₀ (by omega)).trans
                    ((congrArg (fun idx => T.curveMk (T.negPoint idx)) h1.symm).trans
                      (congrArg T.curveMk hp_eq.symm))
                · have h2 := T.curveMk_posPoint_eq_negPoint ⟨j.val, by omega⟩ (by dsimp; omega)
                  have h3 : (⟨(⟨j.val, by omega⟩ : Fin k).val + 1, by dsimp; omega⟩ : Fin k) = i₀ := by
                    apply Fin.ext; dsimp; omega
                  exact (congrArg (fun idx => T.curveMk (T.negPoint idx)) h3.symm).trans
                    (h2.symm.trans ((congrArg (fun idx => T.curveMk (T.posPoint idx)) h0.symm).trans
                      (congrArg T.curveMk hq_eq.symm)))
              · left
                have hstep : (embK ⟨j.val + 1, hj⟩).val = (embK j).val + 1 := by
                  rw [hembK_val, hembK_val]; dsimp; split_ifs <;> omega
                have h2 := T.curveMk_posPoint_eq_negPoint (embK j) (by omega)
                have h3 : (⟨(embK j).val + 1, by omega⟩ : Fin k) = embK ⟨j.val + 1, hj⟩ :=
                  Fin.ext hstep.symm
                rw [hp_eq, hq_eq, ← h3]; exact h2.symm
    · rintro (rfl | ⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩⟩)
      · rfl
      · change T'.curveMk (mapPre p) = T'.curveMk (mapPre q)
        dsimp only [mapPre]
        rw [dif_pos (show p.1 = c₀ from hp), dif_pos (show q.1 = c₀ from hq)]
  have hp_mark_zero : p_tree (T.markPoint 0) = T'.markPoint 0 := by
    by_cases hi0 : i₀.val = 0
    · have hj0 : j₀ = 0 := Fin.ext hi0
      have h0 : (0 : Fin (k + 1)) = i₀.castSucc := Fin.ext hi0.symm
      rw [h0, ← curveMk_negPoint_eq_markPoint T i₀, ← hj0]
      change T'.curveMk (mapPre (T.negPoint i₀)) = T'.markPoint j₀
      dsimp only [mapPre, AN.FloerCylinderTree.negPoint]
      rw [dif_pos rfl, hatt'_mk]
    · have hne : T.main ⟨0, by omega⟩ ≠ c₀ := fun h => hi0 (congrArg Fin.val (T.main_injective h)).symm
      have h1 : embK ⟨0, hk'_pos⟩ = ⟨0, by omega⟩ := hembK_lt 0 (by omega)
      unfold AN.FloerCylinderTree.markPoint
      rw [dif_pos (by show 0 < k; omega), dif_pos (by show 0 < k'; omega)]
      dsimp only [Fin.val_zero]
      have hpt : (eBr ⟨T.main ⟨0, by omega⟩, hne⟩, T.negEnd ⟨0, by omega⟩) =
          T'.negPoint ⟨0, hk'_pos⟩ :=
        (Prod.ext (congrArg eBr (Subtype.ext (congrArg T.main h1.symm)))
          (congrArg T.negEnd h1.symm)).trans (hT'_neg ⟨0, hk'_pos⟩).symm
      exact (hp_comm _ hne _).trans (congrArg T'.curveMk hpt)
  have hp_mark_last : p_tree (T.markPoint (Fin.last k)) = T'.markPoint (Fin.last k') := by
    by_cases hlast : i₀.val = k'
    · have hj0 : j₀ = Fin.last k' := Fin.ext hlast
      have h1 : Fin.last k = i₀.succ := by apply Fin.ext; dsimp [Fin.last]; omega
      rw [h1, ← curveMk_posPoint_eq_markPoint T i₀, ← hj0]
      change T'.curveMk (mapPre (T.posPoint i₀)) = T'.markPoint j₀
      dsimp only [mapPre, AN.FloerCylinderTree.posPoint]
      rw [dif_pos rfl, hatt'_mk]
    · have hne : T.main ⟨k - 1, by omega⟩ ≠ c₀ := fun h => by
        have := congrArg Fin.val (T.main_injective h); dsimp at this; omega
      have h1 : embK ⟨k' - 1, by omega⟩ = ⟨k - 1, by omega⟩ := by
        rw [hembK_ge (k' - 1) (by omega) (by omega)]; apply Fin.ext; dsimp; omega
      unfold AN.FloerCylinderTree.markPoint
      rw [dif_neg (by show ¬ k < k; omega), dif_neg (by show ¬ k' < k'; omega)]
      have hpt : (eBr ⟨T.main ⟨k - 1, by omega⟩, hne⟩, T.posEnd ⟨k - 1, by omega⟩) =
          T'.posPoint ⟨k' - 1, by omega⟩ :=
        (Prod.ext (congrArg eBr (Subtype.ext (congrArg T.main h1.symm)))
          (congrArg T.posEnd h1.symm)).trans (hT'_pos ⟨k' - 1, by omega⟩).symm
      exact (hp_comm _ hne _).trans (congrArg T'.curveMk hpt)
  have hp_c0 : ∀ (q : T.Preimage), q.1 = c₀ → p_tree (T.curveMk q) = T'.markPoint j₀ := by
    intro q hqc
    change T'.curveMk (mapPre q) = T'.markPoint j₀
    simp only [mapPre, dif_pos hqc, hatt'_mk]
  exact ⟨p_tree, hp_cont, hp_comm, hp_c0, hp_fib, hp_mark_zero, hp_mark_last⟩

omit [FiniteDimensional ℝ E] in
/-- Contract one trivial piece `i₀` (with `2 ≤ st.k`, constant Morse vertices, `s`-independent
`mainCylinderMap`, and no bubble branches) to a trajectory of length `st.k - 1`, preserving the
no-unstable-constant-bubble invariant. -/
theorem contractOneTrivialPiece {k₀ : ℕ} {b₀ : FloerTrajectory σ γm γp k₀}
    {P₀ : FloerCurvePresentation b₀.tree}
    (hTP : TreePresentationAll)
    (st : ContractionState b₀ P₀)
    (hk2 : 2 ≤ st.k)
    (i₀ : Fin st.k)
    (hv : st.traj.line.vertex i₀.castSucc = st.traj.line.vertex i₀.succ)
    (hs : ∀ t s₁ s₂,
      st.traj.tree.mainCylinderMap st.traj.building.map i₀ (t, s₁) =
        st.traj.tree.mainCylinderMap st.traj.building.map i₀ (t, s₂))
    (hnobub : ∀ c : st.traj.tree.Branch, st.traj.tree.pieceOf c = i₀ → c = st.traj.tree.main i₀)
    (hno_uns_bub : ∀ (c : st.traj.tree.Branch), c ≠ st.traj.tree.main (st.traj.tree.pieceOf c) →
      (incidentNodes st.traj.tree c).card ≤ 2 →
      ∃ x y : AN.RiemannSphere,
        st.traj.building.map (st.traj.tree.pieceOf c) c x ≠
          st.traj.building.map (st.traj.tree.pieceOf c) c y) :
    ∃ st' : ContractionState b₀ P₀,
      st'.k < st.k ∧
      ∀ (c : st'.traj.tree.Branch), c ≠ st'.traj.tree.main (st'.traj.tree.pieceOf c) →
        (incidentNodes st'.traj.tree c).card ≤ 2 →
        ∃ x y : AN.RiemannSphere,
          st'.traj.building.map (st'.traj.tree.pieceOf c) c x ≠
            st'.traj.building.map (st'.traj.tree.pieceOf c) c y := by
  classical
  -- Unpack `st.k = k' + 1` with `1 ≤ k'`.
  obtain ⟨k', hk'⟩ : ∃ k', st.k = k' + 1 := ⟨st.k - 1, by omega⟩
  have hk'_pos : 1 ≤ k' := by omega
  let T := st.traj.tree
  let c₀ : T.Branch := T.main i₀
  have hpiece_iff : ∀ c : T.Branch, T.pieceOf c = i₀ ↔ c = c₀ :=
    fun c => ⟨hnobub c, fun h => h ▸ T.main_piece i₀⟩
  have hno_nd : ∀ nd : Fin T.nBubble, ∀ s : Fin 2, (T.bubbleNode nd s).1 ≠ c₀ := by
    intro nd s h
    have hp0 : T.pieceOf (T.bubbleNode nd 0).1 = i₀ := by
      fin_cases s
      · exact (congrArg T.pieceOf h).trans (T.main_piece i₀)
      · exact (T.bubbleNode_piece nd).trans ((congrArg T.pieceOf h).trans (T.main_piece i₀))
    have hp1 : T.pieceOf (T.bubbleNode nd 1).1 = i₀ := (T.bubbleNode_piece nd).symm.trans hp0
    exact bubbleNode_sides_ne T nd ((hnobub _ hp0).trans (hnobub _ hp1).symm)
  -- Orbit & main-cylinder constancy on piece `i₀`.
  obtain ⟨hmain_eq_orbit, horbit_eq⟩ := orbit_eq_of_trivial_piece st.traj i₀ hv hs
    (fun c hci hcm => absurd (hnobub c hci) hcm)
  -- Piece embedding `embK : Fin k' ↪o Fin st.k` skipping `i₀`.
  let i₀' : Fin (k' + 1) := finCongr hk' i₀
  let embK : Fin k' ↪ Fin st.k :=
    { toFun := fun j => finCongr hk'.symm (i₀'.succAbove j)
      inj' := fun j₁ j₂ h => Fin.succAbove_right_injective ((finCongr hk'.symm).injective h) }
  have hembK_val : ∀ j : Fin k', (embK j).val = if j.val < i₀.val then j.val else j.val + 1 := by
    intro j
    dsimp only [embK, Function.Embedding.coeFn_mk, finCongr, i₀', Fin.succAbove]
    split_ifs with h1 h2 h2 <;> simp_all [Fin.lt_def]
  have hembK_ne : ∀ j : Fin k', embK j ≠ i₀ := by
    intro j h
    have hval := congrArg Fin.val h
    rw [hembK_val] at hval
    split_ifs at hval <;> omega
  have hembK_surj : ∀ i : Fin st.k, i ≠ i₀ → ∃ j : Fin k', embK j = i := by
    intro i hi
    have hi' : finCongr hk' i ≠ i₀' := fun h => hi ((finCongr hk').injective h)
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi'
    refine ⟨j, ?_⟩
    dsimp only [embK, Function.Embedding.coeFn_mk]
    rw [hj]
    exact (finCongr hk').symm_apply_apply i
  -- Vertex embedding `embV : Fin (k' + 1) → Fin (st.k + 1)` skipping `i₀.succ`.
  let embV : Fin (k' + 1) → Fin (st.k + 1) := fun j =>
    if h : j.val ≤ i₀.val then ⟨j.val, by have := j.isLt; omega⟩ else ⟨j.val + 1, by have := j.isLt; omega⟩
  have hembV_mono : Monotone embV := by
    intro a b hab
    change (embV a).val ≤ (embV b).val
    have ha := a.isLt; have hb := b.isLt
    have hle : a.val ≤ b.val := hab
    dsimp only [embV]; split_ifs <;> dsimp <;> omega
  have hembV_zero : embV 0 = 0 := by
    apply Fin.ext
    change (if h : (0 : ℕ) ≤ i₀.val then (⟨0, _⟩ : Fin (st.k + 1)) else _).val = 0
    rw [dif_pos (Nat.zero_le _)]
  have hembV_castSucc_vertex : ∀ j : Fin k',
      st.traj.line.vertex (embV j.castSucc) = st.traj.line.vertex (embK j).castSucc := by
    intro j
    have hj := j.isLt; have hi := i₀.isLt
    by_cases hlt : j.val < i₀.val
    · have heq : embV j.castSucc = (embK j).castSucc := by
        apply Fin.ext; dsimp only [embV]; rw [dif_pos (by dsimp; omega)]
        simp [hembK_val, hlt]
      rw [heq]
    · by_cases heq_i : j.val = i₀.val
      · have h1 : embV j.castSucc = i₀.castSucc := by
          apply Fin.ext; dsimp only [embV]; rw [dif_pos (by dsimp; omega)]; exact heq_i
        have h2 : (embK j).castSucc = i₀.succ := by
          apply Fin.ext; simp [hembK_val, hlt, heq_i]
        rw [h1, h2, hv]
      · have heq : embV j.castSucc = (embK j).castSucc := by
          apply Fin.ext; dsimp only [embV]; rw [dif_neg (by dsimp; omega)]
          simp [hembK_val, hlt]
        rw [heq]
  have hembV_succ_vertex : ∀ j : Fin k',
      st.traj.line.vertex (embV j.succ) = st.traj.line.vertex (embK j).succ := by
    intro j
    have heq : embV j.succ = (embK j).succ := by
      apply Fin.ext
      dsimp only [embV]
      by_cases hlt : j.val < i₀.val
      · rw [dif_pos (by dsimp; omega)]; simp [hembK_val, hlt]
      · rw [dif_neg (by dsimp; omega)]; simp [hembK_val, hlt]
    rw [heq]
  have hembV_last_vertex :
      st.traj.line.vertex (embV (Fin.last k')) = Fin.last n := by
    have hi := i₀.isLt
    by_cases hlast : i₀.val = k'
    · have h1 : embV (Fin.last k') = i₀.castSucc := by
        apply Fin.ext; dsimp only [embV, Fin.last]; rw [dif_pos (by omega)]; exact hlast.symm
      have h2 : i₀.succ = Fin.last st.k := by
        apply Fin.ext; dsimp [Fin.last]; omega
      rw [h1, hv, h2, st.traj.line.last]
    · have h1 : embV (Fin.last k') = Fin.last st.k := by
        apply Fin.ext; dsimp only [embV, Fin.last]; rw [dif_neg (by omega)]; dsimp; omega
      rw [h1, st.traj.line.last]
  have hembV_castSucc_orbit : ∀ j : Fin k',
      HEq (st.traj.building.orbit (embV j.castSucc))
        (st.traj.building.orbit (embK j).castSucc) := by
    intro j
    have hj := j.isLt; have hi := i₀.isLt
    by_cases hlt : j.val < i₀.val
    · have heq : embV j.castSucc = (embK j).castSucc := by
        apply Fin.ext; dsimp only [embV]; rw [dif_pos (by dsimp; omega)]; simp [hembK_val, hlt]
      rw [heq]
    · by_cases heq_i : j.val = i₀.val
      · have h1 : embV j.castSucc = i₀.castSucc := by
          apply Fin.ext; dsimp only [embV]; rw [dif_pos (by dsimp; omega)]; exact heq_i
        have h2 : (embK j).castSucc = i₀.succ := by
          apply Fin.ext; simp [hembK_val, hlt, heq_i]
        rw [h1, h2, ← horbit_eq]
        exact (cast_heq _ _).symm
      · have heq : embV j.castSucc = (embK j).castSucc := by
          apply Fin.ext; dsimp only [embV]; rw [dif_neg (by dsimp; omega)]; simp [hembK_val, hlt]
        rw [heq]
  have hembV_succ_orbit : ∀ j : Fin k',
      HEq (st.traj.building.orbit (embV j.succ))
        (st.traj.building.orbit (embK j).succ) := by
    intro j
    have heq : embV j.succ = (embK j).succ := by
      apply Fin.ext; dsimp only [embV]
      by_cases hlt : j.val < i₀.val
      · rw [dif_pos (by dsimp; omega)]; simp [hembK_val, hlt]
      · rw [dif_neg (by dsimp; omega)]; simp [hembK_val, hlt]
    rw [heq]
  -- Construct `T' : AN.FloerCylinderTree k'` via opaque top-level `eraseTrivialPieceTree`.
  let nB' : ℕ := Fintype.card {c : T.Branch // c ≠ c₀}
  let eBr : {c : T.Branch // c ≠ c₀} ≃ Fin nB' := Fintype.equivFin _
  let T' : AN.FloerCylinderTree k' :=
    eraseTrivialPieceTree T hk'_pos i₀ embK hembK_ne hembK_surj hpiece_iff hno_nd eBr
  have hT'_piece : ∀ c' : T'.Branch, embK (T'.pieceOf c') = T.pieceOf (eBr.symm c').1 := fun c' =>
    (hembK_surj (T.pieceOf (eBr.symm c').1) (mt (hpiece_iff _).mp (eBr.symm c').2)).choose_spec
  have hT'_main : ∀ j : Fin k',
      T'.main j = eBr ⟨T.main (embK j), fun h => hembK_ne j (T.main_injective h)⟩ := fun _ => rfl
  have hT'_negEnd : ∀ j : Fin k', T'.negEnd j = T.negEnd (embK j) := fun _ => rfl
  have hT'_posEnd : ∀ j : Fin k', T'.posEnd j = T.posEnd (embK j) := fun _ => rfl
  have hT'_main : ∀ j : Fin k',
      T'.main j = eBr ⟨T.main (embK j), fun h => hembK_ne j (T.main_injective h)⟩ := fun _ => rfl
  have hT'_negEnd : ∀ j : Fin k', T'.negEnd j = T.negEnd (embK j) := fun _ => rfl
  have hT'_posEnd : ∀ j : Fin k', T'.posEnd j = T.posEnd (embK j) := fun _ => rfl
  have hT'_bubble : ∀ (nd : Fin T'.nBubble) (s : Fin 2),
      T'.bubbleNode nd s = (eBr ⟨(T.bubbleNode nd s).1, hno_nd nd s⟩, (T.bubbleNode nd s).2) :=
    fun _ _ => rfl
  have hT'_cyl : ∀ (j : Fin k') (c' : T'.Branch) (x : AN.RiemannSphere),
      T'.cylinder j c' x = T.cylinder (embK j) (eBr.symm c').1 x := fun _ _ _ => rfl
  have hT'_neg : ∀ j : Fin k',
      T'.negPoint j = (eBr ⟨T.main (embK j), fun h => hembK_ne j (T.main_injective h)⟩, T.negEnd (embK j)) :=
    fun _ => rfl
  have hT'_pos : ∀ j : Fin k',
      T'.posPoint j = (eBr ⟨T.main (embK j), fun h => hembK_ne j (T.main_injective h)⟩, T.posEnd (embK j)) :=
    fun _ => rfl
  -- Construct `line' : AN.FloerMorsePath n k'`.
  let line' : AN.FloerMorsePath n k' := {
    positive := hk'_pos
    vertex := fun j => st.traj.line.vertex (embV j)
    first := by dsimp only; rw [hembV_zero]; exact st.traj.line.first
    last := hembV_last_vertex
    ordered := st.traj.line.ordered.comp hembV_mono
    line := fun j => st.traj.line.line (embK j)
    smooth := fun j => st.traj.line.smooth (embK j)
    flow := fun j => st.traj.line.flow (embK j)
    leftLimit := fun j => by dsimp only; rw [hembV_castSucc_vertex]; exact st.traj.line.leftLimit (embK j)
    rightLimit := fun j => by dsimp only; rw [hembV_succ_vertex]; exact st.traj.line.rightLimit (embK j)
  }
  -- Construct `building' : AN.FloerSmoothBuilding σ T' line' γm γp`.
  let map' : Fin k' → T'.Branch → AN.RiemannSphere → X :=
    fun j c' x => st.traj.building.map (embK j) (eBr.symm c').1 x
  have hdom_eq : ∀ (j : Fin k') (c' : T'.Branch),
      AN.cylinderDomain T'.main T'.negEnd T'.posEnd j c' =
        AN.cylinderDomain T.main T.negEnd T.posEnd (embK j) (eBr.symm c').1 := by
    intro j c'
    unfold AN.cylinderDomain
    have hiff : c' = T'.main j ↔ (eBr.symm c').1 = T.main (embK j) := by
      constructor
      · intro h; rw [h, hT'_main, Equiv.symm_apply_apply]
      · intro h; apply eBr.symm.injective; apply Subtype.ext; rw [hT'_main, Equiv.symm_apply_apply]; exact h
    by_cases h : c' = T'.main j
    · rw [if_pos h, if_pos (hiff.mp h), hT'_negEnd, hT'_posEnd]
    · rw [if_neg h, if_neg (mt hiff.mpr h)]
  have hmainCyl_eq : ∀ j : Fin k',
      T'.mainCylinderMap map' j = T.mainCylinderMap st.traj.building.map (embK j) := by
    intro j; funext q
    unfold AN.FloerCylinderTree.mainCylinderMap map'
    have h1 : (eBr.symm (T'.main j)).1 = T.main (embK j) := by
      rw [hT'_main, Equiv.symm_apply_apply]
    have hme : T'.mainEquiv j = T.mainEquiv (embK j) := by
      apply Equiv.ext
      rintro ⟨x, hx⟩
      change T'.cylinder j (T'.main j) x = T.cylinder (embK j) (T.main (embK j)) x
      rw [hT'_cyl, h1]
    rw [h1, hme]
    rfl
  let building' : AN.FloerSmoothBuilding σ T' line' γm γp := {
    orbit := fun j => st.traj.building.orbit (embV j)
    orbit_first := by
      have hheq : HEq (st.traj.building.orbit (embV 0)) (st.traj.building.orbit 0) := by
        rw [hembV_zero]
      have h1 : HEq (cast (congrArg σ.Orbit line'.first) (st.traj.building.orbit (embV 0)))
          (cast (congrArg σ.Orbit st.traj.line.first) (st.traj.building.orbit 0)) :=
        (cast_heq _ _).trans (hheq.trans (cast_heq _ _).symm)
      exact eq_of_heq (h1.trans (heq_of_eq st.traj.building.orbit_first))
    orbit_last := by
      have hheq : HEq (st.traj.building.orbit (embV (Fin.last k')))
          (st.traj.building.orbit (Fin.last st.k)) := by
        have hi := i₀.isLt
        by_cases hlast : i₀.val = k'
        · have h1 : embV (Fin.last k') = i₀.castSucc := by
            apply Fin.ext; dsimp only [embV, Fin.last]; rw [dif_pos (by omega)]; exact hlast.symm
          have h2 : i₀.succ = Fin.last st.k := by
            apply Fin.ext; dsimp [Fin.last]; omega
          rw [h1, ← h2, ← horbit_eq]
          exact (cast_heq _ _).symm
        · have h1 : embV (Fin.last k') = Fin.last st.k := by
            apply Fin.ext; dsimp only [embV, Fin.last]; rw [dif_neg (by omega)]; dsimp; omega
          rw [h1]
      have h1 : HEq (cast (congrArg σ.Orbit line'.last) (st.traj.building.orbit (embV (Fin.last k'))))
          (cast (congrArg σ.Orbit st.traj.line.last) (st.traj.building.orbit (Fin.last st.k))) :=
        (cast_heq _ _).trans (hheq.trans (cast_heq _ _).symm)
      exact eq_of_heq (h1.trans (heq_of_eq st.traj.building.orbit_last))
    map := map'
    map_smooth := fun j c' hc' => by
      rw [hdom_eq]
      exact st.traj.building.map_smooth (embK j) (eBr.symm c').1 (by rw [← hT'_piece, hc'])
    map_node := fun nd => by
      have hp0 : embK (T'.pieceOf (T'.bubbleNode nd 0).1) = T.pieceOf (T.bubbleNode nd 0).1 := by
        rw [hT'_piece, hT'_bubble, Equiv.symm_apply_apply]
      change st.traj.building.map (embK (T'.pieceOf (T'.bubbleNode nd 0).1))
        (eBr.symm (T'.bubbleNode nd 0).1).1 (T'.bubbleNode nd 0).2 =
        st.traj.building.map (embK (T'.pieceOf (T'.bubbleNode nd 0).1))
          (eBr.symm (T'.bubbleNode nd 1).1).1 (T'.bubbleNode nd 1).2
      rw [hp0, hT'_bubble, hT'_bubble, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact st.traj.building.map_node nd
    asymptotic_neg := fun j => by
      rw [hmainCyl_eq]
      have hloop := (orbit_props_of_heq (hembV_castSucc_vertex j) _ _ (hembV_castSucc_orbit j)).2.1
      rw [hloop]
      exact st.traj.building.asymptotic_neg (embK j)
    asymptotic_pos := fun j => by
      rw [hmainCyl_eq]
      have hloop := (orbit_props_of_heq (hembV_succ_vertex j) _ _ (hembV_succ_orbit j)).2.1
      rw [hloop]
      exact st.traj.building.asymptotic_pos (embK j)
    finite_energy := fun j => by
      have hfun : (fun q : ℝ × ℝ => T'.mainCylinderMap map' j ((q.1 : AN.AngleCircle), q.2)) =
          fun q : ℝ × ℝ => T.mainCylinderMap st.traj.building.map (embK j) ((q.1 : AN.AngleCircle), q.2) := by
        funext q; rw [hmainCyl_eq]
      rw [hfun]
      exact st.traj.building.finite_energy (embK j)
    homology := fun j D₀ D₁ hD₀ hD₁ => by
      have h0 := orbit_props_of_heq (hembV_castSucc_vertex j) _ _ (hembV_castSucc_orbit j)
      have h1 := orbit_props_of_heq (hembV_succ_vertex j) _ _ (hembV_succ_orbit j)
      have hpc : T'.pieceChain map'
            (st.traj.building.orbit (embV j.castSucc)).angleLoop
            (st.traj.building.orbit (embV j.succ)).angleLoop j =
          T.pieceChain st.traj.building.map
            (st.traj.building.orbit (embK j).castSucc).angleLoop
            (st.traj.building.orbit (embK j).succ).angleLoop (embK j) := by
        rw [h0.2.1, h1.2.1]
        exact pieceChain_eq_of_reindex_piece T T' st.traj.building.map map' _ _ j (embK j) c₀ eBr
          (hmainCyl_eq j)
          (fun c' => ⟨fun h => (hT'_piece c').symm.trans (congrArg embK h),
            fun h => embK.injective ((hT'_piece c').trans h)⟩)
          (fun c' => ⟨fun h => by
              rw [h, hT'_main]
              exact congrArg Subtype.val (eBr.symm_apply_apply _),
            fun h => eBr.symm.injective (Subtype.ext (by
              rw [hT'_main]
              exact h.trans (congrArg Subtype.val
                (eBr.symm_apply_apply ⟨T.main (embK j), fun hm => hembK_ne j (T.main_injective hm)⟩)).symm))⟩)
          (fun _ => rfl)
          (fun h => hembK_ne j (h.symm.trans (T.main_piece i₀)))
      rw [hpc]
      let D₀' : AN.FloerCap (st.traj.building.orbit (embK j).castSucc).loop := h0.1 ▸ D₀
      let D₁' : AN.FloerCap (st.traj.building.orbit (embK j).succ).loop := h1.1 ▸ D₁
      obtain ⟨hc0, ht0⟩ := floerCap_cast_props h0.1 D₀
      obtain ⟨hc1, ht1⟩ := floerCap_cast_props h1.1 D₁
      have hD₀' : D₀'.toClass = (st.traj.building.orbit (embK j).castSucc).cap :=
        eq_of_heq (ht0.trans ((heq_of_eq hD₀).trans h0.2.2))
      have hD₁' : D₁'.toClass = (st.traj.building.orbit (embK j).succ).cap :=
        eq_of_heq (ht1.trans ((heq_of_eq hD₁).trans h1.2.2))
      have hhom := st.traj.building.homology (embK j) D₀' D₁' hD₀' hD₁'
      rwa [hc0, hc1] at hhom
  }
  let traj' : FloerTrajectory σ γm γp k' := {
    tree := T'
    line := line'
    building := building'
    equation := fun j c' hc' x hx v => by
      rw [hdom_eq] at hx
      exact st.traj.equation (embK j) (eBr.symm c').1 (by rw [← hT'_piece, hc']) x hx v
  }
  -- `HasStableComponent` is preserved because piece `i₀` was trivial.
  have hStab' : HasStableComponent T' line' building'.map := by
    rcases st.hasStable with ⟨i, hlt⟩ | ⟨i, t, s₁, s₂, hne⟩ | ⟨i, c, hci, hcmain, x, y, hxy⟩
    · left
      have hine : i ≠ i₀ := fun h => ne_of_lt hlt (h ▸ hv)
      obtain ⟨j, rfl⟩ := hembK_surj i hine
      refine ⟨j, ?_⟩
      show st.traj.line.vertex (embV j.castSucc) < st.traj.line.vertex (embV j.succ)
      rw [hembV_castSucc_vertex, hembV_succ_vertex]
      exact hlt
    · right; left
      have hine : i ≠ i₀ := fun h => hne (h ▸ hs t s₁ s₂)
      obtain ⟨j, rfl⟩ := hembK_surj i hine
      refine ⟨j, t, s₁, s₂, ?_⟩
      change T'.mainCylinderMap map' j (t, s₁) ≠ T'.mainCylinderMap map' j (t, s₂)
      rw [hmainCyl_eq]; exact hne
    · right; right
      have hine : i ≠ i₀ := fun h => hcmain (hnobub c (h ▸ hci) ▸ h ▸ rfl)
      obtain ⟨j, rfl⟩ := hembK_surj i hine
      have hcne : c ≠ c₀ := fun h => hine (hci.symm.trans (h ▸ T.main_piece i₀))
      refine ⟨j, eBr ⟨c, hcne⟩,
        by apply embK.injective; rw [hT'_piece, Equiv.symm_apply_apply]; exact hci,
        fun h => hcmain (by
          have h' := congrArg (fun x => (eBr.symm x).1) h
          rw [hT'_main] at h'
          simp only [Equiv.symm_apply_apply] at h'
          exact h'), x, y, ?_⟩
      change st.traj.building.map (embK j) (eBr.symm (eBr ⟨c, hcne⟩)).1 x ≠
        st.traj.building.map (embK j) (eBr.symm (eBr ⟨c, hcne⟩)).1 y
      simpa using hxy
  let j₀ : Fin (k' + 1) := ⟨i₀.val, by omega⟩
  have hembK_lt : ∀ (m : ℕ) (hm : m < i₀.val), embK ⟨m, by omega⟩ = ⟨m, by omega⟩ := by
    intro m hm; apply Fin.ext; rw [hembK_val]; simp [hm]
  have hembK_ge : ∀ (m : ℕ) (hm : i₀.val ≤ m) (hmk : m < k'), embK ⟨m, hmk⟩ = ⟨m + 1, by omega⟩ := by
    intro m hm hmk; apply Fin.ext; rw [hembK_val]; simp [Nat.not_lt.mpr hm]
  obtain ⟨p_tree, hp_cont, hp_comm, hp_c0, hp_fib, hp_mark_zero, hp_mark_last⟩ :=
    eraseTrivialPiece_curve_map T hk' hk'_pos i₀ embK hembK_val hembK_ne hembK_surj
      hpiece_iff hno_nd eBr
  -- Mark-point compatibility (`hMarks`), giving `p_tree (T.markPoint 0) = T'.markPoint 0` and `last` as corollaries.
  have hMarks : ∀ j : Fin (st.k + 1), ∃ j' : Fin (k' + 1),
      p_tree (T.markPoint j) = T'.markPoint j' ∧
      traj'.line.vertex j' = st.traj.line.vertex j ∧
      HEq (traj'.building.orbit j') (st.traj.building.orbit j) := by
    intro j
    have hj_lt := j.isLt; have hi0_lt := i₀.isLt
    by_cases hlt : j.val < i₀.val
    · refine ⟨⟨j.val, by omega⟩, ?_, ?_, ?_⟩
      · have hne : T.main ⟨j.val, by omega⟩ ≠ c₀ := fun h => by
          have := congrArg Fin.val (T.main_injective h); dsimp at this; omega
        have h1 : embK ⟨j.val, by omega⟩ = ⟨j.val, by omega⟩ := hembK_lt j.val hlt
        unfold AN.FloerCylinderTree.markPoint
        rw [dif_pos (by omega), dif_pos (by dsimp; omega)]
        have hpt : (eBr ⟨T.main ⟨j.val, by omega⟩, hne⟩, T.negEnd ⟨j.val, by omega⟩) =
            T'.negPoint ⟨j.val, by omega⟩ :=
          (Prod.ext (congrArg eBr (Subtype.ext (congrArg T.main h1.symm)))
            (congrArg T.negEnd h1.symm)).trans (hT'_neg ⟨j.val, by omega⟩).symm
        exact (hp_comm _ hne _).trans (congrArg T'.curveMk hpt)
      · have heq : embV ⟨j.val, by omega⟩ = j := by
          apply Fin.ext; dsimp only [embV]; rw [dif_pos (by show j.val ≤ i₀.val; omega)]
        change st.traj.line.vertex (embV ⟨j.val, by omega⟩) = _; rw [heq]
      · have heq : embV ⟨j.val, by omega⟩ = j := by
          apply Fin.ext; dsimp only [embV]; rw [dif_pos (by show j.val ≤ i₀.val; omega)]
        change HEq (st.traj.building.orbit (embV ⟨j.val, by omega⟩)) _; rw [heq]
    · by_cases heq_j : j.val = i₀.val
      · refine ⟨j₀, ?_, ?_, ?_⟩
        · have hj_eq : j = i₀.castSucc := Fin.ext heq_j
          rw [hj_eq, ← curveMk_negPoint_eq_markPoint T i₀]
          exact hp_c0 (T.negPoint i₀) rfl
        · have heq : embV j₀ = j := by
            apply Fin.ext; dsimp only [embV, j₀]; rw [dif_pos (le_refl i₀.val)]; exact heq_j.symm
          change st.traj.line.vertex (embV j₀) = _; rw [heq]
        · have heq : embV j₀ = j := by
            apply Fin.ext; dsimp only [embV, j₀]; rw [dif_pos (le_refl i₀.val)]; exact heq_j.symm
          change HEq (st.traj.building.orbit (embV j₀)) _; rw [heq]
      · by_cases hsucc : j.val = i₀.val + 1
        · refine ⟨j₀, ?_, ?_, ?_⟩
          · have hj_eq : j = i₀.succ := Fin.ext hsucc
            rw [hj_eq, ← curveMk_posPoint_eq_markPoint T i₀]
            exact hp_c0 (T.posPoint i₀) rfl
          · have h1 : embV j₀ = i₀.castSucc := by
              apply Fin.ext; dsimp only [embV, j₀]; rw [dif_pos (le_refl i₀.val)]; rfl
            have h2 : j = i₀.succ := Fin.ext hsucc
            change st.traj.line.vertex (embV j₀) = st.traj.line.vertex j
            rw [h1, h2, hv]
          · have h1 : embV j₀ = i₀.castSucc := by
              apply Fin.ext; dsimp only [embV, j₀]; rw [dif_pos (le_refl i₀.val)]; rfl
            have h2 : j = i₀.succ := Fin.ext hsucc
            change HEq (st.traj.building.orbit (embV j₀)) (st.traj.building.orbit j)
            rw [h1, h2, ← horbit_eq]
            exact (cast_heq _ _).symm
        · have hgt : i₀.val + 1 < j.val := by omega
          refine ⟨⟨j.val - 1, by omega⟩, ?_, ?_, ?_⟩
          · by_cases hlt_k : j.val < st.k
            · have hne : T.main ⟨j.val, hlt_k⟩ ≠ c₀ := fun h => by
                have := congrArg Fin.val (T.main_injective h); dsimp at this; omega
              have h1 : embK ⟨j.val - 1, by omega⟩ = ⟨j.val, hlt_k⟩ := by
                rw [hembK_ge (j.val - 1) (by omega) (by omega)]; apply Fin.ext; dsimp; omega
              unfold AN.FloerCylinderTree.markPoint
              rw [dif_pos hlt_k, dif_pos (by dsimp; omega)]
              have hpt : (eBr ⟨T.main ⟨j.val, hlt_k⟩, hne⟩, T.negEnd ⟨j.val, hlt_k⟩) =
                  T'.negPoint ⟨j.val - 1, by omega⟩ :=
                (Prod.ext (congrArg eBr (Subtype.ext (congrArg T.main h1.symm)))
                  (congrArg T.negEnd h1.symm)).trans (hT'_neg ⟨j.val - 1, by omega⟩).symm
              exact (hp_comm _ hne _).trans (congrArg T'.curveMk hpt)
            · have hj_last : j.val = st.k := by omega
              have hne : T.main ⟨st.k - 1, by omega⟩ ≠ c₀ := fun h => by
                have := congrArg Fin.val (T.main_injective h); dsimp at this; omega
              have h1 : embK ⟨k' - 1, by omega⟩ = ⟨st.k - 1, by omega⟩ := by
                rw [hembK_ge (k' - 1) (by omega) (by omega)]; apply Fin.ext; dsimp; omega
              unfold AN.FloerCylinderTree.markPoint
              rw [dif_neg hlt_k, dif_neg (by dsimp; omega)]
              have hpt : (eBr ⟨T.main ⟨st.k - 1, by omega⟩, hne⟩, T.posEnd ⟨st.k - 1, by omega⟩) =
                  T'.posPoint ⟨k' - 1, by omega⟩ :=
                (Prod.ext (congrArg eBr (Subtype.ext (congrArg T.main h1.symm)))
                  (congrArg T.posEnd h1.symm)).trans (hT'_pos ⟨k' - 1, by omega⟩).symm
              exact (hp_comm _ hne _).trans (congrArg T'.curveMk hpt)
          · have heq : embV ⟨j.val - 1, by omega⟩ = j := by
              apply Fin.ext; dsimp only [embV]; rw [dif_neg (by show ¬ (j.val - 1 ≤ i₀.val); omega)]; dsimp; omega
            change st.traj.line.vertex (embV ⟨j.val - 1, by omega⟩) = _; rw [heq]
          · have heq : embV ⟨j.val - 1, by omega⟩ = j := by
              apply Fin.ext; dsimp only [embV]; rw [dif_neg (by show ¬ (j.val - 1 ≤ i₀.val); omega)]; dsimp; omega
            change HEq (st.traj.building.orbit (embV ⟨j.val - 1, by omega⟩)) _; rw [heq]
  obtain ⟨⟨pres'⟩, _⟩ := hTP k' T'
  have hOne : DM.ContractsOne st.pres.marked pres'.marked
      (fun x => pres'.curve.symm (p_tree (st.pres.curve x))) :=
    contractsOne_of_branch_collapse st.pres pres' c₀ eBr p_tree hp_cont
      hp_mark_zero hp_mark_last
      (specialOn_trivialMain_ncard_le st.pres i₀ hnobub)
      hp_fib hp_comm
  -- Verify `hFwd` and `hBwd`.
  have hFwd : ∀ q : T.Preimage, trajPunctured st.traj.toData q →
      (∃ q' : T'.Preimage, trajPunctured traj'.toData q' ∧
        trajObs traj'.toData q' = trajObs st.traj.toData q ∧
        p_tree (T.curveMk q) = T'.curveMk q') ∨
      (∃ (j : Fin (k' + 1)) (t : AN.AngleCircle),
        trajObs st.traj.toData q = ((traj'.building.orbit j).angleLoop t, t,
          AN.FloerSimplex.vertex (traj'.line.vertex j)) ∧
        p_tree (T.curveMk q) = T'.markPoint j) := by
    intro q hq
    by_cases hqc : q.1 = c₀
    · right
      refine ⟨j₀, (T.cylinder i₀ c₀ q.2).1, ?_, ?_⟩
      · have hpi : T.pieceOf q.1 = i₀ := hqc ▸ T.main_piece i₀
        have hq_ends : q.2 ≠ T.negEnd i₀ ∧ q.2 ≠ T.posEnd i₀ := by
          unfold trajPunctured AN.cylinderDomain at hq
          change q.2 ∈ if q.1 = T.main (T.pieceOf q.1) then
            ({T.negEnd (T.pieceOf q.1), T.posEnd (T.pieceOf q.1)} : Set AN.RiemannSphere)ᶜ else Set.univ at hq
          rw [hpi, if_pos hqc] at hq
          simpa [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hq
        have hme_symm : (T.mainEquiv i₀).symm (T.cylinder i₀ c₀ q.2) = ⟨q.2, hq_ends⟩ :=
          (T.mainEquiv i₀).symm_apply_apply ⟨q.2, hq_ends⟩
        have hmap_val : st.traj.building.map i₀ c₀ q.2 =
            (st.traj.building.orbit i₀.castSucc).angleLoop (T.cylinder i₀ c₀ q.2).1 := by
          have h1 := hmain_eq_orbit (T.cylinder i₀ c₀ q.2).1 (T.cylinder i₀ c₀ q.2).2
          unfold AN.FloerCylinderTree.mainCylinderMap at h1
          rw [Prod.mk.eta, hme_symm] at h1
          exact h1
        have hline_val : st.traj.line.line i₀ (T.cylinder i₀ c₀ q.2).2 =
            AN.FloerSimplex.vertex (st.traj.line.vertex i₀.castSucc) :=
          morseLine_const_of_vertex_eq st.traj.line i₀ hv _
        have hj₀_emb : embV j₀ = i₀.castSucc := by
          apply Fin.ext; dsimp only [embV, j₀]; rw [dif_pos (le_refl i₀.val)]; rfl
        unfold trajObs AN.FloerSmoothBuilding.value
        change (st.traj.building.map (T.pieceOf q.1) q.1 q.2,
            (T.cylinder (T.pieceOf q.1) q.1 q.2).1,
            st.traj.line.line (T.pieceOf q.1) (T.cylinder (T.pieceOf q.1) q.1 q.2).2) =
          ((st.traj.building.orbit (embV j₀)).angleLoop (T.cylinder i₀ c₀ q.2).1,
            (T.cylinder i₀ c₀ q.2).1,
            AN.FloerSimplex.vertex (st.traj.line.vertex (embV j₀)))
        rw [hpi, hqc, hj₀_emb, hmap_val, hline_val]
      · exact hp_c0 q hqc
    · left
      refine ⟨(eBr ⟨q.1, hqc⟩, q.2), ?_, ?_, hp_comm q.1 hqc q.2⟩
      · unfold trajPunctured at hq ⊢
        change q.2 ∈ AN.cylinderDomain T'.main T'.negEnd T'.posEnd (T'.pieceOf (eBr ⟨q.1, hqc⟩)) (eBr ⟨q.1, hqc⟩)
        rw [hdom_eq, hT'_piece]
        simpa using hq
      · unfold trajObs AN.FloerSmoothBuilding.value
        have hp : embK (T'.pieceOf (eBr ⟨q.1, hqc⟩)) = T.pieceOf q.1 := by
          rw [hT'_piece]; simp
        change (st.traj.building.map (embK (T'.pieceOf (eBr ⟨q.1, hqc⟩))) (eBr.symm (eBr ⟨q.1, hqc⟩)).1 q.2,
            (T'.cylinder (T'.pieceOf (eBr ⟨q.1, hqc⟩)) (eBr ⟨q.1, hqc⟩) q.2).1,
            st.traj.line.line (embK (T'.pieceOf (eBr ⟨q.1, hqc⟩)))
              (T'.cylinder (T'.pieceOf (eBr ⟨q.1, hqc⟩)) (eBr ⟨q.1, hqc⟩) q.2).2) =
          (st.traj.building.map (T.pieceOf q.1) q.1 q.2,
            (T.cylinder (T.pieceOf q.1) q.1 q.2).1,
            st.traj.line.line (T.pieceOf q.1) (T.cylinder (T.pieceOf q.1) q.1 q.2).2)
        rw [hT'_cyl, hp, Equiv.symm_apply_apply]
  have hBwd : ∀ q' : T'.Preimage, trajPunctured traj'.toData q' →
      ∃ q : T.Preimage, trajPunctured st.traj.toData q ∧
        trajObs st.traj.toData q = trajObs traj'.toData q' ∧
        p_tree (T.curveMk q) = T'.curveMk q' := by
    intro q' hq'
    refine ⟨((eBr.symm q'.1).1, q'.2), ?_, ?_, ?_⟩
    · unfold trajPunctured at hq' ⊢
      change q'.2 ∈ AN.cylinderDomain T'.main T'.negEnd T'.posEnd (T'.pieceOf q'.1) q'.1 at hq'
      rw [hdom_eq, hT'_piece] at hq'
      exact hq'
    · unfold trajObs AN.FloerSmoothBuilding.value
      have hp : embK (T'.pieceOf q'.1) = T.pieceOf (eBr.symm q'.1).1 := hT'_piece q'.1
      change (st.traj.building.map (T.pieceOf (eBr.symm q'.1).1) (eBr.symm q'.1).1 q'.2,
          (T.cylinder (T.pieceOf (eBr.symm q'.1).1) (eBr.symm q'.1).1 q'.2).1,
          st.traj.line.line (T.pieceOf (eBr.symm q'.1).1)
            (T.cylinder (T.pieceOf (eBr.symm q'.1).1) (eBr.symm q'.1).1 q'.2).2) =
        (st.traj.building.map (embK (T'.pieceOf q'.1)) (eBr.symm q'.1).1 q'.2,
          (T'.cylinder (T'.pieceOf q'.1) q'.1 q'.2).1,
          st.traj.line.line (embK (T'.pieceOf q'.1))
            (T'.cylinder (T'.pieceOf q'.1) q'.1 q'.2).2)
      rw [hT'_cyl, hp]
    · exact (hp_comm (eBr.symm q'.1).1 (eBr.symm q'.1).2 q'.2).trans
        (congrArg T'.curveMk (Prod.ext (eBr.apply_symm_apply q'.1) rfl))
  -- No-unstable-constant-bubble invariant is preserved because bubble nodes and bubble maps are unchanged.
  have hno_uns_bub' : ∀ (c' : T'.Branch), c' ≠ T'.main (T'.pieceOf c') →
      (incidentNodes T' c').card ≤ 2 →
      ∃ x y : AN.RiemannSphere,
        traj'.building.map (T'.pieceOf c') c' x ≠
          traj'.building.map (T'.pieceOf c') c' y := by
    intro c' hc' hcard'
    have hc_not_main : (eBr.symm c').1 ≠ T.main (T.pieceOf (eBr.symm c').1) := by
      intro h; apply hc'
      apply eBr.symm.injective; apply Subtype.ext
      rw [hT'_main]
      exact h.trans ((congrArg T.main (hT'_piece c').symm).trans
        (congrArg Subtype.val (eBr.symm_apply_apply
          ⟨T.main (embK (T'.pieceOf c')), fun hm => hembK_ne (T'.pieceOf c') (T.main_injective hm)⟩)).symm)
    have hcard_eq : (incidentNodes T (eBr.symm c').1).card = (incidentNodes T' c').card := by
      congr 1
      ext nd
      simp only [incidentNodes, Finset.mem_filter, Finset.mem_univ, true_and, hT'_bubble]
      constructor
      · rintro (h | h)
        · left; apply eBr.symm.injective; exact Subtype.ext (by simpa using h)
        · right; apply eBr.symm.injective; exact Subtype.ext (by simpa using h)
      · rintro (h | h)
        · left; exact (congrArg Subtype.val (eBr.symm_apply_apply _)).symm.trans
            (congrArg (fun x => (eBr.symm x).1) h)
        · right; exact (congrArg Subtype.val (eBr.symm_apply_apply _)).symm.trans
            (congrArg (fun x => (eBr.symm x).1) h)
    obtain ⟨x, y, hxy⟩ := hno_uns_bub (eBr.symm c').1 hc_not_main (hcard_eq.trans_le hcard')
    refine ⟨x, y, ?_⟩
    change st.traj.building.map (embK (T'.pieceOf c')) (eBr.symm c').1 x ≠
      st.traj.building.map (embK (T'.pieceOf c')) (eBr.symm c').1 y
    rw [hT'_piece]; exact hxy
  exact ⟨st.step traj' pres' hStab' p_tree hOne hFwd hBwd hMarks, by show k' < st.k; omega, hno_uns_bub'⟩

omit [FiniteDimensional ℝ E] in
/-- Iteratively contract all trivial constant-Morse pieces (when `2 ≤ st.k`), preserving the
no-unstable-constant-bubble invariant. The resulting state either has no trivial piece, or has
`st.k = 1`, which cannot be trivial because `st.hasStable` guarantees a non-trivial component! -/
theorem contractAllTrivialPieces {k₀ : ℕ} {b₀ : FloerTrajectory σ γm γp k₀}
    {P₀ : FloerCurvePresentation b₀.tree}
    (hTP : TreePresentationAll)
    (st₀ : ContractionState b₀ P₀)
    (hno_uns_bub₀ : ∀ (c : st₀.traj.tree.Branch),
      c ≠ st₀.traj.tree.main (st₀.traj.tree.pieceOf c) →
      (incidentNodes st₀.traj.tree c).card ≤ 2 →
      ∃ x y : AN.RiemannSphere,
        st₀.traj.building.map (st₀.traj.tree.pieceOf c) c x ≠
          st₀.traj.building.map (st₀.traj.tree.pieceOf c) c y) :
    ∃ st : ContractionState b₀ P₀,
      (∀ (c : st.traj.tree.Branch), c ≠ st.traj.tree.main (st.traj.tree.pieceOf c) →
        (incidentNodes st.traj.tree c).card ≤ 2 →
        ∃ x y : AN.RiemannSphere,
          st.traj.building.map (st.traj.tree.pieceOf c) c x ≠
            st.traj.building.map (st.traj.tree.pieceOf c) c y) ∧
      (∀ (i : Fin st.k),
        st.traj.line.vertex i.castSucc < st.traj.line.vertex i.succ ∨
        (∃ t s₁ s₂,
          st.traj.tree.mainCylinderMap st.traj.building.map i (t, s₁) ≠
            st.traj.tree.mainCylinderMap st.traj.building.map i (t, s₂)) ∨
        (∃ c : st.traj.tree.Branch,
          st.traj.tree.pieceOf c = i ∧ c ≠ st.traj.tree.main i)) := by
  classical
  have hgen : ∀ (K : ℕ) (st : ContractionState b₀ P₀), st.k = K →
      (∀ (c : st.traj.tree.Branch), c ≠ st.traj.tree.main (st.traj.tree.pieceOf c) →
        (incidentNodes st.traj.tree c).card ≤ 2 →
        ∃ x y : AN.RiemannSphere,
          st.traj.building.map (st.traj.tree.pieceOf c) c x ≠
            st.traj.building.map (st.traj.tree.pieceOf c) c y) →
      ∃ st' : ContractionState b₀ P₀,
        (∀ (c : st'.traj.tree.Branch), c ≠ st'.traj.tree.main (st'.traj.tree.pieceOf c) →
          (incidentNodes st'.traj.tree c).card ≤ 2 →
          ∃ x y : AN.RiemannSphere,
            st'.traj.building.map (st'.traj.tree.pieceOf c) c x ≠
              st'.traj.building.map (st'.traj.tree.pieceOf c) c y) ∧
        (∀ (i : Fin st'.k),
          st'.traj.line.vertex i.castSucc < st'.traj.line.vertex i.succ ∨
          (∃ t s₁ s₂,
            st'.traj.tree.mainCylinderMap st'.traj.building.map i (t, s₁) ≠
              st'.traj.tree.mainCylinderMap st'.traj.building.map i (t, s₂)) ∨
          (∃ c : st'.traj.tree.Branch,
            st'.traj.tree.pieceOf c = i ∧ c ≠ st'.traj.tree.main i)) := by
    intro K
    induction K using Nat.strong_induction_on with
    | h K ih =>
      intro st hK hno
      rcases Classical.em (∃ (i : Fin st.k),
          st.traj.line.vertex i.castSucc = st.traj.line.vertex i.succ ∧
          (∀ t s₁ s₂,
            st.traj.tree.mainCylinderMap st.traj.building.map i (t, s₁) =
              st.traj.tree.mainCylinderMap st.traj.building.map i (t, s₂)) ∧
          (∀ c : st.traj.tree.Branch, st.traj.tree.pieceOf c = i → c = st.traj.tree.main i)) with
        hex | hex
      · obtain ⟨i₀, hv, hs, hnobub⟩ := hex
        by_cases hk2 : 2 ≤ st.k
        · obtain ⟨st₁, hlt, hno₁⟩ := contractOneTrivialPiece hTP st hk2 i₀ hv hs hnobub hno
          exact ih st₁.k (hK ▸ hlt) st₁ rfl hno₁
        · -- Impossible when `st.k = 1`, because `st.hasStable` contradicts triviality of the unique piece `i₀`!
          exfalso
          have hk1 : st.k = 1 := by have := st.traj.tree.one_le; omega
          have hi_uniq : ∀ i : Fin st.k, i = i₀ := fun i => Fin.ext (by omega)
          rcases st.hasStable with ⟨i, hlt⟩ | ⟨i, t, s₁, s₂, hne⟩ | ⟨i, c, hci, hcmain, _, _, _⟩
          · rw [hi_uniq i] at hlt
            exact ne_of_lt hlt hv
          · rw [hi_uniq i] at hne
            exact hne (hs t s₁ s₂)
          · rw [hi_uniq i] at hci hcmain
            exact hcmain (hnobub c hci)
      · refine ⟨st, hno, ?_⟩
        intro i
        by_contra hnot
        push_neg at hnot
        rcases hnot with ⟨hle, hs, hnobub⟩
        have hmono : st.traj.line.vertex i.castSucc ≤ st.traj.line.vertex i.succ :=
          st.traj.line.ordered (by show i.val ≤ i.val + 1; omega)
        exact hex ⟨i, le_antisymm hmono hle, hs, hnobub⟩
  exact hgen st₀.k st₀ rfl hno_uns_bub₀

end CylinderContraction

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize
end