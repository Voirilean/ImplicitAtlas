import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize.Homology
import ImplicitAtlas.Specs.Full.HF.TrajCompactSplit
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereGenus.Basic
import ImplicitAtlas.Impl.Full.GW.GromovSeparated.Forget

/-!
# Contracting unstable constant bubble spheres of a Floer trajectory

Provides:
1. `ContractionState`: inductive state bundling a trajectory `traj`, presentation `pres`,
   `HasStableComponent`, `DM.Contraction`, and exact forward/backward graph & mark-point tracking.
2. Dual-graph tree properties for `AN.FloerCylinderTree`: every bubble node joins two distinct
   branches (`bubbleNode_sides_ne`), distinct bubble nodes join distinct unordered pairs
   (`bubbleNode_edge_injective`), and every bubble branch has at least one incident bubble node.
3. Single-step contraction of a leaf (`card = 1`) or bridge (`card = 2`) constant bubble branch,
   producing a `DM.ContractsOne` step on `FloerCurvePresentation.marked` and updating
   `ContractionState`.
4. Strong induction on `nBranch` (`contractAllUnstableBubbles`) eliminating all constant bubble
   branches with `≤ 2` incident bubble nodes.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 600000

open scoped Classical Manifold Topology ContDiff
open Filter Set

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit

/-! ### 1. Contraction state bundle and composition -/

section State

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

/-- State maintained while iteratively contracting unstable constant bubble spheres and trivial
pieces of a solved trajectory `b₀` with curve presentation `P₀`. -/
structure ContractionState {k₀ : ℕ} (b₀ : FloerTrajectory σ γm γp k₀)
    (P₀ : FloerCurvePresentation b₀.tree) where
  k : ℕ
  traj : FloerTrajectory σ γm γp k
  pres : FloerCurvePresentation traj.tree
  hasStable : HasStableComponent traj.tree traj.line traj.building.map
  contract : P₀.marked.curve.C → pres.marked.curve.C
  isContraction : DM.Contraction P₀.marked pres.marked contract
  graph_fwd : ∀ q : b₀.tree.Preimage, trajPunctured b₀.toData q →
    (∃ q' : traj.tree.Preimage, trajPunctured traj.toData q' ∧
      trajObs traj.toData q' = trajObs b₀.toData q ∧
      pres.curve (contract (P₀.curve.symm (b₀.tree.curveMk q))) = traj.tree.curveMk q') ∨
    (∃ (j : Fin (k + 1)) (t : AN.AngleCircle),
      trajObs b₀.toData q = ((traj.building.orbit j).angleLoop t, t,
        AN.FloerSimplex.vertex (traj.line.vertex j)) ∧
      pres.curve (contract (P₀.curve.symm (b₀.tree.curveMk q))) = traj.tree.markPoint j)
  graph_bwd : ∀ q' : traj.tree.Preimage, trajPunctured traj.toData q' →
    ∃ q : b₀.tree.Preimage, trajPunctured b₀.toData q ∧
      trajObs b₀.toData q = trajObs traj.toData q' ∧
      pres.curve (contract (P₀.curve.symm (b₀.tree.curveMk q))) = traj.tree.curveMk q'
  marks_fwd : ∀ j₀ : Fin (k₀ + 1), ∃ j : Fin (k + 1),
    pres.curve (contract (P₀.curve.symm (b₀.tree.markPoint j₀))) = traj.tree.markPoint j ∧
    traj.line.vertex j = b₀.line.vertex j₀ ∧
    HEq (traj.building.orbit j) (b₀.building.orbit j₀)

/-- Transitivity of `DM.Contraction`. -/
theorem contraction_trans {g m : ℕ} {A B D : GW.MarkedCurve g m}
    {p : A.curve.C → B.curve.C} {q : B.curve.C → D.curve.C}
    (hp : DM.Contraction A B p) (hq : DM.Contraction B D q) :
    DM.Contraction A D (q ∘ p) := by
  induction hp with
  | iso e => exact ImplicitAtlas.Impl.Full.GW.GromovSeparated.contraction_comp_iso e hq
  | @step A' B' C' p₁ p₂ h1 _ ih =>
    change DM.Contraction A' D ((q ∘ p₂) ∘ p₁)
    exact DM.Contraction.step h1 (ih hq)

/-- Initial identity `ContractionState` for `(b₀, P₀)`. -/
def ContractionState.init {k₀ : ℕ} (b₀ : FloerTrajectory σ γm γp k₀)
    (P₀ : FloerCurvePresentation b₀.tree)
    (hStab : HasStableComponent b₀.tree b₀.line b₀.building.map) :
    ContractionState b₀ P₀ where
  k := k₀
  traj := b₀
  pres := P₀
  hasStable := hStab
  contract := id
  isContraction := DM.Contraction.iso (GW.MarkedCurve.Iso.refl P₀.marked)
  graph_fwd := fun q hq => Or.inl ⟨q, hq, rfl, by simp⟩
  graph_bwd := fun q hq => ⟨q, hq, rfl, by simp⟩
  marks_fwd := fun j₀ => ⟨j₀, by simp, rfl, HEq.rfl⟩

/-- Compose a `ContractionState` with one elementary contraction step. -/
def ContractionState.step {k₀ : ℕ} {b₀ : FloerTrajectory σ γm γp k₀}
    {P₀ : FloerCurvePresentation b₀.tree} (st : ContractionState b₀ P₀)
    {k' : ℕ} (traj' : FloerTrajectory σ γm γp k')
    (pres' : FloerCurvePresentation traj'.tree)
    (hStab' : HasStableComponent traj'.tree traj'.line traj'.building.map)
    (p_tree : st.traj.tree.Curve → traj'.tree.Curve)
    (hOne : DM.ContractsOne st.pres.marked pres'.marked
      (fun x => pres'.curve.symm (p_tree (st.pres.curve x))))
    (hFwd : ∀ q : st.traj.tree.Preimage, trajPunctured st.traj.toData q →
      (∃ q' : traj'.tree.Preimage, trajPunctured traj'.toData q' ∧
        trajObs traj'.toData q' = trajObs st.traj.toData q ∧
        p_tree (st.traj.tree.curveMk q) = traj'.tree.curveMk q') ∨
      (∃ (j : Fin (k' + 1)) (t : AN.AngleCircle),
        trajObs st.traj.toData q = ((traj'.building.orbit j).angleLoop t, t,
          AN.FloerSimplex.vertex (traj'.line.vertex j)) ∧
        p_tree (st.traj.tree.curveMk q) = traj'.tree.markPoint j))
    (hBwd : ∀ q' : traj'.tree.Preimage, trajPunctured traj'.toData q' →
      ∃ q : st.traj.tree.Preimage, trajPunctured st.traj.toData q ∧
        trajObs st.traj.toData q = trajObs traj'.toData q' ∧
        p_tree (st.traj.tree.curveMk q) = traj'.tree.curveMk q')
    (hMarks : ∀ j : Fin (st.k + 1), ∃ j' : Fin (k' + 1),
      p_tree (st.traj.tree.markPoint j) = traj'.tree.markPoint j' ∧
      traj'.line.vertex j' = st.traj.line.vertex j ∧
      HEq (traj'.building.orbit j') (st.traj.building.orbit j)) :
    ContractionState b₀ P₀ where
  k := k'
  traj := traj'
  pres := pres'
  hasStable := hStab'
  contract := (fun x => pres'.curve.symm (p_tree (st.pres.curve x))) ∘ st.contract
  isContraction := contraction_trans st.isContraction
    (DM.Contraction.step hOne (DM.Contraction.iso (GW.MarkedCurve.Iso.refl pres'.marked)))
  graph_fwd := by
    intro q hq
    rcases st.graph_fwd q hq with ⟨q₁, hq₁, hobs₁, hpt₁⟩ | ⟨j₁, t, hobs₁, hpt₁⟩
    · rcases hFwd q₁ hq₁ with ⟨q', hq', hobs', hpt'⟩ | ⟨j', t, hobs', hpt'⟩
      · left
        refine ⟨q', hq', hobs'.trans hobs₁, ?_⟩
        simp only [Function.comp_apply, Homeomorph.apply_symm_apply, hpt₁, hpt']
      · right
        refine ⟨j', t, hobs₁.symm.trans hobs', ?_⟩
        simp only [Function.comp_apply, Homeomorph.apply_symm_apply, hpt₁, hpt']
    · obtain ⟨j', hmj', hvj', hoj'⟩ := hMarks j₁
      right
      refine ⟨j', t, ?_, ?_⟩
      · have hangle : (traj'.building.orbit j').angleLoop = (st.traj.building.orbit j₁).angleLoop := by
          have hgen : ∀ {v₁ v₂ : Fin (n + 1)} (hv : v₁ = v₂) (o₁ : σ.Orbit v₁) (o₂ : σ.Orbit v₂),
              HEq o₁ o₂ → o₁.angleLoop = o₂.angleLoop := by
            rintro v₁ _ rfl o₁ o₂ h; cases eq_of_heq h; rfl
          exact hgen hvj' _ _ hoj'
        rw [hobs₁, hangle, hvj']
      · simp only [Function.comp_apply, Homeomorph.apply_symm_apply, hpt₁, hmj']
  graph_bwd := by
    intro q' hq'
    obtain ⟨q₁, hq₁, hobs₁, hpt₁⟩ := hBwd q' hq'
    obtain ⟨q, hq, hobs, hpt⟩ := st.graph_bwd q₁ hq₁
    refine ⟨q, hq, hobs.trans hobs₁, ?_⟩
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply, hpt, hpt₁]
  marks_fwd := by
    intro j₀
    obtain ⟨j₁, hpt₁, hv₁, ho₁⟩ := st.marks_fwd j₀
    obtain ⟨j', hpt', hv', ho'⟩ := hMarks j₁
    refine ⟨j', ?_, hv'.trans hv₁, ho'.trans ho₁⟩
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply, hpt₁, hpt']

end State

/-! ### 2. Finite tree properties of a piece of `AN.FloerCylinderTree` -/

section TreeGraph

/-- Any connected finite simple graph on `V` has at least `Fintype.card V - 1` edges, i.e.,
`Fintype.card V ≤ G.edgeFinset.card + 1`. -/
private theorem card_le_edgeFinset_card_add_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    Fintype.card V ≤ G.edgeFinset.card + 1 := by
  classical
  -- Prove by induction on `n = G.edgeFinset.card`: for ANY finite simple graph `H` on `V`,
  -- `Fintype.card V ≤ H.edgeFinset.card + Fintype.card H.ConnectedComponent`.
  have hgen : ∀ (m : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj],
      H.edgeFinset.card = m →
      Fintype.card V ≤ m + Nat.card H.ConnectedComponent := by
    intro m
    induction m with
    | zero =>
      intro H _ hm
      have hempty : H.edgeFinset = ∅ := Finset.card_eq_zero.mp hm
      have hno_adj : ∀ u v : V, ¬ H.Adj u v := by
        intro u v hadj
        have hmem : s(u, v) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
        rw [hempty] at hmem
        exact Finset.not_mem_empty _ hmem
      have hinj : Function.Injective H.connectedComponentMk := by
        intro u v huv
        have hreach : H.Reachable u v := SimpleGraph.ConnectedComponent.exact huv
        obtain ⟨w⟩ := hreach
        cases w with
        | nil => rfl
        | cons hadj _ => exact absurd hadj (hno_adj _ _)
      have hle : Nat.card V ≤ Nat.card H.ConnectedComponent :=
        Finite.card_le_of_injective H.connectedComponentMk hinj
      simpa [Nat.card_eq_fintype_card] using hle
    | succ m ih =>
      intro H _ hm
      have hne : H.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨e, he⟩ := hne
      let H' : SimpleGraph V := H.deleteEdges {e}
      have hcard' : H'.edgeFinset.card = m := by
        have hdel : H'.edgeFinset = H.edgeFinset.erase e := by
          ext x
          simp only [H', SimpleGraph.mem_edgeFinset, SimpleGraph.deleteEdges_adj,
            SimpleGraph.edgeSet_deleteEdges, Set.mem_diff, Set.mem_singleton_iff,
            Finset.mem_erase, and_comm]
        rw [hdel, Finset.card_erase_of_mem he, hm, Nat.add_sub_cancel]
      have hih := ih H' hcard'
      -- `H.ConnectedComponent` is obtained from `H'.ConnectedComponent` by identifying at most one pair of components!
      obtain ⟨u, v⟩ := e
      have huv_adj : H.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      let q : H'.ConnectedComponent → H.ConnectedComponent :=
        SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le {s(u, v)}))
      have hq_surj : Function.Surjective q := by
        intro c
        obtain ⟨x, rfl⟩ := c.exists_rep
        exact ⟨H'.connectedComponentMk x, rfl⟩
      -- Every element of `H'.ConnectedComponent` outside `{H'.connectedComponentMk u}` has image in `H.ConnectedComponent`:
      -- Better: prove `Nat.card H'.ConnectedComponent ≤ Nat.card H.ConnectedComponent + 1`!
      have hcomp_le : Nat.card H'.ConnectedComponent ≤ Nat.card H.ConnectedComponent + 1 := by
        -- Any two elements in the same fibre of `q` are either equal, or one is `c_u` and the other is `c_v`!
        -- Wait: every walk in `H` using edge `s(u, v)` passes through `u` or `v`!
        -- So for any `x`, `H.Reachable x y` implies `H'.Reachable x y ∨ (H'.Reachable x u ∨ H'.Reachable x v)`!
        have hwalk_or : ∀ {a b : V} (w : H.Walk a b),
            H'.Reachable a b ∨ (H'.Reachable a u ∨ H'.Reachable a v) := by
          intro a b w
          induction w with
          | @nil x => exact Or.inl (SimpleGraph.Reachable.refl x)
          | @cons x y z hxy _ ihw =>
            by_cases hxe : s(x, y) = s(u, v)
            · rw [Sym2.eq_iff] at hxe
              rcases hxe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inr (Or.inl (SimpleGraph.Reachable.refl x))
              · exact Or.inr (Or.inr (SimpleGraph.Reachable.refl x))
            · have hxy' : H'.Adj x y := ⟨hxy, fun hmem => hxe (Set.mem_singleton_iff.mp hmem.1)⟩
              rcases ihw with h1 | (h2 | h3)
              · exact Or.inl (hxy'.reachable.trans h1)
              · exact Or.inr (Or.inl (hxy'.reachable.trans h2))
              · exact Or.inr (Or.inr (hxy'.reachable.trans h3))
        have hfib : ∀ c₁ c₂ : H'.ConnectedComponent, q c₁ = q c₂ → c₁ ≠ c₂ →
            (c₁ = H'.connectedComponentMk u ∨ c₁ = H'.connectedComponentMk v) ∧
            (c₂ = H'.connectedComponentMk u ∨ c₂ = H'.connectedComponentMk v) := by
          intro c₁ c₂ hq hne
          obtain ⟨x, rfl⟩ := c₁.exists_rep
          obtain ⟨y, rfl⟩ := c₂.exists_rep
          have hreach : H.Reachable x y := SimpleGraph.ConnectedComponent.exact hq
          have hreach_symm : H.Reachable y x := hreach.symm
          have hnot : ¬ H'.Reachable x y := fun h => hne (SimpleGraph.ConnectedComponent.sound h)
          obtain ⟨w₁⟩ := hreach
          obtain ⟨w₂⟩ := hreach_symm
          have hx : H'.Reachable x u ∨ H'.Reachable x v := (hwalk_or w₁).resolve_left hnot
          have hy : H'.Reachable y u ∨ H'.Reachable y v :=
            (hwalk_or w₂).resolve_left (fun h => hnot h.symm)
          exact ⟨hx.imp SimpleGraph.ConnectedComponent.sound SimpleGraph.ConnectedComponent.sound,
                 hy.imp SimpleGraph.ConnectedComponent.sound SimpleGraph.ConnectedComponent.sound⟩
        let f : H'.ConnectedComponent → Option H.ConnectedComponent :=
          fun c => if c = H'.connectedComponentMk v then none else some (q c)
        have hf_inj : Function.Injective f := by
          intro c₁ c₂ h
          by_cases h1 : c₁ = H'.connectedComponentMk v <;> by_cases h2 : c₂ = H'.connectedComponentMk v
          · exact h1.trans h2.symm
          · simp only [f, h1, h2, ↓reduceIte] at h; exact Option.noConfusion h
          · simp only [f, h1, h2, ↓reduceIte] at h; exact Option.noConfusion h
          · simp only [f, h1, h2, ↓reduceIte] at h
            have hqeq : q c₁ = q c₂ := Option.some.inj h
            by_contra hne
            have ⟨hc₁, hc₂⟩ := hfib c₁ c₂ hqeq hne
            have h1u : c₁ = H'.connectedComponentMk u := hc₁.resolve_right h1
            have h2u : c₂ = H'.connectedComponentMk u := hc₂.resolve_right h2
            exact hne (h1u.trans h2u.symm)
        haveI : Fintype H'.ConnectedComponent := Fintype.ofFinite _
        haveI : Fintype H.ConnectedComponent := Fintype.ofFinite _
        have hle := Fintype.card_le_of_injective f hf_inj
        rw [Fintype.card_option] at hle
        simpa [Nat.card_eq_fintype_card] using hle
      omega
  have h1 := hgen G.edgeFinset.card G rfl
  haveI : Subsingleton G.ConnectedComponent := ⟨fun a b => by
    obtain ⟨x, rfl⟩ := a.exists_rep
    obtain ⟨y, rfl⟩ := b.exists_rep
    exact SimpleGraph.ConnectedComponent.sound (hconn x y)⟩
  haveI : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk hconn.nonempty.some⟩
  have hcard1 : Nat.card G.ConnectedComponent = 1 := Nat.card_unique
  rw [hcard1] at h1
  exact h1

/-- Every bubble node joins two distinct branches, and distinct bubble nodes in a piece join
distinct unordered pairs of branches. -/
theorem piece_tree_edge_props {k : ℕ} (T : AN.FloerCylinderTree k) (i : Fin k) :
    (∀ nd : Fin T.nBubble, T.pieceOf (T.bubbleNode nd 0).1 = i →
      (T.bubbleNode nd 0).1 ≠ (T.bubbleNode nd 1).1) ∧
    (∀ nd₁ nd₂ : Fin T.nBubble,
      T.pieceOf (T.bubbleNode nd₁ 0).1 = i →
      T.pieceOf (T.bubbleNode nd₂ 0).1 = i →
      s((T.bubbleNode nd₁ 0).1, (T.bubbleNode nd₁ 1).1) =
        s((T.bubbleNode nd₂ 0).1, (T.bubbleNode nd₂ 1).1) →
      nd₁ = nd₂) := by
  classical
  let V := {c : T.Branch | T.pieceOf c = i}
  let G : SimpleGraph V := (AN.nodeAdjacency T.bubbleNode).induce V
  have hconn : G.Connected := T.piece_connected i
  have hcard_le : Fintype.card V ≤ G.edgeFinset.card + 1 := card_le_edgeFinset_card_add_one G hconn
  let N_i : Finset (Fin T.nBubble) := Finset.univ.filter fun m => T.pieceOf (T.bubbleNode m 0).1 = i
  let N_good : Finset (Fin T.nBubble) := N_i.filter fun m => (T.bubbleNode m 0).1 ≠ (T.bubbleNode m 1).1
  have hpiece_card : N_i.card + 1 = Fintype.card V := by
    rw [Fintype.card_subtype]
    exact T.piece_card i
  let edgeOf : Fin T.nBubble → Sym2 T.Branch :=
    fun m => s((T.bubbleNode m 0).1, (T.bubbleNode m 1).1)
  let E_i : Finset (Sym2 T.Branch) := G.edgeFinset.image (Sym2.map Subtype.val)
  have hmap_inj : Function.Injective (Sym2.map (Subtype.val : V → T.Branch)) :=
    Sym2.map.injective Subtype.val_injective
  have hE_card : E_i.card = G.edgeFinset.card :=
    Finset.card_image_of_injective _ hmap_inj
  have hE_sub : E_i ⊆ N_good.image edgeOf := by
    intro e he
    rw [Finset.mem_image] at he
    obtain ⟨e', he', rfl⟩ := he
    rcases e' with ⟨a, b⟩
    have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he'
    have hne : a.1 ≠ b.1 := fun h => hadj.ne (Subtype.ext h)
    have hrel : (∃ m, (T.bubbleNode m 0).1 = a.1 ∧ (T.bubbleNode m 1).1 = b.1) ∨
        (∃ m, (T.bubbleNode m 0).1 = b.1 ∧ (T.bubbleNode m 1).1 = a.1) := by
      have hadj' : (AN.nodeAdjacency T.bubbleNode).Adj a.1 b.1 := hadj
      exact ((SimpleGraph.fromRel_adj _ _ _).mp hadj').2
    rw [Finset.mem_image]
    rcases hrel with ⟨m, hm0, hm1⟩ | ⟨m, hm0, hm1⟩
    · refine ⟨m, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, hm0.symm ▸ a.2⟩, by rw [hm0, hm1]; exact hne⟩
      · simp [edgeOf, hm0, hm1]
    · refine ⟨m, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, hm0.symm ▸ b.2⟩, by rw [hm0, hm1]; exact hne.symm⟩
      · simp [edgeOf, hm0, hm1, Sym2.eq_swap]
  have h1 : N_i.card ≤ E_i.card := by rw [hE_card]; omega
  have h2 : E_i.card ≤ (N_good.image edgeOf).card := Finset.card_le_card hE_sub
  have h3 : (N_good.image edgeOf).card ≤ N_good.card := Finset.card_image_le
  have h4 : N_good.card ≤ N_i.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hgood_eq : N_good = N_i :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  have himg_eq : (N_i.image edgeOf).card = N_i.card := by
    rw [← hgood_eq]; omega
  have hinj : Set.InjOn edgeOf (N_i : Set (Fin T.nBubble)) :=
    Finset.injOn_of_card_image_eq himg_eq
  refine ⟨?_, ?_⟩
  · intro nd hnd
    have hmem : nd ∈ N_good := by
      rw [hgood_eq, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hnd⟩
    exact (Finset.mem_filter.mp hmem).2
  · intro nd₁ nd₂ h₁ h₂ heq
    exact hinj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₂⟩) heq

theorem bubbleNode_sides_ne {k : ℕ} (T : AN.FloerCylinderTree k) (nd : Fin T.nBubble) :
    (T.bubbleNode nd 0).1 ≠ (T.bubbleNode nd 1).1 :=
  (piece_tree_edge_props T (T.pieceOf (T.bubbleNode nd 0).1)).1 nd rfl

theorem bubbleNode_edge_injective {k : ℕ} (T : AN.FloerCylinderTree k)
    (nd₁ nd₂ : Fin T.nBubble)
    (heq : s((T.bubbleNode nd₁ 0).1, (T.bubbleNode nd₁ 1).1) =
      s((T.bubbleNode nd₂ 0).1, (T.bubbleNode nd₂ 1).1)) :
    nd₁ = nd₂ := by
  have hp : T.pieceOf (T.bubbleNode nd₁ 0).1 = T.pieceOf (T.bubbleNode nd₂ 0).1 := by
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h0, _⟩ | ⟨h0, _⟩
    · rw [h0]
    · rw [h0, T.bubbleNode_piece nd₂]
  exact (piece_tree_edge_props T (T.pieceOf (T.bubbleNode nd₁ 0).1)).2 nd₁ nd₂ rfl hp.symm heq

/-! ### 3. Explicit equivalence classes of `T.glueSetoid` and `DM.ContractsOne` bridge -/

/-- No point of `T.Preimage` appears in two distinct gluing relations. -/
private theorem glueRel_unique_left {k : ℕ} (T : AN.FloerCylinderTree k)
    {a b c : T.Preimage} (h₁ : T.GlueRel a b) (h₂ : T.GlueRel a c) : b = c := by
  rcases h₁ with ⟨n₁, rfl, rfl⟩ | ⟨i₁, hi₁, rfl, rfl⟩
  · rcases h₂ with ⟨n₂, hn, rfl⟩ | ⟨i₂, hi₂, hp, _⟩
    · have h := @T.bubbleNode_injective (n₁, 0) (n₂, 0) hn
      have hn' : n₁ = n₂ := congrArg Prod.fst h
      subst hn'; rfl
    · exact absurd hp.symm (T.ends_ne_bubbleNode i₂ n₁ 0).2
  · rcases h₂ with ⟨n₂, hn, _⟩ | ⟨i₂, hi₂, hp, rfl⟩
    · exact absurd hn (T.ends_ne_bubbleNode i₁ n₂ 0).2
    · have h := T.main_injective (congrArg Prod.fst hp)
      subst h; rfl

private theorem glueRel_unique_right {k : ℕ} (T : AN.FloerCylinderTree k)
    {a b c : T.Preimage} (h₁ : T.GlueRel a c) (h₂ : T.GlueRel b c) : a = b := by
  rcases h₁ with ⟨n₁, rfl, rfl⟩ | ⟨i₁, hi₁, rfl, rfl⟩
  · rcases h₂ with ⟨n₂, rfl, hn⟩ | ⟨i₂, hi₂, _, hp⟩
    · have h := @T.bubbleNode_injective (n₁, 1) (n₂, 1) hn
      have hn' : n₁ = n₂ := congrArg Prod.fst h
      subst hn'; rfl
    · exact absurd hp.symm (T.ends_ne_bubbleNode ⟨i₂.val + 1, hi₂⟩ n₁ 1).1
  · rcases h₂ with ⟨n₂, _, hn⟩ | ⟨i₂, hi₂, rfl, hp⟩
    · exact absurd hn (T.ends_ne_bubbleNode ⟨i₁.val + 1, hi₁⟩ n₂ 1).1
    · have h := T.main_injective (congrArg Prod.fst hp)
      have hi : i₁ = i₂ := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      subst hi; rfl

private theorem glueRel_disjoint_sides {k : ℕ} (T : AN.FloerCylinderTree k)
    {a b c : T.Preimage} (h₁ : T.GlueRel a b) (h₂ : T.GlueRel b c) : False := by
  rcases h₁ with ⟨n₁, _, rfl⟩ | ⟨i₁, hi₁, _, rfl⟩
  · rcases h₂ with ⟨n₂, hn, _⟩ | ⟨i₂, hi₂, hp, _⟩
    · have h := @T.bubbleNode_injective (n₁, 1) (n₂, 0) hn
      have h2 : (1 : Fin 2) = 0 := congrArg Prod.snd h
      exact absurd h2 (by decide)
    · exact (T.ends_ne_bubbleNode i₂ n₁ 1).2 hp.symm
  · rcases h₂ with ⟨n₂, hn, _⟩ | ⟨i₂, hi₂, hp, _⟩
    · exact (T.ends_ne_bubbleNode ⟨i₁.val + 1, hi₁⟩ n₂ 0).1 hn
    · have hm : (⟨i₁.val + 1, hi₁⟩ : Fin k) = i₂ := T.main_injective (congrArg Prod.fst hp)
      subst hm
      exact T.negEnd_ne_posEnd _ (congrArg Prod.snd hp)

/-- Explicit characterization of `T.curveMk p = T.curveMk q`: every equivalence class of
`T.glueSetoid` is either a singleton or a single `GlueRel` pair. -/
theorem curveMk_eq_iff {k : ℕ} (T : AN.FloerCylinderTree k) (p q : T.Preimage) :
    T.curveMk p = T.curveMk q ↔ p = q ∨ T.GlueRel p q ∨ T.GlueRel q p := by
  constructor
  · intro h
    have hgen : Relation.EqvGen T.GlueRel p q := Quotient.exact h
    clear h
    induction hgen with
    | rel a b hab => exact Or.inr (Or.inl hab)
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with rfl | h1 | h2
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h1)
      · exact Or.inr (Or.inl h2)
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with rfl | h1 | h1
      · exact ih2
      · rcases ih2 with rfl | h2 | h2
        · exact Or.inr (Or.inl h1)
        · exact False.elim (glueRel_disjoint_sides T h1 h2)
        · exact Or.inl (glueRel_unique_right T h1 h2)
      · rcases ih2 with rfl | h2 | h2
        · exact Or.inr (Or.inr h1)
        · exact Or.inl (glueRel_unique_left T h1 h2)
        · exact False.elim (glueRel_disjoint_sides T h2 h1)
  · rintro (rfl | h | h)
    · rfl
    · exact Quotient.sound (Relation.EqvGen.rel _ _ h)
    · exact Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h))

/-- Every branch `c` of `T` corresponds to a connected component `K` of `P.marked.curve.N`,
with `{x | ConnectedComponents.mk x = K} = {x | (P.normal x).1 = c}` and genus 0. -/
theorem presentation_component_of_branch {k : ℕ} {T : AN.FloerCylinderTree k}
    (P : FloerCurvePresentation T) (c : T.Branch) :
    let K := ConnectedComponents.mk (P.normal.symm (c, OnePoint.infty))
    {x : P.marked.curve.N | ConnectedComponents.mk x = K} = {x | (P.normal x).1 = c} ∧
    P.marked.curve.componentGenus K = 0 := by
  have hconn_S : ConnectedSpace AN.RiemannSphere := by
    haveI : ConnectedSpace ℂ := inferInstance
    have hconn_univ : IsConnected (Set.univ : Set AN.RiemannSphere) := by
      refine ⟨⟨OnePoint.infty, Set.mem_univ _⟩, ?_⟩
      have hdense : Dense (Set.range (OnePoint.some : ℂ → AN.RiemannSphere)) := by
        intro x
        induction x using OnePoint.rec with
        | coe z => exact subset_closure ⟨z, rfl⟩
        | infty =>
          haveI : NeBot (coclosedCompact ℂ) := by
            rw [coclosedCompact_eq_cocompact, Filter.neBot_iff]
            intro hbot
            have hempty : (∅ : Set ℂ) ∈ Filter.cocompact ℂ := by rw [hbot]; trivial
            rw [Filter.mem_cocompact] at hempty
            obtain ⟨K, hKcomp, hKsub⟩ := hempty
            have hKuniv : K = Set.univ := by
              ext w; simp only [Set.mem_univ, iff_true]; by_contra hw; exact hKsub hw
            obtain ⟨R, hR⟩ := hKcomp.isBounded.subset_closedBall (0 : ℂ)
            have hmem : ((max R 0 + 1 : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) R :=
              hR (hKuniv.symm ▸ Set.mem_univ _)
            rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (by positivity)] at hmem
            linarith only [hmem, le_max_left R 0]
          exact mem_closure_of_tendsto OnePoint.tendsto_coe_infty
            (Filter.Eventually.of_forall fun z => ⟨z, rfl⟩)
      have hpre : IsPreconnected (Set.range (OnePoint.some : ℂ → AN.RiemannSphere)) := by
        rw [← Set.image_univ]
        exact isPreconnected_univ.image _ OnePoint.continuous_coe.continuousOn
      have hcl := hpre.closure
      rw [hdense.closure_eq] at hcl
      exact hcl
    exact connectedSpace_iff_univ.mpr hconn_univ
  let K := ConnectedComponents.mk (P.normal.symm (c, OnePoint.infty))
  have hE : {x : P.marked.curve.N | ConnectedComponents.mk x = K} = {x | (P.normal x).1 = c} := by
    ext x
    simp only [Set.mem_setOf_eq, K, ConnectedComponents.coe_eq_coe']
    constructor
    · intro hx
      have hclopen : IsClopen {y : P.marked.curve.N | (P.normal y).1 = c} := by
        have h1 : IsClopen ({c} ×ˢ (Set.univ : Set AN.RiemannSphere)) :=
          ⟨(isClosed_discrete _).prod isClosed_univ, (isOpen_discrete _).prod isOpen_univ⟩
        have hset : P.normal ⁻¹' ({c} ×ˢ (Set.univ : Set AN.RiemannSphere)) =
            {y : P.marked.curve.N | (P.normal y).1 = c} := by
          ext y; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ,
            and_true, Set.mem_setOf_eq]
        rw [← hset]
        exact h1.preimage P.normal.continuous
      have hmem : P.normal.symm (c, OnePoint.infty) ∈ {y : P.marked.curve.N | (P.normal y).1 = c} := by
        simp
      exact hclopen.connectedComponent_subset hmem hx
    · intro hx
      have hpre : IsPreconnected (P.normal.symm '' ({c} ×ˢ (Set.univ : Set AN.RiemannSphere))) :=
        (isPreconnected_singleton.prod isPreconnected_univ).image _ P.normal.symm.continuous.continuousOn
      have h1 : P.normal.symm (c, OnePoint.infty) ∈
          P.normal.symm '' ({c} ×ˢ (Set.univ : Set AN.RiemannSphere)) :=
        ⟨(c, OnePoint.infty), ⟨rfl, trivial⟩, rfl⟩
      have h2 : x ∈ P.normal.symm '' ({c} ×ˢ (Set.univ : Set AN.RiemannSphere)) :=
        ⟨P.normal x, ⟨hx, trivial⟩, P.normal.symm_apply_apply x⟩
      exact hpre.subset_connectedComponent h1 h2
  refine ⟨hE, ?_⟩
  unfold GW.NodalCurve.componentGenus
  have hfibre : (ConnectedComponents.mk ⁻¹' {K} : Set P.marked.curve.N) = {x | (P.normal x).1 = c} := hE
  let e : ↥(ConnectedComponents.mk ⁻¹' {K} : Set P.marked.curve.N) ≃ₜ AN.RiemannSphere :=
    { toFun := fun p => (P.normal p.1).2
      invFun := fun z => ⟨P.normal.symm (c, z), by rw [hfibre]; simp⟩
      left_inv := fun p => by
        apply Subtype.ext
        dsimp only
        have hp : (P.normal p.1).1 = c := Eq.mp (congrArg (p.1 ∈ ·) hfibre) p.2
        have hpair : (c, (P.normal p.1).2) = P.normal p.1 := Prod.ext hp.symm rfl
        rw [hpair, P.normal.symm_apply_apply]
      right_inv := fun z => by simp
      continuous_toFun := continuous_snd.comp (P.normal.continuous.comp continuous_subtype_val)
      continuous_invFun := Continuous.subtype_mk
        (P.normal.symm.continuous.comp (continuous_const.prod_mk continuous_id))
        (fun z => by rw [hfibre]; simp) }
  rw [ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereGenus.finrank_H1_of_homeoToRiemannSphere e]

/-- Generic bridge: collapsing a single branch `c₀` of `T` onto a point of `T'` with a bijection
`eBr` on the remaining branches induces a `DM.ContractsOne` step between presentations `P` and `P'`. -/
theorem contractsOne_of_branch_collapse {k k' : ℕ}
    {T : AN.FloerCylinderTree k} {T' : AN.FloerCylinderTree k'}
    (P : FloerCurvePresentation T) (P' : FloerCurvePresentation T')
    (c₀ : T.Branch) (eBr : {c : T.Branch // c ≠ c₀} ≃ T'.Branch)
    (p_tree : T.Curve → T'.Curve)
    (hcont : Continuous p_tree)
    (hmark0 : p_tree (T.markPoint 0) = T'.markPoint 0)
    (hmark1 : p_tree (T.markPoint (Fin.last k)) = T'.markPoint (Fin.last k'))
    (hsp : (DM.specialOn P.marked (ConnectedComponents.mk (P.normal.symm (c₀, OnePoint.infty)))).ncard ≤ 2)
    (hfib : ∀ x y : T.Curve, p_tree x = p_tree y ↔
      x = y ∨ (x ∈ T.curveMk '' {q : T.Preimage | q.1 = c₀} ∧
               y ∈ T.curveMk '' {q : T.Preimage | q.1 = c₀}))
    (hcomm : ∀ (c : T.Branch) (hc : c ≠ c₀) (z : AN.RiemannSphere),
      p_tree (T.curveMk (c, z)) = T'.curveMk (eBr ⟨c, hc⟩, z)) :
    DM.ContractsOne P.marked P'.marked
      (fun x => P'.curve.symm (p_tree (P.curve x))) := by
  let p : P.marked.curve.C → P'.marked.curve.C := fun x => P'.curve.symm (p_tree (P.curve x))
  have hp_cont : Continuous p := P'.curve.symm.continuous.comp (hcont.comp P.curve.continuous)
  have hp_surj : Function.Surjective p := by
    intro y
    obtain ⟨⟨c', z⟩, hz⟩ := Quotient.exists_rep (P'.curve y)
    refine ⟨P.curve.symm (T.curveMk ((eBr.symm c').1, z)), ?_⟩
    dsimp only [p]
    rw [P.curve.apply_symm_apply, hcomm (eBr.symm c').1 (eBr.symm c').2 z, eBr.apply_symm_apply]
    exact (P'.curve.symm_apply_eq).mpr hz
  have hp_quot : Topology.IsQuotientMap p := by
    letI : CompactSpace P.marked.curve.C := P.marked.curve.compactSpace_C
    letI : T2Space P'.marked.curve.C := P'.marked.curve.t2Space_C
    exact hp_cont.isClosedMap.isQuotientMap hp_cont hp_surj
  have hp_marks : ∀ i : Fin 2, p (P.marked.mark i) = P'.marked.mark i := by
    intro i
    fin_cases i
    · change P'.curve.symm (p_tree (P.curve (P.marked.mark 0))) = P'.marked.mark 0
      rw [P.minus, hmark0, ← P'.minus, P'.curve.symm_apply_apply]
    · change P'.curve.symm (p_tree (P.curve (P.marked.mark 1))) = P'.marked.mark 1
      rw [P.plus, hmark1, ← P'.plus, P'.curve.symm_apply_apply]
  let K := ConnectedComponents.mk (P.normal.symm (c₀, OnePoint.infty))
  obtain ⟨hE_eq, hgenus⟩ := presentation_component_of_branch P c₀
  have hsp_fin : (DM.specialOn P.marked K).Finite := by
    have hsub : DM.specialOn P.marked K ⊆
        P.marked.curve.branchPoints ∪ P.marked.curve.ν ⁻¹' Set.range P.marked.mark := by
      rintro x ⟨_, h | h⟩
      · exact Or.inl h
      · exact Or.inr h
    refine (P.marked.curve.branchPoints_finite.union ?_).subset hsub
    have hpre : P.marked.curve.ν ⁻¹' Set.range P.marked.mark =
        ⋃ i : Fin 2, P.marked.curve.ν ⁻¹' {P.marked.mark i} := by
      ext x; simp [eq_comm]
    rw [hpre]
    refine Set.finite_iUnion fun i => Set.Subsingleton.finite fun x hx y hy => ?_
    by_contra hne
    exact P.marked.legal.2 i ⟨x, y, hne, hx, hy⟩
  have hfib_p : ∀ x y : P.marked.curve.C, p x = p y ↔
      x = y ∨ (x ∈ P.marked.curve.ν '' {z : P.marked.curve.N | ConnectedComponents.mk z = K} ∧
               y ∈ P.marked.curve.ν '' {z : P.marked.curve.N | ConnectedComponents.mk z = K}) := by
    intro x y
    have himg : P.curve '' (P.marked.curve.ν '' {z : P.marked.curve.N | ConnectedComponents.mk z = K}) =
        T.curveMk '' {q : T.Preimage | q.1 = c₀} := by
      rw [hE_eq]
      ext w
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨P.normal z, hz, (P.commute z).symm⟩
      · rintro ⟨q, hq, rfl⟩
        refine ⟨P.marked.curve.ν (P.normal.symm q), ⟨P.normal.symm q, by simpa using hq, rfl⟩, ?_⟩
        rw [P.commute, P.normal.apply_symm_apply]
    have hmem_iff : ∀ u : P.marked.curve.C,
        u ∈ P.marked.curve.ν '' {z : P.marked.curve.N | ConnectedComponents.mk z = K} ↔
        P.curve u ∈ T.curveMk '' {q : T.Preimage | q.1 = c₀} := by
      intro u
      rw [← himg]
      exact ⟨fun hu => ⟨u, hu, rfl⟩, fun ⟨v, hv, huv⟩ => (P.curve.injective huv) ▸ hv⟩
    dsimp only [p]
    rw [P'.curve.symm.injective.eq_iff, hfib, P.curve.injective.eq_iff, hmem_iff x, hmem_iff y]
  -- Define `f : P.marked.curve.N → P'.marked.curve.N` and `j : P'.marked.curve.N → P.marked.curve.N`.
  let c'_def : T'.Branch := T'.main ⟨0, by have := T'.one_le; omega⟩
  let f : P.marked.curve.N → P'.marked.curve.N := fun x =>
    if h : (P.normal x).1 = c₀ then P'.normal.symm (c'_def, (P.normal x).2)
    else P'.normal.symm (eBr ⟨(P.normal x).1, h⟩, (P.normal x).2)
  let j : P'.marked.curve.N → P.marked.curve.N := fun y =>
    P.normal.symm ((eBr.symm (P'.normal y).1).1, (P'.normal y).2)
  have hf_mdiff : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f
      {x : P.marked.curve.N | ConnectedComponents.mk x = K}ᶜ := by
    rw [hE_eq]
    intro x hx
    have hne : (P.normal x).1 ≠ c₀ := hx
    let c := (P.normal x).1
    have hU_open : IsOpen {z : P.marked.curve.N | (P.normal z).1 = c} :=
      (isOpen_discrete {c}).preimage (continuous_fst.comp P.normal.continuous)
    have hcomp : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun z : P.marked.curve.N => P'.normal.symm (eBr ⟨c, hne⟩, (P.normal z).2)) x :=
      ((P'.inverseHolomorphic (eBr ⟨c, hne⟩)).contMDiffAt).comp x
        ((P.forwardHolomorphic c x rfl).contMDiffAt (hU_open.mem_nhds rfl))
    have hev : f =ᶠ[𝓝 x] fun z => P'.normal.symm (eBr ⟨c, hne⟩, (P.normal z).2) := by
      filter_upwards [hU_open.mem_nhds rfl] with z hz
      have hz' : (P.normal z).1 = c := hz
      have hzne : (P.normal z).1 ≠ c₀ := hz'.symm ▸ hne
      simp only [f, dif_neg hzne]
      have hsub : (⟨(P.normal z).1, hzne⟩ : {b : T.Branch // b ≠ c₀}) = ⟨c, hne⟩ := Subtype.ext hz'
      rw [hsub]
    exact (hcomp.congr_of_eventuallyEq hev).contMDiffWithinAt
  have hj_mdiff : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω j := by
    intro y
    let c' := (P'.normal y).1
    have hU_open : IsOpen {z : P'.marked.curve.N | (P'.normal z).1 = c'} :=
      (isOpen_discrete {c'}).preimage (continuous_fst.comp P'.normal.continuous)
    have hcomp : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun z : P'.marked.curve.N => P.normal.symm ((eBr.symm c').1, (P'.normal z).2)) y :=
      ((P.inverseHolomorphic (eBr.symm c').1).contMDiffAt).comp y
        ((P'.forwardHolomorphic c' y rfl).contMDiffAt (hU_open.mem_nhds rfl))
    have hev : j =ᶠ[𝓝 y] fun z => P.normal.symm ((eBr.symm c').1, (P'.normal z).2) := by
      filter_upwards [hU_open.mem_nhds rfl] with z hz
      have hz' : (P'.normal z).1 = c' := hz
      simp only [j, hz']
    exact hcomp.congr_of_eventuallyEq hev
  refine ⟨hp_quot, hp_marks, K, ⟨hgenus, hsp_fin, hsp⟩, hfib_p, f, j, hf_mdiff, hj_mdiff, ?_, ?_⟩
  · intro y
    have hnj : P.normal (j y) = ((eBr.symm (P'.normal y).1).1, (P'.normal y).2) :=
      P.normal.apply_symm_apply _
    have hj_mem : j y ∈ {x : P.marked.curve.N | ConnectedComponents.mk x = K}ᶜ := by
      rw [hE_eq]; show (P.normal (j y)).1 ≠ c₀; rw [hnj]; exact (eBr.symm (P'.normal y).1).2
    refine ⟨hj_mem, ?_⟩
    have hne : (P.normal (j y)).1 ≠ c₀ := by rw [hnj]; exact (eBr.symm (P'.normal y).1).2
    dsimp only [f]
    rw [dif_neg hne]
    have hsub : (⟨(P.normal (j y)).1, hne⟩ : {c : T.Branch // c ≠ c₀}) = eBr.symm (P'.normal y).1 :=
      Subtype.ext (congrArg Prod.fst hnj)
    have hsnd : (P.normal (j y)).2 = (P'.normal y).2 := congrArg Prod.snd hnj
    rw [hsub, hsnd, eBr.apply_symm_apply, Prod.mk.eta, P'.normal.symm_apply_apply]
  · intro x hx
    have hne : (P.normal x).1 ≠ c₀ := by
      change x ∉ {z : P.marked.curve.N | ConnectedComponents.mk z = K} at hx
      rw [hE_eq] at hx; exact hx
    have hnf : P'.normal (f x) = (eBr ⟨(P.normal x).1, hne⟩, (P.normal x).2) := by
      dsimp only [f]; rw [dif_neg hne, P'.normal.apply_symm_apply]
    refine ⟨?_, ?_⟩
    · dsimp only [j]; rw [hnf, eBr.symm_apply_apply, Prod.mk.eta, P.normal.symm_apply_apply]
    · dsimp only [p]
      apply P'.curve.injective
      rw [P'.commute, P'.curve.apply_symm_apply, P.commute, hnf]
      exact (hcomm (P.normal x).1 hne (P.normal x).2).symm

end TreeGraph

/-! ### 4. Incident bubble nodes and single-step constant bubble contraction -/

section BubbleContraction

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

/-- The finset of bubble nodes incident to a branch `c`. -/
def incidentNodes {k : ℕ} (T : AN.FloerCylinderTree k) (c : T.Branch) : Finset (Fin T.nBubble) :=
  Finset.univ.filter fun nd => (T.bubbleNode nd 0).1 = c ∨ (T.bubbleNode nd 1).1 = c

/-- The preimage on `c` of a bubble node `nd` incident to `c`. -/
def thisSide {k : ℕ} (T : AN.FloerCylinderTree k) (c : T.Branch) (nd : Fin T.nBubble) : T.Preimage :=
  if (T.bubbleNode nd 0).1 = c then T.bubbleNode nd 0 else T.bubbleNode nd 1

/-- The preimage on the OTHER branch of a bubble node `nd` incident to `c`. -/
def otherSide {k : ℕ} (T : AN.FloerCylinderTree k) (c : T.Branch) (nd : Fin T.nBubble) : T.Preimage :=
  if (T.bubbleNode nd 0).1 = c then T.bubbleNode nd 1 else T.bubbleNode nd 0

theorem thisSide_branch {k : ℕ} (T : AN.FloerCylinderTree k) {c : T.Branch} {nd : Fin T.nBubble}
    (h : nd ∈ incidentNodes T c) : (thisSide T c nd).1 = c := by
  rw [incidentNodes, Finset.mem_filter] at h
  unfold thisSide
  split_ifs with h0
  · exact h0
  · exact h.2.resolve_left h0

theorem otherSide_ne {k : ℕ} (T : AN.FloerCylinderTree k) {c : T.Branch} {nd : Fin T.nBubble}
    (_ : nd ∈ incidentNodes T c) : (otherSide T c nd).1 ≠ c := by
  unfold otherSide
  split_ifs with h0
  · rw [← h0]; exact (bubbleNode_sides_ne T nd).symm
  · exact h0

theorem otherSide_piece {k : ℕ} (T : AN.FloerCylinderTree k) {c : T.Branch} {nd : Fin T.nBubble}
    (h : nd ∈ incidentNodes T c) : T.pieceOf (otherSide T c nd).1 = T.pieceOf c := by
  rw [incidentNodes, Finset.mem_filter] at h
  unfold otherSide
  split_ifs with h0
  · rw [← h0]; exact (T.bubbleNode_piece nd).symm
  · have h1 : (T.bubbleNode nd 1).1 = c := h.2.resolve_left h0
    rw [← h1]; exact T.bubbleNode_piece nd

theorem incidentNodes_piece {k : ℕ} (T : AN.FloerCylinderTree k) {c : T.Branch} {nd : Fin T.nBubble}
    (h : nd ∈ incidentNodes T c) : T.pieceOf (T.bubbleNode nd 0).1 = T.pieceOf c := by
  rw [incidentNodes, Finset.mem_filter] at h
  rcases h.2 with h0 | h1
  · rw [h0]
  · rw [T.bubbleNode_piece nd, h1]

theorem otherSide_branch_ne_of_ne {k : ℕ} (T : AN.FloerCylinderTree k) {c : T.Branch}
    {nd₁ nd₂ : Fin T.nBubble} (h₁ : nd₁ ∈ incidentNodes T c) (h₂ : nd₂ ∈ incidentNodes T c)
    (hne : nd₁ ≠ nd₂) : (otherSide T c nd₁).1 ≠ (otherSide T c nd₂).1 := by
  intro heq
  apply hne
  apply bubbleNode_edge_injective T nd₁ nd₂
  have hs : ∀ nd ∈ incidentNodes T c,
      s((T.bubbleNode nd 0).1, (T.bubbleNode nd 1).1) = s(c, (otherSide T c nd).1) := by
    intro nd hnd
    rw [incidentNodes, Finset.mem_filter] at hnd
    unfold otherSide
    split_ifs with h0
    · rw [h0]
    · have h1 : (T.bubbleNode nd 1).1 = c := hnd.2.resolve_left h0
      rw [h1, Sym2.eq_swap]
  rw [hs nd₁ h₁, hs nd₂ h₂, heq]

theorem curveMk_thisSide_eq_otherSide {k : ℕ} (T : AN.FloerCylinderTree k) {c : T.Branch}
    {nd : Fin T.nBubble} :
    T.curveMk (thisSide T c nd) = T.curveMk (otherSide T c nd) := by
  unfold thisSide otherSide
  split_ifs
  · exact (T.curveMk_bubbleNode nd 1).symm
  · exact T.curveMk_bubbleNode nd 1

theorem otherSide_ne_otherSide {k : ℕ} (T : AN.FloerCylinderTree k) {c : T.Branch}
    {nd₁ nd₂ : Fin T.nBubble} (hne : nd₁ ≠ nd₂) :
    otherSide T c nd₁ ≠ otherSide T c nd₂ := by
  intro h
  unfold otherSide at h
  split_ifs at h with h1 h2 h2
  · exact hne (congrArg Prod.fst (@T.bubbleNode_injective (nd₁, 1) (nd₂, 1) h))
  · have h2 : (1 : Fin 2) = 0 := congrArg Prod.snd (@T.bubbleNode_injective (nd₁, 1) (nd₂, 0) h)
    exact absurd h2 (by decide)
  · have h2 : (0 : Fin 2) = 1 := congrArg Prod.snd (@T.bubbleNode_injective (nd₁, 0) (nd₂, 1) h)
    exact absurd h2 (by decide)
  · exact hne (congrArg Prod.fst (@T.bubbleNode_injective (nd₁, 0) (nd₂, 0) h))

/-- Every bubble branch has at least one incident bubble node. -/
theorem incidentNodes_nonempty_of_bubble {k : ℕ} (T : AN.FloerCylinderTree k)
    (c : T.Branch) (hcb : c ≠ T.main (T.pieceOf c)) :
    (incidentNodes T c).Nonempty := by
  let i := T.pieceOf c
  let V := {b : T.Branch | T.pieceOf b = i}
  have hconn := T.piece_connected i
  have hreach : ((AN.nodeAdjacency T.bubbleNode).induce V).Reachable
      ⟨c, rfl⟩ ⟨T.main i, T.main_piece i⟩ := hconn _ _
  obtain ⟨w⟩ := hreach
  have hgen : ∀ (a b : V) (w : ((AN.nodeAdjacency T.bubbleNode).induce V).Walk a b),
      a.1 = c → b.1 = T.main i → (incidentNodes T c).Nonempty := by
    intro a b w ha hb
    cases w with
    | nil => exact absurd (ha.symm.trans hb) hcb
    | @cons u v _ huv _ =>
      have hadj : (AN.nodeAdjacency T.bubbleNode).Adj c v.1 := ha ▸ huv
      have hrel : (∃ nd, (T.bubbleNode nd 0).1 = c ∧ (T.bubbleNode nd 1).1 = v.1) ∨
          (∃ nd, (T.bubbleNode nd 0).1 = v.1 ∧ (T.bubbleNode nd 1).1 = c) :=
        ((SimpleGraph.fromRel_adj _ _ _).mp hadj).2
      rcases hrel with ⟨nd, h0, _⟩ | ⟨nd, _, h1⟩
      · exact ⟨nd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h0⟩⟩
      · exact ⟨nd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h1⟩⟩
  exact hgen ⟨c, rfl⟩ ⟨T.main i, T.main_piece i⟩ w rfl rfl

/-- Special points on a bubble branch `c` in `P.marked` have cardinality at most
`(incidentNodes T c).card`. -/
theorem specialOn_bubble_ncard_le {k : ℕ} {T : AN.FloerCylinderTree k}
    (P : FloerCurvePresentation T) (c : T.Branch) (hcb : c ≠ T.main (T.pieceOf c)) :
    (DM.specialOn P.marked (ConnectedComponents.mk (P.normal.symm (c, OnePoint.infty)))).ncard ≤
      (incidentNodes T c).card := by
  obtain ⟨hE, _⟩ := presentation_component_of_branch P c
  let S : Finset P.marked.curve.N :=
    (incidentNodes T c).image fun nd => P.normal.symm (thisSide T c nd)
  have hsub : DM.specialOn P.marked (ConnectedComponents.mk (P.normal.symm (c, OnePoint.infty))) ⊆
      (S : Set P.marked.curve.N) := by
    intro x hx
    have hx_br : (P.normal x).1 = c := by
      have hmem : x ∈ {y : P.marked.curve.N | ConnectedComponents.mk y =
          ConnectedComponents.mk (P.normal.symm (c, OnePoint.infty))} := hx.1
      rw [hE] at hmem
      exact hmem
    have hnot_main : ∀ j : Fin k, c ≠ T.main j := fun j h => by
      have hj : T.pieceOf c = j := by rw [h, T.main_piece]
      exact hcb (hj.symm ▸ h)
    rcases hx.2 with ⟨y, hyne, hν⟩ | ⟨j, hj⟩
    · have hceq : T.curveMk (P.normal x) = T.curveMk (P.normal y) := by
        rw [← P.commute x, ← P.commute y, hν]
      have hne_p : P.normal x ≠ P.normal y := fun h => hyne (P.normal.injective h)
      rw [curveMk_eq_iff] at hceq
      rcases hceq with h | h | h
      · exact absurd h hne_p
      · rcases h with ⟨nd, h0, _⟩ | ⟨i, _, hp, _⟩
        · have hnd : nd ∈ incidentNodes T c :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (by rw [← h0, hx_br])⟩
          refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨nd, hnd, ?_⟩)
          have hts : thisSide T c nd = P.normal x := by
            unfold thisSide; rw [if_pos (by rw [← h0, hx_br]), ← h0]
          rw [hts, P.normal.symm_apply_apply]
        · exact absurd (hx_br.symm.trans (congrArg Prod.fst hp)) (hnot_main i)
      · rcases h with ⟨nd, _, h1⟩ | ⟨i, hi, _, hn⟩
        · have hnd : nd ∈ incidentNodes T c :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by rw [← h1, hx_br])⟩
          refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨nd, hnd, ?_⟩)
          have h0ne : (T.bubbleNode nd 0).1 ≠ c := by
            rw [← hx_br, h1]; exact bubbleNode_sides_ne T nd
          have hts : thisSide T c nd = P.normal x := by
            unfold thisSide; rw [if_neg h0ne, ← h1]
          rw [hts, P.normal.symm_apply_apply]
        · exact absurd (hx_br.symm.trans (congrArg Prod.fst hn)) (hnot_main ⟨i.val + 1, hi⟩)
    · exfalso
      have hceq : T.curveMk (P.normal x) = P.curve (P.marked.mark j) := by
        rw [← P.commute x, hj]
      fin_cases j
      · change T.curveMk (P.normal x) = P.curve (P.marked.mark 0) at hceq
        rw [P.minus] at hceq
        have hmp : T.markPoint 0 = T.curveMk (T.negPoint ⟨0, by have := T.one_le; omega⟩) :=
          (curveMk_negPoint_eq_markPoint T ⟨0, by have := T.one_le; omega⟩).symm
        rw [hmp, curveMk_eq_iff] at hceq
        rcases hceq with h | h | h
        · exact hnot_main ⟨0, by have := T.one_le; omega⟩ (hx_br.symm.trans (congrArg Prod.fst h))
        · rcases h with ⟨nd, _, h1⟩ | ⟨i, hi, _, hn⟩
          · exact (T.ends_ne_bubbleNode ⟨0, by have := T.one_le; omega⟩ nd 1).1 h1
          · have h0 := T.main_injective (congrArg Prod.fst hn)
            have hval := congrArg Fin.val h0
            dsimp at hval; omega
        · rcases h with ⟨nd, h0, _⟩ | ⟨i, hi, hp, _⟩
          · exact (T.ends_ne_bubbleNode ⟨0, by have := T.one_le; omega⟩ nd 0).1 h0
          · have h0 := T.main_injective (congrArg Prod.fst hp)
            have h2 := congrArg Prod.snd hp
            dsimp only [AN.FloerCylinderTree.negPoint, AN.FloerCylinderTree.posPoint] at h2
            rw [← h0] at h2
            exact T.negEnd_ne_posEnd _ h2
      · change T.curveMk (P.normal x) = P.curve (P.marked.mark 1) at hceq
        rw [P.plus] at hceq
        have hmp : T.markPoint (Fin.last k) = T.curveMk (T.posPoint ⟨k - 1, by have := T.one_le; omega⟩) := by
          have hlast : (⟨k - 1, by have := T.one_le; omega⟩ : Fin k).succ = Fin.last k := by
            apply Fin.ext; dsimp [Fin.last]; have := T.one_le; omega
          rw [← hlast]
          exact (curveMk_posPoint_eq_markPoint T ⟨k - 1, by have := T.one_le; omega⟩).symm
        rw [hmp, curveMk_eq_iff] at hceq
        rcases hceq with h | h | h
        · exact hnot_main ⟨k - 1, by have := T.one_le; omega⟩ (hx_br.symm.trans (congrArg Prod.fst h))
        · rcases h with ⟨nd, _, h1⟩ | ⟨i, hi, _, hn⟩
          · exact (T.ends_ne_bubbleNode ⟨k - 1, by have := T.one_le; omega⟩ nd 1).2 h1
          · have h0 := T.main_injective (congrArg Prod.fst hn)
            have h2 := congrArg Prod.snd hn
            dsimp only [AN.FloerCylinderTree.posPoint, AN.FloerCylinderTree.negPoint] at h2
            rw [h0] at h2
            exact (T.negEnd_ne_posEnd _).symm h2
        · rcases h with ⟨nd, h0, _⟩ | ⟨i, hi, hp, _⟩
          · exact (T.ends_ne_bubbleNode ⟨k - 1, by have := T.one_le; omega⟩ nd 0).2 h0
          · have h0 := T.main_injective (congrArg Prod.fst hp)
            have hval := congrArg Fin.val h0
            dsimp at hval; omega
  calc
    (DM.specialOn P.marked (ConnectedComponents.mk (P.normal.symm (c, OnePoint.infty)))).ncard
        ≤ (S : Set P.marked.curve.N).ncard := Set.ncard_le_ncard hsub S.finite_toSet
    _ = S.card := Set.ncard_coe_Finset S
    _ ≤ (incidentNodes T c).card := Finset.card_image_le

/-- Contracted cylinder tree obtained by deleting a single bubble branch `c₀` with at most 2
incident bubble nodes, keeping the remaining branches via `eBr` and remaining bubble nodes via `eNd`. -/
private noncomputable def eraseBubbleTree {k : ℕ} (T : AN.FloerCylinderTree k)
    (c₀ : T.Branch) (hcb : c₀ ≠ T.main (T.pieceOf c₀))
    (hcard : (incidentNodes T c₀).card ≤ 2)
    (nd₀ : Fin T.nBubble) (hnd₀ : nd₀ ∈ incidentNodes T c₀)
    {nB' nN' : ℕ}
    (eBr : {c : T.Branch // c ≠ c₀} ≃ Fin nB')
    (eNd : {nd : Fin T.nBubble // nd ≠ nd₀} ≃ Fin nN') :
    AN.FloerCylinderTree k := by
  classical
  let i₀ := T.pieceOf c₀
  have hmain_ne : ∀ i : Fin k, T.main i ≠ c₀ := by
    intro i h
    have hi : i = i₀ := by dsimp only [i₀]; rw [← h, T.main_piece]
    exact hcb (by change c₀ = T.main i₀; rw [← hi]; exact h.symm)
  let att : T.Preimage := otherSide T c₀ nd₀
  have hatt_ne : att.1 ≠ c₀ := otherSide_ne T hnd₀
  have hatt_piece : T.pieceOf att.1 = i₀ := otherSide_piece T hnd₀
  let att' : Fin nB' × AN.RiemannSphere := (eBr ⟨att.1, hatt_ne⟩, att.2)
  have hinc_unique : ∀ nd₁ nd₂ : Fin T.nBubble,
      nd₁ ∈ incidentNodes T c₀ → nd₂ ∈ incidentNodes T c₀ →
      nd₁ ≠ nd₀ → nd₂ ≠ nd₀ → nd₁ = nd₂ := by
    intro nd₁ nd₂ h1 h2 hne1 hne2
    by_contra hne12
    have hsub : ({nd₀, nd₁, nd₂} : Finset (Fin T.nBubble)) ⊆ incidentNodes T c₀ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hnd₀
      · exact h1
      · exact h2
    have h3 : ({nd₀, nd₁, nd₂} : Finset (Fin T.nBubble)).card = 3 := by
      rw [Finset.card_insert_of_not_mem (by simp [hne1.symm, hne2.symm]),
        Finset.card_insert_of_not_mem (by simp [hne12]), Finset.card_singleton]
    have hle := Finset.card_le_card hsub
    omega
  let mapPre : T.Preimage → Fin nB' × AN.RiemannSphere := fun q =>
    if h : q.1 = c₀ then att' else (eBr ⟨q.1, h⟩, q.2)
  let bubbleNode' : Fin nN' → Fin 2 → Fin nB' × AN.RiemannSphere :=
    fun m s => mapPre (T.bubbleNode (eNd.symm m).1 s)
  let pieceOf' : Fin nB' → Fin k := fun c' => T.pieceOf (eBr.symm c').1
  let main' : Fin k → Fin nB' := fun i => eBr ⟨T.main i, hmain_ne i⟩
  have hpieceOf'_mapPre : ∀ q : T.Preimage, pieceOf' (mapPre q).1 = T.pieceOf q.1 := by
    intro q
    dsimp only [mapPre]
    split_ifs with h
    · dsimp only [pieceOf', att']; rw [Equiv.symm_apply_apply, hatt_piece, h]
    · dsimp only [pieceOf']; rw [Equiv.symm_apply_apply]
  exact {
    one_le := T.one_le
    nBranch := nB'
    nBubble := nN'
    pieceOf := pieceOf'
    main := main'
    main_piece := fun i => by dsimp only [pieceOf', main']; rw [Equiv.symm_apply_apply]; exact T.main_piece i
    negEnd := T.negEnd
    posEnd := T.posEnd
    negEnd_ne_posEnd := T.negEnd_ne_posEnd
    bubbleNode := bubbleNode'
    bubbleNode_piece := fun m => by
      dsimp only [bubbleNode']
      rw [hpieceOf'_mapPre, hpieceOf'_mapPre]
      exact T.bubbleNode_piece _
    bubbleNode_injective := by
      rintro ⟨m₁, s₁⟩ ⟨m₂, s₂⟩ heq
      dsimp only [bubbleNode', mapPre] at heq
      have hm₁_ne : (eNd.symm m₁).1 ≠ nd₀ := (eNd.symm m₁).2
      have hm₂_ne : (eNd.symm m₂).1 ≠ nd₀ := (eNd.symm m₂).2
      split_ifs at heq with h1 h2 h2
      · -- Both sides were on `c₀`, so both `(eNd.symm m₁).1` and `(eNd.symm m₂).1` are in `incidentNodes T c₀ \ {nd₀}`.
        have hinc1 : (eNd.symm m₁).1 ∈ incidentNodes T c₀ := by
          rw [incidentNodes, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩; fin_cases s₁
          · exact Or.inl h1
          · exact Or.inr h1
        have hinc2 : (eNd.symm m₂).1 ∈ incidentNodes T c₀ := by
          rw [incidentNodes, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩; fin_cases s₂
          · exact Or.inl h2
          · exact Or.inr h2
        have hnd_eq : (eNd.symm m₁).1 = (eNd.symm m₂).1 :=
          hinc_unique _ _ hinc1 hinc2 hm₁_ne hm₂_ne
        have hm_eq : m₁ = m₂ := eNd.symm.injective (Subtype.ext hnd_eq)
        subst hm_eq
        have hs_eq : s₁ = s₂ := by
          fin_cases s₁ <;> fin_cases s₂
          · rfl
          · exact absurd (h1.trans h2.symm) (bubbleNode_sides_ne T _)
          · exact absurd (h2.trans h1.symm) (bubbleNode_sides_ne T _)
          · rfl
        exact Prod.ext rfl hs_eq
      · dsimp only [att'] at heq
        have ⟨hfst, hsnd⟩ := Prod.mk.inj heq
        have hbr : att.1 = (T.bubbleNode (eNd.symm m₂).1 s₂).1 :=
          congrArg Subtype.val (eBr.injective hfst)
        have hpt : att = T.bubbleNode (eNd.symm m₂).1 s₂ := Prod.ext hbr hsnd
        unfold att otherSide at hpt
        split_ifs at hpt
        · exact absurd (congrArg Prod.fst (@T.bubbleNode_injective (nd₀, 1)
            ((eNd.symm m₂).1, s₂) hpt)) hm₂_ne.symm
        · exact absurd (congrArg Prod.fst (@T.bubbleNode_injective (nd₀, 0)
            ((eNd.symm m₂).1, s₂) hpt)) hm₂_ne.symm
      · dsimp only [att'] at heq
        have ⟨hfst, hsnd⟩ := Prod.mk.inj heq
        have hbr : (T.bubbleNode (eNd.symm m₁).1 s₁).1 = att.1 :=
          congrArg Subtype.val (eBr.injective hfst)
        have hpt : T.bubbleNode (eNd.symm m₁).1 s₁ = att := Prod.ext hbr hsnd
        unfold att otherSide at hpt
        split_ifs at hpt
        · exact absurd (congrArg Prod.fst (@T.bubbleNode_injective ((eNd.symm m₁).1, s₁)
            (nd₀, 1) hpt)) hm₁_ne
        · exact absurd (congrArg Prod.fst (@T.bubbleNode_injective ((eNd.symm m₁).1, s₁)
            (nd₀, 0) hpt)) hm₁_ne
      · have ⟨hfst, hsnd⟩ := Prod.mk.inj heq
        have hbr : (T.bubbleNode (eNd.symm m₁).1 s₁).1 = (T.bubbleNode (eNd.symm m₂).1 s₂).1 :=
          congrArg Subtype.val (eBr.injective hfst)
        have hpt : T.bubbleNode (eNd.symm m₁).1 s₁ = T.bubbleNode (eNd.symm m₂).1 s₂ :=
          Prod.ext hbr hsnd
        have hpair := @T.bubbleNode_injective ((eNd.symm m₁).1, s₁) ((eNd.symm m₂).1, s₂) hpt
        have ⟨hp1, hp2⟩ := Prod.mk.inj hpair
        exact Prod.ext (eNd.symm.injective (Subtype.ext hp1)) hp2
    ends_ne_bubbleNode := by
      intro i m s
      dsimp only [main', bubbleNode', mapPre]
      split_ifs with h
      · constructor <;> intro heq
        · dsimp only [att'] at heq
          have hbr : T.main i = att.1 := congrArg Subtype.val (eBr.injective (congrArg Prod.fst heq))
          have hsnd : T.negEnd i = att.2 := congrArg Prod.snd heq
          have hpt : (T.main i, T.negEnd i) = att := Prod.ext hbr hsnd
          unfold att otherSide at hpt
          split_ifs at hpt
          · exact (T.ends_ne_bubbleNode i nd₀ 1).1 hpt
          · exact (T.ends_ne_bubbleNode i nd₀ 0).1 hpt
        · dsimp only [att'] at heq
          have hbr : T.main i = att.1 := congrArg Subtype.val (eBr.injective (congrArg Prod.fst heq))
          have hsnd : T.posEnd i = att.2 := congrArg Prod.snd heq
          have hpt : (T.main i, T.posEnd i) = att := Prod.ext hbr hsnd
          unfold att otherSide at hpt
          split_ifs at hpt
          · exact (T.ends_ne_bubbleNode i nd₀ 1).2 hpt
          · exact (T.ends_ne_bubbleNode i nd₀ 0).2 hpt
      · constructor <;> intro heq
        · have hbr : T.main i = (T.bubbleNode (eNd.symm m).1 s).1 :=
            congrArg Subtype.val (eBr.injective (congrArg Prod.fst heq))
          have hsnd : T.negEnd i = (T.bubbleNode (eNd.symm m).1 s).2 := congrArg Prod.snd heq
          exact (T.ends_ne_bubbleNode i (eNd.symm m).1 s).1 (Prod.ext hbr hsnd)
        · have hbr : T.main i = (T.bubbleNode (eNd.symm m).1 s).1 :=
            congrArg Subtype.val (eBr.injective (congrArg Prod.fst heq))
          have hsnd : T.posEnd i = (T.bubbleNode (eNd.symm m).1 s).2 := congrArg Prod.snd heq
          exact (T.ends_ne_bubbleNode i (eNd.symm m).1 s).2 (Prod.ext hbr hsnd)
    piece_connected := by
      intro i
      let V := {c : T.Branch | T.pieceOf c = i}
      let V' := {c' : Fin nB' | pieceOf' c' = i}
      let G := (AN.nodeAdjacency T.bubbleNode).induce V
      let G' := (AN.nodeAdjacency bubbleNode').induce V'
      have hne_V' : Nonempty V' :=
        ⟨⟨main' i, by show pieceOf' (main' i) = i; dsimp only [pieceOf', main']; rw [Equiv.symm_apply_apply]; exact T.main_piece i⟩⟩
      let toV' : ∀ (a : V) (_ : a.1 ≠ c₀), V' := fun a ha =>
        ⟨eBr ⟨a.1, ha⟩, by show pieceOf' (eBr ⟨a.1, ha⟩) = i; dsimp only [pieceOf']; rw [Equiv.symm_apply_apply]; exact a.2⟩
      -- Every edge `(a, b)` of `G` with `a ≠ c₀` and `b ≠ c₀` becomes an edge of `G'`.
      have hedge_surv : ∀ (a b : V) (ha : a.1 ≠ c₀) (hb : b.1 ≠ c₀),
          G.Adj a b → G'.Adj (toV' a ha) (toV' b hb) := by
        intro a b ha hb hab
        have hne : a.1 ≠ b.1 := fun h => hab.ne (Subtype.ext h)
        have hrel : (∃ nd, (T.bubbleNode nd 0).1 = a.1 ∧ (T.bubbleNode nd 1).1 = b.1) ∨
            (∃ nd, (T.bubbleNode nd 0).1 = b.1 ∧ (T.bubbleNode nd 1).1 = a.1) := by
          have hab' : (AN.nodeAdjacency T.bubbleNode).Adj a.1 b.1 := hab
          exact ((SimpleGraph.fromRel_adj _ _ _).mp hab').2
        have hne' : (toV' a ha).1 ≠ (toV' b hb).1 := fun h =>
          hne (congrArg (fun x : {c : T.Branch // c ≠ c₀} => x.1) (eBr.injective h))
        change (AN.nodeAdjacency bubbleNode').Adj (toV' a ha).1 (toV' b hb).1
        refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne', ?_⟩
        rcases hrel with ⟨nd, h0, h1⟩ | ⟨nd, h0, h1⟩
        · have hnd_ne : nd ≠ nd₀ := by
            intro h; subst h
            rcases (Finset.mem_filter.mp hnd₀).2 with hc0 | hc1
            · exact ha (h0.symm.trans hc0)
            · exact hb (h1.symm.trans hc1)
          left
          refine ⟨eNd ⟨nd, hnd_ne⟩, ?_, ?_⟩
          · dsimp only [bubbleNode', mapPre, toV']; rw [Equiv.symm_apply_apply, dif_neg (h0.symm ▸ ha)]
            exact congrArg eBr (Subtype.ext h0)
          · dsimp only [bubbleNode', mapPre, toV']; rw [Equiv.symm_apply_apply, dif_neg (h1.symm ▸ hb)]
            exact congrArg eBr (Subtype.ext h1)
        · have hnd_ne : nd ≠ nd₀ := by
            intro h; subst h
            rcases (Finset.mem_filter.mp hnd₀).2 with hc0 | hc1
            · exact hb (h0.symm.trans hc0)
            · exact ha (h1.symm.trans hc1)
          right
          refine ⟨eNd ⟨nd, hnd_ne⟩, ?_, ?_⟩
          · dsimp only [bubbleNode', mapPre, toV']; rw [Equiv.symm_apply_apply, dif_neg (h0.symm ▸ hb)]
            exact congrArg eBr (Subtype.ext h0)
          · dsimp only [bubbleNode', mapPre, toV']; rw [Equiv.symm_apply_apply, dif_neg (h1.symm ▸ ha)]
            exact congrArg eBr (Subtype.ext h1)
      -- Every two distinct neighbors `a ≠ b` of `c₀` in `G` become adjacent in `G'` (bridge edge!).
      have hedge_bridge : ∀ (a b : V) (ha : a.1 ≠ c₀) (hb : b.1 ≠ c₀) (hab : a.1 ≠ b.1)
          (hc : T.pieceOf c₀ = i),
          G.Adj a ⟨c₀, hc⟩ → G.Adj ⟨c₀, hc⟩ b →
          G'.Adj (toV' a ha) (toV' b hb) := by
        intro a b ha hb hab hc hadja hadjb
        have hfind : ∀ (u : V) (hu : u.1 ≠ c₀), G.Adj u ⟨c₀, hc⟩ →
            ∃ nd ∈ incidentNodes T c₀, (otherSide T c₀ nd).1 = u.1 := by
          intro u hu hadju
          have hrel : (∃ nd, (T.bubbleNode nd 0).1 = u.1 ∧ (T.bubbleNode nd 1).1 = c₀) ∨
              (∃ nd, (T.bubbleNode nd 0).1 = c₀ ∧ (T.bubbleNode nd 1).1 = u.1) := by
            have hadju' : (AN.nodeAdjacency T.bubbleNode).Adj u.1 c₀ := hadju
            exact ((SimpleGraph.fromRel_adj _ _ _).mp hadju').2
          rcases hrel with ⟨nd, h0, h1⟩ | ⟨nd, h0, h1⟩
          · refine ⟨nd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h1⟩, ?_⟩
            unfold otherSide; rw [if_neg (h0.symm ▸ hu)]; exact h0
          · refine ⟨nd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h0⟩, ?_⟩
            unfold otherSide; rw [if_pos h0]; exact h1
        obtain ⟨ndA, hndA, hotherA⟩ := hfind a ha hadja
        obtain ⟨ndB, hndB, hotherB⟩ := hfind b hb hadjb.symm
        have hndAB : ndA ≠ ndB := fun h => hab (hotherA.symm.trans (h ▸ hotherB))
        have hne' : (toV' a ha).1 ≠ (toV' b hb).1 := fun h =>
          hab (congrArg (fun x : {c : T.Branch // c ≠ c₀} => x.1) (eBr.injective h))
        change (AN.nodeAdjacency bubbleNode').Adj (toV' a ha).1 (toV' b hb).1
        refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne', ?_⟩
        by_cases hA0 : ndA = nd₀
        · have hB_ne : ndB ≠ nd₀ := hA0 ▸ hndAB.symm
          have hotherA' : (otherSide T c₀ nd₀).1 = a.1 := hA0 ▸ hotherA
          have hB_inc : (T.bubbleNode ndB 0).1 = c₀ ∨ (T.bubbleNode ndB 1).1 = c₀ :=
            (Finset.mem_filter.mp hndB).2
          rcases hB_inc with hB0 | hB1
          · left
            refine ⟨eNd ⟨ndB, hB_ne⟩, ?_, ?_⟩
            · dsimp only [bubbleNode', mapPre, toV']
              rw [Equiv.symm_apply_apply, dif_pos hB0]
              exact congrArg eBr (Subtype.ext hotherA')
            · dsimp only [bubbleNode', mapPre, toV']
              have h1ne : (T.bubbleNode ndB 1).1 ≠ c₀ := hB0 ▸ (bubbleNode_sides_ne T ndB).symm
              rw [Equiv.symm_apply_apply, dif_neg h1ne]
              exact congrArg eBr (Subtype.ext (by unfold otherSide at hotherB; rw [if_pos hB0] at hotherB; exact hotherB))
          · right
            refine ⟨eNd ⟨ndB, hB_ne⟩, ?_, ?_⟩
            · dsimp only [bubbleNode', mapPre, toV']
              have h0ne : (T.bubbleNode ndB 0).1 ≠ c₀ := hB1 ▸ bubbleNode_sides_ne T ndB
              rw [Equiv.symm_apply_apply, dif_neg h0ne]
              exact congrArg eBr (Subtype.ext (by unfold otherSide at hotherB; rw [if_neg h0ne] at hotherB; exact hotherB))
            · dsimp only [bubbleNode', mapPre, toV']
              rw [Equiv.symm_apply_apply, dif_pos hB1]
              exact congrArg eBr (Subtype.ext hotherA')
        · have hB0 : ndB = nd₀ := by
            by_contra hBne
            exact hndAB (hinc_unique ndA ndB hndA hndB hA0 hBne)
          have hotherB' : (otherSide T c₀ nd₀).1 = b.1 := hB0 ▸ hotherB
          have hA_inc : (T.bubbleNode ndA 0).1 = c₀ ∨ (T.bubbleNode ndA 1).1 = c₀ :=
            (Finset.mem_filter.mp hndA).2
          rcases hA_inc with hA0' | hA1'
          · right
            refine ⟨eNd ⟨ndA, hA0⟩, ?_, ?_⟩
            · dsimp only [bubbleNode', mapPre, toV']
              rw [Equiv.symm_apply_apply, dif_pos hA0']
              exact congrArg eBr (Subtype.ext hotherB')
            · dsimp only [bubbleNode', mapPre, toV']
              have h1ne : (T.bubbleNode ndA 1).1 ≠ c₀ := hA0' ▸ (bubbleNode_sides_ne T ndA).symm
              rw [Equiv.symm_apply_apply, dif_neg h1ne]
              exact congrArg eBr (Subtype.ext (by unfold otherSide at hotherA; rw [if_pos hA0'] at hotherA; exact hotherA))
          · left
            refine ⟨eNd ⟨ndA, hA0⟩, ?_, ?_⟩
            · dsimp only [bubbleNode', mapPre, toV']
              have h0ne : (T.bubbleNode ndA 0).1 ≠ c₀ := hA1' ▸ bubbleNode_sides_ne T ndA
              rw [Equiv.symm_apply_apply, dif_neg h0ne]
              exact congrArg eBr (Subtype.ext (by unfold otherSide at hotherA; rw [if_neg h0ne] at hotherA; exact hotherA))
            · dsimp only [bubbleNode', mapPre, toV']
              rw [Equiv.symm_apply_apply, dif_pos hA1']
              exact congrArg eBr (Subtype.ext hotherB')
      -- Walk-compression induction on `L = w.length`: any walk in `G` between vertices `≠ c₀`
      -- gives reachability in `G'`.
      have hwalk : ∀ (L : ℕ) (a b : V) (w : G.Walk a b), w.length ≤ L →
          (ha : a.1 ≠ c₀) → (hb : b.1 ≠ c₀) →
          G'.Reachable (toV' a ha) (toV' b hb) := by
        intro L
        induction L with
        | zero =>
          intro a b w hw ha hb
          cases w with
          | nil => exact SimpleGraph.Reachable.refl _
          | cons _ _ => simp at hw
        | succ L ih =>
          intro a b w hw ha hb
          cases w with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons _ u _ hadj w' =>
            by_cases hu : u.1 = c₀
            · cases w' with
              | nil => exact absurd hu hb
              | @cons _ v _ hadj2 w'' =>
                have hv : v.1 ≠ c₀ := fun h => hadj2.ne (Subtype.ext (hu.trans h.symm))
                have hlen : w''.length ≤ L := by simp at hw; omega
                have hrest := ih v b w'' hlen hv hb
                by_cases hav : a.1 = v.1
                · have heq_av : toV' a ha = toV' v hv :=
                    Subtype.ext (congrArg eBr (Subtype.ext hav))
                  rw [heq_av]; exact hrest
                · have huc : T.pieceOf c₀ = i := hu ▸ u.2
                  have hu_eq : u = ⟨c₀, huc⟩ := Subtype.ext hu
                  rw [hu_eq] at hadj hadj2
                  exact (hedge_bridge a v ha hv hav huc hadj hadj2).reachable.trans hrest
            · have hlen : w'.length ≤ L := by simp at hw; omega
              exact (hedge_surv a u ha hu hadj).reachable.trans (ih u b w' hlen hu hb)
      refine (SimpleGraph.connected_iff G').mpr ⟨fun x y => ?_, hne_V'⟩
      let ax : V := ⟨(eBr.symm x.1).1, x.2⟩
      let by_ : V := ⟨(eBr.symm y.1).1, y.2⟩
      obtain ⟨w⟩ := (T.piece_connected i) ax by_
      have hr := hwalk w.length ax by_ w le_rfl (eBr.symm x.1).2 (eBr.symm y.1).2
      have hx_eq : toV' ax (eBr.symm x.1).2 = x := Subtype.ext (by simp [toV', ax])
      have hy_eq : toV' by_ (eBr.symm y.1).2 = y := Subtype.ext (by simp [toV', by_])
      rwa [hx_eq, hy_eq] at hr
    piece_card := by
      intro i
      have hcard_old := T.piece_card i
      have hbr_card : (Finset.univ.filter fun c' : Fin nB' => pieceOf' c' = i).card =
          ((Finset.univ.filter fun c : T.Branch => T.pieceOf c = i).erase c₀).card := by
        refine Finset.card_bij (fun c' _ => (eBr.symm c').1) ?_ ?_ ?_
        · intro c' hc'
          rw [Finset.mem_filter] at hc'
          rw [Finset.mem_erase, Finset.mem_filter]
          exact ⟨(eBr.symm c').2, Finset.mem_univ _, hc'.2⟩
        · intro c₁ _ c₂ _ heq
          exact eBr.symm.injective (Subtype.ext heq)
        · intro c hc
          rw [Finset.mem_erase, Finset.mem_filter] at hc
          refine ⟨eBr ⟨c, hc.1⟩, ?_, by simp⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by dsimp only [pieceOf']; rw [Equiv.symm_apply_apply]; exact hc.2.2⟩
      have hnd_card : (Finset.univ.filter fun m : Fin nN' => pieceOf' (bubbleNode' m 0).1 = i).card =
          ((Finset.univ.filter fun nd : Fin T.nBubble => T.pieceOf (T.bubbleNode nd 0).1 = i).erase nd₀).card := by
        refine Finset.card_bij (fun m _ => (eNd.symm m).1) ?_ ?_ ?_
        · intro m hm
          rw [Finset.mem_filter] at hm
          rw [Finset.mem_erase, Finset.mem_filter]
          refine ⟨(eNd.symm m).2, Finset.mem_univ _, ?_⟩
          have hp := hm.2
          dsimp only [bubbleNode'] at hp
          rwa [hpieceOf'_mapPre] at hp
        · intro m₁ _ m₂ _ heq
          exact eNd.symm.injective (Subtype.ext heq)
        · intro nd hnd
          rw [Finset.mem_erase, Finset.mem_filter] at hnd
          refine ⟨eNd ⟨nd, hnd.1⟩, ?_, by simp⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          dsimp only [bubbleNode']
          rw [hpieceOf'_mapPre, Equiv.symm_apply_apply]
          exact hnd.2.2
      rw [hbr_card, hnd_card]
      by_cases hi : i = i₀
      · subst hi
        have hc₀_mem : c₀ ∈ Finset.univ.filter (fun c : T.Branch => T.pieceOf c = i₀) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have hnd₀_mem : nd₀ ∈ Finset.univ.filter (fun nd : Fin T.nBubble => T.pieceOf (T.bubbleNode nd 0).1 = i₀) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, incidentNodes_piece T hnd₀⟩
        have h1 := Finset.card_erase_of_mem hc₀_mem
        have h2 := Finset.card_erase_of_mem hnd₀_mem
        have hpos_nd : 0 < (Finset.univ.filter fun nd : Fin T.nBubble => T.pieceOf (T.bubbleNode nd 0).1 = i₀).card :=
          Finset.card_pos.mpr ⟨nd₀, hnd₀_mem⟩
        have hcard_i₀ : (Finset.univ.filter fun nd : Fin T.nBubble => T.pieceOf (T.bubbleNode nd 0).1 = i₀).card + 1 =
            (Finset.univ.filter fun c : T.Branch => T.pieceOf c = i₀).card := T.piece_card i₀
        rw [h1, h2]
        omega
      · have hc₀_nmem : c₀ ∉ Finset.univ.filter (fun c : T.Branch => T.pieceOf c = i) := by
          rw [Finset.mem_filter]; exact fun h => hi h.2.symm
        have hnd₀_nmem : nd₀ ∉ Finset.univ.filter (fun nd : Fin T.nBubble => T.pieceOf (T.bubbleNode nd 0).1 = i) := by
          rw [Finset.mem_filter]; exact fun h => hi ((incidentNodes_piece T hnd₀).symm.trans h.2).symm
        rw [Finset.erase_eq_of_not_mem hc₀_nmem, Finset.erase_eq_of_not_mem hnd₀_nmem]
        exact hcard_old
    cylinder := fun i c' x => T.cylinder i (eBr.symm c').1 x
    cylinder_holomorphic := fun i c' hc' => by
      have hdom : AN.cylinderDomain main' T.negEnd T.posEnd i c' =
          AN.cylinderDomain T.main T.negEnd T.posEnd i (eBr.symm c').1 := by
        unfold AN.cylinderDomain
        have hiff : c' = main' i ↔ (eBr.symm c').1 = T.main i := by
          constructor
          · intro h; rw [h]; simp [main']
          · intro h; apply eBr.symm.injective; exact Subtype.ext (by simp [main', h])
        by_cases h : c' = main' i
        · rw [if_pos h, if_pos (hiff.mp h)]
        · rw [if_neg h, if_neg (mt hiff.mpr h)]
      rw [hdom]
      exact T.cylinder_holomorphic i (eBr.symm c').1 hc'
    cylinder_node := by
      intro m
      let nd := (eNd.symm m).1
      have hnode_eq : ∀ s : Fin 2,
          T.cylinder (pieceOf' (bubbleNode' m 0).1) (eBr.symm (bubbleNode' m s).1).1 (bubbleNode' m s).2 =
            T.cylinder (T.pieceOf (T.bubbleNode nd 0).1) (T.bubbleNode nd s).1 (T.bubbleNode nd s).2 := by
        intro s
        have hp0 : pieceOf' (bubbleNode' m 0).1 = T.pieceOf (T.bubbleNode nd 0).1 :=
          hpieceOf'_mapPre _
        rw [hp0]
        dsimp only [bubbleNode', mapPre]
        split_ifs with h
        · dsimp only [att']
          rw [Equiv.symm_apply_apply]
          have hpi : T.pieceOf (T.bubbleNode nd 0).1 = i₀ := by
            fin_cases s
            · exact h.symm ▸ rfl
            · rw [T.bubbleNode_piece nd]; exact h.symm ▸ rfl
          rw [hpi]
          have hcyl_nd₀ : T.cylinder i₀ att.1 att.2 = T.cylinder i₀ (thisSide T c₀ nd₀).1 (thisSide T c₀ nd₀).2 := by
            have h0 := T.cylinder_node nd₀
            rw [incidentNodes_piece T hnd₀] at h0
            unfold att otherSide thisSide
            split_ifs
            · exact h0.symm
            · exact h0
          rw [hcyl_nd₀]
          have hts_br : (thisSide T c₀ nd₀).1 = c₀ := thisSide_branch T hnd₀
          have hconst_c := cylinder_const_on_bubble T i₀ c₀ rfl hcb (thisSide T c₀ nd₀).2 (T.bubbleNode nd s).2
          rw [hts_br]
          conv_rhs => rw [h]
          exact hconst_c
        · rw [Equiv.symm_apply_apply]
      exact (hnode_eq 0).trans ((T.cylinder_node nd).trans (hnode_eq 1).symm)
    cylinder_main_bijective := fun i => by
      have h1 : (eBr.symm (main' i)).1 = T.main i := by simp [main']
      have hfun : (fun x : {x : AN.RiemannSphere // x ≠ T.negEnd i ∧ x ≠ T.posEnd i} =>
            T.cylinder i (eBr.symm (main' i)).1 x.1) =
          (fun x => T.cylinder i (T.main i) x.1) := by
        funext x; rw [h1]
      rw [hfun]; exact T.cylinder_main_bijective i
    cylinder_tendsto_neg := fun i => by
      have h1 : (eBr.symm (main' i)).1 = T.main i := by simp [main']
      have hfun : (fun x : AN.RiemannSphere => (T.cylinder i (eBr.symm (main' i)).1 x).2) =
          (fun x => (T.cylinder i (T.main i) x).2) := by
        funext x; rw [h1]
      rw [hfun]; exact T.cylinder_tendsto_neg i
    cylinder_tendsto_pos := fun i => by
      have h1 : (eBr.symm (main' i)).1 = T.main i := by simp [main']
      have hfun : (fun x : AN.RiemannSphere => (T.cylinder i (eBr.symm (main' i)).1 x).2) =
          (fun x => (T.cylinder i (T.main i) x).2) := by
        funext x; rw [h1]
      rw [hfun]; exact T.cylinder_tendsto_pos i
  }

omit [FiniteDimensional ℝ E] in
/-- Unified single-step contraction of an unstable constant bubble branch `c₀`
(`c₀ ≠ T.main (T.pieceOf c₀)`, `(incidentNodes T c₀).card ≤ 2`, `map` constant on `c₀`). -/
theorem contractOneBubble {k₀ : ℕ} {b₀ : FloerTrajectory σ γm γp k₀}
    {P₀ : FloerCurvePresentation b₀.tree}
    (hTP : TreePresentationAll)
    (st : ContractionState b₀ P₀)
    (c₀ : st.traj.tree.Branch) (hcb : c₀ ≠ st.traj.tree.main (st.traj.tree.pieceOf c₀))
    (hcard : (incidentNodes st.traj.tree c₀).card ≤ 2)
    (hconst : ∀ x y : AN.RiemannSphere,
      st.traj.building.map (st.traj.tree.pieceOf c₀) c₀ x =
        st.traj.building.map (st.traj.tree.pieceOf c₀) c₀ y) :
    ∃ st' : ContractionState b₀ P₀,
      st'.k = st.k ∧ st'.traj.tree.nBranch < st.traj.tree.nBranch := by
  classical
  let T := st.traj.tree
  let i₀ := T.pieceOf c₀
  obtain ⟨nd₀, hnd₀⟩ := incidentNodes_nonempty_of_bubble T c₀ hcb
  let nB' : ℕ := Fintype.card {c : T.Branch // c ≠ c₀}
  let eBr : {c : T.Branch // c ≠ c₀} ≃ Fin nB' := Fintype.equivFin _
  let nN' : ℕ := Fintype.card {nd : Fin T.nBubble // nd ≠ nd₀}
  let eNd : {nd : Fin T.nBubble // nd ≠ nd₀} ≃ Fin nN' := Fintype.equivFin _
  have hnB'_lt : nB' < T.nBranch := by
    have hcard_eq : nB' = (Finset.univ.erase c₀).card := by
      change Fintype.card {c : T.Branch // c ≠ c₀} = _
      rw [Fintype.card_subtype]
      congr 1; ext c; simp
    rw [hcard_eq, Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, Fintype.card_fin]
    have hpos : 0 < T.nBranch := Fin.pos c₀
    exact Nat.sub_lt hpos Nat.zero_lt_one
  have hmain_ne : ∀ i : Fin st.k, T.main i ≠ c₀ := by
    intro i h
    have hi : i = i₀ := by dsimp only [i₀]; rw [← h, T.main_piece]
    exact hcb (by change c₀ = T.main i₀; rw [← hi]; exact h.symm)
  let att : T.Preimage := otherSide T c₀ nd₀
  have hatt_ne : att.1 ≠ c₀ := otherSide_ne T hnd₀
  have hatt_piece : T.pieceOf att.1 = i₀ := otherSide_piece T hnd₀
  let att' : Fin nB' × AN.RiemannSphere := (eBr ⟨att.1, hatt_ne⟩, att.2)
  let mapPre : T.Preimage → Fin nB' × AN.RiemannSphere := fun q =>
    if h : q.1 = c₀ then att' else (eBr ⟨q.1, h⟩, q.2)
  let T' : AN.FloerCylinderTree st.k := eraseBubbleTree T c₀ hcb hcard nd₀ hnd₀ eBr eNd
  have hT'_piece : ∀ c' : T'.Branch, T'.pieceOf c' = T.pieceOf (eBr.symm c').1 := fun _ => rfl
  have hT'_main : ∀ i : Fin st.k, T'.main i = eBr ⟨T.main i, hmain_ne i⟩ := fun _ => rfl
  have hT'_bubble : ∀ m s, T'.bubbleNode m s = mapPre (T.bubbleNode (eNd.symm m).1 s) := fun _ _ => rfl
  have hT'_pos : ∀ i : Fin st.k, T'.posPoint i = (eBr ⟨T.main i, hmain_ne i⟩, T.posEnd i) := fun _ => rfl
  have hT'_neg : ∀ i : Fin st.k, T'.negPoint i = (eBr ⟨T.main i, hmain_ne i⟩, T.negEnd i) := fun _ => rfl
  have hpieceOf'_mapPre : ∀ q : T.Preimage, T'.pieceOf (mapPre q).1 = T.pieceOf q.1 := by
    intro q
    dsimp only [mapPre]
    split_ifs with h
    · rw [hT'_piece]; dsimp only [att']; rw [Equiv.symm_apply_apply, hatt_piece, h]
    · rw [hT'_piece]; rw [Equiv.symm_apply_apply]
  -- Build the contracted smooth building `building'` and solved trajectory `traj'`.
  let map' : Fin st.k → T'.Branch → AN.RiemannSphere → X :=
    fun i c' x => st.traj.building.map i (eBr.symm c').1 x
  have hmainCyl_eq : ∀ i : Fin st.k,
      T'.mainCylinderMap map' i = T.mainCylinderMap st.traj.building.map i := by
    intro i; funext q
    unfold AN.FloerCylinderTree.mainCylinderMap map'
    have hme : T'.mainEquiv i = T.mainEquiv i := by
      apply Equiv.ext
      rintro ⟨x, hx⟩
      show T.cylinder i (eBr.symm (T'.main i)).1 x = T.cylinder i (T.main i) x
      rw [hT'_main, eBr.symm_apply_apply]
    have h1 : (eBr.symm (T'.main i)).1 = T.main i := by
      rw [hT'_main, eBr.symm_apply_apply]
    rw [h1, hme]; rfl
  have hdom_eq : ∀ (i : Fin st.k) (c' : T'.Branch),
      AN.cylinderDomain T'.main T'.negEnd T'.posEnd i c' =
        AN.cylinderDomain T.main T.negEnd T.posEnd i (eBr.symm c').1 := by
    intro i c'
    unfold AN.cylinderDomain
    have hiff : c' = T'.main i ↔ (eBr.symm c').1 = T.main i := by
      constructor
      · intro h; rw [h]; change (eBr.symm (eBr ⟨T.main i, hmain_ne i⟩)).1 = T.main i; rw [eBr.symm_apply_apply]
      · intro h; apply eBr.symm.injective; apply Subtype.ext
        change (eBr.symm c').1 = (eBr.symm (eBr ⟨T.main i, hmain_ne i⟩)).1
        rw [eBr.symm_apply_apply]; exact h
    by_cases h : c' = T'.main i
    · rw [if_pos h, if_pos (hiff.mp h)]; rfl
    · rw [if_neg h, if_neg (mt hiff.mpr h)]
  let building' : AN.FloerSmoothBuilding σ T' st.traj.line γm γp := {
    orbit := st.traj.building.orbit
    orbit_first := st.traj.building.orbit_first
    orbit_last := st.traj.building.orbit_last
    map := map'
    map_smooth := fun i c' hc' => by
      rw [hdom_eq]
      exact st.traj.building.map_smooth i (eBr.symm c').1 hc'
    map_node := by
      intro m
      let nd := (eNd.symm m).1
      have hnode_eq : ∀ s : Fin 2,
          map' (T'.pieceOf (T'.bubbleNode m 0).1) (T'.bubbleNode m s).1 (T'.bubbleNode m s).2 =
            st.traj.building.map (T.pieceOf (T.bubbleNode nd 0).1) (T.bubbleNode nd s).1 (T.bubbleNode nd s).2 := by
        intro s
        have hp0 : T'.pieceOf (T'.bubbleNode m 0).1 = T.pieceOf (T.bubbleNode nd 0).1 := by
          rw [hT'_bubble]; exact hpieceOf'_mapPre _
        rw [hp0, hT'_bubble]
        dsimp only [map', mapPre]
        by_cases h : (T.bubbleNode nd s).1 = c₀
        · rw [dif_pos h]
          dsimp only [att']
          rw [Equiv.symm_apply_apply]
          have hpi : T.pieceOf (T.bubbleNode nd 0).1 = i₀ := by
            fin_cases s
            · exact h.symm ▸ rfl
            · rw [T.bubbleNode_piece nd]; exact h.symm ▸ rfl
          rw [hpi]
          have hmap_nd₀ : st.traj.building.map i₀ att.1 att.2 =
              st.traj.building.map i₀ (thisSide T c₀ nd₀).1 (thisSide T c₀ nd₀).2 := by
            have h0 := st.traj.building.map_node nd₀
            rw [incidentNodes_piece T hnd₀] at h0
            unfold att otherSide thisSide
            split_ifs
            · exact h0.symm
            · exact h0
          rw [hmap_nd₀]
          have hts_br : (thisSide T c₀ nd₀).1 = c₀ := thisSide_branch T hnd₀
          rw [hts_br]
          conv_rhs => rw [h]
          exact hconst _ _
        · rw [dif_neg h, Equiv.symm_apply_apply]
      exact (hnode_eq 0).trans ((st.traj.building.map_node nd).trans (hnode_eq 1).symm)
    asymptotic_neg := fun i => by rw [hmainCyl_eq]; exact st.traj.building.asymptotic_neg i
    asymptotic_pos := fun i => by rw [hmainCyl_eq]; exact st.traj.building.asymptotic_pos i
    finite_energy := fun i => by
      have hfun : (fun q : ℝ × ℝ => T'.mainCylinderMap map' i ((q.1 : AN.AngleCircle), q.2)) =
          fun q : ℝ × ℝ => T.mainCylinderMap st.traj.building.map i ((q.1 : AN.AngleCircle), q.2) := by
        funext q; rw [hmainCyl_eq]
      rw [hfun]; exact st.traj.building.finite_energy i
    homology := by
      intro i D₀ D₁ hD₀ hD₁
      have hpc : T'.pieceChain map' (st.traj.building.orbit i.castSucc).angleLoop
          (st.traj.building.orbit i.succ).angleLoop i =
          T.pieceChain st.traj.building.map (st.traj.building.orbit i.castSucc).angleLoop
          (st.traj.building.orbit i.succ).angleLoop i :=
        pieceChain_eq_of_erase_const_bubble T T' st.traj.building.map map' _ _ i c₀ eBr
          (hmainCyl_eq i) (fun _ => rfl)
          (fun c' => ⟨fun h => by
              rw [h]; change (eBr.symm (eBr ⟨T.main i, hmain_ne i⟩)).1 = T.main i
              rw [eBr.symm_apply_apply],
            fun h => eBr.symm.injective (Subtype.ext (by
              change (eBr.symm c').1 = (eBr.symm (eBr ⟨T.main i, hmain_ne i⟩)).1
              rw [eBr.symm_apply_apply]; exact h))⟩)
          (fun _ => rfl)
          (fun hi _ => hi ▸ hconst)
      rw [hpc]
      exact st.traj.building.homology i D₀ D₁ hD₀ hD₁
  }
  let traj' : FloerTrajectory σ γm γp st.k := {
    tree := T'
    line := st.traj.line
    building := building'
    equation := by
      intro i c' hc' x hx v
      rw [hdom_eq] at hx
      exact st.traj.equation i (eBr.symm c').1 hc' x hx v
  }
  -- `HasStableComponent` is preserved because we only removed a constant bubble branch `c₀`.
  have hStab' : HasStableComponent T' traj'.line traj'.building.map := by
    rcases st.hasStable with h1 | h2 | ⟨i, c, hci, hcmain, x, y, hxy⟩
    · exact Or.inl h1
    · right; left
      obtain ⟨i, t, s₁, s₂, hne⟩ := h2
      refine ⟨i, t, s₁, s₂, ?_⟩
      change T'.mainCylinderMap map' i (t, s₁) ≠ T'.mainCylinderMap map' i (t, s₂)
      rw [hmainCyl_eq]; exact hne
    · right; right
      have hcne : c ≠ c₀ := by
        intro h; subst h
        have hi : i = i₀ := hci.symm
        subst hi
        exact hxy (hconst x y)
      refine ⟨i, eBr ⟨c, hcne⟩, by rw [hT'_piece, Equiv.symm_apply_apply]; exact hci,
        fun h => hcmain (congrArg Subtype.val (eBr.injective h)), x, y, ?_⟩
      change st.traj.building.map i (eBr.symm (eBr ⟨c, hcne⟩)).1 x ≠
        st.traj.building.map i (eBr.symm (eBr ⟨c, hcne⟩)).1 y
      simpa using hxy
  -- Build the tree contraction map `p_tree : T.Curve → T'.Curve`.
  have hmapPre_glue : ∀ p q : T.Preimage, T.GlueRel p q →
      T'.curveMk (mapPre p) = T'.curveMk (mapPre q) := by
    intro p q hrel
    rcases hrel with ⟨nd, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
    · by_cases hnd : nd = nd₀
      · rw [hnd]
        have h01 : (T.bubbleNode nd₀ 0).1 = c₀ ∨ (T.bubbleNode nd₀ 1).1 = c₀ :=
          (Finset.mem_filter.mp hnd₀).2
        dsimp only [mapPre]
        rcases h01 with h0 | h1
        · have h1ne : (T.bubbleNode nd₀ 1).1 ≠ c₀ := h0 ▸ (bubbleNode_sides_ne T nd₀).symm
          rw [dif_pos h0, dif_neg h1ne]
          congr 1
          have hatt_eq : att = T.bubbleNode nd₀ 1 := by
            dsimp only [att, otherSide]; rw [if_pos h0]
          change (eBr ⟨att.1, hatt_ne⟩, att.2) = _
          exact Prod.ext (congrArg eBr (Subtype.ext (congrArg Prod.fst hatt_eq)))
            (congrArg (Prod.snd : T.Preimage → AN.RiemannSphere) hatt_eq)
        · have h0ne : (T.bubbleNode nd₀ 0).1 ≠ c₀ := h1 ▸ bubbleNode_sides_ne T nd₀
          rw [dif_neg h0ne, dif_pos h1]
          congr 1
          have hatt_eq : att = T.bubbleNode nd₀ 0 := by
            dsimp only [att, otherSide]; rw [if_neg h0ne]
          change _ = (eBr ⟨att.1, hatt_ne⟩, att.2)
          exact Prod.ext (congrArg eBr (Subtype.ext (congrArg Prod.fst hatt_eq))).symm
            (congrArg (Prod.snd : T.Preimage → AN.RiemannSphere) hatt_eq).symm
      · have hnd0 : T'.bubbleNode (eNd ⟨nd, hnd⟩) 0 = mapPre (T.bubbleNode nd 0) := by
          rw [hT'_bubble, eNd.symm_apply_apply]
        have hnd1 : T'.bubbleNode (eNd ⟨nd, hnd⟩) 1 = mapPre (T.bubbleNode nd 1) := by
          rw [hT'_bubble, eNd.symm_apply_apply]
        rw [← hnd0, ← hnd1]
        exact (T'.curveMk_bubbleNode (eNd ⟨nd, hnd⟩) 1).symm
    · dsimp only [mapPre, AN.FloerCylinderTree.posPoint, AN.FloerCylinderTree.negPoint]
      rw [dif_neg (hmain_ne i), dif_neg (hmain_ne ⟨i.val + 1, hi⟩)]
      rw [← hT'_pos i, ← hT'_neg ⟨i.val + 1, hi⟩]
      exact T'.curveMk_posPoint_eq_negPoint i hi
  let p_tree : T.Curve → T'.Curve :=
    Quotient.lift (fun q : T.Preimage => T'.curveMk (mapPre q)) (by
      intro p q h
      induction h with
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
  have hp_mark : ∀ j : Fin (st.k + 1), p_tree (T.markPoint j) = T'.markPoint j := by
    intro j
    unfold AN.FloerCylinderTree.markPoint
    split_ifs with h
    · exact hp_comm (T.main ⟨j.val, h⟩) (hmain_ne _) (T.negEnd ⟨j.val, h⟩)
    · exact hp_comm (T.main ⟨st.k - 1, _⟩) (hmain_ne _) (T.posEnd ⟨st.k - 1, _⟩)
  -- Fibre characterization of `p_tree`.
  have hpair : ∀ {p₁ p₂ : T.Preimage} (h₁ : p₁.1 ≠ c₀) (h₂ : p₂.1 ≠ c₀),
      ((eBr ⟨p₁.1, h₁⟩, p₁.2) : T'.Preimage) = (eBr ⟨p₂.1, h₂⟩, p₂.2) → p₁ = p₂ :=
    fun h₁ h₂ h => Prod.ext (congrArg Subtype.val (eBr.injective (Prod.mk.inj h).1)) (Prod.mk.inj h).2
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
        · have hq_in : T.curveMk q ∈ T.curveMk '' {r : T.Preimage | r.1 = c₀} := by
            dsimp only [mapPre] at hxy
            rw [dif_pos hp, dif_neg hq, curveMk_eq_iff] at hxy
            rcases hxy with heq | hrel | hrel
            · have hqatt : q = att := (hpair hatt_ne hq heq).symm
              refine ⟨thisSide T c₀ nd₀, thisSide_branch T hnd₀, ?_⟩
              rw [curveMk_thisSide_eq_otherSide, hqatt]
            · rcases hrel with ⟨m, hm0, hm1⟩ | ⟨i, hi, hp', _⟩
              · have hnd_ne : (eNd.symm m).1 ≠ nd₀ := (eNd.symm m).2
                rw [hT'_bubble] at hm0 hm1
                dsimp only [mapPre] at hm0 hm1
                by_cases h0c : (T.bubbleNode (eNd.symm m).1 0).1 = c₀
                · have h1ne : (T.bubbleNode (eNd.symm m).1 1).1 ≠ c₀ :=
                    h0c ▸ (bubbleNode_sides_ne T _).symm
                  rw [dif_neg h1ne] at hm1
                  have hqeq : q = T.bubbleNode (eNd.symm m).1 1 := hpair hq h1ne hm1
                  refine ⟨T.bubbleNode (eNd.symm m).1 0, h0c, ?_⟩
                  rw [hqeq]; exact (T.curveMk_bubbleNode _ 1).symm
                · rw [dif_neg h0c] at hm0
                  exfalso
                  have heq_att : att = T.bubbleNode (eNd.symm m).1 0 := hpair hatt_ne h0c hm0
                  unfold att otherSide at heq_att
                  split_ifs at heq_att
                  · exact hnd_ne.symm (congrArg Prod.fst (@T.bubbleNode_injective (nd₀, 1) ((eNd.symm m).1, 0) heq_att))
                  · exact hnd_ne.symm (congrArg Prod.fst (@T.bubbleNode_injective (nd₀, 0) ((eNd.symm m).1, 0) heq_att))
              · exfalso
                rw [hT'_pos] at hp'
                have heq_att : att = T.posPoint i := hpair hatt_ne (hmain_ne i) hp'
                unfold att otherSide at heq_att
                split_ifs at heq_att
                · exact (T.ends_ne_bubbleNode i nd₀ 1).2 heq_att.symm
                · exact (T.ends_ne_bubbleNode i nd₀ 0).2 heq_att.symm
            · rcases hrel with ⟨m, hm0, hm1⟩ | ⟨i, hi, _, hn'⟩
              · have hnd_ne : (eNd.symm m).1 ≠ nd₀ := (eNd.symm m).2
                rw [hT'_bubble] at hm0 hm1
                dsimp only [mapPre] at hm0 hm1
                by_cases h1c : (T.bubbleNode (eNd.symm m).1 1).1 = c₀
                · have h0ne : (T.bubbleNode (eNd.symm m).1 0).1 ≠ c₀ :=
                    h1c ▸ bubbleNode_sides_ne T _
                  rw [dif_neg h0ne] at hm0
                  have hqeq : q = T.bubbleNode (eNd.symm m).1 0 := hpair hq h0ne hm0
                  refine ⟨T.bubbleNode (eNd.symm m).1 1, h1c, ?_⟩
                  rw [hqeq]; exact T.curveMk_bubbleNode _ 1
                · rw [dif_neg h1c] at hm1
                  exfalso
                  have heq_att : att = T.bubbleNode (eNd.symm m).1 1 := hpair hatt_ne h1c hm1
                  unfold att otherSide at heq_att
                  split_ifs at heq_att
                  · exact hnd_ne.symm (congrArg Prod.fst (@T.bubbleNode_injective (nd₀, 1) ((eNd.symm m).1, 1) heq_att))
                  · exact hnd_ne.symm (congrArg Prod.fst (@T.bubbleNode_injective (nd₀, 0) ((eNd.symm m).1, 1) heq_att))
              · exfalso
                rw [hT'_neg] at hn'
                have heq_att : att = T.negPoint ⟨i.val + 1, hi⟩ := hpair hatt_ne (hmain_ne ⟨i.val + 1, hi⟩) hn'
                unfold att otherSide at heq_att
                split_ifs at heq_att
                · exact (T.ends_ne_bubbleNode ⟨i.val + 1, hi⟩ nd₀ 1).1 heq_att.symm
                · exact (T.ends_ne_bubbleNode ⟨i.val + 1, hi⟩ nd₀ 0).1 heq_att.symm
          exact Or.inr ⟨⟨p, hp, rfl⟩, hq_in⟩
      · by_cases hq : q.1 = c₀
        · have hp_in : T.curveMk p ∈ T.curveMk '' {r : T.Preimage | r.1 = c₀} := by
            dsimp only [mapPre] at hxy
            rw [dif_neg hp, dif_pos hq, eq_comm, curveMk_eq_iff] at hxy
            rcases hxy with heq | hrel | hrel
            · have hpatt : p = att := (hpair hatt_ne hp heq).symm
              refine ⟨thisSide T c₀ nd₀, thisSide_branch T hnd₀, ?_⟩
              rw [curveMk_thisSide_eq_otherSide, hpatt]
            · rcases hrel with ⟨m, hm0, hm1⟩ | ⟨i, hi, hp', _⟩
              · have hnd_ne : (eNd.symm m).1 ≠ nd₀ := (eNd.symm m).2
                rw [hT'_bubble] at hm0 hm1
                dsimp only [mapPre] at hm0 hm1
                by_cases h0c : (T.bubbleNode (eNd.symm m).1 0).1 = c₀
                · have h1ne : (T.bubbleNode (eNd.symm m).1 1).1 ≠ c₀ :=
                    h0c ▸ (bubbleNode_sides_ne T _).symm
                  rw [dif_neg h1ne] at hm1
                  have hpeq : p = T.bubbleNode (eNd.symm m).1 1 := hpair hp h1ne hm1
                  refine ⟨T.bubbleNode (eNd.symm m).1 0, h0c, ?_⟩
                  rw [hpeq]; exact (T.curveMk_bubbleNode _ 1).symm
                · rw [dif_neg h0c] at hm0
                  exfalso
                  have heq_att : att = T.bubbleNode (eNd.symm m).1 0 := hpair hatt_ne h0c hm0
                  unfold att otherSide at heq_att
                  split_ifs at heq_att
                  · exact hnd_ne.symm (congrArg Prod.fst (@T.bubbleNode_injective (nd₀, 1) ((eNd.symm m).1, 0) heq_att))
                  · exact hnd_ne.symm (congrArg Prod.fst (@T.bubbleNode_injective (nd₀, 0) ((eNd.symm m).1, 0) heq_att))
              · exfalso
                rw [hT'_pos] at hp'
                have heq_att : att = T.posPoint i := hpair hatt_ne (hmain_ne i) hp'
                unfold att otherSide at heq_att
                split_ifs at heq_att
                · exact (T.ends_ne_bubbleNode i nd₀ 1).2 heq_att.symm
                · exact (T.ends_ne_bubbleNode i nd₀ 0).2 heq_att.symm
            · rcases hrel with ⟨m, hm0, hm1⟩ | ⟨i, hi, _, hn'⟩
              · have hnd_ne : (eNd.symm m).1 ≠ nd₀ := (eNd.symm m).2
                rw [hT'_bubble] at hm0 hm1
                dsimp only [mapPre] at hm0 hm1
                by_cases h1c : (T.bubbleNode (eNd.symm m).1 1).1 = c₀
                · have h0ne : (T.bubbleNode (eNd.symm m).1 0).1 ≠ c₀ :=
                    h1c ▸ bubbleNode_sides_ne T _
                  rw [dif_neg h0ne] at hm0
                  have hpeq : p = T.bubbleNode (eNd.symm m).1 0 := hpair hp h0ne hm0
                  refine ⟨T.bubbleNode (eNd.symm m).1 1, h1c, ?_⟩
                  rw [hpeq]; exact T.curveMk_bubbleNode _ 1
                · rw [dif_neg h1c] at hm1
                  exfalso
                  have heq_att : att = T.bubbleNode (eNd.symm m).1 1 := hpair hatt_ne h1c hm1
                  unfold att otherSide at heq_att
                  split_ifs at heq_att
                  · exact hnd_ne.symm (congrArg Prod.fst (@T.bubbleNode_injective (nd₀, 1) ((eNd.symm m).1, 1) heq_att))
                  · exact hnd_ne.symm (congrArg Prod.fst (@T.bubbleNode_injective (nd₀, 0) ((eNd.symm m).1, 1) heq_att))
              · exfalso
                rw [hT'_neg] at hn'
                have heq_att : att = T.negPoint ⟨i.val + 1, hi⟩ := hpair hatt_ne (hmain_ne ⟨i.val + 1, hi⟩) hn'
                unfold att otherSide at heq_att
                split_ifs at heq_att
                · exact (T.ends_ne_bubbleNode ⟨i.val + 1, hi⟩ nd₀ 1).1 heq_att.symm
                · exact (T.ends_ne_bubbleNode ⟨i.val + 1, hi⟩ nd₀ 0).1 heq_att.symm
          exact Or.inr ⟨hp_in, ⟨q, hq, rfl⟩⟩
        · dsimp only [mapPre] at hxy
          rw [dif_neg hp, dif_neg hq, curveMk_eq_iff] at hxy
          rcases hxy with heq | hrel | hrel
          · left; exact congrArg T.curveMk (hpair hp hq heq)
          · rcases hrel with ⟨m, hm0, hm1⟩ | ⟨i, hi, hp', hq'⟩
            · rw [hT'_bubble] at hm0 hm1
              dsimp only [mapPre] at hm0 hm1
              by_cases h0c : (T.bubbleNode (eNd.symm m).1 0).1 = c₀
              · have h1ne : (T.bubbleNode (eNd.symm m).1 1).1 ≠ c₀ := h0c ▸ (bubbleNode_sides_ne T _).symm
                rw [dif_pos h0c] at hm0; rw [dif_neg h1ne] at hm1
                have hpatt : p = att := hpair hp hatt_ne hm0
                have hqeq : q = T.bubbleNode (eNd.symm m).1 1 := hpair hq h1ne hm1
                right
                refine ⟨⟨thisSide T c₀ nd₀, thisSide_branch T hnd₀, by rw [curveMk_thisSide_eq_otherSide, hpatt]; rfl⟩,
                  ⟨T.bubbleNode (eNd.symm m).1 0, h0c, by rw [hqeq]; exact (T.curveMk_bubbleNode _ 1).symm⟩⟩
              · rw [dif_neg h0c] at hm0
                by_cases h1c : (T.bubbleNode (eNd.symm m).1 1).1 = c₀
                · rw [dif_pos h1c] at hm1
                  have hpeq : p = T.bubbleNode (eNd.symm m).1 0 := hpair hp h0c hm0
                  have hqatt : q = att := hpair hq hatt_ne hm1
                  right
                  refine ⟨⟨T.bubbleNode (eNd.symm m).1 1, h1c, by rw [hpeq]; exact T.curveMk_bubbleNode _ 1⟩,
                    ⟨thisSide T c₀ nd₀, thisSide_branch T hnd₀, by rw [curveMk_thisSide_eq_otherSide, hqatt]; rfl⟩⟩
                · rw [dif_neg h1c] at hm1
                  left
                  have hpeq : p = T.bubbleNode (eNd.symm m).1 0 := hpair hp h0c hm0
                  have hqeq : q = T.bubbleNode (eNd.symm m).1 1 := hpair hq h1c hm1
                  rw [hpeq, hqeq]; exact (T.curveMk_bubbleNode _ 1).symm
            · left
              rw [hT'_pos] at hp'; rw [hT'_neg] at hq'
              have hpeq : p = T.posPoint i := hpair hp (hmain_ne i) hp'
              have hqeq : q = T.negPoint ⟨i.val + 1, hi⟩ := hpair hq (hmain_ne ⟨i.val + 1, hi⟩) hq'
              rw [hpeq, hqeq]; exact T.curveMk_posPoint_eq_negPoint i hi
          · rcases hrel with ⟨m, hm0, hm1⟩ | ⟨i, hi, hq', hp'⟩
            · rw [hT'_bubble] at hm0 hm1
              dsimp only [mapPre] at hm0 hm1
              by_cases h0c : (T.bubbleNode (eNd.symm m).1 0).1 = c₀
              · have h1ne : (T.bubbleNode (eNd.symm m).1 1).1 ≠ c₀ := h0c ▸ (bubbleNode_sides_ne T _).symm
                rw [dif_pos h0c] at hm0; rw [dif_neg h1ne] at hm1
                have hqatt : q = att := hpair hq hatt_ne hm0
                have hpeq : p = T.bubbleNode (eNd.symm m).1 1 := hpair hp h1ne hm1
                right
                refine ⟨⟨T.bubbleNode (eNd.symm m).1 0, h0c, by rw [hpeq]; exact (T.curveMk_bubbleNode _ 1).symm⟩,
                  ⟨thisSide T c₀ nd₀, thisSide_branch T hnd₀, by rw [curveMk_thisSide_eq_otherSide, hqatt]; rfl⟩⟩
              · rw [dif_neg h0c] at hm0
                by_cases h1c : (T.bubbleNode (eNd.symm m).1 1).1 = c₀
                · rw [dif_pos h1c] at hm1
                  have hqeq : q = T.bubbleNode (eNd.symm m).1 0 := hpair hq h0c hm0
                  have hpatt : p = att := hpair hp hatt_ne hm1
                  right
                  refine ⟨⟨thisSide T c₀ nd₀, thisSide_branch T hnd₀, by rw [curveMk_thisSide_eq_otherSide, hpatt]; rfl⟩,
                    ⟨T.bubbleNode (eNd.symm m).1 1, h1c, by rw [hqeq]; exact T.curveMk_bubbleNode _ 1⟩⟩
                · rw [dif_neg h1c] at hm1
                  left
                  have hqeq : q = T.bubbleNode (eNd.symm m).1 0 := hpair hq h0c hm0
                  have hpeq : p = T.bubbleNode (eNd.symm m).1 1 := hpair hp h1c hm1
                  rw [hpeq, hqeq]; exact T.curveMk_bubbleNode _ 1
            · left
              rw [hT'_pos] at hq'; rw [hT'_neg] at hp'
              have hqeq : q = T.posPoint i := hpair hq (hmain_ne i) hq'
              have hpeq : p = T.negPoint ⟨i.val + 1, hi⟩ := hpair hp (hmain_ne ⟨i.val + 1, hi⟩) hp'
              rw [hpeq, hqeq]; exact (T.curveMk_posPoint_eq_negPoint i hi).symm
    · rintro (rfl | ⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩⟩)
      · rfl
      · dsimp only [Set.mem_setOf_eq] at hp hq
        change T'.curveMk (mapPre p) = T'.curveMk (mapPre q)
        dsimp only [mapPre]
        rw [dif_pos hp, dif_pos hq]
  obtain ⟨⟨pres'⟩, _⟩ := hTP st.k T'
  have hOne : DM.ContractsOne st.pres.marked pres'.marked
      (fun x => pres'.curve.symm (p_tree (st.pres.curve x))) :=
    contractsOne_of_branch_collapse st.pres pres' c₀ eBr p_tree hp_cont
      (hp_mark 0) (hp_mark (Fin.last st.k))
      ((specialOn_bubble_ncard_le st.pres c₀ hcb).trans hcard)
      hp_fib hp_comm
  -- Verify `hFwd`, `hBwd`, `hMarks`.
  have hFwd : ∀ q : T.Preimage, trajPunctured st.traj.toData q →
      (∃ q' : T'.Preimage, trajPunctured traj'.toData q' ∧
        trajObs traj'.toData q' = trajObs st.traj.toData q ∧
        p_tree (T.curveMk q) = T'.curveMk q') ∨
      (∃ (j : Fin (st.k + 1)) (t : AN.AngleCircle),
        trajObs st.traj.toData q = ((traj'.building.orbit j).angleLoop t, t,
          AN.FloerSimplex.vertex (traj'.line.vertex j)) ∧
        p_tree (T.curveMk q) = T'.markPoint j) := by
    intro q hq
    left
    by_cases hqc : q.1 = c₀
    · refine ⟨att', ?_, ?_, ?_⟩
      · unfold trajPunctured AN.cylinderDomain
        dsimp only [FloerTrajectory.toData, traj']
        by_cases hm : att'.1 = T'.main (T'.pieceOf att'.1)
        · rw [if_pos hm]
          have hpiece : T'.pieceOf att'.1 = i₀ := by
            rw [hT'_piece]; dsimp only [att']; rw [eBr.symm_apply_apply]; exact hatt_piece
          have hatt_main : att.1 = T.main i₀ := by
            rw [hpiece, hT'_main] at hm
            exact congrArg Subtype.val (eBr.injective hm)
          rintro (he | he)
          · have hpt : (T.main i₀, T.negEnd i₀) = att := Prod.ext hatt_main.symm (hpiece ▸ he.symm)
            unfold att otherSide at hpt
            split_ifs at hpt
            · exact (T.ends_ne_bubbleNode i₀ nd₀ 1).1 hpt
            · exact (T.ends_ne_bubbleNode i₀ nd₀ 0).1 hpt
          · have hpt : (T.main i₀, T.posEnd i₀) = att := Prod.ext hatt_main.symm (hpiece ▸ he.symm)
            unfold att otherSide at hpt
            split_ifs at hpt
            · exact (T.ends_ne_bubbleNode i₀ nd₀ 1).2 hpt
            · exact (T.ends_ne_bubbleNode i₀ nd₀ 0).2 hpt
        · rw [if_neg hm]; trivial
      · unfold trajObs AN.FloerSmoothBuilding.value
        dsimp only [FloerTrajectory.toData, traj', building', T]
        have hp_att' : T'.pieceOf att'.1 = i₀ := by
          rw [hT'_piece]; dsimp only [att']; rw [eBr.symm_apply_apply]; exact hatt_piece
        have hp_q : T.pieceOf q.1 = i₀ := hqc.symm ▸ rfl
        have hcyl_eq : T'.cylinder (T'.pieceOf att'.1) att'.1 att'.2 =
            T.cylinder (T.pieceOf q.1) q.1 q.2 := by
          rw [hp_att', hp_q]
          change T.cylinder i₀ (eBr.symm (eBr ⟨att.1, hatt_ne⟩)).1 att.2 = T.cylinder i₀ q.1 q.2
          rw [Equiv.symm_apply_apply]
          have h0 := T.cylinder_node nd₀
          rw [incidentNodes_piece T hnd₀] at h0
          have hcyl_nd₀ : T.cylinder i₀ att.1 att.2 = T.cylinder i₀ (thisSide T c₀ nd₀).1 (thisSide T c₀ nd₀).2 := by
            unfold att otherSide thisSide; split_ifs; exact h0.symm; exact h0
          rw [hcyl_nd₀, thisSide_branch T hnd₀, hqc]
          exact cylinder_const_on_bubble T i₀ c₀ rfl hcb _ _
        have hmap_eq : map' (T'.pieceOf att'.1) att'.1 att'.2 =
            st.traj.building.map (T.pieceOf q.1) q.1 q.2 := by
          rw [hp_att', hp_q]
          change st.traj.building.map i₀ (eBr.symm (eBr ⟨att.1, hatt_ne⟩)).1 att.2 =
            st.traj.building.map i₀ q.1 q.2
          rw [Equiv.symm_apply_apply]
          have h0 := st.traj.building.map_node nd₀
          rw [incidentNodes_piece T hnd₀] at h0
          have hmap_nd₀ : st.traj.building.map i₀ att.1 att.2 =
              st.traj.building.map i₀ (thisSide T c₀ nd₀).1 (thisSide T c₀ nd₀).2 := by
            unfold att otherSide thisSide; split_ifs; exact h0.symm; exact h0
          rw [hmap_nd₀, thisSide_branch T hnd₀, hqc]
          exact hconst _ _
        have hcyl_fst : (T'.cylinder (T'.pieceOf att'.1) att'.1 att'.2).1 =
            (T.cylinder (T.pieceOf q.1) q.1 q.2).1 := congrArg Prod.fst hcyl_eq
        have hcyl_snd : (T'.cylinder (T'.pieceOf att'.1) att'.1 att'.2).2 =
            (T.cylinder (T.pieceOf q.1) q.1 q.2).2 := congrArg Prod.snd hcyl_eq
        have hline_eq : st.traj.line.line (T'.pieceOf att'.1)
              (T'.cylinder (T'.pieceOf att'.1) att'.1 att'.2).2 =
            st.traj.line.line (T.pieceOf q.1)
              (T.cylinder (T.pieceOf q.1) q.1 q.2).2 := by
          rw [hcyl_snd, hp_att', hp_q]
        exact Prod.ext hmap_eq (Prod.ext hcyl_fst hline_eq)
      · change T'.curveMk (mapPre q) = T'.curveMk att'
        dsimp only [mapPre]; rw [dif_pos hqc]
    · refine ⟨(eBr ⟨q.1, hqc⟩, q.2), ?_, ?_, hp_comm q.1 hqc q.2⟩
      · unfold trajPunctured at hq ⊢
        dsimp only [FloerTrajectory.toData, traj'] at hq ⊢
        have hp : T'.pieceOf (eBr ⟨q.1, hqc⟩) = T.pieceOf q.1 := by
          rw [hT'_piece, eBr.symm_apply_apply]
        change q.2 ∈ AN.cylinderDomain T'.main T'.negEnd T'.posEnd (T'.pieceOf (eBr ⟨q.1, hqc⟩)) (eBr ⟨q.1, hqc⟩)
        rw [hp, hdom_eq, eBr.symm_apply_apply]
        exact hq
      · unfold trajObs AN.FloerSmoothBuilding.value
        dsimp only [FloerTrajectory.toData, traj', building']
        have hp : T'.pieceOf (eBr ⟨q.1, hqc⟩) = T.pieceOf q.1 := by
          rw [hT'_piece, eBr.symm_apply_apply]
        change (map' (T'.pieceOf (eBr ⟨q.1, hqc⟩)) (eBr ⟨q.1, hqc⟩) q.2,
            (T'.cylinder (T'.pieceOf (eBr ⟨q.1, hqc⟩)) (eBr ⟨q.1, hqc⟩) q.2).1,
            st.traj.line.line (T'.pieceOf (eBr ⟨q.1, hqc⟩))
              (T'.cylinder (T'.pieceOf (eBr ⟨q.1, hqc⟩)) (eBr ⟨q.1, hqc⟩) q.2).2) = _
        rw [hp]
        change (st.traj.building.map (T.pieceOf q.1) (eBr.symm (eBr ⟨q.1, hqc⟩)).1 q.2,
            (T.cylinder (T.pieceOf q.1) (eBr.symm (eBr ⟨q.1, hqc⟩)).1 q.2).1,
            st.traj.line.line (T.pieceOf q.1) (T.cylinder (T.pieceOf q.1) (eBr.symm (eBr ⟨q.1, hqc⟩)).1 q.2).2) = _
        rw [eBr.symm_apply_apply]
  have hBwd : ∀ q' : T'.Preimage, trajPunctured traj'.toData q' →
      ∃ q : T.Preimage, trajPunctured st.traj.toData q ∧
        trajObs st.traj.toData q = trajObs traj'.toData q' ∧
        p_tree (T.curveMk q) = T'.curveMk q' := by
    intro q' hq'
    refine ⟨((eBr.symm q'.1).1, q'.2), ?_, ?_, ?_⟩
    · unfold trajPunctured at hq' ⊢
      dsimp only [FloerTrajectory.toData, traj'] at hq' ⊢
      change q'.2 ∈ AN.cylinderDomain T'.main T'.negEnd T'.posEnd (T'.pieceOf q'.1) q'.1 at hq'
      rw [hT'_piece, hdom_eq] at hq'
      exact hq'
    · unfold trajObs AN.FloerSmoothBuilding.value
      rfl
    · exact (hp_comm (eBr.symm q'.1).1 (eBr.symm q'.1).2 q'.2).trans (by simp)
  have hMarks : ∀ j : Fin (st.k + 1), ∃ j' : Fin (st.k + 1),
      p_tree (T.markPoint j) = T'.markPoint j' ∧
      traj'.line.vertex j' = st.traj.line.vertex j ∧
      HEq (traj'.building.orbit j') (st.traj.building.orbit j) :=
    fun j => ⟨j, hp_mark j, rfl, HEq.rfl⟩
  exact ⟨st.step traj' pres' hStab' p_tree hOne hFwd hBwd hMarks, rfl, hnB'_lt⟩

omit [FiniteDimensional ℝ E] in
/-- Iteratively contract all unstable constant bubble branches (leaving `k` unchanged). -/
theorem contractAllUnstableBubbles {k₀ : ℕ} {b₀ : FloerTrajectory σ γm γp k₀}
    {P₀ : FloerCurvePresentation b₀.tree}
    (hTP : TreePresentationAll)
    (st₀ : ContractionState b₀ P₀) :
    ∃ st : ContractionState b₀ P₀,
      ∀ (c : st.traj.tree.Branch), c ≠ st.traj.tree.main (st.traj.tree.pieceOf c) →
        (incidentNodes st.traj.tree c).card ≤ 2 →
        ∃ x y : AN.RiemannSphere,
          st.traj.building.map (st.traj.tree.pieceOf c) c x ≠
            st.traj.building.map (st.traj.tree.pieceOf c) c y := by
  have hgen : ∀ (N : ℕ) (st : ContractionState b₀ P₀), st.traj.tree.nBranch = N →
      ∃ st' : ContractionState b₀ P₀,
        ∀ (c : st'.traj.tree.Branch), c ≠ st'.traj.tree.main (st'.traj.tree.pieceOf c) →
          (incidentNodes st'.traj.tree c).card ≤ 2 →
          ∃ x y : AN.RiemannSphere,
            st'.traj.building.map (st'.traj.tree.pieceOf c) c x ≠
              st'.traj.building.map (st'.traj.tree.pieceOf c) c y := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro st hN
      rcases Classical.em (∃ (c : st.traj.tree.Branch),
          c ≠ st.traj.tree.main (st.traj.tree.pieceOf c) ∧
          (incidentNodes st.traj.tree c).card ≤ 2 ∧
          ∀ x y : AN.RiemannSphere,
            st.traj.building.map (st.traj.tree.pieceOf c) c x =
              st.traj.building.map (st.traj.tree.pieceOf c) c y) with
        ⟨c₀, hcb, hcard, hconst⟩ | hno
      · obtain ⟨st₁, _, hlt⟩ := contractOneBubble hTP st c₀ hcb hcard hconst
        exact ih st₁.traj.tree.nBranch (hN ▸ hlt) st₁ rfl
      · refine ⟨st, fun c hcb hcard => ?_⟩
        by_contra h
        exact hno ⟨c, hcb, hcard, fun x y => by_contra fun hne => h ⟨x, y, hne⟩⟩
  exact hgen st₀.traj.tree.nBranch st₀ rfl

end BubbleContraction

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize
end
