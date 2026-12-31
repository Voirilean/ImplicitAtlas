import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingForwardFour

set_option synthInstance.maxHeartbeats 200000

/-!
# Tree-Cut & Fibre-Crossing Helpers (`ClutchingSplitTree`)
Provides `treePath`, `cutLeft`, `cutLeft_ne_iff_mem_edges`, `mem_treePath_edges_iff_of_nodup`,
and `edge_maps_to_of_fibre` for genus-0 dual trees.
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

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingSplitTree

section TreeCut

variable {V : Type*} {G : SimpleGraph V}

/-- Extract endpoints and adjacency from an edge in `p.edges`. -/
theorem exists_adj_of_mem_edges {a b : V} {p : G.Walk a b} {e : Sym2 V} (he : e ∈ p.edges) :
    ∃ u v, e = s(u, v) ∧ G.Adj u v := by
  induction p with
  | nil => simp at he
  | @cons x y z hxy r ih =>
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | h
    · exact ⟨x, y, rfl, hxy⟩
    · exact ih h

/-- The unique simple path between two vertices in a tree. -/
noncomputable def treePath (hTree : G.IsTree) (a b : V) : {p : G.Walk a b // p.IsPath} :=
  (hTree.isConnected a b).some.toPath

theorem treePath_unique (hTree : G.IsTree) {a b : V} {p q : G.Walk a b} (hp : p.IsPath) (hq : q.IsPath) :
    p = q :=
  ((SimpleGraph.isTree_iff_existsUnique_path.mp hTree).2 a b).unique hp hq

/-- Bipartition of a tree induced by cutting an edge `(u, v)`: `true` on the `u`-side. -/
noncomputable def cutLeft (hTree : G.IsTree) {u v : V} (_ : G.Adj u v) (K : V) : Bool :=
  decide (s(u, v) ∉ (treePath hTree u K).1.edges)

theorem cutLeft_self (hTree : G.IsTree) {u v : V} (hadj : G.Adj u v) : cutLeft hTree hadj u = true := by
  have heq : (treePath hTree u u).1 = SimpleGraph.Walk.nil :=
    treePath_unique hTree (treePath hTree u u).2 SimpleGraph.Walk.IsPath.nil
  simp [cutLeft, heq]

theorem cutLeft_other (hTree : G.IsTree) {u v : V} (hadj : G.Adj u v) : cutLeft hTree hadj v = false := by
  have hp : (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil).IsPath :=
    SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hadj.ne])
  have heq : (treePath hTree u v).1 = SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil :=
    treePath_unique hTree (treePath hTree u v).2 hp
  simp [cutLeft, heq]

theorem cutLeft_unique_cross (hTree : G.IsTree) {u v : V} (hadj : G.Adj u v) {x y : V} (hxy : G.Adj x y)
    (hx : cutLeft hTree hadj x = true) (hy : cutLeft hTree hadj y = false) :
    x = u ∧ y = v := by
  have hx' : s(u, v) ∉ (treePath hTree u x).1.edges := by simpa [cutLeft] using hx
  have hy' : s(u, v) ∈ (treePath hTree u y).1.edges := by simpa [cutLeft] using hy
  have hynot : y ∉ (treePath hTree u x).1.support := by
    intro hmem
    have htake : ((treePath hTree u x).1.takeUntil y hmem).IsPath :=
      (treePath hTree u x).2.takeUntil hmem
    have heq := treePath_unique hTree (treePath hTree u y).2 htake
    rw [heq] at hy'
    exact hx' (SimpleGraph.Walk.edges_takeUntil_subset _ hmem hy')
  have hcat : ((treePath hTree u x).1.concat hxy).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_concat, List.concat_eq_append, List.nodup_append]
    exact ⟨(treePath hTree u x).2.support_nodup, List.nodup_singleton y,
      fun a ha hb => hynot (by rwa [List.mem_singleton.mp hb] at ha)⟩
  have heq := treePath_unique hTree (treePath hTree u y).2 hcat
  rw [heq, SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hy'
  rcases hy' with h | h
  · exact absurd h hx'
  · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · rw [cutLeft_other hTree hadj] at hx; exact absurd hx (by decide)

theorem cutLeft_ne_iff_mem_edges (hTree : G.IsTree) {u v : V} (hadj : G.Adj u v) {a b : V} (q : G.Walk a b)
    (hnd : q.edges.Nodup) :
    cutLeft hTree hadj a ≠ cutLeft hTree hadj b ↔ s(u, v) ∈ q.edges := by
  induction q with
  | nil => simp
  | @cons x y z hxy r ih =>
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
    have hstep : cutLeft hTree hadj x ≠ cutLeft hTree hadj y ↔ s(u, v) = s(x, y) := by
      constructor
      · intro hne
        cases hx : cutLeft hTree hadj x <;> cases hy : cutLeft hTree hadj y
        · exact absurd (hx.trans hy.symm) hne
        · obtain ⟨rfl, rfl⟩ := cutLeft_unique_cross hTree hadj hxy.symm hy hx
          exact Sym2.eq_swap
        · obtain ⟨rfl, rfl⟩ := cutLeft_unique_cross hTree hadj hxy hx hy
          rfl
        · exact absurd (hx.trans hy.symm) hne
      · intro heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [cutLeft_self, cutLeft_other]; decide
        · rw [cutLeft_other, cutLeft_self]; decide
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
    by_cases hcur : s(u, v) = s(x, y)
    · have hxy_ne : cutLeft hTree hadj x ≠ cutLeft hTree hadj y := hstep.mpr hcur
      have hnotr : s(u, v) ∉ r.edges := by rw [hcur]; exact hnd.1
      have hyz_eq : cutLeft hTree hadj y = cutLeft hTree hadj z :=
        not_ne_iff.mp fun h => hnotr ((ih hnd.2).mp h)
      rw [← hyz_eq]; exact ⟨fun _ => Or.inl hcur, fun _ => hxy_ne⟩
    · have hxy_eq : cutLeft hTree hadj x = cutLeft hTree hadj y :=
        not_ne_iff.mp fun h => hcur (hstep.mp h)
      rw [hxy_eq, ih hnd.2]
      exact ⟨fun h => Or.inr h, fun h => h.resolve_left hcur⟩

theorem mem_treePath_edges_iff_of_nodup (hTree : G.IsTree) {a b : V} (q : G.Walk a b) (hnd : q.edges.Nodup)
    {u v : V} (hadj : G.Adj u v) :
    s(u, v) ∈ (treePath hTree a b).1.edges ↔ s(u, v) ∈ q.edges := by
  rw [← cutLeft_ne_iff_mem_edges hTree hadj (treePath hTree a b).1 (treePath hTree a b).2.edges_nodup,
      cutLeft_ne_iff_mem_edges hTree hadj q hnd]

end TreeCut

/-- In a genus-0 curve, any preconnected set `F ⊆ Γ.C` meeting components `mk x₁` and `mk x₂`
must contain every node along the unique dual-tree path between `mk x₁` and `mk x₂`. -/
theorem edge_maps_to_of_fibre {Γ : NodalCurve} (h0 : Γ.arithmeticGenus = 0)
    {F : Set Γ.C} (hF : IsPreconnected F) {x₁ x₂ : Γ.N}
    (hx₁ : Γ.ν x₁ ∈ F) (hx₂ : Γ.ν x₂ ∈ F)
    {u v : ConnectedComponents Γ.N} (hadj : (dualGraph Γ).Adj u v)
    (he : s(u, v) ∈ (treePath (genusZero_tree_facts Γ h0).2.2.2.2
      (ConnectedComponents.mk x₁) (ConnectedComponents.mk x₂)).1.edges)
    {a_u a_v : Γ.N} (hau : ConnectedComponents.mk a_u = u) (hav : ConnectedComponents.mk a_v = v)
    (hν : Γ.ν a_u = Γ.ν a_v) :
    Γ.ν a_u ∈ F := by
  let hTree := (genusZero_tree_facts Γ h0).2.2.2.2
  let isL := cutLeft hTree hadj
  have hne : isL (ConnectedComponents.mk x₁) ≠ isL (ConnectedComponents.mk x₂) :=
    (cutLeft_ne_iff_mem_edges hTree hadj _ (treePath hTree _ _).2.edges_nodup).mpr he
  have hcl : ∀ b : Bool, IsClopen {x : Γ.N | isL (ConnectedComponents.mk x) = b} := fun b => by
    haveI : LocallyConnectedSpace Γ.N := ChartedSpace.locallyConnectedSpace ℂ _
    haveI : Finite (ConnectedComponents Γ.N) := DM.Impl.ElementaryContraction.finite_connectedComponents _
    have h1 : ∀ K : ConnectedComponents Γ.N,
        IsClopen (ConnectedComponents.mk ⁻¹' ({K} : Set (ConnectedComponents Γ.N))) := fun K => by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
      have heq : (ConnectedComponents.mk ⁻¹' ({ConnectedComponents.mk x} : Set _)) = connectedComponent x := by
        ext y; exact ⟨fun h => ConnectedComponents.coe_eq_coe'.mp h, fun h => ConnectedComponents.coe_eq_coe'.mpr h⟩
      rw [heq]; exact ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
    have hset : {x : Γ.N | isL (ConnectedComponents.mk x) = b} =
        ⋃ (K : {K // isL K = b}), (ConnectedComponents.mk ⁻¹' ({K.1} : Set _)) := by ext x; simp
    rw [hset]; exact ⟨isClosed_iUnion_of_finite fun K => (h1 K.1).1, isOpen_iUnion fun K => (h1 K.1).2⟩
  let C_L := Γ.ν '' {x : Γ.N | isL (ConnectedComponents.mk x) = true}
  let C_R := Γ.ν '' {x : Γ.N | isL (ConnectedComponents.mk x) = false}
  have hCL_cl : IsClosed C_L := Γ.isClosedMap_ν _ (hcl true).1
  have hCR_cl : IsClosed C_R := Γ.isClosedMap_ν _ (hcl false).1
  have hcross : ∀ x y : Γ.N, isL (ConnectedComponents.mk x) = true →
      isL (ConnectedComponents.mk y) = false → Γ.ν x = Γ.ν y → Γ.ν x = Γ.ν a_u := by
    intro x y hx hy hxy
    have hne_mk : ConnectedComponents.mk x ≠ ConnectedComponents.mk y := fun h => by
      rw [h, hy] at hx; exact absurd hx (by decide)
    have hne_xy : x ≠ y := fun h => hne_mk (congrArg ConnectedComponents.mk h)
    have hadj_xy : (dualGraph Γ).Adj (ConnectedComponents.mk x) (ConnectedComponents.mk y) :=
      (dualGraph_adj_iff Γ _ _).mpr ⟨hne_mk, x, y, ⟨hne_xy, hxy⟩, rfl, rfl⟩
    obtain ⟨hxu, hyv⟩ := cutLeft_unique_cross hTree hadj hadj_xy hx hy
    have hne_a : a_u ≠ a_v := fun h => hadj.ne (by rw [← hau, ← hav, h])
    have ⟨hEq, _⟩ := genusZero_unique_node_between h0 ⟨hne_xy, hxy⟩ ⟨hne_a, hν⟩
      (hxu.trans hau.symm) (hyv.trans hav.symm)
    rw [hEq]
  by_contra hnot
  have hsub : F ⊆ C_Rᶜ ∪ C_Lᶜ := fun z hz => by
    obtain ⟨x, rfl⟩ := Γ.ν_surjective z
    cases hx : isL (ConnectedComponents.mk x)
    · right; rintro ⟨y, hy, hyx⟩
      exact hnot ((hcross y x hy hx hyx).symm.trans hyx ▸ hz)
    · left; rintro ⟨y, hy, hyx⟩
      exact hnot ((hcross x y hx hy hyx.symm).symm ▸ hz)
  have hdisj : (F ∩ (C_Rᶜ ∩ C_Lᶜ)).Nonempty → False := fun ⟨z, _, h1, h2⟩ => by
    obtain ⟨x, rfl⟩ := Γ.ν_surjective z
    cases hx : isL (ConnectedComponents.mk x)
    · exact h1 ⟨x, hx, rfl⟩
    · exact h2 ⟨x, hx, rfl⟩
  have h1 : (F ∩ C_Rᶜ).Nonempty := by
    cases hx1 : isL (ConnectedComponents.mk x₁)
    · have hx2 : isL (ConnectedComponents.mk x₂) = true := by
        cases h : isL (ConnectedComponents.mk x₂)
        · exact absurd (hx1.trans h.symm) hne
        · rfl
      refine ⟨Γ.ν x₂, hx₂, fun ⟨y, hy, hyx⟩ => hnot ((hcross x₂ y hx2 hy hyx.symm).symm ▸ hx₂)⟩
    · refine ⟨Γ.ν x₁, hx₁, fun ⟨y, hy, hyx⟩ => hnot ((hcross x₁ y hx1 hy hyx.symm).symm ▸ hx₁)⟩
  have h2 : (F ∩ C_Lᶜ).Nonempty := by
    cases hx1 : isL (ConnectedComponents.mk x₁)
    · refine ⟨Γ.ν x₁, hx₁, fun ⟨y, hy, hyx⟩ => hnot ((hcross y x₁ hy hx1 hyx).symm.trans hyx ▸ hx₁)⟩
    · have hx2 : isL (ConnectedComponents.mk x₂) = false := by
        cases h : isL (ConnectedComponents.mk x₂)
        · rfl
        · exact absurd (hx1.trans h.symm) hne
      refine ⟨Γ.ν x₂, hx₂, fun ⟨y, hy, hyx⟩ => hnot ((hcross y x₂ hy hx2 hyx).symm.trans hyx ▸ hx₂)⟩
  exact hdisj (hF C_Rᶜ C_Lᶜ hCR_cl.isOpen_compl hCL_cl.isOpen_compl hsub h1 h2)

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingSplitTree
end
