import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingContr

set_option synthInstance.maxHeartbeats 200000

/-!
# Base Helpers for Forward Stabilization (`ClutchingForwardBase`)
Index embeddings (`leftMarkEmb`, `rightMarkEmb`, `fourMarkEmb`) and graph/topological lemmas
for dual-tree bipartitions with a unique crossing node.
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

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingForwardBase

/-- Embedding of the left `2 + r_a` marks into `2 + (r_a + r_b)`. -/
def leftMarkEmb (r_a r_b : ℕ) : Fin (2 + r_a) ↪ Fin (2 + (r_a + r_b)) where
  toFun k := ⟨k.val, by omega⟩
  inj' a b h := Fin.ext (by simpa using congrArg Fin.val h)

/-- Embedding of the right `2 + r_b` marks into `2 + (r_a + r_b)`. -/
def rightMarkEmb (r_a r_b : ℕ) : Fin (2 + r_b) ↪ Fin (2 + (r_a + r_b)) where
  toFun k := ⟨if k.val < 2 then k.val else k.val + r_a, by split_ifs <;> omega⟩
  inj' a b h := by
    have hv := congrArg Fin.val h; dsimp only at hv; split_ifs at hv <;> exact Fin.ext (by omega)

/-- Embedding of the 4 marks `(0, 1, 2 + i, 2 + r_a + j)` into `2 + (r_a + r_b)`. -/
def fourMarkEmb (r_a r_b : ℕ) (i : Fin r_a) (j : Fin r_b) : Fin 4 ↪ Fin (2 + (r_a + r_b)) where
  toFun k := match k with
    | ⟨0, _⟩ => ⟨0, by omega⟩
    | ⟨1, _⟩ => ⟨1, by omega⟩
    | ⟨2, _⟩ => ⟨2 + i.val, by omega⟩
    | ⟨3, _⟩ => ⟨2 + r_a + j.val, by omega⟩
  inj' a b h := by
    have hv := congrArg Fin.val h
    fin_cases a <;> fin_cases b <;> simp at hv ⊢ <;> omega

theorem exists_crossing_edge {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (P : V → Bool) {v w : V} (hv : P v = true) (hw : P w = false) :
    ∃ a b, P a = true ∧ P b = false ∧ G.Adj a b := by
  obtain ⟨p⟩ := hconn v w
  induction p with
  | nil => rw [hv] at hw; exact absurd hw (by decide)
  | @cons u u' w hadj p ih =>
    cases hu' : P u'
    · exact ⟨u, u', hv, hu', hadj⟩
    · exact ih hu' hw

theorem section_isLeft_const {α β N : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace N] {j : N → α ⊕ β} (hj : Continuous j) {y y' : N}
    (hmk : ConnectedComponents.mk y = ConnectedComponents.mk y') :
    (j y).isLeft = (j y').isLeft := by
  have hy' : y' ∈ connectedComponent y := ConnectedComponents.coe_eq_coe'.mp hmk.symm
  cases h : (j y).isLeft
  · have hmem : j y ∈ Set.range (Sum.inr : β → α ⊕ β) := by
      cases hjy : j y with
      | inl a => rw [hjy] at h; simp at h
      | inr b => exact ⟨b, rfl⟩
    have hcl : IsClopen (j ⁻¹' Set.range (Sum.inr : β → α ⊕ β)) :=
      ⟨isClosed_range_inr.preimage hj, isOpen_range_inr.preimage hj⟩
    obtain ⟨b, hb⟩ := isPreconnected_connectedComponent.subset_isClopen hcl
      ⟨y, mem_connectedComponent, hmem⟩ hy'
    simp [← hb]
  · have hmem : j y ∈ Set.range (Sum.inl : α → α ⊕ β) := by
      cases hjy : j y with
      | inl a => exact ⟨a, rfl⟩
      | inr b => rw [hjy] at h; simp at h
    have hcl : IsClopen (j ⁻¹' Set.range (Sum.inl : α → α ⊕ β)) :=
      ⟨isClosed_range_inl.preimage hj, isOpen_range_inl.preimage hj⟩
    obtain ⟨a, ha⟩ := isPreconnected_connectedComponent.subset_isClopen hcl
      ⟨y, mem_connectedComponent, hmem⟩ hy'
    simp [← ha]

theorem mem_range_inl_of_isLeft {r_a r_b : ℕ} {X : MarkedCurve 0 (2 + r_a)}
    {Y : MarkedCurve 0 (2 + r_b)} {x : X.curve.N ⊕ Y.curve.N} (h : x.isLeft = true) :
    (clutchNodalCurve X Y).ν x ∈ Set.range (clutchInl X Y) := by
  cases x with
  | inl a => exact ⟨X.curve.ν a, clutchInl_ν X Y a⟩
  | inr b => simp at h

theorem mem_range_inr_of_isLeft {r_a r_b : ℕ} {X : MarkedCurve 0 (2 + r_a)}
    {Y : MarkedCurve 0 (2 + r_b)} {x : X.curve.N ⊕ Y.curve.N} (h : x.isLeft = false) :
    (clutchNodalCurve X Y).ν x ∈ Set.range (clutchInr X Y) := by
  cases x with
  | inl a => simp at h
  | inr b => exact ⟨Y.curve.ν b, clutchInr_ν X Y b⟩

theorem pair_eq_of_fibre_le_two {Γ : NodalCurve} {a b c : Γ.N}
    (hne : a ≠ b) (hab : Γ.ν a = Γ.ν b) (hac : Γ.ν c = Γ.ν a) : c = a ∨ c = b := by
  rcases Γ.fibre_le_two a b c hab hac.symm with h | h | h
  · exact absurd h hne
  · exact Or.inl h.symm
  · exact Or.inr h.symm

/-- In a genus-0 nodal curve, if a bipartition `isLeft` of the dual tree has a unique crossing
node `(aL, aR)`, then the image of each side in `Γ.C` is preconnected. -/
theorem preconnected_side_of_unique_crossing {Γ : NodalCurve} (h0 : Γ.arithmeticGenus = 0)
    (isLeft : ConnectedComponents Γ.N → Bool) (aL aR : Γ.N)
    (haL : isLeft (ConnectedComponents.mk aL) = true)
    (haR : isLeft (ConnectedComponents.mk aR) = false)
    (hcross : ∀ x y : Γ.N, isLeft (ConnectedComponents.mk x) = true →
      isLeft (ConnectedComponents.mk y) = false → Γ.ν x = Γ.ν y → x = aL ∧ y = aR)
    (b : Bool) :
    IsPreconnected (Γ.ν '' {x : Γ.N | isLeft (ConnectedComponents.mk x) = b}) := by
  let G := dualGraph Γ
  have hconn := (genusZero_tree_facts Γ h0).2.2.2.2.isConnected
  have hwalk_cross : ∀ {u v : ConnectedComponents Γ.N} (q : G.Walk u v),
      isLeft u ≠ isLeft v → s(ConnectedComponents.mk aL, ConnectedComponents.mk aR) ∈ q.edges := by
    intro u v q hne
    induction q with
    | nil => exact absurd rfl hne
    | @cons x y z hadj r ih =>
      by_cases hxy : isLeft x = isLeft y
      · exact List.mem_cons_of_mem _ (ih (hxy ▸ hne))
      · obtain ⟨_, p, q', hp, hpx, hqy⟩ := (dualGraph_adj_iff Γ x y).mp hadj
        have heq : s(x, y) = s(ConnectedComponents.mk aL, ConnectedComponents.mk aR) := by
          cases hx : isLeft x <;> cases hy : isLeft y
          · exact absurd (hx.trans hy.symm) hxy
          · have ⟨h1, h2⟩ := hcross q' p (by rw [hqy]; exact hy) (by rw [hpx]; exact hx) hp.2.symm
            rw [← hpx, ← hqy, h1, h2, Sym2.eq_swap]
          · have ⟨h1, h2⟩ := hcross p q' (by rw [hpx]; exact hx) (by rw [hqy]; exact hy) hp.2
            rw [← hpx, ← hqy, h1, h2]
          · exact absurd (hx.trans hy.symm) hxy
        rw [← heq]; exact List.mem_cons_self _ _
  have hwalk_in : ∀ {K₁ K₂ : ConnectedComponents Γ.N} (p : G.Walk K₁ K₂),
      p.IsPath → isLeft K₁ = b → isLeft K₂ = b → ∀ K ∈ p.support, isLeft K = b := by
    intro K₁ K₂ p hp h1 h2 K hK
    by_contra hKb
    have hnd := hp.edges_nodup
    have hsp : p.edges = (p.takeUntil K hK).edges ++ (p.dropUntil K hK).edges := by
      rw [← SimpleGraph.Walk.edges_append, SimpleGraph.Walk.take_spec]
    rw [hsp, List.nodup_append] at hnd
    exact hnd.2.2 (hwalk_cross (p.takeUntil K hK) (by rw [h1]; exact Ne.symm hKb))
      (hwalk_cross (p.dropUntil K hK) (by rw [h2]; exact hKb))
  have hcomp_pre : ∀ K : ConnectedComponents Γ.N,
      IsPreconnected (Γ.ν '' (ConnectedComponents.mk ⁻¹' {K})) := fun K => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
    have heq : (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} : Set Γ.N) = connectedComponent x := by
      ext y; exact ⟨fun h => ConnectedComponents.coe_eq_coe'.mp h, fun h => ConnectedComponents.coe_eq_coe'.mpr h⟩
    rw [heq]; exact isPreconnected_connectedComponent.image _ Γ.isQuotientMap.continuous.continuousOn
  have hwalk_pre : ∀ {K₁ K₂ : ConnectedComponents Γ.N} (p : G.Walk K₁ K₂),
      IsPreconnected (⋃ K ∈ p.support, Γ.ν '' (ConnectedComponents.mk ⁻¹' {K})) := by
    intro K₁ K₂ p
    induction p with
    | nil => simp only [SimpleGraph.Walk.support_nil, List.mem_singleton, Set.iUnion_iUnion_eq_left]; exact hcomp_pre _
    | @cons u v w hadj q ih =>
      have heq : (⋃ K ∈ (SimpleGraph.Walk.cons hadj q).support, Γ.ν '' (ConnectedComponents.mk ⁻¹' {K})) =
          (Γ.ν '' (ConnectedComponents.mk ⁻¹' {u})) ∪ (⋃ K ∈ q.support, Γ.ν '' (ConnectedComponents.mk ⁻¹' {K})) := by
        ext z; simp [SimpleGraph.Walk.support_cons]
      rw [heq]
      obtain ⟨_, x, y, hp, hx, hy⟩ := (dualGraph_adj_iff Γ u v).mp hadj
      exact (hcomp_pre u).union (Γ.ν x) ⟨x, hx, rfl⟩
        (Set.mem_iUnion₂.mpr ⟨v, q.start_mem_support, y, hy, hp.2.symm⟩) ih
  let a₀ : Γ.N := if b then aL else aR
  have ha₀ : isLeft (ConnectedComponents.mk a₀) = b := by cases b <;> simpa [a₀] using ‹_›
  let T : {x : Γ.N // isLeft (ConnectedComponents.mk x) = b} → Set Γ.C := fun x =>
    let p := (hconn (ConnectedComponents.mk a₀) (ConnectedComponents.mk x.1)).some.toPath
    ⋃ K ∈ p.1.support, Γ.ν '' (ConnectedComponents.mk ⁻¹' {K})
  have hcov : (Γ.ν '' {x : Γ.N | isLeft (ConnectedComponents.mk x) = b}) = ⋃ x, T x := by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩
      exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Set.mem_iUnion₂.mpr
        ⟨ConnectedComponents.mk x, SimpleGraph.Walk.end_mem_support _, x, rfl, rfl⟩⟩
    · intro hz
      obtain ⟨⟨x, hx⟩, hxz⟩ := Set.mem_iUnion.mp hz
      obtain ⟨K, hK, y, hy, rfl⟩ := Set.mem_iUnion₂.mp hxz
      exact ⟨y, by
        change isLeft (ConnectedComponents.mk y) = b
        rw [show ConnectedComponents.mk y = K from hy]
        exact hwalk_in _ (SimpleGraph.Walk.toPath _).2 ha₀ hx K hK, rfl⟩
  have hcov' : (Γ.ν '' {x : Γ.N | isLeft (ConnectedComponents.mk x) = b}) = ⋃₀ Set.range T := by
    rw [Set.sUnion_range]; exact hcov
  rw [hcov']
  exact isPreconnected_sUnion (Γ.ν a₀) (Set.range T)
    (fun _ hs => by
      rcases hs with ⟨x, rfl⟩
      exact Set.mem_iUnion₂.mpr
        ⟨ConnectedComponents.mk a₀, SimpleGraph.Walk.start_mem_support _, a₀, rfl, rfl⟩)
    (fun _ hs => by rcases hs with ⟨x, rfl⟩; exact hwalk_pre _)

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingForwardBase
end
