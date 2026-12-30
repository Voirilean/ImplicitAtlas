import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMGenus0.RiemannSphereMobius
import ImplicitAtlas.Impl.Full.DM.StableComponents.Basic
import ImplicitAtlas.Impl.Full.DM.Uniformization.Basic

/-!
# Combinatorics and geometry of stable genus-0 nodal curves

For every `A : StableMarked 0 n` (`n ≥ 3`):
* every normalization component has `componentGenus = 0` and is biholomorphic to `RiemannSphere`;
* the dual graph has `numComponents = numNodes + 1` and is a tree (no self-nodes, every node
  disconnects the dual graph into two complementary half-trees `side A a` and `side A (partner a)`);
* every component has `≥ 3` special points and every half-tree contains at least one mark;
* `Subsingleton (automorphismGroup (markedRelation 0 n) A.val)` (trivial automorphisms);
* unique median component `median A ...` and canonical stabilization map
  `stabMap A ... : A.val.curve.C → RiemannSphere` for any 3 distinct smooth points;
* exact edge relation `EdgeRel` between stabilization maps anchored at `m_∞`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
open ImplicitAtlas.Full.DM.Impl.StableComponents
open ImplicitAtlas.Full.DM.Impl.Uniformization
open ImplicitAtlas.Full.DM.Impl.UniversalProjection
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMGenus0

/-! ### Finite graph component-counting lemma -/

section GraphCount

private def adjIn {V E : Type*} (u v : E → V) (S : Finset E) (x y : V) : Prop :=
  ∃ e ∈ S, (u e = x ∧ v e = y) ∨ (u e = y ∧ v e = x)

private def compSetoid {V E : Type*} (u v : E → V) (S : Finset E) : Setoid V :=
  Relation.EqvGen.setoid (adjIn u v S)

private lemma compSetoid_le {V E : Type*} (u v : E → V) {S T : Finset E} (hST : S ⊆ T)
    {x y : V} (h : (compSetoid u v S).r x y) : (compSetoid u v T).r x y := by
  induction h with
  | rel _ _ hxy =>
    rcases hxy with ⟨e, he, h'⟩
    exact Relation.EqvGen.rel _ _ ⟨e, hST he, h'⟩
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private def nComp {V E : Type*} [Fintype V] (u v : E → V) (S : Finset E) : ℕ := by
  classical
  exact Nat.card (Quotient (compSetoid u v S))

private lemma nComp_empty {V E : Type*} [Fintype V] (u v : E → V) :
    nComp u v (∅ : Finset E) = Fintype.card V := by
  classical
  unfold nComp
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    (Equiv.ofBijective (Quotient.mk (compSetoid u v ∅)) ⟨?_, Quotient.mk_surjective⟩).symm
  intro x y h
  have hrel : Relation.EqvGen (adjIn u v ∅) x y := Quotient.exact h
  clear h
  induction hrel with
  | rel _ _ hxy => rcases hxy with ⟨e, he, _⟩; exact absurd he (Finset.not_mem_empty e)
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private lemma nComp_insert_le {V E : Type*} [Fintype V] [DecidableEq E]
    (u v : E → V) (S : Finset E) (e : E) :
    nComp u v S ≤ nComp u v (insert e S) + 1 := by
  classical
  let qS := Quotient (compSetoid u v S)
  let qT := Quotient (compSetoid u v (insert e S))
  haveI : Finite qS := Finite.of_surjective _ Quotient.mk_surjective
  haveI : Finite qT := Finite.of_surjective _ Quotient.mk_surjective
  let f : qS → qT := Quotient.lift (Quotient.mk (compSetoid u v (insert e S)))
    (fun _ _ h => Quotient.sound (compSetoid_le u v (Finset.subset_insert e S) h))
  let cu : qS := Quotient.mk _ (u e)
  let cv : qS := Quotient.mk _ (v e)
  have hfib : ∀ a b : qS, f a = f b → a = b ∨ (a = cu ∧ b = cv) ∨ (a = cv ∧ b = cu) := by
    intro a b hab
    obtain ⟨x, rfl⟩ := Quotient.exists_rep a
    obtain ⟨y, rfl⟩ := Quotient.exists_rep b
    have hrel : Relation.EqvGen (adjIn u v (insert e S)) x y := Quotient.exact hab
    have step : ∀ p q : V, Relation.EqvGen (adjIn u v (insert e S)) p q →
        (compSetoid u v S).r p q ∨
        ((compSetoid u v S).r p (u e) ∨ (compSetoid u v S).r p (v e)) ∧
        ((compSetoid u v S).r q (u e) ∨ (compSetoid u v S).r q (v e)) := by
      intro p q hpq
      induction hpq with
      | rel p q h =>
        rcases h with ⟨e', he', h'⟩
        rcases Finset.mem_insert.mp he' with rfl | heS
        · refine Or.inr ⟨?_, ?_⟩
          · rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl (Relation.EqvGen.refl _)
            · exact Or.inr (Relation.EqvGen.refl _)
          · rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr (Relation.EqvGen.refl _)
            · exact Or.inl (Relation.EqvGen.refl _)
        · exact Or.inl (Relation.EqvGen.rel _ _ ⟨e', heS, h'⟩)
      | refl _ => exact Or.inl (Relation.EqvGen.refl _)
      | symm _ _ _ ih =>
        rcases ih with h | ⟨h1, h2⟩
        · exact Or.inl (Relation.EqvGen.symm _ _ h)
        · exact Or.inr ⟨h2, h1⟩
      | trans a b c _ _ ih1 ih2 =>
        rcases ih1 with h1 | ⟨h1a, h1b⟩
        · rcases ih2 with h2 | ⟨h2b, h2c⟩
          · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 h2)
          · refine Or.inr ⟨?_, h2c⟩
            rcases h2b with hb | hb
            · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 hb)
            · exact Or.inr (Relation.EqvGen.trans _ _ _ h1 hb)
        · rcases ih2 with h2 | ⟨_, h2c⟩
          · refine Or.inr ⟨h1a, ?_⟩
            rcases h1b with hb | hb
            · exact Or.inl (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2) hb)
            · exact Or.inr (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2) hb)
          · exact Or.inr ⟨h1a, h2c⟩
    rcases step x y hrel with hS | ⟨hx, hy⟩
    · exact Or.inl (Quotient.sound hS)
    · rcases hx with hxu | hxv <;> rcases hy with hyu | hyv
      · exact Or.inl (Quotient.sound (Relation.EqvGen.trans _ _ _ hxu (Relation.EqvGen.symm _ _ hyu)))
      · exact Or.inr (Or.inl ⟨Quotient.sound hxu, Quotient.sound hyv⟩)
      · exact Or.inr (Or.inr ⟨Quotient.sound hxv, Quotient.sound hyu⟩)
      · exact Or.inl (Quotient.sound (Relation.EqvGen.trans _ _ _ hxv (Relation.EqvGen.symm _ _ hyv)))
  let g : qS → Option qT := fun a => if a = cv then none else some (f a)
  have hg : Function.Injective g := by
    intro a b hab
    by_cases ha : a = cv <;> by_cases hb : b = cv
    · exact ha.trans hb.symm
    · simp [g, ha, hb] at hab
    · simp [g, ha, hb] at hab
    · simp only [g, if_neg ha, if_neg hb, Option.some.injEq] at hab
      rcases hfib a b hab with h | ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h hb
      · exact absurd h ha
  letI : Fintype qS := Fintype.ofFinite qS
  letI : Fintype qT := Fintype.ofFinite qT
  have hle := Fintype.card_le_of_injective g hg
  rw [Fintype.card_option] at hle
  simpa only [nComp, Nat.card_eq_fintype_card] using hle

private lemma nComp_ge_card_sub {V E : Type*} [Fintype V] [DecidableEq E]
    (u v : E → V) (S : Finset E) :
    Fintype.card V ≤ nComp u v S + S.card := by
  induction S using Finset.induction_on with
  | empty => simp [nComp_empty]
  | @insert e S he ih =>
    rw [Finset.card_insert_of_not_mem he]
    have h := nComp_insert_le u v S e
    omega

private lemma nComp_eq_one_of_connected {V E : Type*} [Fintype V] [Nonempty V]
    (u v : E → V) (S : Finset E) (hconn : ∀ x y : V, (compSetoid u v S).r x y) :
    nComp u v S = 1 := by
  classical
  unfold nComp
  haveI : Nonempty (Quotient (compSetoid u v S)) := ⟨Quotient.mk _ (Classical.arbitrary V)⟩
  haveI : Subsingleton (Quotient (compSetoid u v S)) := ⟨fun a b => by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep a
    obtain ⟨y, rfl⟩ := Quotient.exists_rep b
    exact Quotient.sound (hconn x y)⟩
  exact Nat.card_unique

end GraphCount

/-! ### Dual tree of a genus-0 marked curve -/

section DualTree

variable {n : ℕ} (A : StableMarked 0 n)

/-- Connected components of the normalization of `A`. -/
abbrev Comp (A : StableMarked 0 n) := ConnectedComponents A.val.curve.N

instance comp_finite : Finite (Comp A) := by
  haveI := locallyConnected A.val
  exact finite_connectedComponents A.val.curve.N

instance comp_nonempty : Nonempty (Comp A) := by
  haveI := A.val.curve.connected
  obtain ⟨c⟩ := (inferInstance : Nonempty A.val.curve.C)
  obtain ⟨x, _⟩ := A.val.curve.ν_surjective c
  exact ⟨ConnectedComponents.mk x⟩

instance nodes_finite : Finite A.val.curve.nodes :=
  Set.Finite.to_subtype A.val.curve.nodes_finite

/-- Chosen first branch point over a node `c ∈ A.val.curve.nodes`. -/
def nodeBranch0 (c : A.val.curve.nodes) : A.val.curve.N :=
  c.2.choose

/-- Chosen second branch point over a node `c ∈ A.val.curve.nodes`. -/
def nodeBranch1 (c : A.val.curve.nodes) : A.val.curve.N :=
  c.2.choose_spec.choose

theorem nodeBranch_ne (c : A.val.curve.nodes) : nodeBranch0 A c ≠ nodeBranch1 A c :=
  c.2.choose_spec.choose_spec.1

theorem nodeBranch0_ν (c : A.val.curve.nodes) : A.val.curve.ν (nodeBranch0 A c) = c.1 :=
  c.2.choose_spec.choose_spec.2.1

theorem nodeBranch1_ν (c : A.val.curve.nodes) : A.val.curve.ν (nodeBranch1 A c) = c.1 :=
  c.2.choose_spec.choose_spec.2.2

theorem nodeBranch_paired (c : A.val.curve.nodes) :
    A.val.curve.Paired (nodeBranch0 A c) (nodeBranch1 A c) :=
  ⟨nodeBranch_ne A c, (nodeBranch0_ν A c).trans (nodeBranch1_ν A c).symm⟩

theorem partner_nodeBranch0 (c : A.val.curve.nodes) :
    A.val.curve.partner (nodeBranch0 A c) = nodeBranch1 A c :=
  A.val.curve.partner_eq (nodeBranch_paired A c)

theorem partner_nodeBranch1 (c : A.val.curve.nodes) :
    A.val.curve.partner (nodeBranch1 A c) = nodeBranch0 A c :=
  A.val.curve.partner_eq (nodeBranch_paired A c).symm

/-- First component endpoint of a node. -/
def nodeEnd0 (c : A.val.curve.nodes) : Comp A :=
  ConnectedComponents.mk (nodeBranch0 A c)

/-- Second component endpoint of a node. -/
def nodeEnd1 (c : A.val.curve.nodes) : Comp A :=
  ConnectedComponents.mk (nodeBranch1 A c)

/-- Every node connects the components of its two branches, making the dual graph connected. -/
theorem dual_connected (u v : Comp A) :
    letI := Fintype.ofFinite A.val.curve.nodes
    (compSetoid (nodeEnd0 A) (nodeEnd1 A) Finset.univ).r u v := by
  classical
  letI := Fintype.ofFinite A.val.curve.nodes
  let R := compSetoid (nodeEnd0 A) (nodeEnd1 A) Finset.univ
  let W : Set A.val.curve.N := {x | R.r u (ConnectedComponents.mk x)}
  have hW_clopen : IsClopen W := by
    have heq : W = ⋃ (K : Comp A) (_ : R.r u K), E A.val K := by
      ext x
      simp only [W, E, mem_setOf_eq, mem_iUnion, exists_prop]
      exact ⟨fun h => ⟨ConnectedComponents.mk x, h, rfl⟩, fun ⟨_, h, he⟩ => he ▸ h⟩
    rw [heq]
    haveI : Finite (Comp A) := comp_finite A
    refine ⟨?_, isOpen_biUnion fun K _ => (isClopen_E A.val K).2⟩
    exact Set.Finite.isClosed_biUnion (Set.toFinite _) fun K _ => (isClopen_E A.val K).1
  have hW_sat : ∀ a b : A.val.curve.N, A.val.curve.ν a = A.val.curve.ν b → (a ∈ W ↔ b ∈ W) := by
    intro a b hab
    by_cases h : a = b
    · subst h; rfl
    · have hnode : A.val.curve.ν a ∈ A.val.curve.nodes := ⟨a, b, h, rfl, hab.symm⟩
      let c : A.val.curve.nodes := ⟨A.val.curve.ν a, hnode⟩
      have hpa : A.val.curve.Paired a b := ⟨h, hab⟩
      have hpair : (a = nodeBranch0 A c ∧ b = nodeBranch1 A c) ∨
          (a = nodeBranch1 A c ∧ b = nodeBranch0 A c) := by
        rcases A.val.curve.fibre_le_two (nodeBranch0 A c) (nodeBranch1 A c) a
          ((nodeBranch0_ν A c).trans (nodeBranch1_ν A c).symm)
          ((nodeBranch0_ν A c).trans rfl) with h1 | h1 | h1
        · exact absurd h1 (nodeBranch_ne A c)
        · left
          refine ⟨h1.symm, ?_⟩
          rw [← h1] at hpa
          exact ((nodeBranch_paired A c).unique hpa).symm
        · right
          refine ⟨h1.symm, ?_⟩
          rw [← h1] at hpa
          exact ((nodeBranch_paired A c).symm.unique hpa).symm
      have hadj : R.r (ConnectedComponents.mk a) (ConnectedComponents.mk b) := by
        refine Relation.EqvGen.rel _ _ ⟨c, Finset.mem_univ c, ?_⟩
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨congrArg ConnectedComponents.mk h1.symm, congrArg ConnectedComponents.mk h2.symm⟩
        · exact Or.inr ⟨congrArg ConnectedComponents.mk h2.symm, congrArg ConnectedComponents.mk h1.symm⟩
      exact ⟨fun ha => Relation.EqvGen.trans _ _ _ ha hadj,
             fun hb => Relation.EqvGen.trans _ _ _ hb (Relation.EqvGen.symm _ _ hadj)⟩
  have hpre : A.val.curve.ν ⁻¹' (A.val.curve.ν '' W) = W := by
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact (hW_sat y x hyx).mp hy
    · intro hx; exact ⟨x, hx, rfl⟩
  have hcl : IsClopen (A.val.curve.ν '' W) :=
    ⟨(A.val.curve.isQuotientMap.isClosed_preimage).mp (hpre.symm ▸ hW_clopen.1),
     (A.val.curve.isQuotientMap.isOpen_preimage).mp (hpre.symm ▸ hW_clopen.2)⟩
  have hne : (A.val.curve.ν '' W).Nonempty := by
    obtain ⟨x, hx⟩ := E_nonempty A.val u
    exact ⟨A.val.curve.ν x, x,
      by change R.r u (ConnectedComponents.mk x); rw [hx], rfl⟩
  haveI := A.val.curve.connected
  have huniv : A.val.curve.ν '' W = univ :=
    eq_univ_of_forall fun c =>
      isPreconnected_univ.subset_isClopen hcl ((univ_inter _).symm ▸ hne) (mem_univ c)
  obtain ⟨y, hy⟩ := E_nonempty A.val v
  have hyW : y ∈ W := by
    rw [← hpre]; exact huniv ▸ mem_univ (A.val.curve.ν y)
  change (compSetoid (nodeEnd0 A) (nodeEnd1 A) Finset.univ).r u (ConnectedComponents.mk y) at hyW
  rwa [hy] at hyW

/-- In genus 0, every component has genus 0 and `numComponents = numNodes + 1`. -/
theorem genus0_tree_counts :
    (∀ K : Comp A, A.val.curve.componentGenus K = 0) ∧
    A.val.curve.numComponents = A.val.curve.numNodes + 1 := by
  classical
  letI : Fintype (Comp A) := Fintype.ofFinite (Comp A)
  letI : Fintype A.val.curve.nodes := Fintype.ofFinite A.val.curve.nodes
  have h1 := nComp_ge_card_sub (nodeEnd0 A) (nodeEnd1 A) (Finset.univ : Finset A.val.curve.nodes)
  rw [nComp_eq_one_of_connected (nodeEnd0 A) (nodeEnd1 A) Finset.univ (dual_connected A),
    Finset.card_univ] at h1
  have hcomp : A.val.curve.numComponents = Fintype.card (Comp A) := Nat.card_eq_fintype_card
  have hnodes : A.val.curve.numNodes = Fintype.card A.val.curve.nodes := by
    unfold NodalCurve.numNodes
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hle_nc : A.val.curve.numComponents ≤ 1 + A.val.curve.numNodes := by omega
  have hg : A.val.curve.arithmeticGenus = 0 := A.val.genus_eq
  unfold NodalCurve.arithmeticGenus at hg
  have hsum_nonneg : (0 : ℤ) ≤ ∑ᶠ K : ConnectedComponents A.val.curve.N,
      (A.val.curve.componentGenus K : ℤ) :=
    finsum_nonneg fun _ => Int.natCast_nonneg _
  have hsum_zero : (∑ᶠ K : ConnectedComponents A.val.curve.N,
      (A.val.curve.componentGenus K : ℤ)) = 0 := by omega
  have hcount : A.val.curve.numComponents = A.val.curve.numNodes + 1 := by omega
  refine ⟨?_, hcount⟩
  intro K
  have hfin : (Function.support fun L : ConnectedComponents A.val.curve.N =>
      (A.val.curve.componentGenus L : ℤ)).Finite := Set.toFinite _
  rw [finsum_eq_sum _ hfin] at hsum_zero
  have hle : (A.val.curve.componentGenus K : ℤ) ≤
      ∑ L ∈ hfin.toFinset, (A.val.curve.componentGenus L : ℤ) := by
    by_cases hK : K ∈ hfin.toFinset
    · exact Finset.single_le_sum
        (f := fun L : ConnectedComponents A.val.curve.N => (A.val.curve.componentGenus L : ℤ))
        (fun _ _ => Int.natCast_nonneg _) hK
    · have h0 : (A.val.curve.componentGenus K : ℤ) = 0 := by
        simpa [Function.mem_support] using hK
      omega
  omega

theorem componentGenus_eq_zero (K : Comp A) : A.val.curve.componentGenus K = 0 :=
  (genus0_tree_counts A).1 K

/-- Connected component `K` as an open subset of `A.val.curve.N`, carrying `ChartedSpace ℂ`. -/
def compOpen (K : Comp A) : TopologicalSpace.Opens A.val.curve.N :=
  haveI := locallyConnected A.val
  ⟨E A.val K, (isClopen_E A.val K).2⟩

/-- Every component of `A.val.curve.N` is biholomorphic to `RiemannSphere`. -/
theorem component_biholo_sphere (K : Comp A) :
    Nonempty (↥(compOpen A K) ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ RiemannSphere) := by
  haveI := locallyConnected A.val
  haveI : CompactSpace ↥(compOpen A K) :=
    isCompact_iff_compactSpace.mp (isClopen_E A.val K).1.isCompact
  haveI : ConnectedSpace ↥(compOpen A K) := by
    obtain ⟨x, hx⟩ := E_nonempty A.val K
    exact isConnected_iff_connectedSpace.mp
      (by show IsConnected (E A.val K); rw [E_eq_component A.val K hx]; exact isConnected_connectedComponent)
  exact genusZeroUniformization ↥(compOpen A K) (componentGenus_eq_zero A K)

/-- Every component of `A` has at least 3 special points. -/
theorem three_le_specialOn (K : Comp A) :
    (specialOn A.val K).Finite ∧ 3 ≤ (specialOn A.val K).ncard := by
  have hfin : (specialOn A.val K).Finite := by
    refine ((A.val.curve.branchPoints_finite).union
      (Set.Finite.preimage (f := A.val.curve.ν) ?_ (Set.finite_range A.val.mark))).subset ?_
    · intro x hx y _ hxy
      by_contra hne
      obtain ⟨i, hi⟩ := hx
      exact A.val.mark_not_mem_nodes i ⟨x, y, hne, hi.symm, hxy.symm.trans hi.symm⟩
    · rintro x ⟨_, h | h⟩
      · exact Or.inl h
      · exact Or.inr h
  refine ⟨hfin, ?_⟩
  have hnu := noUnstableRational_of_isStable 0 n A.val A.property K
  unfold unstableRational at hnu
  have hg := componentGenus_eq_zero A K
  by_contra hlt
  push_neg at hlt
  exact hnu ⟨hg, hfin, by omega⟩

/-! ### Deleting a node splits the dual tree into two complementary half-trees -/

/-- Adjacency in the dual graph without crossing the node `c`. -/
def adjWithout (c : A.val.curve.nodes) (x y : Comp A) : Prop :=
  ∃ e : A.val.curve.nodes, e ≠ c ∧
    ((nodeEnd0 A e = x ∧ nodeEnd1 A e = y) ∨ (nodeEnd0 A e = y ∧ nodeEnd1 A e = x))

/-- Reachability in the dual graph without crossing the node `c`. -/
def reachWithout (c : A.val.curve.nodes) (u v : Comp A) : Prop :=
  Relation.EqvGen (adjWithout A c) u v

theorem reachWithout_refl (c : A.val.curve.nodes) (u : Comp A) : reachWithout A c u u :=
  Relation.EqvGen.refl _

theorem reachWithout_symm {c : A.val.curve.nodes} {u v : Comp A} (h : reachWithout A c u v) :
    reachWithout A c v u :=
  Relation.EqvGen.symm _ _ h

theorem reachWithout_trans {c : A.val.curve.nodes} {u v w : Comp A}
    (h1 : reachWithout A c u v) (h2 : reachWithout A c v w) : reachWithout A c u w :=
  Relation.EqvGen.trans _ _ _ h1 h2

/-- Deleting any node disconnects its two endpoint components (bridge property). -/
theorem not_reachWithout_ends (c : A.val.curve.nodes) :
    ¬ reachWithout A c (nodeEnd0 A c) (nodeEnd1 A c) := by
  classical
  letI : Fintype (Comp A) := Fintype.ofFinite (Comp A)
  letI : Fintype A.val.curve.nodes := Fintype.ofFinite A.val.curve.nodes
  intro hreach
  have hreach_to : ∀ u v : Comp A, reachWithout A c u v →
      (compSetoid (nodeEnd0 A) (nodeEnd1 A) (Finset.univ.erase c)).r u v := by
    intro u v huv
    induction huv with
    | rel a b hab =>
      rcases hab with ⟨e, he, h⟩
      exact Relation.EqvGen.rel _ _ ⟨e, Finset.mem_erase.mpr ⟨he, Finset.mem_univ e⟩, h⟩
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have hreach' := hreach_to _ _ hreach
  have hconn : ∀ x y : Comp A,
      (compSetoid (nodeEnd0 A) (nodeEnd1 A) (Finset.univ.erase c)).r x y := by
    intro x y
    have hfull := dual_connected A x y
    induction hfull with
    | rel a b hab =>
      rcases hab with ⟨e, _, h⟩
      by_cases he : e = c
      · rw [he] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hreach'
        · exact Relation.EqvGen.symm _ _ hreach'
      · exact Relation.EqvGen.rel _ _ ⟨e, Finset.mem_erase.mpr ⟨he, Finset.mem_univ e⟩, h⟩
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have h1 := nComp_ge_card_sub (nodeEnd0 A) (nodeEnd1 A) (Finset.univ.erase c)
  rw [nComp_eq_one_of_connected _ _ _ hconn, Finset.card_erase_of_mem (Finset.mem_univ c),
    Finset.card_univ] at h1
  have hcount := (genus0_tree_counts A).2
  have hcomp : A.val.curve.numComponents = Fintype.card (Comp A) := Nat.card_eq_fintype_card
  have hnodes : A.val.curve.numNodes = Fintype.card A.val.curve.nodes := by
    unfold NodalCurve.numNodes
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hpos : 0 < Fintype.card A.val.curve.nodes := Fintype.card_pos_iff.mpr ⟨c⟩
  omega

/-- No self-nodes: paired branches lie in distinct connected components. -/
theorem paired_ne_comp {a b : A.val.curve.N} (h : A.val.curve.Paired a b) :
    ConnectedComponents.mk a ≠ ConnectedComponents.mk b := by
  let c : A.val.curve.nodes := ⟨A.val.curve.ν a, a, b, h.1, rfl, h.2.symm⟩
  intro heq
  have hbr := not_reachWithout_ends A c
  rcases A.val.curve.fibre_le_two (nodeBranch0 A c) (nodeBranch1 A c) a
    ((nodeBranch0_ν A c).trans (nodeBranch1_ν A c).symm) (nodeBranch0_ν A c) with h1 | h1 | h1
  · exact absurd h1 (nodeBranch_ne A c)
  · have hb : b = nodeBranch1 A c := ((nodeBranch_paired A c).unique (h1.symm ▸ h)).symm
    apply hbr
    change reachWithout A c (ConnectedComponents.mk (nodeBranch0 A c))
      (ConnectedComponents.mk (nodeBranch1 A c))
    rw [h1, ← hb, heq]
    exact reachWithout_refl A c _
  · have hb : b = nodeBranch0 A c := ((nodeBranch_paired A c).symm.unique (h1.symm ▸ h)).symm
    apply hbr
    change reachWithout A c (ConnectedComponents.mk (nodeBranch0 A c))
      (ConnectedComponents.mk (nodeBranch1 A c))
    rw [← hb, h1, ← heq]
    exact reachWithout_refl A c _

/-- Every component lies on the `nodeEnd0 c`-side or the `nodeEnd1 c`-side when `c` is deleted. -/
theorem reachWithout_dichotomy (c : A.val.curve.nodes) (w : Comp A) :
    reachWithout A c (nodeEnd0 A c) w ∨ reachWithout A c (nodeEnd1 A c) w := by
  classical
  letI := Fintype.ofFinite A.val.curve.nodes
  have hfull := dual_connected A (nodeEnd0 A c) w
  have symStep : ∀ p q : Comp A,
      (compSetoid (nodeEnd0 A) (nodeEnd1 A) Finset.univ).r p q →
      ((reachWithout A c (nodeEnd0 A c) p ∨ reachWithout A c (nodeEnd1 A c) p) ↔
       (reachWithout A c (nodeEnd0 A c) q ∨ reachWithout A c (nodeEnd1 A c) q)) := by
    intro p q hpq
    induction hpq with
    | rel a b hab =>
      rcases hab with ⟨e, _, h⟩
      by_cases he : e = c
      · rw [he] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨fun _ => Or.inr (reachWithout_refl A c _), fun _ => Or.inl (reachWithout_refl A c _)⟩
        · exact ⟨fun _ => Or.inl (reachWithout_refl A c _), fun _ => Or.inr (reachWithout_refl A c _)⟩
      · have hadj : reachWithout A c a b :=
          Relation.EqvGen.rel _ _ ⟨e, he, h⟩
        exact ⟨fun ha => ha.imp (fun h0 => reachWithout_trans A h0 hadj)
                                (fun h1 => reachWithout_trans A h1 hadj),
               fun hb => hb.imp (fun h0 => reachWithout_trans A h0 (reachWithout_symm A hadj))
                                (fun h1 => reachWithout_trans A h1 (reachWithout_symm A hadj))⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact (symStep _ _ hfull).mp (Or.inl (reachWithout_refl A c _))

/-- The half-tree strictly beyond a branch point `a ∈ branchPoints` (the side of `partner a`). -/
def side (a : A.val.curve.N) (ha : a ∈ A.val.curve.branchPoints) : Set (Comp A) :=
  let c : A.val.curve.nodes := ⟨A.val.curve.ν a, a, A.val.curve.partner a,
    (A.val.curve.paired_partner ha).1, rfl, (A.val.curve.paired_partner ha).2.symm⟩
  {w | reachWithout A c (ConnectedComponents.mk (A.val.curve.partner a)) w}

/-- Transport membership in `side` across an equality of branch points. -/
theorem mem_side_of_eq {a b : A.val.curve.N} (ha : a ∈ A.val.curve.branchPoints)
    (hb : b ∈ A.val.curve.branchPoints) (hab : a = b) {w : Comp A} (h : w ∈ side A a ha) :
    w ∈ side A b hb := by
  subst hab; exact h

theorem partner_mem_side {a : A.val.curve.N} (ha : a ∈ A.val.curve.branchPoints) :
    ConnectedComponents.mk (A.val.curve.partner a) ∈ side A a ha :=
  reachWithout_refl A _ _

theorem self_not_mem_side {a : A.val.curve.N} (ha : a ∈ A.val.curve.branchPoints) :
    ConnectedComponents.mk a ∉ side A a ha := by
  intro hmem
  let c : A.val.curve.nodes := ⟨A.val.curve.ν a, a, A.val.curve.partner a,
    (A.val.curve.paired_partner ha).1, rfl, (A.val.curve.paired_partner ha).2.symm⟩
  have hpa := A.val.curve.paired_partner ha
  apply not_reachWithout_ends A c
  rcases A.val.curve.fibre_le_two (nodeBranch0 A c) (nodeBranch1 A c) a
    ((nodeBranch0_ν A c).trans (nodeBranch1_ν A c).symm) (nodeBranch0_ν A c) with h1 | h1 | h1
  · exact absurd h1 (nodeBranch_ne A c)
  · have hb : A.val.curve.partner a = nodeBranch1 A c :=
      ((nodeBranch_paired A c).unique (h1.symm ▸ hpa)).symm
    change reachWithout A c (ConnectedComponents.mk (nodeBranch0 A c))
      (ConnectedComponents.mk (nodeBranch1 A c))
    rw [h1, ← hb]
    exact reachWithout_symm A hmem
  · have hb : A.val.curve.partner a = nodeBranch0 A c :=
      ((nodeBranch_paired A c).symm.unique (h1.symm ▸ hpa)).symm
    change reachWithout A c (ConnectedComponents.mk (nodeBranch0 A c))
      (ConnectedComponents.mk (nodeBranch1 A c))
    rw [← hb, h1]
    exact hmem

theorem mem_side_or_partner {a : A.val.curve.N} (ha : a ∈ A.val.curve.branchPoints) (w : Comp A) :
    w ∈ side A a ha ∨ w ∈ side A (A.val.curve.partner a)
      ⟨a, (A.val.curve.paired_partner ha).1.symm, (A.val.curve.paired_partner ha).2.symm⟩ := by
  let c : A.val.curve.nodes := ⟨A.val.curve.ν a, a, A.val.curve.partner a,
    (A.val.curve.paired_partner ha).1, rfl, (A.val.curve.paired_partner ha).2.symm⟩
  have hpa := A.val.curve.paired_partner ha
  have hdic := reachWithout_dichotomy A c w
  have hc_eq : (⟨A.val.curve.ν (A.val.curve.partner a),
      A.val.curve.partner a, A.val.curve.partner (A.val.curve.partner a),
      (A.val.curve.paired_partner ⟨a, hpa.1.symm, hpa.2.symm⟩).1, rfl,
      (A.val.curve.paired_partner ⟨a, hpa.1.symm, hpa.2.symm⟩).2.symm⟩ : A.val.curve.nodes) = c :=
    Subtype.ext hpa.2.symm
  rcases A.val.curve.fibre_le_two (nodeBranch0 A c) (nodeBranch1 A c) a
    ((nodeBranch0_ν A c).trans (nodeBranch1_ν A c).symm) (nodeBranch0_ν A c) with h1 | h1 | h1
  · exact absurd h1 (nodeBranch_ne A c)
  · have hb : A.val.curve.partner a = nodeBranch1 A c :=
      ((nodeBranch_paired A c).unique (h1.symm ▸ hpa)).symm
    rcases hdic with h0 | h1'
    · right
      change reachWithout A _
        (ConnectedComponents.mk (A.val.curve.partner (A.val.curve.partner a))) w
      rw [A.val.curve.partner_partner, hc_eq, ← h1]
      exact h0
    · left
      change reachWithout A c (ConnectedComponents.mk (A.val.curve.partner a)) w
      rw [hb]; exact h1'
  · have hb : A.val.curve.partner a = nodeBranch0 A c :=
      ((nodeBranch_paired A c).symm.unique (h1.symm ▸ hpa)).symm
    rcases hdic with h0 | h1'
    · left
      change reachWithout A c (ConnectedComponents.mk (A.val.curve.partner a)) w
      rw [hb]; exact h0
    · right
      change reachWithout A _
        (ConnectedComponents.mk (A.val.curve.partner (A.val.curve.partner a))) w
      rw [A.val.curve.partner_partner, hc_eq, ← h1]
      exact h1'

theorem side_disjoint_partner {a : A.val.curve.N} (ha : a ∈ A.val.curve.branchPoints) (w : Comp A) :
    ¬ (w ∈ side A a ha ∧ w ∈ side A (A.val.curve.partner a)
      ⟨a, (A.val.curve.paired_partner ha).1.symm, (A.val.curve.paired_partner ha).2.symm⟩) := by
  rintro ⟨h1, h2⟩
  have hpa := A.val.curve.paired_partner ha
  let c : A.val.curve.nodes := ⟨A.val.curve.ν a, a, A.val.curve.partner a,
    hpa.1, rfl, hpa.2.symm⟩
  have hc_eq : (⟨A.val.curve.ν (A.val.curve.partner a),
      A.val.curve.partner a, A.val.curve.partner (A.val.curve.partner a),
      (A.val.curve.paired_partner ⟨a, hpa.1.symm, hpa.2.symm⟩).1, rfl,
      (A.val.curve.paired_partner ⟨a, hpa.1.symm, hpa.2.symm⟩).2.symm⟩ : A.val.curve.nodes) = c :=
    Subtype.ext hpa.2.symm
  have h2' : reachWithout A c (ConnectedComponents.mk a) w := by
    change reachWithout A _
      (ConnectedComponents.mk (A.val.curve.partner (A.val.curve.partner a))) w at h2
    rwa [A.val.curve.partner_partner, hc_eq] at h2
  exact self_not_mem_side A ha (reachWithout_trans A h1 (reachWithout_symm A h2'))

theorem side_step {a b : A.val.curve.N} (ha : a ∈ A.val.curve.branchPoints)
    (hb : b ∈ A.val.curve.branchPoints) (hne : A.val.curve.ν b ≠ A.val.curve.ν a) :
    ConnectedComponents.mk b ∈ side A a ha ↔
      ConnectedComponents.mk (A.val.curve.partner b) ∈ side A a ha := by
  classical
  letI := Fintype.ofFinite A.val.curve.nodes
  let ca : A.val.curve.nodes := ⟨A.val.curve.ν a, a, A.val.curve.partner a,
    (A.val.curve.paired_partner ha).1, rfl, (A.val.curve.paired_partner ha).2.symm⟩
  let cb : A.val.curve.nodes := ⟨A.val.curve.ν b, b, A.val.curve.partner b,
    (A.val.curve.paired_partner hb).1, rfl, (A.val.curve.paired_partner hb).2.symm⟩
  have hne' : cb ≠ ca := fun h => hne (congrArg Subtype.val h)
  have hpb := A.val.curve.paired_partner hb
  have hadj : reachWithout A ca (ConnectedComponents.mk b)
      (ConnectedComponents.mk (A.val.curve.partner b)) := by
    refine Relation.EqvGen.rel _ _ ⟨cb, hne', ?_⟩
    rcases A.val.curve.fibre_le_two (nodeBranch0 A cb) (nodeBranch1 A cb) b
      ((nodeBranch0_ν A cb).trans (nodeBranch1_ν A cb).symm) (nodeBranch0_ν A cb) with h1 | h1 | h1
    · exact absurd h1 (nodeBranch_ne A cb)
    · have hp : A.val.curve.partner b = nodeBranch1 A cb :=
        ((nodeBranch_paired A cb).unique (h1.symm ▸ hpb)).symm
      exact Or.inl ⟨congrArg ConnectedComponents.mk h1, congrArg ConnectedComponents.mk hp.symm⟩
    · have hp : A.val.curve.partner b = nodeBranch0 A cb :=
        ((nodeBranch_paired A cb).symm.unique (h1.symm ▸ hpb)).symm
      exact Or.inr ⟨congrArg ConnectedComponents.mk hp.symm, congrArg ConnectedComponents.mk h1⟩
  exact ⟨fun h => reachWithout_trans A h hadj,
         fun h => reachWithout_trans A h (reachWithout_symm A hadj)⟩

theorem side_subset_of_not_mem {a b : A.val.curve.N} (ha : a ∈ A.val.curve.branchPoints)
    (hb : b ∈ A.val.curve.branchPoints) (hne : A.val.curve.ν b ≠ A.val.curve.ν a)
    (hba : ConnectedComponents.mk b ∈ side A a ha)
    (hnot : ConnectedComponents.mk a ∉ side A b hb) :
    side A b hb ⊆ side A a ha := by
  intro w hw
  have hpb : ConnectedComponents.mk (A.val.curve.partner b) ∈ side A a ha :=
    (side_step A ha hb hne).mp hba
  classical
  letI := Fintype.ofFinite A.val.curve.nodes
  let ca : A.val.curve.nodes := ⟨A.val.curve.ν a, a, A.val.curve.partner a,
    (A.val.curve.paired_partner ha).1, rfl, (A.val.curve.paired_partner ha).2.symm⟩
  let cb : A.val.curve.nodes := ⟨A.val.curve.ν b, b, A.val.curve.partner b,
    (A.val.curve.paired_partner hb).1, rfl, (A.val.curve.paired_partner hb).2.symm⟩
  have hpa_not : ConnectedComponents.mk (A.val.curve.partner a) ∉ side A b hb := by
    intro hmem
    exact hnot ((side_step A hb ha hne.symm).mpr hmem)
  have hca_not : nodeEnd0 A ca ∉ side A b hb ∧ nodeEnd1 A ca ∉ side A b hb := by
    have hpa := A.val.curve.paired_partner ha
    rcases A.val.curve.fibre_le_two (nodeBranch0 A ca) (nodeBranch1 A ca) a
      ((nodeBranch0_ν A ca).trans (nodeBranch1_ν A ca).symm) (nodeBranch0_ν A ca) with h1 | h1 | h1
    · exact absurd h1 (nodeBranch_ne A ca)
    · have hp : A.val.curve.partner a = nodeBranch1 A ca :=
        ((nodeBranch_paired A ca).unique (h1.symm ▸ hpa)).symm
      exact ⟨by unfold nodeEnd0; rwa [h1], by unfold nodeEnd1; rwa [← hp]⟩
    · have hp : A.val.curve.partner a = nodeBranch0 A ca :=
        ((nodeBranch_paired A ca).symm.unique (h1.symm ▸ hpa)).symm
      exact ⟨by unfold nodeEnd0; rwa [← hp], by unfold nodeEnd1; rwa [h1]⟩
  have step : ∀ p q : Comp A, reachWithout A cb p q →
      (p ∈ side A b hb → (p ∈ side A a ha ↔ q ∈ side A a ha)) := by
    intro p q hpq
    induction hpq with
    | rel x y hxy =>
      intro hx
      rcases hxy with ⟨e, _, h⟩
      have hne_ea : e ≠ ca := by
        intro he
        rw [he] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hca_not.1 hx
        · exact hca_not.2 hx
      have hadj : reachWithout A ca x y :=
        Relation.EqvGen.rel _ _ ⟨e, hne_ea, h⟩
      exact ⟨fun hxa => reachWithout_trans A hxa hadj,
             fun hya => reachWithout_trans A hya (reachWithout_symm A hadj)⟩
    | refl _ => intro _; exact Iff.rfl
    | symm x y hxy ih =>
      intro hy
      have hx : x ∈ side A b hb := reachWithout_trans A hy (reachWithout_symm A hxy)
      exact (ih hx).symm
    | trans x y z hxy hyz ih1 ih2 =>
      intro hx
      have hy : y ∈ side A b hb := reachWithout_trans A hx hxy
      exact (ih1 hx).trans (ih2 hy)
  exact (step _ _ hw (partner_mem_side A hb)).mp hpb

theorem side_disjoint_same_comp {a b : A.val.curve.N}
    (ha : a ∈ A.val.curve.branchPoints) (hb : b ∈ A.val.curve.branchPoints)
    (hcomp : ConnectedComponents.mk a = ConnectedComponents.mk b) (hab : a ≠ b) :
    Disjoint (side A a ha) (side A b hb) := by
  have hne : A.val.curve.ν b ≠ A.val.curve.ν a := by
    intro heq
    have hpb := A.val.curve.paired_partner ha
    have : b = A.val.curve.partner a :=
      ((A.val.curve.paired_partner ha).unique ⟨hab, heq.symm⟩).symm
    exact paired_ne_comp A hpb (hcomp.trans (congrArg ConnectedComponents.mk this))
  rw [Set.disjoint_left]
  intro w hwa hwb
  have h1 : ConnectedComponents.mk b ∉ side A a ha := hcomp ▸ self_not_mem_side A ha
  have h4 : ConnectedComponents.mk b ∈
      side A (A.val.curve.partner a) ⟨a, (A.val.curve.paired_partner ha).1.symm,
        (A.val.curve.paired_partner ha).2.symm⟩ :=
    (mem_side_or_partner A ha _).resolve_left h1
  have hpa_ne : A.val.curve.ν b ≠ A.val.curve.ν (A.val.curve.partner a) := by
    rw [A.val.curve.ν_partner]; exact hne
  have hnot : ConnectedComponents.mk (A.val.curve.partner a) ∉ side A b hb := by
    intro hm
    have := (side_step A hb ha hne.symm).mpr hm
    exact self_not_mem_side A hb (hcomp ▸ this)
  have hsub := side_subset_of_not_mem A
    (⟨a, (A.val.curve.paired_partner ha).1.symm, (A.val.curve.paired_partner ha).2.symm⟩)
    hb hpa_ne h4 hnot
  exact side_disjoint_partner A ha w ⟨hwa, hsub hwb⟩

theorem existsUnique_dir (K w : Comp A) (hne : w ≠ K) :
    ∃! a : A.val.curve.N, ∃ (ha : a ∈ A.val.curve.branchPoints),
      ConnectedComponents.mk a = K ∧ w ∈ side A a ha := by
  suffices hex : ∃ a : A.val.curve.N, ∃ (ha : a ∈ A.val.curve.branchPoints),
      ConnectedComponents.mk a = K ∧ w ∈ side A a ha by
    obtain ⟨a, ha, hK, hw⟩ := hex
    refine ⟨a, ⟨ha, hK, hw⟩, ?_⟩
    rintro b ⟨hb, hKb, hwb⟩
    by_contra hba
    exact Set.disjoint_left.mp
      (side_disjoint_same_comp A ha hb (hK.trans hKb.symm) (Ne.symm hba)) hw hwb
  classical
  letI := Fintype.ofFinite A.val.curve.nodes
  have hpath := dual_connected A K w
  have edge_iff : ∀ (c : A.val.curve.nodes) (x y : Comp A),
      ((nodeEnd0 A c = x ∧ nodeEnd1 A c = y) ∨ (nodeEnd0 A c = y ∧ nodeEnd1 A c = x)) →
      (x = K ∨ ∃ a, ∃ ha : a ∈ A.val.curve.branchPoints,
        ConnectedComponents.mk a = K ∧ x ∈ side A a ha) →
      (y = K ∨ ∃ a, ∃ ha : a ∈ A.val.curve.branchPoints,
        ConnectedComponents.mk a = K ∧ y ∈ side A a ha) := by
    intro c x y hxy hx
    by_cases hyK : y = K
    · exact Or.inl hyK
    · right
      by_cases hxK : x = K
      · subst hxK
        rcases hxy with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · refine ⟨nodeBranch0 A c, ⟨nodeBranch1 A c, nodeBranch_paired A c⟩, h0, ?_⟩
          have hp := partner_mem_side A (a := nodeBranch0 A c) ⟨nodeBranch1 A c, nodeBranch_paired A c⟩
          rw [partner_nodeBranch0] at hp
          exact h1 ▸ hp
        · refine ⟨nodeBranch1 A c, ⟨nodeBranch0 A c, (nodeBranch_paired A c).symm⟩, h1, ?_⟩
          have hp := partner_mem_side A (a := nodeBranch1 A c) ⟨nodeBranch0 A c, (nodeBranch_paired A c).symm⟩
          rw [partner_nodeBranch1] at hp
          exact h0 ▸ hp
      · obtain ⟨a, ha, haK, hxa⟩ := hx.resolve_left hxK
        have hne_c : c.1 ≠ A.val.curve.ν a := by
          intro heq
          rcases A.val.curve.fibre_le_two (nodeBranch0 A c) (nodeBranch1 A c) a
            ((nodeBranch0_ν A c).trans (nodeBranch1_ν A c).symm)
            ((nodeBranch0_ν A c).trans heq) with h1 | h1 | h1
          · exact absurd h1 (nodeBranch_ne A c)
          · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hxK (by unfold nodeEnd0; rw [h1, haK])
            · exact hyK (by unfold nodeEnd0; rw [h1, haK])
          · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hyK (by unfold nodeEnd1; rw [h1, haK])
            · exact hxK (by unfold nodeEnd1; rw [h1, haK])
        refine ⟨a, ha, haK, ?_⟩
        rcases hxy with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · have hstep := side_step A ha ⟨nodeBranch1 A c, nodeBranch_paired A c⟩
            (by rw [nodeBranch0_ν]; exact hne_c)
          rw [partner_nodeBranch0] at hstep
          change ConnectedComponents.mk (nodeBranch0 A c) = x at h0
          change ConnectedComponents.mk (nodeBranch1 A c) = y at h1
          rw [← h1]
          exact hstep.mp (h0.symm ▸ hxa)
        · have hstep := side_step A ha ⟨nodeBranch0 A c, (nodeBranch_paired A c).symm⟩
            (by rw [nodeBranch1_ν]; exact hne_c)
          rw [partner_nodeBranch1] at hstep
          change ConnectedComponents.mk (nodeBranch0 A c) = y at h0
          change ConnectedComponents.mk (nodeBranch1 A c) = x at h1
          rw [← h0]
          exact hstep.mp (h1.symm ▸ hxa)
  have step : ∀ p q : Comp A,
      (compSetoid (nodeEnd0 A) (nodeEnd1 A) Finset.univ).r p q →
      ((p = K ∨ ∃ a, ∃ ha : a ∈ A.val.curve.branchPoints,
        ConnectedComponents.mk a = K ∧ p ∈ side A a ha) ↔
       (q = K ∨ ∃ a, ∃ ha : a ∈ A.val.curve.branchPoints,
        ConnectedComponents.mk a = K ∧ q ∈ side A a ha)) := by
    intro p q hpq
    induction hpq with
    | rel x y hxy =>
      rcases hxy with ⟨c, _, h⟩
      refine ⟨edge_iff c x y h, edge_iff c y x ?_⟩
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  rcases (step K w hpath).mp (Or.inl rfl) with hwK | hex
  · exact absurd hwK hne
  · exact hex

/-- Every half-tree `side A a` contains at least one marked point's component. -/
theorem exists_mark_in_side {a : A.val.curve.N} (ha : a ∈ A.val.curve.branchPoints) :
    ∃ i : Fin n, ∃ x : A.val.curve.N, A.val.curve.ν x = A.val.mark i ∧
      ConnectedComponents.mk x ∈ side A a ha := by
  classical
  letI : Fintype (Comp A) := Fintype.ofFinite (Comp A)
  suffices ∀ (k : ℕ) (a : A.val.curve.N) (ha : a ∈ A.val.curve.branchPoints),
      (Finset.univ.filter fun w : Comp A => w ∈ side A a ha).card ≤ k →
      ∃ i : Fin n, ∃ x : A.val.curve.N, A.val.curve.ν x = A.val.mark i ∧
        ConnectedComponents.mk x ∈ side A a ha by
    exact this (Fintype.card (Comp A)) a ha (Finset.card_filter_le _ _)
  intro k
  induction k with
  | zero =>
    intro a ha hk
    have hpos : 0 < (Finset.univ.filter fun w : Comp A => w ∈ side A a ha).card :=
      Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, partner_mem_side A ha⟩⟩
    omega
  | succ k ih =>
    intro a ha hk
    let b := A.val.curve.partner a
    let K := ConnectedComponents.mk b
    have hK_mem : K ∈ side A a ha := partner_mem_side A ha
    obtain ⟨_, h3⟩ := three_le_specialOn A K
    have hex : ∃ y ∈ specialOn A.val K, y ≠ b := by
      by_contra hno
      push_neg at hno
      have hsub : specialOn A.val K ⊆ {b} := fun y hy => hno y hy
      have hle := Set.ncard_le_ncard hsub (Set.finite_singleton b)
      rw [Set.ncard_singleton] at hle
      omega
    obtain ⟨y, ⟨hyK, hybr | ⟨i, hi⟩⟩, hyb⟩ := hex
    · have hne : A.val.curve.ν y ≠ A.val.curve.ν a := by
        intro heq
        have hpa := A.val.curve.paired_partner ha
        rcases A.val.curve.fibre_le_two a b y hpa.2 (heq.symm.trans rfl) with h1 | h1 | h1
        · exact hpa.1 h1
        · rw [← h1] at hyK; exact self_not_mem_side A ha (hyK.symm ▸ hK_mem)
        · exact hyb h1.symm
      have hnot : ConnectedComponents.mk a ∉ side A y hybr := by
        intro hmem
        have hstep := (side_step A hybr ha hne.symm).mp hmem
        exact self_not_mem_side A hybr (hyK.symm ▸ hstep)
      have hsub := side_subset_of_not_mem A ha hybr hne (hyK.symm ▸ hK_mem) hnot
      have hssub : (Finset.univ.filter fun w : Comp A => w ∈ side A y hybr) ⊂
          (Finset.univ.filter fun w : Comp A => w ∈ side A a ha) := by
        rw [Finset.ssubset_iff_of_subset (fun w hw => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          exact hsub hw)]
        refine ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK_mem⟩, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hyK ▸ self_not_mem_side A hybr
      have hlt := Finset.card_lt_card hssub
      obtain ⟨i, x, hx, hxs⟩ := ih y hybr (by omega)
      exact ⟨i, x, hx, hsub hxs⟩
    · exact ⟨i, y, hi.symm, hyK.symm ▸ hK_mem⟩

/-! ### Direction map `dirPt` and trivial automorphism group -/

/-- Lift of a non-nodal point `c ∈ A.val.curve.C \ A.val.curve.nodes` to `A.val.curve.N`. -/
def smoothLift {c : A.val.curve.C} (_hc : c ∉ A.val.curve.nodes) : A.val.curve.N :=
  (A.val.curve.ν_surjective c).choose

theorem smoothLift_ν {c : A.val.curve.C} (hc : c ∉ A.val.curve.nodes) :
    A.val.curve.ν (smoothLift A hc) = c :=
  (A.val.curve.ν_surjective c).choose_spec

theorem smoothLift_not_branch {c : A.val.curve.C} (hc : c ∉ A.val.curve.nodes) :
    smoothLift A hc ∉ A.val.curve.branchPoints := by
  rintro ⟨b, hne, heq⟩
  exact hc ⟨smoothLift A hc, b, hne, smoothLift_ν A hc, heq.symm.trans (smoothLift_ν A hc)⟩

theorem smoothLift_unique {c : A.val.curve.C} (hc : c ∉ A.val.curve.nodes) {x : A.val.curve.N}
    (hx : A.val.curve.ν x = c) : x = smoothLift A hc := by
  by_contra hne
  exact hc ⟨x, smoothLift A hc, hne, hx, smoothLift_ν A hc⟩

/-- Direction from component `K` toward any point `x : A.val.curve.N` of the normalization. -/
def dirNorm (K : Comp A) (x : A.val.curve.N) : ↥(compOpen A K) := by
  classical
  exact if h : ConnectedComponents.mk x = K then ⟨x, h⟩
  else
    let hU := existsUnique_dir A K (ConnectedComponents.mk x) h
    ⟨hU.choose, hU.choose_spec.1.choose_spec.1⟩

theorem dirNorm_of_mem {K : Comp A} {x : A.val.curve.N} (hx : ConnectedComponents.mk x = K) :
    (dirNorm A K x).1 = x := by
  unfold dirNorm; simp only [dif_pos hx]

theorem dirNorm_of_ne {K : Comp A} {x : A.val.curve.N} (hx : ConnectedComponents.mk x ≠ K) :
    ∃ (ha : (dirNorm A K x).1 ∈ A.val.curve.branchPoints),
      ConnectedComponents.mk (dirNorm A K x).1 = K ∧
      ConnectedComponents.mk x ∈ side A (dirNorm A K x).1 ha := by
  have heq : (dirNorm A K x).1 = (existsUnique_dir A K (ConnectedComponents.mk x) hx).choose := by
    unfold dirNorm; simp only [dif_neg hx]
  rw [heq]
  exact (existsUnique_dir A K (ConnectedComponents.mk x) hx).choose_spec.1

theorem dirNorm_eq_of_side {K : Comp A} {a x : A.val.curve.N}
    (ha : a ∈ A.val.curve.branchPoints) (haK : ConnectedComponents.mk a = K)
    (hx : ConnectedComponents.mk x ∈ side A a ha) :
    (dirNorm A K x).1 = a := by
  have hne : ConnectedComponents.mk x ≠ K := fun h => self_not_mem_side A ha (haK ▸ h ▸ hx)
  unfold dirNorm
  simp only [dif_neg hne]
  exact ((existsUnique_dir A K (ConnectedComponents.mk x) hne).choose_spec.2 a ⟨ha, haK, hx⟩).symm

theorem dirNorm_eq_of_ν_eq (K : Comp A) {x y : A.val.curve.N} (h : A.val.curve.ν x = A.val.curve.ν y) :
    dirNorm A K x = dirNorm A K y := by
  by_cases hxy : x = y
  · rw [hxy]
  have hp : A.val.curve.Paired x y := ⟨hxy, h⟩
  have hxbr : x ∈ A.val.curve.branchPoints := ⟨y, hp⟩
  have hybr : y ∈ A.val.curve.branchPoints := ⟨x, hp.symm⟩
  by_cases hxK : ConnectedComponents.mk x = K
  · apply Subtype.ext
    rw [dirNorm_of_mem A hxK]
    have hpy : A.val.curve.partner x = y := A.val.curve.partner_eq hp
    exact (dirNorm_eq_of_side A hxbr hxK (hpy ▸ partner_mem_side A hxbr)).symm
  · by_cases hyK : ConnectedComponents.mk y = K
    · apply Subtype.ext
      rw [dirNorm_of_mem A hyK]
      have hpx : A.val.curve.partner y = x := A.val.curve.partner_eq hp.symm
      exact dirNorm_eq_of_side A hybr hyK (hpx ▸ partner_mem_side A hybr)
    · obtain ⟨ha, haK, hxa⟩ := dirNorm_of_ne A hxK
      have hne : A.val.curve.ν x ≠ A.val.curve.ν (dirNorm A K x).1 := by
        intro heq
        rcases A.val.curve.fibre_le_two x y (dirNorm A K x).1 h heq with h1 | h1 | h1
        · exact hxy h1
        · exact hxK ((congrArg ConnectedComponents.mk h1).trans haK)
        · exact hyK ((congrArg ConnectedComponents.mk h1).trans haK)
      have hya : ConnectedComponents.mk y ∈ side A (dirNorm A K x).1 ha := by
        have hstep := (side_step A ha hxbr hne).mp hxa
        rwa [A.val.curve.partner_eq hp] at hstep
      exact Subtype.ext (dirNorm_eq_of_side A ha haK hya).symm

/-- Direction from component `K` toward any point `c : A.val.curve.C`. -/
def dirPt (K : Comp A) (c : A.val.curve.C) : ↥(compOpen A K) :=
  dirNorm A K (A.val.curve.ν_surjective c).choose

theorem dirPt_ν (K : Comp A) (x : A.val.curve.N) : dirPt A K (A.val.curve.ν x) = dirNorm A K x :=
  dirNorm_eq_of_ν_eq A K (A.val.curve.ν_surjective (A.val.curve.ν x)).choose_spec

theorem dirPt_eq_of_smooth_mem {K : Comp A} {c : A.val.curve.C} (hc : c ∉ A.val.curve.nodes)
    (hK : ConnectedComponents.mk (smoothLift A hc) = K) :
    (dirPt A K c).1 = smoothLift A hc := by
  conv_lhs => rw [← smoothLift_ν A hc]
  rw [dirPt_ν, dirNorm_of_mem A hK]

theorem dirPt_eq_of_side {K : Comp A} {a : A.val.curve.N} (ha : a ∈ A.val.curve.branchPoints)
    (haK : ConnectedComponents.mk a = K) {c : A.val.curve.C} {x : A.val.curve.N}
    (hxν : A.val.curve.ν x = c) (hxs : ConnectedComponents.mk x ∈ side A a ha) :
    (dirPt A K c).1 = a := by
  rw [← hxν, dirPt_ν]
  exact dirNorm_eq_of_side A ha haK hxs

theorem continuous_dirPt (K : Comp A) : Continuous (dirPt A K) := by
  rw [A.val.curve.isQuotientMap.continuous_iff]
  have hcomp : dirPt A K ∘ A.val.curve.ν = dirNorm A K := funext (dirPt_ν A K)
  rw [hcomp, continuous_iff_continuousAt]
  intro x
  rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
  haveI := locallyConnected A.val
  let L := ConnectedComponents.mk x
  have hopen : IsOpen (E A.val L) := (isClopen_E A.val L).2
  have hxL : x ∈ E A.val L := rfl
  by_cases hLK : L = K
  · subst hLK
    refine continuousAt_id.congr ?_
    filter_upwards [hopen.mem_nhds hxL] with y hy
    exact (dirNorm_of_mem A hy).symm
  · refine (continuousAt_const (y := (dirNorm A K x).1)).congr ?_
    filter_upwards [hopen.mem_nhds hxL] with y hy
    obtain ⟨ha, haK, hxa⟩ := dirNorm_of_ne A hLK
    exact (dirNorm_eq_of_side A ha haK (by rwa [show ConnectedComponents.mk y = L from hy])).symm

/-! ### Median component of three distinct smooth points -/

theorem existsUnique_median {p₀ p₁ p₂ : A.val.curve.C}
    (hp₀ : p₀ ∉ A.val.curve.nodes) (hp₁ : p₁ ∉ A.val.curve.nodes) (hp₂ : p₂ ∉ A.val.curve.nodes)
    (h01 : p₀ ≠ p₁) (h12 : p₁ ≠ p₂) (h02 : p₀ ≠ p₂) :
    ∃! K : Comp A, dirPt A K p₀ ≠ dirPt A K p₁ ∧
      dirPt A K p₁ ≠ dirPt A K p₂ ∧ dirPt A K p₀ ≠ dirPt A K p₂ := by
  let x₀ := smoothLift A hp₀
  let x₁ := smoothLift A hp₁
  let x₂ := smoothLift A hp₂
  have hx₀ : A.val.curve.ν x₀ = p₀ := smoothLift_ν A hp₀
  have hx₁ : A.val.curve.ν x₁ = p₁ := smoothLift_ν A hp₁
  have hx₂ : A.val.curve.ν x₂ = p₂ := smoothLift_ν A hp₂
  -- Uniqueness: if `K₁ ≠ K₂`, split the three points across the edge leaving `K₁` toward `K₂`.
  have huniq : ∀ K₁ K₂ : Comp A,
      (dirPt A K₁ p₀ ≠ dirPt A K₁ p₁ ∧ dirPt A K₁ p₁ ≠ dirPt A K₁ p₂ ∧ dirPt A K₁ p₀ ≠ dirPt A K₁ p₂) →
      (dirPt A K₂ p₀ ≠ dirPt A K₂ p₁ ∧ dirPt A K₂ p₁ ≠ dirPt A K₂ p₂ ∧ dirPt A K₂ p₀ ≠ dirPt A K₂ p₂) →
      K₁ = K₂ := by
    intro K₁ K₂ h1 h2
    by_contra hne
    obtain ⟨a, ha, haK₁, hK₂a⟩ := (existsUnique_dir A K₁ K₂ (Ne.symm hne)).exists
    let b := A.val.curve.partner a
    have hpa := A.val.curve.paired_partner ha
    have hb : b ∈ A.val.curve.branchPoints := ⟨a, hpa.1.symm, hpa.2.symm⟩
    have hbK₂ : ConnectedComponents.mk b ∈ side A a ha := partner_mem_side A ha
    -- For any `x`, either `mk x ∈ side A a ha` (forcing `dirNorm K₁ x = a`) or
    -- `mk x ∈ side A b hb` (forcing `dirNorm K₂ x` to be `dir K₂ K₁`!).
    have hK₂_dir : ∀ x : A.val.curve.N, ConnectedComponents.mk x ∈ side A b hb →
        dirNorm A K₂ x = dirNorm A K₂ a := by
      intro x hx
      by_cases hKb : ConnectedComponents.mk b = K₂
      · apply Subtype.ext
        rw [dirNorm_eq_of_side A hb hKb hx, dirNorm_eq_of_side A hb hKb
          (by rw [← A.val.curve.partner_partner a]; exact partner_mem_side A hb)]
      · obtain ⟨d, hd, hdK₂, hbd⟩ := (existsUnique_dir A K₂ (ConnectedComponents.mk b) hKb).exists
        have hne_da : A.val.curve.ν d ≠ A.val.curve.ν b := by
          intro heq
          rcases A.val.curve.fibre_le_two a b d hpa.2 (hpa.2.trans heq.symm) with h' | h' | h'
          · exact hpa.1 h'
          · rw [← h'] at hdK₂; exact self_not_mem_side A ha (hdK₂.symm ▸ hK₂a)
          · exact hKb (h' ▸ hdK₂)
        -- `mk d = K₂ ∈ side A a ha` so `mk d ∉ side A b hb`, hence `side A b ⊆ side A d`!
        have hnot_b : ConnectedComponents.mk d ∉ side A b hb :=
          fun h => side_disjoint_partner A ha K₂ ⟨hK₂a, hdK₂ ▸ h⟩
        -- Step from `mk b ∈ side A d` to `mk a ∈ side A d`, and `side A b ⊆ side A d`.
        have hsub : side A b hb ⊆ side A d hd := by
          refine side_subset_of_not_mem A hd hb hne_da.symm hbd ?_
          exact hnot_b
        have ha_in : ConnectedComponents.mk a ∈ side A d hd :=
          hsub (by rw [← A.val.curve.partner_partner a]; exact partner_mem_side A hb)
        apply Subtype.ext
        rw [dirNorm_eq_of_side A hd hdK₂ (hsub hx), dirNorm_eq_of_side A hd hdK₂ ha_in]
    have hsplit : ∀ x : A.val.curve.N,
        (dirNorm A K₁ x).1 = a ∨ dirNorm A K₂ x = dirNorm A K₂ a := by
      intro x
      rcases mem_side_or_partner A ha (ConnectedComponents.mk x) with hxa | hxb
      · exact Or.inl (dirNorm_eq_of_side A ha haK₁ hxa)
      · exact Or.inr (hK₂_dir x hxb)
    simp only [← hx₀, ← hx₁, ← hx₂, dirPt_ν] at h1 h2
    rcases hsplit x₀ with s0 | s0 <;> rcases hsplit x₁ with s1 | s1 <;> rcases hsplit x₂ with s2 | s2
    · exact h1.1 (Subtype.ext (s0.trans s1.symm))
    · exact h1.1 (Subtype.ext (s0.trans s1.symm))
    · exact h1.2.2 (Subtype.ext (s0.trans s2.symm))
    · exact h2.2.1 (s1.trans s2.symm)
    · exact h1.2.1 (Subtype.ext (s1.trans s2.symm))
    · exact h2.2.2 (s0.trans s2.symm)
    · exact h2.1 (s0.trans s1.symm)
    · exact h2.1 (s0.trans s1.symm)
  -- Existence: strong induction on the size of `side A a` containing `{x₁, x₂}` and excluding `x₀`.
  suffices hex : ∃ K : Comp A, dirPt A K p₀ ≠ dirPt A K p₁ ∧
      dirPt A K p₁ ≠ dirPt A K p₂ ∧ dirPt A K p₀ ≠ dirPt A K p₂ by
    obtain ⟨K, hK⟩ := hex
    exact ⟨K, hK, fun K' hK' => huniq K' K hK' hK⟩
  classical
  letI : Fintype (Comp A) := Fintype.ofFinite (Comp A)
  have hstep : ∀ (k : ℕ) (a : A.val.curve.N) (ha : a ∈ A.val.curve.branchPoints),
      (Finset.univ.filter fun w : Comp A => w ∈ side A a ha).card ≤ k →
      ConnectedComponents.mk x₀ ∉ side A a ha →
      ConnectedComponents.mk x₁ ∈ side A a ha →
      ConnectedComponents.mk x₂ ∈ side A a ha →
      ∃ K : Comp A, dirPt A K p₀ ≠ dirPt A K p₁ ∧
        dirPt A K p₁ ≠ dirPt A K p₂ ∧ dirPt A K p₀ ≠ dirPt A K p₂ := by
    intro k
    induction k with
    | zero =>
      intro a ha hk _ hx₁s _
      have hpos : 0 < (Finset.univ.filter fun w : Comp A => w ∈ side A a ha).card :=
        Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₁s⟩⟩
      omega
    | succ k ih =>
      intro a ha hk hx₀s hx₁s hx₂s
      let b := A.val.curve.partner a
      let K := ConnectedComponents.mk b
      have hpa := A.val.curve.paired_partner ha
      have hb : b ∈ A.val.curve.branchPoints := ⟨a, hpa.1.symm, hpa.2.symm⟩
      have hx₀b : ConnectedComponents.mk x₀ ∈ side A b hb :=
        (mem_side_or_partner A ha _).resolve_left hx₀s
      have h0 : (dirPt A K p₀).1 = b := dirPt_eq_of_side A hb rfl hx₀ hx₀b
      have h1_ne_b : (dirPt A K p₁).1 ≠ b := by
        intro heq
        by_cases hx₁K : ConnectedComponents.mk x₁ = K
        · rw [dirPt_eq_of_smooth_mem A hp₁ hx₁K] at heq
          exact smoothLift_not_branch A hp₁ (heq ▸ hb)
        · rw [← hx₁, dirPt_ν] at heq
          obtain ⟨hd, _, hx₁d⟩ := dirNorm_of_ne A hx₁K
          have : ConnectedComponents.mk x₁ ∈ side A b hb := mem_side_of_eq A hd hb heq hx₁d
          exact side_disjoint_partner A ha _ ⟨hx₁s, this⟩
      have h2_ne_b : (dirPt A K p₂).1 ≠ b := by
        intro heq
        by_cases hx₂K : ConnectedComponents.mk x₂ = K
        · rw [dirPt_eq_of_smooth_mem A hp₂ hx₂K] at heq
          exact smoothLift_not_branch A hp₂ (heq ▸ hb)
        · rw [← hx₂, dirPt_ν] at heq
          obtain ⟨hd, _, hx₂d⟩ := dirNorm_of_ne A hx₂K
          have : ConnectedComponents.mk x₂ ∈ side A b hb := mem_side_of_eq A hd hb heq hx₂d
          exact side_disjoint_partner A ha _ ⟨hx₂s, this⟩
      by_cases h12' : dirPt A K p₁ ≠ dirPt A K p₂
      · exact ⟨K, fun h => h1_ne_b (congrArg Subtype.val h.symm |>.trans h0),
               h12', fun h => h2_ne_b (congrArg Subtype.val h.symm |>.trans h0)⟩
      · push_neg at h12'
        -- `dirPt A K p₁ = dirPt A K p₂ = d` must be a branch point `≠ b` on `K`.
        have hx₁_ne_K : ConnectedComponents.mk x₁ ≠ K := by
          intro hK1
          have h1e : (dirPt A K p₁).1 = x₁ := dirPt_eq_of_smooth_mem A hp₁ hK1
          by_cases hK2 : ConnectedComponents.mk x₂ = K
          · have h2e : (dirPt A K p₂).1 = x₂ := dirPt_eq_of_smooth_mem A hp₂ hK2
            exact h12 (hx₁.symm.trans (congrArg A.val.curve.ν (h1e.symm.trans
              ((congrArg Subtype.val h12').trans h2e)) |>.trans hx₂))
          · rw [← hx₂, dirPt_ν] at h12'
            obtain ⟨hd, _, _⟩ := dirNorm_of_ne A hK2
            rw [← congrArg Subtype.val h12', h1e] at hd
            exact smoothLift_not_branch A hp₁ hd
        have hx₂_ne_K : ConnectedComponents.mk x₂ ≠ K := by
          intro hK2
          have h2e : (dirPt A K p₂).1 = x₂ := dirPt_eq_of_smooth_mem A hp₂ hK2
          rw [← hx₁, dirPt_ν] at h12'
          obtain ⟨hd, _, _⟩ := dirNorm_of_ne A hx₁_ne_K
          rw [congrArg Subtype.val h12', h2e] at hd
          exact smoothLift_not_branch A hp₂ hd
        let d := (dirPt A K p₁).1
        have hd_eq1 : (dirNorm A K x₁).1 = d := by rw [← dirPt_ν, hx₁]
        have hd_eq2 : (dirNorm A K x₂).1 = d := by rw [← dirPt_ν, hx₂, ← h12']
        obtain ⟨hd1, hdK1, hx₁d1⟩ := dirNorm_of_ne A hx₁_ne_K
        obtain ⟨hd2, _, hx₂d2⟩ := dirNorm_of_ne A hx₂_ne_K
        have hd : d ∈ A.val.curve.branchPoints := hd_eq1 ▸ hd1
        have hdK : ConnectedComponents.mk d = K := hd_eq1 ▸ hdK1
        have hx₁d : ConnectedComponents.mk x₁ ∈ side A d hd := mem_side_of_eq A hd1 hd hd_eq1 hx₁d1
        have hx₂d' : ConnectedComponents.mk x₂ ∈ side A d hd := mem_side_of_eq A hd2 hd hd_eq2 hx₂d2
        have hdb : d ≠ b := h1_ne_b
        have hne_da : A.val.curve.ν d ≠ A.val.curve.ν a := by
          intro heq
          rcases A.val.curve.fibre_le_two a b d hpa.2 heq.symm with h' | h' | h'
          · exact hpa.1 h'
          · rw [← h'] at hdK; exact self_not_mem_side A ha (hdK.symm ▸ partner_mem_side A ha)
          · exact hdb h'.symm
        have hnot_a : ConnectedComponents.mk a ∉ side A d hd := by
          intro hm
          have hst := (side_step A hd ha hne_da.symm).mp hm
          exact self_not_mem_side A hd (hdK.symm ▸ hst)
        have hsub := side_subset_of_not_mem A ha hd hne_da (hdK.symm ▸ partner_mem_side A ha) hnot_a
        have hssub : (Finset.univ.filter fun w : Comp A => w ∈ side A d hd) ⊂
            (Finset.univ.filter fun w : Comp A => w ∈ side A a ha) := by
          rw [Finset.ssubset_iff_of_subset (fun w hw => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            exact hsub hw)]
          refine ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, partner_mem_side A ha⟩, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hdK ▸ self_not_mem_side A hd
        have hlt := Finset.card_lt_card hssub
        exact ih d hd (by omega) (fun hm => hx₀s (hsub hm)) hx₁d hx₂d'
  -- Start at `K₀ := ConnectedComponents.mk x₀`.
  let K₀ := ConnectedComponents.mk x₀
  have h0e : (dirPt A K₀ p₀).1 = x₀ := dirPt_eq_of_smooth_mem A hp₀ rfl
  have h01' : dirPt A K₀ p₀ ≠ dirPt A K₀ p₁ := by
    intro heq
    by_cases h1K : ConnectedComponents.mk x₁ = K₀
    · have h1e := dirPt_eq_of_smooth_mem A hp₁ h1K
      exact h01 (hx₀.symm.trans (congrArg A.val.curve.ν (h0e.symm.trans
        ((congrArg Subtype.val heq).trans h1e)) |>.trans hx₁))
    · rw [← hx₁, dirPt_ν] at heq
      obtain ⟨hd, _, _⟩ := dirNorm_of_ne A h1K
      rw [← congrArg Subtype.val heq, h0e] at hd
      exact smoothLift_not_branch A hp₀ hd
  have h02' : dirPt A K₀ p₀ ≠ dirPt A K₀ p₂ := by
    intro heq
    by_cases h2K : ConnectedComponents.mk x₂ = K₀
    · have h2e := dirPt_eq_of_smooth_mem A hp₂ h2K
      exact h02 (hx₀.symm.trans (congrArg A.val.curve.ν (h0e.symm.trans
        ((congrArg Subtype.val heq).trans h2e)) |>.trans hx₂))
    · rw [← hx₂, dirPt_ν] at heq
      obtain ⟨hd, _, _⟩ := dirNorm_of_ne A h2K
      rw [← congrArg Subtype.val heq, h0e] at hd
      exact smoothLift_not_branch A hp₀ hd
  by_cases h12' : dirPt A K₀ p₁ ≠ dirPt A K₀ p₂
  · exact ⟨K₀, h01', h12', h02'⟩
  · push_neg at h12'
    have h1_ne : ConnectedComponents.mk x₁ ≠ K₀ := by
      intro hK1
      have h1e := dirPt_eq_of_smooth_mem A hp₁ hK1
      by_cases hK2 : ConnectedComponents.mk x₂ = K₀
      · have h2e := dirPt_eq_of_smooth_mem A hp₂ hK2
        exact h12 (hx₁.symm.trans (congrArg A.val.curve.ν (h1e.symm.trans
          ((congrArg Subtype.val h12').trans h2e)) |>.trans hx₂))
      · rw [← hx₂, dirPt_ν] at h12'
        obtain ⟨hd, _, _⟩ := dirNorm_of_ne A hK2
        rw [← congrArg Subtype.val h12', h1e] at hd
        exact smoothLift_not_branch A hp₁ hd
    have h2_ne : ConnectedComponents.mk x₂ ≠ K₀ := by
      intro hK2
      have h2e := dirPt_eq_of_smooth_mem A hp₂ hK2
      rw [← hx₁, dirPt_ν] at h12'
      obtain ⟨hd, _, _⟩ := dirNorm_of_ne A h1_ne
      rw [congrArg Subtype.val h12', h2e] at hd
      exact smoothLift_not_branch A hp₂ hd
    obtain ⟨ha, haK₀, hx₁a⟩ := dirNorm_of_ne A h1_ne
    obtain ⟨ha2, _, hx₂a⟩ := dirNorm_of_ne A h2_ne
    have heqa : (dirNorm A K₀ x₂).1 = (dirNorm A K₀ x₁).1 := by
      rw [← dirPt_ν, ← dirPt_ν, hx₁, hx₂, h12']
    have hx₂a' : ConnectedComponents.mk x₂ ∈ side A (dirNorm A K₀ x₁).1 ha :=
      mem_side_of_eq A ha2 ha heqa hx₂a
    have hK₀_not : ConnectedComponents.mk x₀ ∉ side A (dirNorm A K₀ x₁).1 ha := by
      have hnot := self_not_mem_side A ha
      rwa [haK₀] at hnot
    exact hstep (Fintype.card (Comp A)) _ ha (Finset.card_filter_le _ _) hK₀_not hx₁a hx₂a'

/-- The unique median component of three distinct smooth points on `A`. -/
def median {p₀ p₁ p₂ : A.val.curve.C}
    (hp₀ : p₀ ∉ A.val.curve.nodes) (hp₁ : p₁ ∉ A.val.curve.nodes) (hp₂ : p₂ ∉ A.val.curve.nodes)
    (h01 : p₀ ≠ p₁) (h12 : p₁ ≠ p₂) (h02 : p₀ ≠ p₂) : Comp A :=
  (existsUnique_median A hp₀ hp₁ hp₂ h01 h12 h02).choose

theorem median_spec {p₀ p₁ p₂ : A.val.curve.C}
    (hp₀ : p₀ ∉ A.val.curve.nodes) (hp₁ : p₁ ∉ A.val.curve.nodes) (hp₂ : p₂ ∉ A.val.curve.nodes)
    (h01 : p₀ ≠ p₁) (h12 : p₁ ≠ p₂) (h02 : p₀ ≠ p₂) :
    let K := median A hp₀ hp₁ hp₂ h01 h12 h02
    dirPt A K p₀ ≠ dirPt A K p₁ ∧ dirPt A K p₁ ≠ dirPt A K p₂ ∧ dirPt A K p₀ ≠ dirPt A K p₂ :=
  (existsUnique_median A hp₀ hp₁ hp₂ h01 h12 h02).choose_spec.1

theorem median_unique {p₀ p₁ p₂ : A.val.curve.C}
    (hp₀ : p₀ ∉ A.val.curve.nodes) (hp₁ : p₁ ∉ A.val.curve.nodes) (hp₂ : p₂ ∉ A.val.curve.nodes)
    (h01 : p₀ ≠ p₁) (h12 : p₁ ≠ p₂) (h02 : p₀ ≠ p₂) (K : Comp A)
    (hK : dirPt A K p₀ ≠ dirPt A K p₁ ∧ dirPt A K p₁ ≠ dirPt A K p₂ ∧ dirPt A K p₀ ≠ dirPt A K p₂) :
    K = median A hp₀ hp₁ hp₂ h01 h12 h02 :=
  (existsUnique_median A hp₀ hp₁ hp₂ h01 h12 h02).choose_spec.2 K hK

/-- Every component `K` of a stable genus-0 curve is the median of 3 distinct marks. -/
theorem exists_marks_median (K : Comp A) :
    ∃ i₀ i₁ i₂ : Fin n, i₀ ≠ i₁ ∧ i₁ ≠ i₂ ∧ i₀ ≠ i₂ ∧
      dirPt A K (A.val.mark i₀) ≠ dirPt A K (A.val.mark i₁) ∧
      dirPt A K (A.val.mark i₁) ≠ dirPt A K (A.val.mark i₂) ∧
      dirPt A K (A.val.mark i₀) ≠ dirPt A K (A.val.mark i₂) := by
  obtain ⟨hfin, h3⟩ := three_le_specialOn A K
  obtain ⟨s₀, hs₀, s₁, hs₁, s₂, hs₂, h01, h02, h12⟩ := (Set.two_lt_ncard hfin).mp (by omega)
  have pick : ∀ s ∈ specialOn A.val K, ∃ i : Fin n, (dirPt A K (A.val.mark i)).1 = s := by
    rintro s ⟨hsK, hsbr | ⟨i, hi⟩⟩
    · obtain ⟨i, x, hxν, hxs⟩ := exists_mark_in_side A hsbr
      exact ⟨i, dirPt_eq_of_side A hsbr hsK hxν hxs⟩
    · exact ⟨i, by rw [hi, dirPt_ν, dirNorm_of_mem A hsK]⟩
  obtain ⟨i₀, hi₀⟩ := pick s₀ hs₀
  obtain ⟨i₁, hi₁⟩ := pick s₁ hs₁
  obtain ⟨i₂, hi₂⟩ := pick s₂ hs₂
  have hd01 : dirPt A K (A.val.mark i₀) ≠ dirPt A K (A.val.mark i₁) :=
    fun h => h01 (hi₀.symm.trans ((congrArg Subtype.val h).trans hi₁))
  have hd12 : dirPt A K (A.val.mark i₁) ≠ dirPt A K (A.val.mark i₂) :=
    fun h => h12 (hi₁.symm.trans ((congrArg Subtype.val h).trans hi₂))
  have hd02 : dirPt A K (A.val.mark i₀) ≠ dirPt A K (A.val.mark i₂) :=
    fun h => h02 (hi₀.symm.trans ((congrArg Subtype.val h).trans hi₂))
  exact ⟨i₀, i₁, i₂, fun h => hd01 (by rw [h]), fun h => hd12 (by rw [h]),
    fun h => hd02 (by rw [h]), hd01, hd12, hd02⟩

/-! ### Transport along marked isomorphisms & trivial automorphism group -/

/-- The bijection on normalization components induced by a marked curve isomorphism. -/
def isoComp {A B : StableMarked 0 n} (e : MarkedCurve.Iso A.val B.val) : Comp A ≃ Comp B where
  toFun K := ConnectedComponents.mk (e.lift (E_nonempty A.val K).choose)
  invFun L := ConnectedComponents.mk (e.lift.symm (E_nonempty B.val L).choose)
  left_inv K := by
    have hA := (E_nonempty A.val K).choose_spec
    let x := (E_nonempty A.val K).choose
    let L := ConnectedComponents.mk (e.lift x)
    have hB := (E_nonempty B.val L).choose_spec
    let y := (E_nonempty B.val L).choose
    have hy_conn : y ∈ connectedComponent (e.lift x) := by
      rw [← E_eq_component B.val L rfl]; exact hB
    have hsym_conn : e.lift.symm y ∈ connectedComponent x := by
      have h1 := (isConnected_connectedComponent (x := e.lift x)).image e.lift.symm
        e.lift.symm.continuous.continuousOn
      have hmem : x ∈ e.lift.symm '' connectedComponent (e.lift x) :=
        ⟨e.lift x, mem_connectedComponent, e.lift.symm_apply_apply x⟩
      exact h1.subset_connectedComponent hmem ⟨y, hy_conn, rfl⟩
    change ConnectedComponents.mk (e.lift.symm y) = K
    have : e.lift.symm y ∈ E A.val K := by
      rw [E_eq_component A.val K hA]; exact hsym_conn
    exact this
  right_inv L := by
    have hB := (E_nonempty B.val L).choose_spec
    let y := (E_nonempty B.val L).choose
    let K := ConnectedComponents.mk (e.lift.symm y)
    have hA := (E_nonempty A.val K).choose_spec
    let x := (E_nonempty A.val K).choose
    have hx_conn : x ∈ connectedComponent (e.lift.symm y) := by
      rw [← E_eq_component A.val K rfl]; exact hA
    have hfwd_conn : e.lift x ∈ connectedComponent y := by
      have h1 := (isConnected_connectedComponent (x := e.lift.symm y)).image e.lift
        e.lift.continuous.continuousOn
      have hmem : y ∈ e.lift '' connectedComponent (e.lift.symm y) :=
        ⟨e.lift.symm y, mem_connectedComponent, e.lift.apply_symm_apply y⟩
      exact h1.subset_connectedComponent hmem ⟨x, hx_conn, rfl⟩
    change ConnectedComponents.mk (e.lift x) = L
    have : e.lift x ∈ E B.val L := by
      rw [E_eq_component B.val L hB]; exact hfwd_conn
    exact this

theorem isoComp_mk {A B : StableMarked 0 n} (e : MarkedCurve.Iso A.val B.val) (x : A.val.curve.N) :
    isoComp e (ConnectedComponents.mk x) = ConnectedComponents.mk (e.lift x) := by
  let K := ConnectedComponents.mk x
  have hA := (E_nonempty A.val K).choose_spec
  let y := (E_nonempty A.val K).choose
  have hy_conn : y ∈ connectedComponent x := by
    rw [← E_eq_component A.val K rfl]; exact hA
  have hfwd : e.lift y ∈ connectedComponent (e.lift x) := by
    have h1 := (isConnected_connectedComponent (x := x)).image e.lift e.lift.continuous.continuousOn
    exact h1.subset_connectedComponent ⟨x, mem_connectedComponent, rfl⟩ ⟨y, hy_conn, rfl⟩
  change ConnectedComponents.mk (e.lift y) = ConnectedComponents.mk (e.lift x)
  have : e.lift y ∈ E B.val (ConnectedComponents.mk (e.lift x)) := by
    rw [E_eq_component B.val _ rfl]; exact hfwd
  exact this

theorem iso_mem_branchPoints {A B : StableMarked 0 n} (e : MarkedCurve.Iso A.val B.val)
    {a : A.val.curve.N} (ha : a ∈ A.val.curve.branchPoints) :
    e.lift a ∈ B.val.curve.branchPoints := by
  obtain ⟨b, hne, heq⟩ := ha
  exact ⟨e.lift b, fun h => hne (e.lift.injective h), by rw [← e.hom_ν, ← e.hom_ν, heq]⟩

theorem iso_partner {A B : StableMarked 0 n} (e : MarkedCurve.Iso A.val B.val)
    {a : A.val.curve.N} (ha : a ∈ A.val.curve.branchPoints) :
    B.val.curve.partner (e.lift a) = e.lift (A.val.curve.partner a) := by
  have hpa := A.val.curve.paired_partner ha
  exact B.val.curve.partner_eq
    ⟨fun h => hpa.1 (e.lift.injective h), by rw [← e.hom_ν, ← e.hom_ν, hpa.2]⟩

theorem iso_mem_side {A B : StableMarked 0 n} (e : MarkedCurve.Iso A.val B.val)
    {a : A.val.curve.N} (ha : a ∈ A.val.curve.branchPoints) {w : Comp A}
    (hw : w ∈ side A a ha) :
    isoComp e w ∈ side B (e.lift a) (iso_mem_branchPoints e ha) := by
  classical
  letI := Fintype.ofFinite A.val.curve.nodes
  letI := Fintype.ofFinite B.val.curve.nodes
  let ca : A.val.curve.nodes := ⟨A.val.curve.ν a, a, A.val.curve.partner a,
    (A.val.curve.paired_partner ha).1, rfl, (A.val.curve.paired_partner ha).2.symm⟩
  let cb : B.val.curve.nodes := ⟨B.val.curve.ν (e.lift a), e.lift a,
    B.val.curve.partner (e.lift a),
    (B.val.curve.paired_partner (iso_mem_branchPoints e ha)).1, rfl,
    (B.val.curve.paired_partner (iso_mem_branchPoints e ha)).2.symm⟩
  change reachWithout B cb (ConnectedComponents.mk (B.val.curve.partner (e.lift a))) (isoComp e w)
  rw [iso_partner e ha, ← isoComp_mk e]
  change reachWithout A ca (ConnectedComponents.mk (A.val.curve.partner a)) w at hw
  have hgen : ∀ u v : Comp A, reachWithout A ca u v →
      reachWithout B cb (isoComp e u) (isoComp e v) := by
    intro u v huv
    induction huv with
    | rel x y hxy =>
      rcases hxy with ⟨c, hc_ne', h⟩
      have hc_ne : c.1 ≠ A.val.curve.ν a := fun h' => hc_ne' (Subtype.ext h')
      have hcb_mem : e.hom c.1 ∈ B.val.curve.nodes := (e.mem_nodes_iff c.1).mpr c.2
      let c' : B.val.curve.nodes := ⟨e.hom c.1, hcb_mem⟩
      have hc'_ne : c' ≠ cb := by
        intro heq
        apply hc_ne
        have h1 : e.hom c.1 = B.val.curve.ν (e.lift a) := congrArg Subtype.val heq
        rw [← e.hom_ν] at h1
        exact e.hom.injective h1
      refine Relation.EqvGen.rel _ _ ⟨c', hc'_ne, ?_⟩
      have h0ν : B.val.curve.ν (e.lift (nodeBranch0 A c)) = c'.1 := by
        rw [← e.hom_ν, nodeBranch0_ν]
      have h1ν : B.val.curve.ν (e.lift (nodeBranch1 A c)) = c'.1 := by
        rw [← e.hom_ν, nodeBranch1_ν]
      have hpair_c : (e.lift (nodeBranch0 A c) = nodeBranch0 B c' ∧
          e.lift (nodeBranch1 A c) = nodeBranch1 B c') ∨
          (e.lift (nodeBranch0 A c) = nodeBranch1 B c' ∧
          e.lift (nodeBranch1 A c) = nodeBranch0 B c') := by
        have hp' : B.val.curve.Paired (e.lift (nodeBranch0 A c)) (e.lift (nodeBranch1 A c)) :=
          ⟨fun h' => nodeBranch_ne A c (e.lift.injective h'), h0ν.trans h1ν.symm⟩
        rcases B.val.curve.fibre_le_two (nodeBranch0 B c') (nodeBranch1 B c')
          (e.lift (nodeBranch0 A c))
          ((nodeBranch0_ν B c').trans (nodeBranch1_ν B c').symm)
          ((nodeBranch0_ν B c').trans h0ν.symm) with h' | h' | h'
        · exact absurd h' (nodeBranch_ne B c')
        · exact Or.inl ⟨h'.symm, ((nodeBranch_paired B c').unique (h'.symm ▸ hp')).symm⟩
        · exact Or.inr ⟨h'.symm, ((nodeBranch_paired B c').symm.unique (h'.symm ▸ hp')).symm⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hpair_c with ⟨p0, p1⟩ | ⟨p0, p1⟩
      · exact Or.inl ⟨by unfold nodeEnd0; rw [isoComp_mk, p0], by unfold nodeEnd1; rw [isoComp_mk, p1]⟩
      · exact Or.inr ⟨by unfold nodeEnd0 nodeEnd1; rw [isoComp_mk, p1], by unfold nodeEnd0 nodeEnd1; rw [isoComp_mk, p0]⟩
      · exact Or.inr ⟨by unfold nodeEnd0; rw [isoComp_mk, p0], by unfold nodeEnd1; rw [isoComp_mk, p1]⟩
      · exact Or.inl ⟨by unfold nodeEnd0 nodeEnd1; rw [isoComp_mk, p1], by unfold nodeEnd0 nodeEnd1; rw [isoComp_mk, p0]⟩
    | refl _ => exact reachWithout_refl B cb _
    | symm _ _ _ ih => exact reachWithout_symm B ih
    | trans _ _ _ _ _ ih1 ih2 => exact reachWithout_trans B ih1 ih2
  exact hgen _ _ hw

theorem iso_dirPt {A B : StableMarked 0 n} (e : MarkedCurve.Iso A.val B.val)
    (K : Comp A) (c : A.val.curve.C) :
    (dirPt B (isoComp e K) (e.hom c)).1 = e.lift (dirPt A K c).1 := by
  obtain ⟨x, rfl⟩ := A.val.curve.ν_surjective c
  rw [e.hom_ν, dirPt_ν, dirPt_ν]
  by_cases hxK : ConnectedComponents.mk x = K
  · rw [dirNorm_of_mem A hxK, dirNorm_of_mem B (by rw [← hxK, isoComp_mk])]
  · obtain ⟨ha, haK, hxa⟩ := dirNorm_of_ne A hxK
    have h1 : ConnectedComponents.mk (e.lift x) ∈
        side B (e.lift (dirNorm A K x).1) (iso_mem_branchPoints e ha) := by
      rw [← isoComp_mk e x]; exact iso_mem_side e ha hxa
    have h2 : ConnectedComponents.mk (e.lift (dirNorm A K x).1) = isoComp e K := by
      conv_rhs => rw [← haK]
      rw [isoComp_mk]
    exact dirNorm_eq_of_side B (iso_mem_branchPoints e ha) h2 h1

private lemma contMDiff_toOpens {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [TopologicalSpace N] [ChartedSpace ℂ N] {U : TopologicalSpace.Opens N}
    {f : M → ↥U} (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => (f x).1)) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f := by
  intro x
  have h1 := hf x
  rw [contMDiffAt_iff] at h1 ⊢
  exact ⟨(continuous_induced_rng.mpr hf.continuous).continuousAt, h1.2⟩

/-- Every marked automorphism of a stable genus-0 curve is the identity. -/
theorem markedIso_eq_id (e : MarkedCurve.Iso A.val A.val) :
    (∀ x : A.val.curve.N, e.lift x = x) ∧ (∀ c : A.val.curve.C, e.hom c = c) := by
  have hlift : ∀ x : A.val.curve.N, e.lift x = x := by
    intro x
    let K := ConnectedComponents.mk x
    -- `e` fixes `K` because `K` is the median of 3 marks fixed by `e`.
    obtain ⟨i₀, i₁, i₂, h01, h12, h02, hd01, hd12, hd02⟩ := exists_marks_median A K
    have hm_not : ∀ i, A.val.mark i ∉ A.val.curve.nodes := A.val.mark_not_mem_nodes
    have hK_med := median_unique A (hm_not i₀) (hm_not i₁) (hm_not i₂)
      (A.val.legal.1.ne h01) (A.val.legal.1.ne h12) (A.val.legal.1.ne h02) K ⟨hd01, hd12, hd02⟩
    have heK_med : isoComp e K = median A (hm_not i₀) (hm_not i₁) (hm_not i₂)
        (A.val.legal.1.ne h01) (A.val.legal.1.ne h12) (A.val.legal.1.ne h02) := by
      refine median_unique A _ _ _ _ _ _ (isoComp e K) ⟨?_, ?_, ?_⟩
      · intro h; apply hd01; apply Subtype.ext; apply e.lift.injective
        change e.lift _ = e.lift _
        rw [← iso_dirPt e K, ← iso_dirPt e K, e.hom_mark, e.hom_mark, h]
      · intro h; apply hd12; apply Subtype.ext; apply e.lift.injective
        change e.lift _ = e.lift _
        rw [← iso_dirPt e K, ← iso_dirPt e K, e.hom_mark, e.hom_mark, h]
      · intro h; apply hd02; apply Subtype.ext; apply e.lift.injective
        change e.lift _ = e.lift _
        rw [← iso_dirPt e K, ← iso_dirPt e K, e.hom_mark, e.hom_mark, h]
    have hfixK : isoComp e K = K := heK_med.trans hK_med.symm
    -- `e.lift` restricts to a holomorphic automorphism of `compOpen A K` fixing every special point!
    have hmaps : ∀ y : A.val.curve.N, y ∈ E A.val K ↔ e.lift y ∈ E A.val K := by
      intro y
      show ConnectedComponents.mk y = K ↔ ConnectedComponents.mk (e.lift y) = K
      rw [← isoComp_mk e y]
      conv_lhs => rw [← (isoComp e).injective.eq_iff, hfixK]
    let eK : ↥(compOpen A K) ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ ↥(compOpen A K) :=
      { toFun := fun y => ⟨e.lift y.1, (hmaps y.1).mp y.2⟩
        invFun := fun y => ⟨e.lift.symm y.1, (hmaps _).mpr (by simp [y.2])⟩
        left_inv := fun y => Subtype.ext (e.lift.symm_apply_apply y.1)
        right_inv := fun y => Subtype.ext (e.lift.apply_symm_apply y.1)
        contMDiff_toFun := by
          haveI := locallyConnected A.val
          exact contMDiff_toOpens (e.lift.contMDiff.comp contMDiff_subtype_val)
        contMDiff_invFun := by
          haveI := locallyConnected A.val
          exact contMDiff_toOpens (e.lift.symm.contMDiff.comp contMDiff_subtype_val) }
    have hfix_spec : ∀ s : ↥(compOpen A K), s.1 ∈ specialOn A.val K → eK s = s := by
      rintro ⟨s, hsK⟩ ⟨_, hsbr | ⟨i, hi⟩⟩
      · obtain ⟨i, y, hyν, hys⟩ := exists_mark_in_side A hsbr
        have h1 : (dirPt A K (A.val.mark i)).1 = s := dirPt_eq_of_side A hsbr hsK hyν hys
        apply Subtype.ext
        change e.lift s = s
        rw [← h1, ← iso_dirPt e K, hfixK, e.hom_mark, h1]
      · apply Subtype.ext
        change e.lift s = s
        have h1 : A.val.curve.ν (e.lift s) = A.val.mark i := by
          rw [← e.hom_ν, ← hi, e.hom_mark]
        exact (smoothLift_unique A (hm_not i) h1).trans (smoothLift_unique A (hm_not i) hi.symm).symm
    obtain ⟨hfin, h3⟩ := three_le_specialOn A K
    obtain ⟨s₀, hs₀, s₁, hs₁, s₂, hs₂, h01', h02', h12'⟩ := (Set.two_lt_ncard hfin).mp (by omega)
    obtain ⟨ψ⟩ := component_biholo_sphere A K
    let φ : RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ RiemannSphere := (ψ.symm.trans eK).trans ψ
    have hfix : ∀ s ∈ specialOn A.val K, ∀ hsK : s ∈ E A.val K, φ (ψ ⟨s, hsK⟩) = ψ ⟨s, hsK⟩ := by
      intro s hs hsK
      show ψ (eK (ψ.symm (ψ ⟨s, hsK⟩))) = ψ ⟨s, hsK⟩
      rw [ψ.symm_apply_apply, hfix_spec ⟨s, hsK⟩ hs]
    have hφid := riemannSphere_aut_fix_three φ
      (ψ ⟨s₀, hs₀.1⟩) (ψ ⟨s₁, hs₁.1⟩) (ψ ⟨s₂, hs₂.1⟩)
      (fun h => h01' (congrArg Subtype.val (ψ.injective h)))
      (fun h => h12' (congrArg Subtype.val (ψ.injective h)))
      (fun h => h02' (congrArg Subtype.val (ψ.injective h)))
      (hfix s₀ hs₀ hs₀.1) (hfix s₁ hs₁ hs₁.1) (hfix s₂ hs₂ hs₂.1)
      (ψ ⟨x, rfl⟩)
    have hxe : eK ⟨x, rfl⟩ = ⟨x, rfl⟩ := by
      apply ψ.injective
      change ψ (eK (ψ.symm (ψ ⟨x, rfl⟩))) = ψ ⟨x, rfl⟩ at hφid
      rwa [ψ.symm_apply_apply] at hφid
    exact congrArg Subtype.val hxe
  refine ⟨hlift, fun c => ?_⟩
  obtain ⟨x, rfl⟩ := A.val.curve.ν_surjective c
  rw [e.hom_ν, hlift x]

/-- Every stable genus-0 curve has trivial automorphism group. -/
theorem subsingleton_automorphismGroup :
    Subsingleton (automorphismGroup (markedRelation 0 n) A.val) := by
  constructor
  intro σ τ
  apply Subtype.ext
  ext c
  have h1 : ∃ e : MarkedCurve.Iso A.val A.val, e.hom = σ.1 := σ.2.1
  have h2 : ∃ e : MarkedCurve.Iso A.val A.val, e.hom = τ.1 := τ.2.1
  obtain ⟨e₁, he₁⟩ := h1
  obtain ⟨e₂, he₂⟩ := h2
  change (σ.1 : A.val.curve.C → A.val.curve.C) c = τ.1 c
  rw [← he₁, ← he₂]
  exact ((markedIso_eq_id A e₁).2 c).trans ((markedIso_eq_id A e₂).2 c).symm

/-- Between any two stable genus-0 curves, a marked isomorphism is unique if it exists. -/
theorem markedIso_unique {A B : StableMarked 0 n} (e₁ e₂ : MarkedCurve.Iso A.val B.val) :
    (∀ x, e₁.lift x = e₂.lift x) ∧ (∀ c, e₁.hom c = e₂.hom c) := by
  have h := markedIso_eq_id A (e₁.trans e₂.symm)
  refine ⟨fun x => ?_, fun c => ?_⟩
  · have := h.1 x
    change e₂.lift.symm (e₁.lift x) = x at this
    exact (e₂.lift.symm_apply_eq).mp this
  · have := h.2 c
    change e₂.hom.symm (e₁.hom c) = c at this
    exact (e₂.hom.symm_apply_eq).mp this

/-! ### Canonical stabilization map `stabMap` and its edge relation -/

/-- Canonical stabilization map `A.val.curve.C → RiemannSphere` determined by 3 distinct smooth
points `p₀, p₁, p₂`, sending `(p₀, p₁, p₂) ↦ (0, 1, ∞)` and collapsing all branches off the
median component. -/
def stabMap {p₀ p₁ p₂ : A.val.curve.C}
    (hp₀ : p₀ ∉ A.val.curve.nodes) (hp₁ : p₁ ∉ A.val.curve.nodes) (hp₂ : p₂ ∉ A.val.curve.nodes)
    (h01 : p₀ ≠ p₁) (h12 : p₁ ≠ p₂) (h02 : p₀ ≠ p₂) (z : A.val.curve.C) : RiemannSphere :=
  let K := median A hp₀ hp₁ hp₂ h01 h12 h02
  let ψ := (component_biholo_sphere A K).some
  sphereCR (ψ (dirPt A K p₀)) (ψ (dirPt A K p₁)) (ψ (dirPt A K p₂)) (ψ (dirPt A K z))

theorem stabMap_eq_of_biholo {p₀ p₁ p₂ : A.val.curve.C}
    (hp₀ : p₀ ∉ A.val.curve.nodes) (hp₁ : p₁ ∉ A.val.curve.nodes) (hp₂ : p₂ ∉ A.val.curve.nodes)
    (h01 : p₀ ≠ p₁) (h12 : p₁ ≠ p₂) (h02 : p₀ ≠ p₂)
    (ψ : ↥(compOpen A (median A hp₀ hp₁ hp₂ h01 h12 h02)) ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ RiemannSphere)
    (z : A.val.curve.C) :
    stabMap A hp₀ hp₁ hp₂ h01 h12 h02 z =
      sphereCR (ψ (dirPt A _ p₀)) (ψ (dirPt A _ p₁)) (ψ (dirPt A _ p₂)) (ψ (dirPt A _ z)) := by
  let K := median A hp₀ hp₁ hp₂ h01 h12 h02
  let ψ₀ := (component_biholo_sphere A K).some
  let φ : RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ RiemannSphere := ψ₀.symm.trans ψ
  have h := sphereCR_aut_invariant φ (ψ₀ (dirPt A K p₀)) (ψ₀ (dirPt A K p₁))
    (ψ₀ (dirPt A K p₂)) (ψ₀ (dirPt A K z))
  have hφ : ∀ u : ↥(compOpen A K), φ (ψ₀ u) = ψ u := fun u => by
    change ψ (ψ₀.symm (ψ₀ u)) = ψ u
    rw [ψ₀.symm_apply_apply]
  rw [hφ, hφ, hφ, hφ] at h
  exact h.symm

theorem stabMap_p0 {p₀ p₁ p₂ : A.val.curve.C}
    (hp₀ : p₀ ∉ A.val.curve.nodes) (hp₁ : p₁ ∉ A.val.curve.nodes) (hp₂ : p₂ ∉ A.val.curve.nodes)
    (h01 : p₀ ≠ p₁) (h12 : p₁ ≠ p₂) (h02 : p₀ ≠ p₂) :
    stabMap A hp₀ hp₁ hp₂ h01 h12 h02 p₀ = OnePoint.some (0 : ℂ) := by
  have hm := median_spec A hp₀ hp₁ hp₂ h01 h12 h02
  let ψ := (component_biholo_sphere A (median A hp₀ hp₁ hp₂ h01 h12 h02)).some
  exact sphereCR_self_0 (fun h => hm.1 (ψ.injective h)) (fun h => hm.2.2 (ψ.injective h))

theorem stabMap_p1 {p₀ p₁ p₂ : A.val.curve.C}
    (hp₀ : p₀ ∉ A.val.curve.nodes) (hp₁ : p₁ ∉ A.val.curve.nodes) (hp₂ : p₂ ∉ A.val.curve.nodes)
    (h01 : p₀ ≠ p₁) (h12 : p₁ ≠ p₂) (h02 : p₀ ≠ p₂) :
    stabMap A hp₀ hp₁ hp₂ h01 h12 h02 p₁ = OnePoint.some (1 : ℂ) := by
  have hm := median_spec A hp₀ hp₁ hp₂ h01 h12 h02
  let ψ := (component_biholo_sphere A (median A hp₀ hp₁ hp₂ h01 h12 h02)).some
  exact sphereCR_self_1 (fun h => hm.1 (ψ.injective h)) (fun h => hm.2.1 (ψ.injective h))

theorem stabMap_p2 {p₀ p₁ p₂ : A.val.curve.C}
    (hp₀ : p₀ ∉ A.val.curve.nodes) (hp₁ : p₁ ∉ A.val.curve.nodes) (hp₂ : p₂ ∉ A.val.curve.nodes)
    (h01 : p₀ ≠ p₁) (h12 : p₁ ≠ p₂) (h02 : p₀ ≠ p₂) :
    stabMap A hp₀ hp₁ hp₂ h01 h12 h02 p₂ = OnePoint.infty :=
  sphereCR_self_infty

theorem stabMap_eq_iff {p₀ p₁ p₂ : A.val.curve.C}
    (hp₀ : p₀ ∉ A.val.curve.nodes) (hp₁ : p₁ ∉ A.val.curve.nodes) (hp₂ : p₂ ∉ A.val.curve.nodes)
    (h01 : p₀ ≠ p₁) (h12 : p₁ ≠ p₂) (h02 : p₀ ≠ p₂) (x y : A.val.curve.C) :
    stabMap A hp₀ hp₁ hp₂ h01 h12 h02 x = stabMap A hp₀ hp₁ hp₂ h01 h12 h02 y ↔
      dirPt A (median A hp₀ hp₁ hp₂ h01 h12 h02) x =
      dirPt A (median A hp₀ hp₁ hp₂ h01 h12 h02) y := by
  have hm := median_spec A hp₀ hp₁ hp₂ h01 h12 h02
  let ψ := (component_biholo_sphere A (median A hp₀ hp₁ hp₂ h01 h12 h02)).some
  unfold stabMap
  exact ⟨fun h => ψ.injective (sphereCR_injective (fun h' => hm.1 (ψ.injective h'))
      (fun h' => hm.2.1 (ψ.injective h')) (fun h' => hm.2.2 (ψ.injective h')) h),
    fun h => by dsimp only; rw [h]⟩

theorem continuous_stabMap {p₀ p₁ p₂ : A.val.curve.C}
    (hp₀ : p₀ ∉ A.val.curve.nodes) (hp₁ : p₁ ∉ A.val.curve.nodes) (hp₂ : p₂ ∉ A.val.curve.nodes)
    (h01 : p₀ ≠ p₁) (h12 : p₁ ≠ p₂) (h02 : p₀ ≠ p₂) :
    Continuous (stabMap A hp₀ hp₁ hp₂ h01 h12 h02) := by
  rw [continuous_iff_continuousAt]
  intro z
  have hm := median_spec A hp₀ hp₁ hp₂ h01 h12 h02
  let K := median A hp₀ hp₁ hp₂ h01 h12 h02
  let ψ := (component_biholo_sphere A K).some
  exact continuousAt_sphereCR continuousAt_const continuousAt_const continuousAt_const
    (ψ.continuous.comp (continuous_dirPt A K)).continuousAt
    (fun h => hm.1 (ψ.injective h)) (fun h => hm.2.1 (ψ.injective h))
    (fun h => hm.2.2 (ψ.injective h))

/-- `stabMap` is invariant under marked isomorphisms. -/
theorem stabMap_iso {A B : StableMarked 0 n} (e : MarkedCurve.Iso A.val B.val)
    {p₀ p₁ p₂ : A.val.curve.C}
    (hp₀ : p₀ ∉ A.val.curve.nodes) (hp₁ : p₁ ∉ A.val.curve.nodes) (hp₂ : p₂ ∉ A.val.curve.nodes)
    (h01 : p₀ ≠ p₁) (h12 : p₁ ≠ p₂) (h02 : p₀ ≠ p₂) (z : A.val.curve.C) :
    stabMap B ((e.mem_nodes_iff p₀).not.mpr hp₀) ((e.mem_nodes_iff p₁).not.mpr hp₁)
      ((e.mem_nodes_iff p₂).not.mpr hp₂)
      (e.hom.injective.ne h01) (e.hom.injective.ne h12) (e.hom.injective.ne h02) (e.hom z) =
    stabMap A hp₀ hp₁ hp₂ h01 h12 h02 z := by
  let K := median A hp₀ hp₁ hp₂ h01 h12 h02
  have hm := median_spec A hp₀ hp₁ hp₂ h01 h12 h02
  have hK' : isoComp e K = median B ((e.mem_nodes_iff p₀).not.mpr hp₀)
      ((e.mem_nodes_iff p₁).not.mpr hp₁) ((e.mem_nodes_iff p₂).not.mpr hp₂)
      (e.hom.injective.ne h01) (e.hom.injective.ne h12) (e.hom.injective.ne h02) := by
    refine median_unique B _ _ _ _ _ _ (isoComp e K) ⟨?_, ?_, ?_⟩
    · intro h; apply hm.1; apply Subtype.ext; apply e.lift.injective
      change e.lift _ = e.lift _
      rw [← iso_dirPt e K, ← iso_dirPt e K, h]
    · intro h; apply hm.2.1; apply Subtype.ext; apply e.lift.injective
      change e.lift _ = e.lift _
      rw [← iso_dirPt e K, ← iso_dirPt e K, h]
    · intro h; apply hm.2.2; apply Subtype.ext; apply e.lift.injective
      change e.lift _ = e.lift _
      rw [← iso_dirPt e K, ← iso_dirPt e K, h]
  let KB := median B ((e.mem_nodes_iff p₀).not.mpr hp₀)
    ((e.mem_nodes_iff p₁).not.mpr hp₁) ((e.mem_nodes_iff p₂).not.mpr hp₂)
    (e.hom.injective.ne h01) (e.hom.injective.ne h12) (e.hom.injective.ne h02)
  let ψB := (component_biholo_sphere B KB).some
  have hmaps : ∀ y : A.val.curve.N, y ∈ E A.val K ↔ e.lift y ∈ E B.val (isoComp e K) := by
    intro y
    show ConnectedComponents.mk y = K ↔ ConnectedComponents.mk (e.lift y) = isoComp e K
    rw [← isoComp_mk e y]
    exact (isoComp e).injective.eq_iff.symm
  let eK : ↥(compOpen A K) ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ ↥(compOpen B KB) :=
    { toFun := fun y => ⟨e.lift y.1, by
        show e.lift y.1 ∈ E B.val KB
        dsimp only [KB]
        rw [← hK']
        exact (hmaps y.1).mp y.2⟩
      invFun := fun y => ⟨e.lift.symm y.1, (hmaps _).mpr (by
        have hy' : y.1 ∈ E B.val (isoComp e K) := Eq.trans y.2 hK'.symm
        simpa only [e.lift.apply_symm_apply] using hy')⟩
      left_inv := fun y => Subtype.ext (e.lift.symm_apply_apply y.1)
      right_inv := fun y => Subtype.ext (e.lift.apply_symm_apply y.1)
      contMDiff_toFun := by
        haveI := locallyConnected A.val
        haveI := locallyConnected B.val
        exact contMDiff_toOpens (e.lift.contMDiff.comp contMDiff_subtype_val)
      contMDiff_invFun := by
        haveI := locallyConnected A.val
        haveI := locallyConnected B.val
        exact contMDiff_toOpens (e.lift.symm.contMDiff.comp contMDiff_subtype_val) }
  rw [stabMap_eq_of_biholo A hp₀ hp₁ hp₂ h01 h12 h02 (eK.trans ψB) z]
  unfold stabMap
  have hdir : ∀ w : A.val.curve.C, eK (dirPt A K w) = dirPt B KB (e.hom w) := by
    intro w
    apply Subtype.ext
    change e.lift (dirPt A K w).1 = _
    rw [← iso_dirPt e K w]
    exact congrArg (fun L => (dirPt B L (e.hom w)).1) hK'
  change sphereCR (ψB (dirPt B KB (e.hom p₀))) (ψB (dirPt B KB (e.hom p₁)))
      (ψB (dirPt B KB (e.hom p₂))) (ψB (dirPt B KB (e.hom z))) =
    sphereCR (ψB (eK (dirPt A K p₀))) (ψB (eK (dirPt A K p₁)))
      (ψB (eK (dirPt A K p₂))) (ψB (eK (dirPt A K z)))
  rw [hdir, hdir, hdir, hdir]

/-- **The Master Edge Relation**: for two triples `(p₀, p₁, mInf)` and `(q₀, q₁, mInf)` sharing the
same point `mInf` at `∞`, if `f_u q₀ = some a` and `f_u q₁ = some (a + t)` are finite, then
`EdgeRel a t (f_u x) (f_v x)` holds for EVERY `x ∈ A.val.curve.C`, and `t ≠ 0 ↔ K_u = K_v`! -/
theorem stabMap_edgeRel {p₀ p₁ q₀ q₁ mInf : A.val.curve.C}
    (hp₀ : p₀ ∉ A.val.curve.nodes) (hp₁ : p₁ ∉ A.val.curve.nodes)
    (hq₀ : q₀ ∉ A.val.curve.nodes) (hq₁ : q₁ ∉ A.val.curve.nodes)
    (hm : mInf ∉ A.val.curve.nodes)
    (hp01 : p₀ ≠ p₁) (hp1m : p₁ ≠ mInf) (hp0m : p₀ ≠ mInf)
    (hq01 : q₀ ≠ q₁) (hq1m : q₁ ≠ mInf) (hq0m : q₀ ≠ mInf)
    {a t : ℂ}
    (ha : stabMap A hp₀ hp₁ hm hp01 hp1m hp0m q₀ = OnePoint.some a)
    (hat : stabMap A hp₀ hp₁ hm hp01 hp1m hp0m q₁ = OnePoint.some (a + t)) :
    (∀ x : A.val.curve.C, EdgeRel a t
      (stabMap A hp₀ hp₁ hm hp01 hp1m hp0m x)
      (stabMap A hq₀ hq₁ hm hq01 hq1m hq0m x)) ∧
    (t ≠ 0 ↔ median A hp₀ hp₁ hm hp01 hp1m hp0m = median A hq₀ hq₁ hm hq01 hq1m hq0m) := by
  let Ku := median A hp₀ hp₁ hm hp01 hp1m hp0m
  let Kv := median A hq₀ hq₁ hm hq01 hq1m hq0m
  let fu := stabMap A hp₀ hp₁ hm hp01 hp1m hp0m
  let fv := stabMap A hq₀ hq₁ hm hq01 hq1m hq0m
  by_cases hK : Ku = Kv
  · -- Same median component: `fu` and `fv` are biholomorphisms of `Ku` both sending `mInf ↦ ∞`,
    -- hence related by an affine transformation `z ↦ a + t * z` with `t ≠ 0`.
    let ψu := (component_biholo_sphere A Ku).some
    have hmu := median_spec A hp₀ hp₁ hm hp01 hp1m hp0m
    have hmv := median_spec A hq₀ hq₁ hm hq01 hq1m hq0m
    let φu : ↥(compOpen A Ku) ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ RiemannSphere :=
      ψu.trans (sphereCRDiffeo
        (fun h => hmu.1 (ψu.injective h))
        (fun h => hmu.2.1 (ψu.injective h))
        (fun h => hmu.2.2 (ψu.injective h)))
    have hfu : ∀ x, fu x = φu (dirPt A Ku x) := fun x => by
      show sphereCR _ _ _ _ = sphereCRDiffeo _ _ _ (ψu (dirPt A Ku x))
      rw [sphereCRDiffeo_apply]
      rfl
    let eK : ↥(compOpen A Ku) ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ ↥(compOpen A Kv) :=
      { toFun := fun y => ⟨y.1, by show y.1 ∈ E A.val Kv; rw [← hK]; exact y.2⟩
        invFun := fun y => ⟨y.1, by show y.1 ∈ E A.val Ku; rw [hK]; exact y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        contMDiff_toFun := by
          haveI := locallyConnected A.val
          exact contMDiff_toOpens contMDiff_subtype_val
        contMDiff_invFun := by
          haveI := locallyConnected A.val
          exact contMDiff_toOpens contMDiff_subtype_val }
    let ψv : ↥(compOpen A Kv) ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ RiemannSphere := eK.symm.trans ψu
    let φv : ↥(compOpen A Kv) ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ RiemannSphere :=
      ψv.trans (sphereCRDiffeo
        (fun h => hmv.1 (ψv.injective h))
        (fun h => hmv.2.1 (ψv.injective h))
        (fun h => hmv.2.2 (ψv.injective h)))
    have hfv : ∀ x, fv x = φv (dirPt A Kv x) := fun x => by
      dsimp only [fv]
      rw [stabMap_eq_of_biholo A hq₀ hq₁ hm hq01 hq1m hq0m ψv x]
      show sphereCR _ _ _ _ = sphereCRDiffeo _ _ _ (ψv (dirPt A Kv x))
      rw [sphereCRDiffeo_apply]
      rfl
    let χ : RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ RiemannSphere :=
      (φv.symm.trans eK.symm).trans φu
    have hdir_eq : ∀ x, eK (dirPt A Ku x) = dirPt A Kv x := fun x =>
      Subtype.ext (congrArg (fun L => (dirPt A L x).1) hK)
    have hχ_apply : ∀ x, χ (fv x) = fu x := fun x => by
      rw [hfv x, hfu x]
      show φu (eK.symm (φv.symm (φv (dirPt A Kv x)))) = φu (dirPt A Ku x)
      rw [φv.symm_apply_apply, ← hdir_eq x, eK.symm_apply_apply]
    have hχ_inf : χ OnePoint.infty = OnePoint.infty := by
      conv_lhs => rw [← stabMap_p2 A hq₀ hq₁ hm hq01 hq1m hq0m]
      change χ (fv mInf) = OnePoint.infty
      rw [hχ_apply mInf]
      exact stabMap_p2 A hp₀ hp₁ hm hp01 hp1m hp0m
    obtain ⟨α, β, hα, hcoe⟩ := sphere_aut_fix_infty_affine χ hχ_inf
    have hβ : β = a := by
      have h0 := hχ_apply q₀
      rw [show fv q₀ = OnePoint.some (0 : ℂ) from stabMap_p0 A hq₀ hq₁ hm hq01 hq1m hq0m,
        hcoe 0, mul_zero, zero_add] at h0
      exact OnePoint.coe_injective (h0.trans ha)
    have hαt : α = t := by
      have h1 := hχ_apply q₁
      rw [show fv q₁ = OnePoint.some (1 : ℂ) from stabMap_p1 A hq₀ hq₁ hm hq01 hq1m hq0m,
        hcoe 1, mul_one, hβ] at h1
      have heq := OnePoint.coe_injective (h1.trans hat)
      linear_combination heq
    have ht_ne : t ≠ 0 := hαt ▸ hα
    refine ⟨fun x => ?_, ⟨fun _ => hK, fun _ => ht_ne⟩⟩
    rw [edgeRel_ne_zero_iff ht_ne]
    change fu x = affineSphere a t (fv x)
    rw [← hχ_apply x]
    induction (fv x) using OnePoint.rec with
    | infty => exact hχ_inf
    | coe w => rw [hcoe w, hβ, hαt, affineSphere_coe]; ring_nf
  · -- Distinct median components: `Ku` must lie in the `mInf`-direction from `Kv`!
    obtain ⟨d, hd, hdKv, hKud⟩ := (existsUnique_dir A Kv Ku hK).exists
    -- Check that `d = (dirPt A Kv mInf).1`: otherwise `mInf` AND at least one of `q₀, q₁`
    -- lie outside `side A d hd`, hence lie in the `Kv`-branch from `Ku`, forcing `fu q₀ = ∞` or `fu q₁ = ∞`!
    have hdm : d = (dirPt A Kv mInf).1 := by
      by_contra hne_dm
      have hm_not : ConnectedComponents.mk (smoothLift A hm) ∉ side A d hd := by
        intro hms
        exact hne_dm (dirPt_eq_of_side A hd hdKv (smoothLift_ν A hm) hms).symm
      -- Since `dirPt Kv q₀ ≠ dirPt Kv q₁`, at most ONE of `q₀, q₁` can lie in `side A d hd`.
      have hq_not : ConnectedComponents.mk (smoothLift A hq₀) ∉ side A d hd ∨
          ConnectedComponents.mk (smoothLift A hq₁) ∉ side A d hd := by
        by_contra hboth
        push_neg at hboth
        have e0 := dirPt_eq_of_side A hd hdKv (smoothLift_ν A hq₀) hboth.1
        have e1 := dirPt_eq_of_side A hd hdKv (smoothLift_ν A hq₁) hboth.2
        exact (median_spec A hq₀ hq₁ hm hq01 hq1m hq0m).1 (Subtype.ext (e0.trans e1.symm))
      -- Every `x` with `mk x ∉ side A d hd` lies in `side A (partner d)` and hence has the same
      -- `dirPt A Ku` as `Kv`!
      obtain ⟨e, he, heKu, hKve⟩ := (existsUnique_dir A Ku Kv (Ne.symm hK)).exists
      have hpd := A.val.curve.paired_partner hd
      let pd := A.val.curve.partner d
      have hpd_br : pd ∈ A.val.curve.branchPoints := ⟨d, hpd.1.symm, hpd.2.symm⟩
      have hsub_to_e : ∀ x : A.val.curve.N, ConnectedComponents.mk x ∉ side A d hd →
          ConnectedComponents.mk x ∈ side A e he := by
        intro x hx_not
        have hx_pd : ConnectedComponents.mk x ∈ side A pd hpd_br :=
          (mem_side_or_partner A hd _).resolve_left hx_not
        by_cases hpdKu : ConnectedComponents.mk pd = Ku
        · have he_eq : e = pd := by
            have := (existsUnique_dir A Ku Kv (Ne.symm hK)).unique ⟨he, heKu, hKve⟩
              ⟨hpd_br, hpdKu, hdKv ▸ (by rw [← A.val.curve.partner_partner d]; exact partner_mem_side A hpd_br)⟩
            exact this
          subst he_eq; exact hx_pd
        · have hne_pde : A.val.curve.ν pd ≠ A.val.curve.ν e := by
            intro heq
            rcases A.val.curve.fibre_le_two d pd e hpd.2 (hpd.2.trans heq) with h' | h' | h'
            · exact hpd.1 h'
            · rw [← h'] at heKu; exact self_not_mem_side A hd (heKu.symm ▸ hKud)
            · exact hpdKu (h' ▸ heKu)
          have hpd_in_e : ConnectedComponents.mk pd ∈ side A e he := by
            -- `Kv ∈ side A e he` and `pd` connects to `Kv` via `d ≠ e`.
            have hstep := (side_step A he hpd_br hne_pde).mpr
            rw [A.val.curve.partner_partner d, hdKv] at hstep
            exact hstep hKve
          have hnot_e : ConnectedComponents.mk e ∉ side A pd hpd_br :=
            fun hm => side_disjoint_partner A hd Ku ⟨hKud, heKu ▸ hm⟩
          exact side_subset_of_not_mem A he hpd_br hne_pde hpd_in_e hnot_e hx_pd
      have hme : (dirPt A Ku mInf).1 = e :=
        dirPt_eq_of_side A he heKu (smoothLift_ν A hm) (hsub_to_e _ hm_not)
      rcases hq_not with hq0_not | hq1_not
      · have hq0e : (dirPt A Ku q₀).1 = e :=
          dirPt_eq_of_side A he heKu (smoothLift_ν A hq₀) (hsub_to_e _ hq0_not)
        have hfu_eq : fu q₀ = fu mInf :=
          (stabMap_eq_iff A hp₀ hp₁ hm hp01 hp1m hp0m q₀ mInf).mpr (Subtype.ext (hq0e.trans hme.symm))
        dsimp only [fu] at hfu_eq
        rw [ha, stabMap_p2 A hp₀ hp₁ hm hp01 hp1m hp0m] at hfu_eq
        exact OnePoint.coe_ne_infty a hfu_eq
      · have hq1e : (dirPt A Ku q₁).1 = e :=
          dirPt_eq_of_side A he heKu (smoothLift_ν A hq₁) (hsub_to_e _ hq1_not)
        have hfu_eq : fu q₁ = fu mInf :=
          (stabMap_eq_iff A hp₀ hp₁ hm hp01 hp1m hp0m q₁ mInf).mpr (Subtype.ext (hq1e.trans hme.symm))
        dsimp only [fu] at hfu_eq
        rw [hat, stabMap_p2 A hp₀ hp₁ hm hp01 hp1m hp0m] at hfu_eq
        exact OnePoint.coe_ne_infty (a + t) hfu_eq
    -- Now `d = (dirPt A Kv mInf).1`! So BOTH `q₀` and `q₁` are OUTSIDE `side A d hd`!
    have hq0_not : ConnectedComponents.mk (smoothLift A hq₀) ∉ side A d hd := by
      intro hmem
      have e0 := dirPt_eq_of_side A hd hdKv (smoothLift_ν A hq₀) hmem
      exact (median_spec A hq₀ hq₁ hm hq01 hq1m hq0m).2.2 (Subtype.ext (e0.trans hdm))
    have hq1_not : ConnectedComponents.mk (smoothLift A hq₁) ∉ side A d hd := by
      intro hmem
      have e1 := dirPt_eq_of_side A hd hdKv (smoothLift_ν A hq₁) hmem
      exact (median_spec A hq₀ hq₁ hm hq01 hq1m hq0m).2.1 (Subtype.ext (e1.trans hdm))
    obtain ⟨e, he, heKu, hKve⟩ := (existsUnique_dir A Ku Kv (Ne.symm hK)).exists
    have hpd := A.val.curve.paired_partner hd
    let pd := A.val.curve.partner d
    have hpd_br : pd ∈ A.val.curve.branchPoints := ⟨d, hpd.1.symm, hpd.2.symm⟩
    have hsub_to_e : ∀ x : A.val.curve.N, ConnectedComponents.mk x ∉ side A d hd →
        ConnectedComponents.mk x ∈ side A e he := by
      intro x hx_not
      have hx_pd : ConnectedComponents.mk x ∈ side A pd hpd_br :=
        (mem_side_or_partner A hd _).resolve_left hx_not
      by_cases hpdKu : ConnectedComponents.mk pd = Ku
      · have he_eq : e = pd := (existsUnique_dir A Ku Kv (Ne.symm hK)).unique ⟨he, heKu, hKve⟩
          ⟨hpd_br, hpdKu, hdKv ▸ (by rw [← A.val.curve.partner_partner d]; exact partner_mem_side A hpd_br)⟩
        subst he_eq; exact hx_pd
      · have hne_pde : A.val.curve.ν pd ≠ A.val.curve.ν e := by
          intro heq
          rcases A.val.curve.fibre_le_two d pd e hpd.2 (hpd.2.trans heq) with h' | h' | h'
          · exact hpd.1 h'
          · rw [← h'] at heKu; exact self_not_mem_side A hd (heKu.symm ▸ hKud)
          · exact hpdKu (h' ▸ heKu)
        have hpd_in_e : ConnectedComponents.mk pd ∈ side A e he := by
          have hstep := (side_step A he hpd_br hne_pde).mpr
          rw [A.val.curve.partner_partner d, hdKv] at hstep
          exact hstep hKve
        have hnot_e : ConnectedComponents.mk e ∉ side A pd hpd_br :=
          fun hm => side_disjoint_partner A hd Ku ⟨hKud, heKu ▸ hm⟩
        exact side_subset_of_not_mem A he hpd_br hne_pde hpd_in_e hnot_e hx_pd
    have hq0e : (dirPt A Ku q₀).1 = e :=
      dirPt_eq_of_side A he heKu (smoothLift_ν A hq₀) (hsub_to_e _ hq0_not)
    have hq1e : (dirPt A Ku q₁).1 = e :=
      dirPt_eq_of_side A he heKu (smoothLift_ν A hq₁) (hsub_to_e _ hq1_not)
    have hfu_eq : fu q₀ = fu q₁ :=
      (stabMap_eq_iff A hp₀ hp₁ hm hp01 hp1m hp0m q₀ q₁).mpr (Subtype.ext (hq0e.trans hq1e.symm))
    dsimp only [fu] at hfu_eq
    rw [ha, hat] at hfu_eq
    have ht0 : t = 0 := by
      have := OnePoint.coe_injective hfu_eq
      linear_combination -this
    subst ht0
    refine ⟨fun x => ?_, ⟨fun h => absurd rfl h, fun h => absurd h hK⟩⟩
    rw [edgeRel_zero_iff]
    obtain ⟨y, rfl⟩ := A.val.curve.ν_surjective x
    by_cases hyd : ConnectedComponents.mk y ∈ side A d hd
    · right
      have hy_dir : (dirPt A Kv (A.val.curve.ν y)).1 = d := dirPt_eq_of_side A hd hdKv rfl hyd
      have hfv_eq : fv (A.val.curve.ν y) = fv mInf :=
        (stabMap_eq_iff A hq₀ hq₁ hm hq01 hq1m hq0m _ mInf).mpr (Subtype.ext (hy_dir.trans hdm))
      exact hfv_eq.trans (stabMap_p2 A hq₀ hq₁ hm hq01 hq1m hq0m)
    · left
      have hy_dir : (dirPt A Ku (A.val.curve.ν y)).1 = e :=
        dirPt_eq_of_side A he heKu rfl (hsub_to_e y hyd)
      have hfu_eq' : fu (A.val.curve.ν y) = fu q₀ :=
        (stabMap_eq_iff A hp₀ hp₁ hm hp01 hp1m hp0m _ q₀).mpr (Subtype.ext (hy_dir.trans hq0e.symm))
      exact hfu_eq'.trans ha

end DualTree

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMGenus0
