import ImplicitAtlas.Impl.Full.DM.StableComponents.Basic
import ImplicitAtlas.Impl.Full.DM.Uniformization.Basic

/-!
# Dual-tree combinatorics and uniformization for genus-0 stable marked curves

Provides the dual-tree structure of any `A : DM.StableMarked 0 n`:
* every normalization component has `componentGenus = 0` and is biholomorphic to `AN.RiemannSphere`;
* `numComponents = numNodes + 1` and every node is a bridge splitting the dual tree into two
  complementary half-trees `side A a ha` and `side A (partner a) _`;
* every component has at least 3 special points, every half-tree contains at least one mark
  (`exists_mark_in_side`), and in fact at least two distinct marks (`exists_two_marks_in_side`);
* unique direction `dirNorm A K x` from component `K` toward any normalization point `x`.
-/

set_option linter.all false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
open ImplicitAtlas.Full.DM.Impl.StableComponents
open ImplicitAtlas.Full.DM.Impl.Uniformization

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitDomainTree.DualTree

/-! ### Finite graph component-counting lemmas -/

section GraphCount

def adjIn {V E : Type*} (u v : E → V) (S : Finset E) (x y : V) : Prop :=
  ∃ e ∈ S, (u e = x ∧ v e = y) ∨ (u e = y ∧ v e = x)

def compSetoid {V E : Type*} (u v : E → V) (S : Finset E) : Setoid V :=
  Relation.EqvGen.setoid (adjIn u v S)

lemma compSetoid_le {V E : Type*} (u v : E → V) {S T : Finset E} (hST : S ⊆ T)
    {x y : V} (h : (compSetoid u v S).r x y) : (compSetoid u v T).r x y := by
  induction h with
  | rel _ _ hxy =>
    rcases hxy with ⟨e, he, h'⟩
    exact Relation.EqvGen.rel _ _ ⟨e, hST he, h'⟩
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

def nComp {V E : Type*} [Fintype V] (u v : E → V) (S : Finset E) : ℕ := by
  classical
  exact Nat.card (Quotient (compSetoid u v S))

lemma nComp_empty {V E : Type*} [Fintype V] (u v : E → V) :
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

lemma nComp_insert_le {V E : Type*} [Fintype V] [DecidableEq E]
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

lemma nComp_ge_card_sub {V E : Type*} [Fintype V] [DecidableEq E]
    (u v : E → V) (S : Finset E) :
    Fintype.card V ≤ nComp u v S + S.card := by
  induction S using Finset.induction_on with
  | empty => simp [nComp_empty]
  | @insert e S he ih =>
    rw [Finset.card_insert_of_not_mem he]
    have h := nComp_insert_le u v S e
    omega

lemma nComp_eq_one_of_connected {V E : Type*} [Fintype V] [Nonempty V]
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

/-! ### Dual tree of a genus-0 stable marked curve -/

section DualTree

variable {n : ℕ} (A : StableMarked 0 n)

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

def nodeBranch0 (c : A.val.curve.nodes) : A.val.curve.N :=
  c.2.choose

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

def nodeEnd0 (c : A.val.curve.nodes) : Comp A :=
  ConnectedComponents.mk (nodeBranch0 A c)

def nodeEnd1 (c : A.val.curve.nodes) : Comp A :=
  ConnectedComponents.mk (nodeBranch1 A c)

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

def compOpen (K : Comp A) : TopologicalSpace.Opens A.val.curve.N :=
  haveI := locallyConnected A.val
  ⟨E A.val K, (isClopen_E A.val K).2⟩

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

def adjWithout (c : A.val.curve.nodes) (x y : Comp A) : Prop :=
  ∃ e : A.val.curve.nodes, e ≠ c ∧
    ((nodeEnd0 A e = x ∧ nodeEnd1 A e = y) ∨ (nodeEnd0 A e = y ∧ nodeEnd1 A e = x))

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

def side (a : A.val.curve.N) (ha : a ∈ A.val.curve.branchPoints) : Set (Comp A) :=
  let c : A.val.curve.nodes := ⟨A.val.curve.ν a, a, A.val.curve.partner a,
    (A.val.curve.paired_partner ha).1, rfl, (A.val.curve.paired_partner ha).2.symm⟩
  {w | reachWithout A c (ConnectedComponents.mk (A.val.curve.partner a)) w}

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

/-- Every half-tree `side A a ha` contains at least two distinct marked points. -/
theorem exists_two_marks_in_side {a : A.val.curve.N} (ha : a ∈ A.val.curve.branchPoints) :
    ∃ (i₁ i₂ : Fin n) (x₁ x₂ : A.val.curve.N), i₁ ≠ i₂ ∧
      A.val.curve.ν x₁ = A.val.mark i₁ ∧ A.val.curve.ν x₂ = A.val.mark i₂ ∧
      ConnectedComponents.mk x₁ ∈ side A a ha ∧ ConnectedComponents.mk x₂ ∈ side A a ha := by
  let b := A.val.curve.partner a
  let K := ConnectedComponents.mk b
  have hK_mem : K ∈ side A a ha := partner_mem_side A ha
  obtain ⟨hfin, h3⟩ := three_le_specialOn A K
  have hex1 : ∃ y₁ ∈ specialOn A.val K, y₁ ≠ b := by
    by_contra hno
    push_neg at hno
    have hle := Set.ncard_le_ncard (show specialOn A.val K ⊆ {b} from fun y hy => hno y hy)
      (Set.finite_singleton b)
    rw [Set.ncard_singleton] at hle
    omega
  obtain ⟨y₁, hy₁, hy₁b⟩ := hex1
  have hex2 : ∃ y₂ ∈ specialOn A.val K, y₂ ≠ b ∧ y₂ ≠ y₁ := by
    by_contra hno
    push_neg at hno
    have hsub : specialOn A.val K ⊆ ({b, y₁} : Set A.val.curve.N) := by
      intro y hy
      by_cases h : y = b
      · exact Or.inl h
      · exact Or.inr (hno y hy h)
    have hle := Set.ncard_le_ncard hsub ((Set.finite_singleton y₁).insert b)
    have h2 : ({b, y₁} : Set A.val.curve.N).ncard ≤ 2 := by
      calc ({b, y₁} : Set A.val.curve.N).ncard
          ≤ ({y₁} : Set A.val.curve.N).ncard + 1 := Set.ncard_insert_le b {y₁}
        _ = 2 := by rw [Set.ncard_singleton]
    omega
  obtain ⟨y₂, hy₂, hy₂b, hy₂₁⟩ := hex2
  have hpick : ∀ y ∈ specialOn A.val K, y ≠ b →
      (∃ i : Fin n, A.val.curve.ν y = A.val.mark i) ∨
      (∃ hybr : y ∈ A.val.curve.branchPoints,
        side A y hybr ⊆ side A a ha ∧
        ∃ i : Fin n, ∃ x : A.val.curve.N, A.val.curve.ν x = A.val.mark i ∧
          ConnectedComponents.mk x ∈ side A y hybr) := by
    intro y ⟨hyK, hsp⟩ hyb
    rcases hsp with hybr | ⟨i, hi⟩
    · right
      have hne : A.val.curve.ν y ≠ A.val.curve.ν a := by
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
      obtain ⟨i, x, hx, hxs⟩ := exists_mark_in_side A hybr
      exact ⟨hybr, hsub, i, x, hx, hxs⟩
    · exact Or.inl ⟨i, hi.symm⟩
  rcases hpick y₁ hy₁ hy₁b with ⟨i₁, hi₁⟩ | ⟨hy₁br, hsub₁, i₁, x₁, hx₁, hx₁s⟩
  · rcases hpick y₂ hy₂ hy₂b with ⟨i₂, hi₂⟩ | ⟨hy₂br, hsub₂, i₂, x₂, hx₂, hx₂s⟩
    · refine ⟨i₁, i₂, y₁, y₂, ?_, hi₁, hi₂, hy₁.1.symm ▸ hK_mem, hy₂.1.symm ▸ hK_mem⟩
      intro heq
      subst heq
      exact A.val.mark_not_mem_nodes i₁ ⟨y₁, y₂, hy₂₁.symm, hi₁, hi₂⟩
    · refine ⟨i₁, i₂, y₁, x₂, ?_, hi₁, hx₂, hy₁.1.symm ▸ hK_mem, hsub₂ hx₂s⟩
      intro heq
      subst heq
      have hxy : y₁ = x₂ := by
        by_contra hne
        exact A.val.mark_not_mem_nodes i₁ ⟨y₁, x₂, hne, hi₁, hx₂⟩
      rw [← hxy] at hx₂s
      exact self_not_mem_side A hy₂br (hy₂.1.trans hy₁.1.symm ▸ hx₂s)
  · rcases hpick y₂ hy₂ hy₂b with ⟨i₂, hi₂⟩ | ⟨hy₂br, hsub₂, i₂, x₂, hx₂, hx₂s⟩
    · refine ⟨i₁, i₂, x₁, y₂, ?_, hx₁, hi₂, hsub₁ hx₁s, hy₂.1.symm ▸ hK_mem⟩
      intro heq
      subst heq
      have hxy : x₁ = y₂ := by
        by_contra hne
        exact A.val.mark_not_mem_nodes i₁ ⟨x₁, y₂, hne, hx₁, hi₂⟩
      rw [hxy] at hx₁s
      exact self_not_mem_side A hy₁br (hy₁.1.trans hy₂.1.symm ▸ hx₁s)
    · refine ⟨i₁, i₂, x₁, x₂, ?_, hx₁, hx₂, hsub₁ hx₁s, hsub₂ hx₂s⟩
      intro heq
      subst heq
      have hxy : x₁ = x₂ := by
        by_contra hne
        exact A.val.mark_not_mem_nodes i₁ ⟨x₁, x₂, hne, hx₁, hx₂⟩
      rw [hxy] at hx₁s
      exact Set.disjoint_left.mp
        (side_disjoint_same_comp A hy₁br hy₂br (hy₁.1.trans hy₂.1.symm) hy₂₁.symm) hx₁s hx₂s

/-! ### Smooth lifts and direction maps -/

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

end DualTree

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitDomainTree.DualTree
