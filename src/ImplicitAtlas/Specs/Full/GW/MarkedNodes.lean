import Mathlib
import VirtualFundamentalClass.Specs.SingularHomology

/-!
# Marked nodal curves, normalization and descent of smooth maps (GW02)

Pardon, arXiv:1309.2370v6, Definition 9.1.1 (p. 95) and Appendix B.1 (pp. 136–137).

* **Definition 9.1.1.** A nodal curve of type `(g, n)` is a compact nodal Riemann surface `C` of
  arithmetic genus `g` together with an injective function `l : {1, …, n} → C` whose image is
  disjoint from the nodes of `C`.  An isomorphism `(C, l) → (C', l')` is an isomorphism of Riemann
  surfaces `ι : C → C'` with `l' = ι ∘ l`.  The curve is *stable* iff its automorphism group is
  finite.
* **Appendix B.1.** For a nodal curve `C`, the normalization `C̃` is the unique smooth compact
  Riemann surface with a map `C̃ → C` identifying points in pairs to form the nodes.  A function
  on `C` is smooth iff its pullback to `C̃` is smooth.

## How the objects are presented

A compact nodal Riemann surface is presented through its normalization, as in B.1:

* `NodalCurve.N` is the normalization `C̃`: a compact Hausdorff complex one-manifold with a
  holomorphic atlas (`IsManifold 𝓘(ℂ, ℂ) ω`), not necessarily connected;
* `NodalCurve.C` is the curve and `ν : N → C` is the normalization map.  `C` carries the quotient
  topology (`IsQuotientMap ν`), the fibres of `ν` have at most two points, and only finitely many
  points have two preimages.  These are the *nodes*, and the two preimages are the *two branches*;
* `C` is connected (Riemann surfaces, and the moduli spaces `M̄_{g,n}` of Definition 9.1.1, consist of
  connected curves).

Morphisms are described through the normalization as well: an isomorphism of curves is a
biholomorphism of the normalizations that descends to a bijection of the curves (Lean:
`MarkedCurve.Iso`).  The equivalence with isomorphisms of complex analytic spaces is the classical
functoriality of the normalization; complex analytic spaces are not in Mathlib, so it is not
formalized here (see `docs`/`notes/GW02.tex`).

## Contents

* `legalMarks`, `branchMatching_iff` — the combinatorial core (used by the target of this card);
* `NodalCurve`, `nodes`, `Paired`, `partner`, `arithmeticGenus`, node fibres;
* smooth maps from a nodal curve through the normalization (`IsSmooth`, `exists_isSmooth_iff`);
* `MarkedCurve g n`, isomorphisms, the automorphism group, `IsStable` and its invariance;
* descent lemmas (marks, nodes, smooth maps) along isomorphisms;
* analytic/compactness statements about the curves: `CurveTopologyStatement` (`C` is compact
  Hausdorff; proved in `Impl/Full/GW/MarkedNodes/Topology.lean`) and the two statements
  `ArithmeticGenusNonnegStatement`, `IsoLiftUniqueStatement`, which are **listed as still to be
  proved**; nothing assumes any of them.

The moduli problem, universal family and stabilization are taken up in the DM group.
-/

open scoped Manifold ContDiff

noncomputable section

namespace ImplicitAtlas.Full.GW

/-! ### The combinatorial core -/

/-- **Legal marks** (Def. 9.1.1, p. 95).  `ν : N → C` is the normalization map; a point of `C` is a
node iff it has two distinct preimages.  The `n` marks `l` must be injective and none of them may
be a node. -/
def legalMarks {N C : Type} {n : ℕ} (ν : N → C) (l : Fin n → C) : Prop :=
  Function.Injective l ∧ ∀ i : Fin n, ¬ ∃ a b : N, a ≠ b ∧ ν a = l i ∧ ν b = l i

/-- **Descent along the normalization** (Appendix B.1: a function on `C` is a function on the
normalization taking equal values on the two branches of every node).  For a surjective `ν`, a
function `f` on `N` factors through `ν` iff it takes equal values on points with equal image. -/
theorem branchMatching_iff {N C X : Type} (ν : N → C) (hs : Function.Surjective ν) (f : N → X) :
    (∀ a b : N, ν a = ν b → f a = f b) ↔ ∃ u : C → X, f = u ∘ ν := by
  constructor
  · intro h
    refine ⟨fun c => f (Classical.choose (hs c)), funext fun a => ?_⟩
    exact h _ _ (Classical.choose_spec (hs (ν a))).symm
  · rintro ⟨u, rfl⟩ a b hab
    exact congrArg u hab

/-- Legality of marks is invariant under a compatible bijection of normalizations and curves. -/
theorem legalMarks_map {N C N' C' : Type} {n : ℕ} {ν : N → C} {ν' : N' → C'} {l : Fin n → C}
    (φ : N ≃ N') (ι : C ≃ C') (h : ∀ a, ι (ν a) = ν' (φ a)) (hl : legalMarks ν l) :
    legalMarks ν' (ι ∘ l) := by
  refine ⟨ι.injective.comp hl.1, ?_⟩
  rintro i ⟨a', b', hne, ha, hb⟩
  obtain ⟨a, rfl⟩ := φ.surjective a'
  obtain ⟨b, rfl⟩ := φ.surjective b'
  refine hl.2 i ⟨a, b, fun hab => hne (by rw [hab]), ι.injective ?_, ι.injective ?_⟩
  · rw [h a]; exact ha
  · rw [h b]; exact hb

/-! ### A holomorphic map is smooth over `ℝ` -/

/-- A holomorphic map of complex one-manifolds is smooth for the underlying real structures. -/
theorem contMDiff_real_of_complex {N N' : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
    [TopologicalSpace N'] [ChartedSpace ℂ N'] {f : N → N'}
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f := by
  intro x
  have h := hf x
  rw [contMDiffAt_iff] at h ⊢
  refine ⟨h.1, ?_⟩
  exact (h.2.restrict_scalars ℝ).of_le le_top

/-! ### Nodal curves presented by their normalization -/

/-- A **compact nodal Riemann surface**, presented as in Appendix B.1 by its normalization `N`
(a compact Hausdorff complex one-manifold, possibly disconnected) and the normalization map
`ν : N → C` which identifies points in pairs to form the nodes.

* `isQuotientMap`: `C` has the quotient topology;
* `fibre_le_two`: every fibre of `ν` has at most two points;
* `nodes_finite`: only finitely many points of `C` have two preimages (the nodes);
* `connected`: `C` is connected. -/
structure NodalCurve where
  /-- The normalization `C̃`. -/
  N : Type
  [instTopN : TopologicalSpace N]
  [instT2N : T2Space N]
  [instCompactN : CompactSpace N]
  [instChartedN : ChartedSpace ℂ N]
  [instManifoldN : IsManifold 𝓘(ℂ, ℂ) ω N]
  /-- The curve `C`. -/
  C : Type
  [instTopC : TopologicalSpace C]
  /-- The normalization map `C̃ → C`. -/
  ν : N → C
  isQuotientMap : Topology.IsQuotientMap ν
  fibre_le_two : ∀ a b c : N, ν a = ν b → ν a = ν c → a = b ∨ a = c ∨ b = c
  nodes_finite : {c : C | ∃ a b : N, a ≠ b ∧ ν a = c ∧ ν b = c}.Finite
  connected : ConnectedSpace C

attribute [instance] NodalCurve.instTopN NodalCurve.instT2N NodalCurve.instCompactN
  NodalCurve.instChartedN NodalCurve.instManifoldN NodalCurve.instTopC

namespace NodalCurve

variable (Γ : NodalCurve)

theorem ν_surjective : Function.Surjective Γ.ν := Γ.isQuotientMap.surjective

/-- The **nodes** of `C`: the points with two distinct preimages in the normalization. -/
def nodes : Set Γ.C := {c | ∃ a b : Γ.N, a ≠ b ∧ Γ.ν a = c ∧ Γ.ν b = c}

/-- The **branch points**: the points of `C̃` lying over nodes (two branches at each node). -/
def branchPoints : Set Γ.N := {a | ∃ b : Γ.N, a ≠ b ∧ Γ.ν a = Γ.ν b}

/-- Two points of `C̃` are **paired** if they are the two distinct branches of one node. -/
def Paired (a b : Γ.N) : Prop := a ≠ b ∧ Γ.ν a = Γ.ν b

theorem Paired.symm {Γ : NodalCurve} {a b : Γ.N} (h : Γ.Paired a b) : Γ.Paired b a :=
  ⟨h.1.symm, h.2.symm⟩

/-- The pairing of branches is unique: a branch point has exactly one partner. -/
theorem Paired.unique {Γ : NodalCurve} {a b c : Γ.N} (hb : Γ.Paired a b) (hc : Γ.Paired a c) :
    b = c := by
  rcases Γ.fibre_le_two a b c hb.2 hc.2 with h | h | h
  · exact absurd h hb.1
  · exact absurd h hc.1
  · exact h

open Classical in
/-- The **branch involution**: the other branch of the node, and the identity away from nodes. -/
def partner (a : Γ.N) : Γ.N := if h : ∃ b, Γ.Paired a b then Classical.choose h else a

theorem partner_eq {Γ : NodalCurve} {a b : Γ.N} (h : Γ.Paired a b) : Γ.partner a = b := by
  have hex : ∃ b, Γ.Paired a b := ⟨b, h⟩
  unfold partner
  rw [dif_pos hex]
  exact Paired.unique (Classical.choose_spec hex) h

theorem partner_of_not_mem {Γ : NodalCurve} {a : Γ.N} (h : a ∉ Γ.branchPoints) :
    Γ.partner a = a := by
  have hex : ¬ ∃ b, Γ.Paired a b := fun ⟨b, hb⟩ => h ⟨b, hb⟩
  unfold partner
  rw [dif_neg hex]

theorem paired_partner {Γ : NodalCurve} {a : Γ.N} (h : a ∈ Γ.branchPoints) :
    Γ.Paired a (Γ.partner a) := by
  obtain ⟨b, hb⟩ := h
  rw [partner_eq (a := a) (b := b) hb]
  exact hb

theorem partner_partner (a : Γ.N) : Γ.partner (Γ.partner a) = a := by
  by_cases h : a ∈ Γ.branchPoints
  · exact partner_eq (paired_partner h).symm
  · rw [partner_of_not_mem h, partner_of_not_mem h]

theorem ν_partner (a : Γ.N) : Γ.ν (Γ.partner a) = Γ.ν a := by
  by_cases h : a ∈ Γ.branchPoints
  · exact (paired_partner h).2.symm
  · rw [partner_of_not_mem h]

/-- Fibre of a node: exactly two branches. -/
theorem fibre_ncard_of_mem_nodes {c : Γ.C} (hc : c ∈ Γ.nodes) : (Γ.ν ⁻¹' {c}).ncard = 2 := by
  obtain ⟨a, b, hne, ha, hb⟩ := hc
  have : Γ.ν ⁻¹' {c} = {a, b} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · intro hx
      rcases Γ.fibre_le_two a b x (ha.trans hb.symm) (ha.trans hx.symm) with h | h | h
      · exact absurd h hne
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    · rintro (rfl | rfl)
      · exact ha
      · exact hb
  rw [this, Set.ncard_pair hne]

/-- Fibre of a non-node: exactly one point. -/
theorem fibre_ncard_of_not_mem_nodes {c : Γ.C} (hc : c ∉ Γ.nodes) : (Γ.ν ⁻¹' {c}).ncard = 1 := by
  obtain ⟨a, ha⟩ := Γ.ν_surjective c
  have : Γ.ν ⁻¹' {c} = {a} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_contra hxa
      exact hc ⟨x, a, hxa, hx, ha⟩
    · rintro rfl
      exact ha
  rw [this, Set.ncard_singleton]

/-! #### Arithmetic genus -/

/-- The topological genus of the connected component `K` of the normalization: half the rank of
`H₁(K; ℚ)` (rational singular homology, `VFC.HQ`). -/
def componentGenus (K : ConnectedComponents Γ.N) : ℕ :=
  Module.finrank ℚ (VFC.HQ 1 ↥(ConnectedComponents.mk ⁻¹' {K} : Set Γ.N)) / 2

/-- The number of connected components of the normalization. -/
def numComponents : ℕ := Nat.card (ConnectedComponents Γ.N)

/-- The number of nodes. -/
def numNodes : ℕ := Γ.nodes.ncard

/-- The **arithmetic genus** of a connected nodal curve:
`p_a(C) = ∑ᵢ g(C̃ᵢ) + #nodes − #components(C̃) + 1`, the sum over the components `C̃ᵢ` of the
normalization.  (Equivalently `1 − χ(𝒪_C)`; this equivalence is the classical computation
for nodal curves and is not used here.) -/
def arithmeticGenus : ℤ :=
  (∑ᶠ K : ConnectedComponents Γ.N, (Γ.componentGenus K : ℤ)) + (Γ.numNodes : ℤ) -
    (Γ.numComponents : ℤ) + 1

/-- The descended map is unique: two maps `C → X` with the same pullback to `C̃` agree. -/
theorem eq_of_comp_ν_eq {X : Type} {u u' : Γ.C → X} (h : u ∘ Γ.ν = u' ∘ Γ.ν) : u = u' :=
  Γ.ν_surjective.injective_comp_right h

/-! #### Smooth maps through the normalization -/

section SmoothMaps

variable {E H X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace X] [ChartedSpace H X]

/-- **Smoothness on a nodal curve** (Appendix B.1): `u : C → X` is smooth iff its pullback
`u ∘ ν` to the normalization is smooth, for the real smooth structure underlying the holomorphic
atlas of `C̃`. -/
def IsSmooth (u : Γ.C → X) : Prop := ContMDiff 𝓘(ℝ, ℂ) I ∞ (u ∘ Γ.ν)

/-- A map from `C̃` is the pullback of a smooth map of `C` iff it is smooth and takes equal values
on the two branches of every node. -/
theorem exists_isSmooth_iff (f : Γ.N → X) :
    (∃ u : Γ.C → X, f = u ∘ Γ.ν ∧ Γ.IsSmooth I u) ↔
      ContMDiff 𝓘(ℝ, ℂ) I ∞ f ∧ ∀ a b : Γ.N, Γ.ν a = Γ.ν b → f a = f b := by
  constructor
  · rintro ⟨u, rfl, hu⟩
    exact ⟨hu, fun a b hab => congrArg u hab⟩
  · rintro ⟨hf, hm⟩
    obtain ⟨u, rfl⟩ := (branchMatching_iff Γ.ν Γ.ν_surjective f).1 hm
    exact ⟨u, rfl, hf⟩

end SmoothMaps

end NodalCurve

/-! ### Marked curves of type `(g, n)` -/

/-- A **nodal curve of type `(g, n)`** (Def. 9.1.1): a compact nodal Riemann surface of arithmetic
genus `g` with `n` marked points, injective and disjoint from the nodes (`legalMarks`). -/
structure MarkedCurve (g n : ℕ) where
  curve : NodalCurve
  mark : Fin n → curve.C
  legal : legalMarks curve.ν mark
  genus_eq : curve.arithmeticGenus = g

namespace MarkedCurve

variable {g n : ℕ}

/-- The marks are never nodes. -/
theorem mark_not_mem_nodes (Γ : MarkedCurve g n) (i : Fin n) : Γ.mark i ∉ Γ.curve.nodes :=
  fun ⟨a, b, hne, ha, hb⟩ => Γ.legal.2 i ⟨a, b, hne, ha, hb⟩

/-- Each mark has a single preimage in the normalization. -/
theorem mark_fibre_ncard (Γ : MarkedCurve g n) (i : Fin n) :
    (Γ.curve.ν ⁻¹' {Γ.mark i}).ncard = 1 :=
  Γ.curve.fibre_ncard_of_not_mem_nodes (Γ.mark_not_mem_nodes i)

/-- An **isomorphism of curves of type `(g, n)`** (Def. 9.1.1): a biholomorphism `lift` of the
normalizations descending to a bijection `hom` of the curves (`ι ∘ ν = ν' ∘ lift`) which carries
the marks to the marks, `ι ∘ l = l'`. -/
structure Iso (Γ Γ' : MarkedCurve g n) where
  lift : Γ.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ Γ'.curve.N
  hom : Γ.curve.C ≃ Γ'.curve.C
  hom_ν : ∀ a : Γ.curve.N, hom (Γ.curve.ν a) = Γ'.curve.ν (lift a)
  hom_mark : ∀ i : Fin n, hom (Γ.mark i) = Γ'.mark i

variable {Γ Γ' Γ'' : MarkedCurve g n}

/-- An isomorphism is determined by the biholomorphism of normalizations. -/
@[ext] theorem Iso.ext {e₁ e₂ : Iso Γ Γ'} (h : ∀ a, e₁.lift a = e₂.lift a) : e₁ = e₂ := by
  have hl : e₁.lift = e₂.lift := Diffeomorph.ext h
  have hh : e₁.hom = e₂.hom := by
    refine Equiv.ext fun c => ?_
    obtain ⟨a, rfl⟩ := Γ.curve.ν_surjective c
    rw [e₁.hom_ν, e₂.hom_ν, hl]
  cases e₁
  cases e₂
  dsimp only at hl hh
  subst hl
  subst hh
  rfl

/-- The identity isomorphism. -/
def Iso.refl (Γ : MarkedCurve g n) : Iso Γ Γ where
  lift := Diffeomorph.refl 𝓘(ℂ, ℂ) Γ.curve.N ω
  hom := Equiv.refl _
  hom_ν _ := rfl
  hom_mark _ := rfl

/-- The inverse isomorphism. -/
def Iso.symm (e : Iso Γ Γ') : Iso Γ' Γ where
  lift := e.lift.symm
  hom := e.hom.symm
  hom_ν b := by
    rw [Equiv.symm_apply_eq, e.hom_ν, Diffeomorph.apply_symm_apply]
  hom_mark i := (Equiv.symm_apply_eq _).2 (e.hom_mark i).symm

/-- Composition of isomorphisms: first `e`, then `e'`. -/
def Iso.trans (e : Iso Γ Γ') (e' : Iso Γ' Γ'') : Iso Γ Γ'' where
  lift := e.lift.trans e'.lift
  hom := e.hom.trans e'.hom
  hom_ν a := by
    show e'.hom (e.hom (Γ.curve.ν a)) = _
    rw [e.hom_ν, e'.hom_ν]
    rfl
  hom_mark i := by
    show e'.hom (e.hom (Γ.mark i)) = _
    rw [e.hom_mark, e'.hom_mark]

/-- The automorphisms of a curve of type `(g, n)`. -/
def Aut (Γ : MarkedCurve g n) : Type := Iso Γ Γ

instance (Γ : MarkedCurve g n) : Group (Aut Γ) where
  mul σ τ := Iso.trans τ σ
  one := Iso.refl Γ
  inv σ := Iso.symm σ
  mul_assoc _ _ _ := Iso.ext fun _ => rfl
  one_mul _ := Iso.ext fun _ => rfl
  mul_one _ := Iso.ext fun _ => rfl
  inv_mul_cancel σ := Iso.ext fun a => Diffeomorph.symm_apply_apply _ _

/-- A curve of type `(g, n)` is **stable** iff its automorphism group is finite (Def. 9.1.1). -/
def IsStable (Γ : MarkedCurve g n) : Prop := Finite (Aut Γ)

/-- Stability is invariant under isomorphism. -/
theorem IsStable.of_iso (e : Iso Γ Γ') (h : IsStable Γ) : IsStable Γ' := by
  have hΓ : Finite (Aut Γ) := h
  let f : Aut Γ' → Aut Γ := fun σ => (e.trans σ).trans e.symm
  have hf : Function.Injective f := by
    intro σ τ hστ
    refine Iso.ext fun b => ?_
    have h1 : (f σ).lift (e.lift.symm b) = (f τ).lift (e.lift.symm b) := by rw [hστ]
    have h2 : ∀ ρ : Aut Γ', (f ρ).lift (e.lift.symm b) = e.lift.symm (ρ.lift b) := by
      intro ρ
      show e.lift.symm (ρ.lift (e.lift (e.lift.symm b))) = _
      rw [Diffeomorph.apply_symm_apply]
    rw [h2, h2] at h1
    exact e.lift.symm.toEquiv.injective h1
  exact Finite.of_injective f hf

/-! #### Descent along isomorphisms -/

/-- An isomorphism is a homeomorphism of the curves. -/
theorem Iso.continuous_hom (e : Iso Γ Γ') : Continuous e.hom := by
  refine (Γ.curve.isQuotientMap.continuous_iff).2 ?_
  have h : (e.hom ∘ Γ.curve.ν) = Γ'.curve.ν ∘ e.lift := funext e.hom_ν
  rw [h]
  exact Γ'.curve.isQuotientMap.continuous.comp e.lift.continuous

/-- The homeomorphism of curves underlying an isomorphism. -/
def Iso.toHomeomorph (e : Iso Γ Γ') : Γ.curve.C ≃ₜ Γ'.curve.C where
  toEquiv := e.hom
  continuous_toFun := e.continuous_hom
  continuous_invFun := e.symm.continuous_hom

/-- Nodes correspond to nodes under an isomorphism. -/
theorem Iso.mem_nodes_iff (e : Iso Γ Γ') (c : Γ.curve.C) :
    e.hom c ∈ Γ'.curve.nodes ↔ c ∈ Γ.curve.nodes := by
  constructor
  · rintro ⟨a', b', hne, ha, hb⟩
    obtain ⟨a, rfl⟩ := e.lift.toEquiv.surjective a'
    obtain ⟨b, rfl⟩ := e.lift.toEquiv.surjective b'
    have ha' : e.hom (Γ.curve.ν a) = e.hom c := (e.hom_ν a).trans ha
    have hb' : e.hom (Γ.curve.ν b) = e.hom c := (e.hom_ν b).trans hb
    exact ⟨a, b, fun hab => hne (by rw [hab]), e.hom.injective ha', e.hom.injective hb'⟩
  · rintro ⟨a, b, hne, ha, hb⟩
    refine ⟨e.lift a, e.lift b, fun hab => hne (e.lift.toEquiv.injective hab), ?_, ?_⟩
    · rw [← e.hom_ν, ha]
    · rw [← e.hom_ν, hb]

/-- Pullback of a smooth map of the target curve along an isomorphism is smooth. -/
theorem Iso.isSmooth_comp {E H X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace X] [ChartedSpace H X]
    (e : Iso Γ Γ') {u : Γ'.curve.C → X} (hu : Γ'.curve.IsSmooth I u) :
    Γ.curve.IsSmooth I (u ∘ e.hom) := by
  have h1 : (u ∘ e.hom) ∘ Γ.curve.ν = (u ∘ Γ'.curve.ν) ∘ e.lift := by
    funext a
    simp only [Function.comp_apply, e.hom_ν]
  unfold NodalCurve.IsSmooth
  rw [h1]
  exact hu.comp (contMDiff_real_of_complex e.lift.contMDiff)

/-- The marks of an isomorphic curve are legal, so the condition is intrinsic. -/
theorem Iso.legalMarks (e : Iso Γ Γ') :
    legalMarks Γ'.curve.ν (e.hom ∘ Γ.mark) :=
  legalMarks_map e.lift.toEquiv e.hom e.hom_ν Γ.legal

end MarkedCurve

/-! ### Statements about the curves

The following closed propositions are the analytic, compactness and descent properties of the
objects above.  The first one is proved in `Impl/Full/GW/MarkedNodes/Topology.lean`; the other two
are left to later cards.  Nothing in the definitions assumes any of them. -/

/-- `C` is a compact Hausdorff space: the quotient of the compact Hausdorff `C̃` by the closed
relation identifying the finitely many node pairs.  (Proved: `curveTopologyStatement`.) -/
def CurveTopologyStatement : Prop := ∀ Γ : NodalCurve, CompactSpace Γ.C ∧ T2Space Γ.C

/-- The arithmetic genus of a connected nodal curve is nonnegative: the dual graph is connected,
so `#nodes ≥ #components − 1`. -/
def ArithmeticGenusNonnegStatement : Prop := ∀ Γ : NodalCurve, 0 ≤ Γ.arithmeticGenus

/-- An isomorphism of marked curves is determined by its descent `ι` to the curves: the lift to
the normalizations is unique (the complement of the preimage of the finitely many nodes is dense
in the one-manifold `C̃`, and the two lifts agree there). -/
def IsoLiftUniqueStatement : Prop :=
  ∀ {g n : ℕ} {Γ Γ' : MarkedCurve g n} (e₁ e₂ : MarkedCurve.Iso Γ Γ'),
    e₁.hom = e₂.hom → e₁.lift = e₂.lift

end ImplicitAtlas.Full.GW

end
