/-
FA01 · Pardon, "Implicit atlases and integral virtual fundamental classes" (arXiv:1309.2370v6),
§7.0–7.1 (pp. 51–53): Convention 7.0.1, Definition 7.1.1–3.

Index data for Floer-type homology theories: semisimplicial index sets (`SemiBase`), graded
generators with a real action (`Generators`), flow triples `(σ, p, q)` (`FlowTriple`) with the
"strictly precedes" order `precedes` of Def. 7.1.3, and the factor-position bookkeeping needed for
(7.1.3)–(7.1.6) and for the index sets (7.2.1).

Definitions and statement-`Prop`s only.  Nothing is proved beyond trivial API lemmas, no `axiom`
is used; the paper's claims are recorded as `Prop`s for later cards.
-/
import Mathlib

noncomputable section
namespace ImplicitAtlas.Full.FA

/-! ## Convention 7.0.1 (ground ring) -/

/-- Convention 7.0.1: we work over a fixed ground ring `R`, and restrict to implicit atlases `A`
for which the order `#Γ_α` of every covering group is invertible in `R`.  Stated here per group;
the atlas-level packaging belongs with the implicit-atlas definitions. -/
def GroupOrderInvertible (R : Type*) [CommRing R] (Γ : Type*) [Group Γ] [Fintype Γ] : Prop :=
  IsUnit ((Fintype.card Γ : R))

/-! ## Definition 7.1.1 (simplicial and semisimplicial sets) -/

/- The category `Δ` has as objects the finite nonempty totally ordered sets, each order-isomorphic
to a unique `Fin (n+1)`, `n : ℕ`; its morphisms are the weakly order-preserving maps
(`Monotone f : Fin (n+1) → Fin (m+1)`), and `Δ_inj` is the subcategory of injective morphisms
(`StrictMono f`).  A simplicial set is a functor `Δᵒᵖ → Set` and a semisimplicial set a functor
`Δ_injᵒᵖ → Set` (Pardon Def. 7.1.1); we encode both concretely. -/

/-- **Definition 7.1.1**, semisimplicial set `Z•`.  `Z.cell n = Z_n` is the set of `n`-simplices
(`n+1` vertices `0,…,n`).  For `σ ∈ Z_m` and an injection `f : Fin (n+1) → Fin (m+1)`,
`Z.face σ f hf = σ|[f(0),…,f(n)]` is the facet of `σ` (the image of `σ` under `Z_m → Z_n`).
`face_id`/`face_comp` record the functoriality of face restriction. -/
structure SemiBase where
  cell : ℕ → Type*
  face : ∀ {n m : ℕ}, cell m → (f : Fin (n + 1) → Fin (m + 1)) → StrictMono f → cell n
  face_id : ∀ {n : ℕ} (σ : cell n), face σ id strictMono_id = σ
  face_comp : ∀ {n k m : ℕ} (σ : cell m) (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g)
      (f : Fin (n + 1) → Fin (k + 1)) (hf : StrictMono f),
      face (face σ g hg) f hf = face σ (g ∘ f) (hg.comp hf)

/-- Any map out of `Fin 1` is strictly monotone. -/
lemma strictMono_fin_one {β : Type*} [Preorder β] (f : Fin 1 → β) : StrictMono f := by
  intro a b h
  have ha : a.val = 0 := Nat.lt_one_iff.mp a.isLt
  have hb : b.val = 0 := Nat.lt_one_iff.mp b.isLt
  exact absurd (Fin.val_injective (by rw [ha, hb])) (ne_of_lt h)

/-- The `i`-th vertex `σ|[i] ∈ Z_0` of an `n`-simplex `σ` (`i : Fin (n+1)`). -/
def SemiBase.vertexAt (Z : SemiBase) {n : ℕ} (σ : Z.cell n) (i : Fin (n + 1)) : Z.cell 0 :=
  Z.face σ (fun _ => i) (strictMono_fin_one _)

/-- The first vertex `σ(0) = σ|[0]`. -/
def SemiBase.vertex (Z : SemiBase) {n : ℕ} (σ : Z.cell n) : Z.cell 0 := Z.vertexAt σ 0

/-- The last vertex `σ(n) = σ|[n]`. -/
def SemiBase.lastVertex (Z : SemiBase) {n : ℕ} (σ : Z.cell n) : Z.cell 0 := Z.vertexAt σ (Fin.last n)

lemma SemiBase.vertex_face (Z : SemiBase) {n m : ℕ} (σ : Z.cell m) (f : Fin (n + 1) → Fin (m + 1))
    (hf : StrictMono f) : Z.vertex (Z.face σ f hf) = Z.vertexAt σ (f 0) := by
  show Z.face (Z.face σ f hf) (fun _ => 0) (strictMono_fin_one _)
      = Z.face σ (fun _ => f 0) (strictMono_fin_one _)
  rw [Z.face_comp]
  rfl

lemma SemiBase.lastVertex_face (Z : SemiBase) {n m : ℕ} (σ : Z.cell m) (f : Fin (n + 1) → Fin (m + 1))
    (hf : StrictMono f) : Z.lastVertex (Z.face σ f hf) = Z.vertexAt σ (f (Fin.last n)) := by
  show Z.face (Z.face σ f hf) (fun _ => Fin.last n) (strictMono_fin_one _)
      = Z.face σ (fun _ => f (Fin.last n)) (strictMono_fin_one _)
  rw [Z.face_comp]
  rfl

/-- `σ'` is a **facet** of `σ` (Pardon Def. 7.1.1): `σ' = σ|[j_0…j_n]` for some `0 ≤ j_0 < ⋯ < j_n ≤ m`. -/
def IsFacet {Z : SemiBase} {n m : ℕ} (σ' : Z.cell n) (σ : Z.cell m) : Prop :=
  ∃ (f : Fin (n + 1) → Fin (m + 1)) (hf : StrictMono f), σ' = Z.face σ f hf

/-- `σ' ⫋ σ`: `σ'` is a facet of `σ` of positive codimension (Pardon Def. 7.1.3 (i)). -/
def IsPositiveCodimFacet {Z : SemiBase} {n m : ℕ} (σ' : Z.cell n) (σ : Z.cell m) : Prop :=
  n < m ∧ IsFacet σ' σ

/-- A morphism `f : Y• → Z•` of semisimplicial sets (a natural transformation): maps on cells
commuting with all face restrictions. -/
structure SemiBase.Hom (Y Z : SemiBase) where
  app : ∀ {n : ℕ}, Y.cell n → Z.cell n
  comm : ∀ {n m : ℕ} (σ : Y.cell m) (f : Fin (n + 1) → Fin (m + 1)) (hf : StrictMono f),
    app (Y.face σ f hf) = Z.face (app σ) f hf

/-- The identity morphism. -/
def SemiBase.Hom.id (Z : SemiBase) : SemiBase.Hom Z Z where
  app σ := σ
  comm _ _ _ := rfl

/-- Composition of morphisms. -/
def SemiBase.Hom.comp {Y Z W : SemiBase} (g : SemiBase.Hom Z W) (f : SemiBase.Hom Y Z) :
    SemiBase.Hom Y W where
  app σ := g.app (f.app σ)
  comm σ φ hφ := by
    show g.app (f.app (Y.face σ φ hφ)) = W.face (g.app (f.app σ)) φ hφ
    rw [f.comm, g.comm]

/-- A **simplicial set** `X : Δᵒᵖ → Set`: cells with the action of *all* weakly order-preserving
maps — faces along injections and degeneracies along surjections — functorially. -/
structure SimpBase where
  cell : ℕ → Type*
  map : ∀ {n m : ℕ}, cell m → (f : Fin (n + 1) → Fin (m + 1)) → Monotone f → cell n
  map_id : ∀ {n : ℕ} (σ : cell n), map σ id monotone_id = σ
  map_comp : ∀ {n k m : ℕ} (σ : cell m) (g : Fin (k + 1) → Fin (m + 1)) (hg : Monotone g)
      (f : Fin (n + 1) → Fin (k + 1)) (hf : Monotone f),
      map (map σ g hg) f hf = map σ (g ∘ f) (hg.comp hf)

/-- Forgetting degeneracies turns a simplicial set into a semisimplicial set. -/
def SimpBase.toSemiBase (X : SimpBase) : SemiBase where
  cell := X.cell
  face σ f hf := X.map σ f hf.monotone
  face_id σ := X.map_id σ
  face_comp σ g hg f hf := X.map_comp σ g hg.monotone f hf.monotone

/-! ## Factor positions (for (7.1.3)–(7.1.6) and (7.2.1)) -/

/-- A **factor position** in an `n`-simplex: an increasing sequence `i_0 < ⋯ < i_m` in `{0,…,n}`,
encoded as the injection `emb : Fin (m+1) → Fin (n+1)`.  We record the *embedding*, not only the
resulting face `σ|[i_0…i_m]`: the same face may arise from different embeddings, and Pardon's index
sets (7.2.1) are coproducts over positions (p. 55, footnote 21: "a particular set `Ā(σ',p',q')` may
appear many times on the right hand side"). -/
structure FactorPos (n : ℕ) where
  /-- Dimension `m` of the face at this position. -/
  m : ℕ
  /-- The increasing sequence `i_0 < ⋯ < i_m`. -/
  emb : Fin (m + 1) → Fin (n + 1)
  strict : StrictMono emb

/-- The face of `σ` at the position `pos`: `σ|[i_0…i_m]`. -/
def FactorPos.face {Z : SemiBase} {n : ℕ} (pos : FactorPos n) (σ : Z.cell n) : Z.cell pos.m :=
  Z.face σ pos.emb pos.strict

/-- The first index `i_0` of the position. -/
def FactorPos.first {n : ℕ} (pos : FactorPos n) : Fin (n + 1) := pos.emb 0

/-- The last index `i_m` of the position. -/
def FactorPos.last {n : ℕ} (pos : FactorPos n) : Fin (n + 1) := pos.emb (Fin.last pos.m)

/-- Face restriction commutes with a base change `f : Y• → Z•`. -/
lemma FactorPos.face_comm {Y Z : SemiBase} (f : SemiBase.Hom Y Z) {n : ℕ} (pos : FactorPos n)
    (σ : Y.cell n) : f.app (pos.face σ) = pos.face (f.app σ) :=
  f.comm σ pos.emb pos.strict

/-! ## Definition 7.1.2 (sets of generators) -/

/-- **Definition 7.1.2**, set of generators `P/Z` over the vertex set `Z_0 = Z.cell 0` of a
semisimplicial set: a family of sets `P_z = P.gen z` (`z ∈ Z_0`), each with a grading
`gr : P_z → ℤ` and an action `a : P_z → ℝ`. -/
structure Generators (Z : SemiBase) where
  gen : Z.cell 0 → Type*
  grade : ∀ (z : Z.cell 0), gen z → ℤ
  action : ∀ (z : Z.cell 0), gen z → ℝ

/-- The total set of generators `∐_{z ∈ Z_0} P_z`. -/
def Generators.total {Z : SemiBase} (P : Generators Z) := (z : Z.cell 0) × P.gen z

/-- **Definition 7.1.2**, pullback along a map `f : Y → Z` of vertex sets: `(f*P)_y := P_{f(y)}`. -/
def Generators.pullbackVertex {Y Z : SemiBase} (f : Y.cell 0 → Z.cell 0) (P : Generators Z) :
    Generators Y where
  gen y := P.gen (f y)
  grade y := P.grade (f y)
  action y := P.action (f y)

/-- Pullback along a morphism of semisimplicial sets `f : Y• → Z•`. -/
def Generators.pullback {Y Z : SemiBase} (f : SemiBase.Hom Y Z) (P : Generators Z) : Generators Y :=
  Generators.pullbackVertex (fun y => f.app y) P

/-! ## Definition 7.1.3 (triples `(σ, p, q)`) -/

/-- **Definition 7.1.3**, triples.  A flow triple over `P/Z•` is an `n`-simplex `σ ∈ Z_n` together
with generators `p ∈ P_{σ(0)}` and `q ∈ P_{σ(n)}` (`σ(0)`, `σ(n)` the first and last vertices),
subject to `allowed : dim σ > 0 ∨ a(p) < a(q)`. -/
structure FlowTriple {Z : SemiBase} (P : Generators Z) where
  /-- Dimension `n = dim σ`. -/
  n : ℕ
  /-- The simplex `σ ∈ Z_n`. -/
  σ : Z.cell n
  /-- `p ∈ P_{σ(0)}`. -/
  p : P.gen (Z.vertex σ)
  /-- `q ∈ P_{σ(n)}`. -/
  q : P.gen (Z.lastVertex σ)
  /-- Either `dim σ > 0` or `a(p) < a(q)`. -/
  allowed : 0 < n ∨ P.action _ p < P.action _ q

/-- The underlying simplex `⟨n, σ⟩ : Σ n, Z.cell n` of a triple. -/
def FlowTriple.underlying {Z : SemiBase} {P : Generators Z} (t : FlowTriple P) : Σ n, Z.cell n :=
  ⟨t.n, t.σ⟩

/-- The virtual dimension `gr(q) − gr(p) + dim σ − 1` (Pardon p. 52 and Remark 7.2.2). -/
def FlowTriple.vdim {Z : SemiBase} {P : Generators Z} (t : FlowTriple P) : ℤ :=
  P.grade _ t.q - P.grade _ t.p + (t.n : ℤ) - 1

/-- **Definition 7.1.3**, "strictly precedes".  `(σ',p',q') ≺ (σ,p,q)` iff
(i) `σ' ⫋ σ` is a facet of `σ` of positive codimension, or
(ii) `σ' = σ`, `a(p) ≤ a(p')`, `a(q') ≤ a(q)`, with at least one inequality strict
(the endpoint interval `[a(p'), a(q')]` is contained in `[a(p), a(q)]` and strictly smaller).
This is *not* the factor order `≼_W` of Def. 7.4.5 (see `FactorOrder`). -/
def precedes {Z : SemiBase} {P : Generators Z} (s t : FlowTriple P) : Prop :=
  (s.n < t.n ∧ ∃ (f : Fin (s.n+1) → Fin (t.n+1)) (hf : StrictMono f),
    s.σ = Z.face t.σ f hf) ∨
  ((⟨s.n, s.σ⟩ : Σ n, Z.cell n) = ⟨t.n, t.σ⟩ ∧
   P.action _ t.p ≤ P.action _ s.p ∧ P.action _ s.q ≤ P.action _ t.q ∧
   (P.action _ t.p < P.action _ s.p ∨ P.action _ s.q < P.action _ t.q))

/-- Pardon p. 53: "It is easy to see that `≺` is a partial order."  (Statement only.) -/
def precedes_isPartialOrder (Z : SemiBase) (P : Generators Z) : Prop :=
  IsIrrefl (FlowTriple P) precedes ∧ IsTrans (FlowTriple P) precedes

/-- Triples along a base change `f : Y• → Z•`: a triple `(σ, p, q)` over `Y` (with generators in
`f*P`) determines the triple `(f(σ), p, q)` over `Z`; Pardon's pullback is
`(f*W)(σ,p,q) := W(f(σ),p,q)`. -/
def FlowTriple.along {Y Z : SemiBase} (f : SemiBase.Hom Y Z) {P : Generators Z}
    (t : FlowTriple (Generators.pullback f P)) : FlowTriple P := by
  have e0 : f.app (Y.vertex t.σ) = Z.vertex (f.app t.σ) := f.comm t.σ _ _
  have e1 : f.app (Y.lastVertex t.σ) = Z.lastVertex (f.app t.σ) := f.comm t.σ _ _
  have key : ∀ (A B : Z.cell 0) (h : A = B) (x : P.gen A),
      P.action B (cast (congrArg P.gen h) x) = P.action A x := by
    intro A B h x; subst h; rfl
  refine ⟨t.n, f.app t.σ, cast (congrArg P.gen e0) t.p, cast (congrArg P.gen e1) t.q, ?_⟩
  rcases t.allowed with h | h
  · exact Or.inl h
  · refine Or.inr ?_
    rw [key _ _ e0 t.p, key _ _ e1 t.q]
    exact h

/-- Base change preserves virtual dimension and the precedence order.  (Statement only.) -/
def along_compat.{u} (Z : SemiBase.{u}) (P : Generators Z) : Prop :=
  ∀ (Y : SemiBase.{u}) (f : SemiBase.Hom Y Z) (s t : FlowTriple (Generators.pullback f P)),
    (s.along f).vdim = s.vdim ∧ (precedes (s.along f) (t.along f) ↔ precedes s t)

/-! ## Factor positions of a triple: (7.1.3)–(7.1.6), and the factor order of Def. 7.4.5 -/

/-- A **decomposition** of `t = (σ,p,q)`: a choice of (7.1.3)–(7.1.5), encoded as a chain of `m`
factor triples `fac 0, …, fac (m−1)` — the left-hand factors of (7.1.6) — together with their
positions `pos i` inside `σ`:
* `face_eq`: the simplex of `fac i` is the face of `σ` at `pos i`;
* `pos_first`, `pos_last`, `pos_chain`: the positions link vertex `0` to vertex `n`
  (the breakpoints `0 = j_{a_0} ≤ ⋯ ≤ j_{a_m} = n` of (7.1.4));
* `gen_first`, `gen_last`, `gen_chain`: the factors link `p` to `q` through shared generators
  (`p_i ∈ P_{σ(j_{a_i})}` of (7.1.5)).

This is the combinatorial content of an element of `S_W(σ,p,q)` (Def. 7.1.7); the support
condition "every factor lies in `supp W`" is imposed in the F-module card. -/
structure Decomposition {Z : SemiBase} {P : Generators Z} (t : FlowTriple P) where
  /-- Number of factors. -/
  m : ℕ
  /-- The factors `(σ|[j_{a_i}…j_{a_{i+1}}], p_i, p_{i+1})`, `i < m`. -/
  fac : Fin m → FlowTriple P
  /-- The positions `[j_{a_i}, …, j_{a_{i+1}}]` of the factors inside `σ`. -/
  pos : Fin m → FactorPos t.n
  face_eq : ∀ i, ((⟨(fac i).n, (fac i).σ⟩ : Σ n, Z.cell n)) = ⟨(pos i).m, (pos i).face t.σ⟩
  pos_first : ∀ hm : 0 < m, (pos ⟨0, hm⟩).emb 0 = 0
  pos_last : ∀ hm : 0 < m,
      (pos ⟨m - 1, by omega⟩).emb (Fin.last (pos ⟨m - 1, by omega⟩).m) = Fin.last t.n
  pos_chain : ∀ (i : Fin m) (h : i.val + 1 < m),
      (pos i).emb (Fin.last (pos i).m) = (pos ⟨i.val + 1, h⟩).emb 0
  gen_first : ∀ hm : 0 < m,
      ((⟨Z.vertex (fac ⟨0, hm⟩).σ, (fac ⟨0, hm⟩).p⟩ : P.total)) = ⟨Z.vertex t.σ, t.p⟩
  gen_last : ∀ hm : 0 < m,
      ((⟨Z.lastVertex (fac ⟨m - 1, by omega⟩).σ, (fac ⟨m - 1, by omega⟩).q⟩ : P.total)) =
        ⟨Z.lastVertex t.σ, t.q⟩
  gen_chain : ∀ (i : Fin m) (h : i.val + 1 < m),
      ((⟨Z.lastVertex (fac i).σ, (fac i).q⟩ : P.total)) =
        ⟨Z.vertex (fac ⟨i.val + 1, h⟩).σ, (fac ⟨i.val + 1, h⟩).p⟩

/-- The vertices of `σ` visited by the decomposition (`{j_0, …, j_ℓ}` of (7.1.3)). -/
def Decomposition.vertices {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
    (d : Decomposition t) : Finset (Fin (t.n + 1)) :=
  Finset.univ.biUnion fun i => Finset.univ.image (d.pos i).emb

/-- `codim s := (m − 1) + (n − ℓ)` (Pardon p. 54), where `ℓ + 1` is the number of visited vertices. -/
def Decomposition.codim {Z : SemiBase} {P : Generators Z} {t : FlowTriple P} (d : Decomposition t) : ℕ :=
  (d.m - 1) + (t.n - (d.vertices.card - 1))

/-- The trivial decomposition `s_top ∈ S(σ,p,q)`: `ℓ = n`, `m = 1`, the single factor is `t` itself. -/
def Decomposition.top {Z : SemiBase} {P : Generators Z} (t : FlowTriple P) : Decomposition t where
  m := 1
  fac := fun _ => t
  pos := (fun _ => ⟨t.n, id, strictMono_id⟩ : Fin 1 → FactorPos t.n)
  face_eq i := by
    show ((⟨t.n, t.σ⟩ : Σ n, Z.cell n) = ⟨t.n, Z.face t.σ id strictMono_id⟩)
    rw [Z.face_id]
  pos_first _ := rfl
  pos_last _ := rfl
  pos_chain i h := absurd h (by omega)
  gen_first _ := rfl
  gen_last _ := rfl
  gen_chain i h := absurd h (by omega)

/-- `s` occurs as a factor of the decomposition `d`. -/
def Decomposition.HasFactor {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
    (d : Decomposition t) (s : FlowTriple P) : Prop :=
  ∃ i : Fin d.m, d.fac i = s

/-- Pardon p. 53: for both (7.1.1) and (7.1.2), the triples indexing the domain strictly precede
the triple indexing the target.  In terms of decompositions: every factor of a decomposition with
at least two factors strictly precedes `t`.  (Statement only.) -/
def decomposition_factors_precede (Z : SemiBase) (P : Generators Z) : Prop :=
  ∀ (t : FlowTriple P) (d : Decomposition t), 2 ≤ d.m → ∀ i : Fin d.m, precedes (d.fac i) t

/-- **Definition 7.4.5** (p. 61) / **Proposition 7.5.5** (p. 64): the factor order `≼_W` on
triples, `(σ',p',q') ≼_W (σ,p,q)` iff `(σ',p',q')` appears as a factor of some element of
`S_W(σ,p,q)`.  Here `S t` selects the admissible decompositions of `t` (for an F-module `W`, the
elements of `S_W(σ,p,q)`); we take the strict part (factor `≠` triple), which is the relation
along which the paper inducts.  Unlike `precedes`, this order is not determined by the two triples
alone: it depends on the support `S`. -/
def FactorOrder {Z : SemiBase} (P : Generators Z) (S : (t : FlowTriple P) → Decomposition t → Prop)
    (s t : FlowTriple P) : Prop :=
  s ≠ t ∧ ∃ d : Decomposition t, S t d ∧ d.HasFactor s

/-- Pardon Def. 7.4.5: "This partial order is well-founded (i.e. there is no strictly decreasing
infinite sequence) since each `S_W(σ,p,q)` is finite."  (Statement only.) -/
def factorOrder_wellFounded {Z : SemiBase} (P : Generators Z)
    (S : (t : FlowTriple P) → Decomposition t → Prop)
    (_hS : ∀ t : FlowTriple P, Finite {d : Decomposition t // S t d}) : Prop :=
  WellFounded (FactorOrder P S)

end ImplicitAtlas.Full.FA
end
