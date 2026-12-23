import Mathlib

/-!
# Pardon §§8.0–8.1 and (8.4.1)–(8.4.6): circle actions, Borel spaces and Dress chains

Source: Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
pseudo-holomorphic curves*, arXiv:1309.2370v6, pp. 73–78 (printed pages; PDF pages 74–79).

**Concrete definitions** (no hypotheses hidden in fields):
* continuous circle actions `Rotation`, stabilizers, almost-free/free/trivial actions, the diagonal
  action on `X × ES¹`, the Borel space `BorelSpace a b = (X × ES¹)/S¹` and `borelProjection`;
* singular chains, the Eilenberg–Zilber shuffle map, generic relative homology
  `pairHomology` with induced maps `pairHomologyMapAt` (and change of ring `pairHomologyBC`);
* the Dress double complex of squares `Δ^p × Δ^q → E` over `Δ^p → B` (8.4.5), its total
  differential, the subdivision map, the subcomplex `C^{S¹}_{•-1}` (8.4.6) as `equivChain`
  (`dressCut`), the Gysin map `π!` (8.4.1), the product `ezDress` (8.4.2), the Gysin quotient
  `C_•(π)/C^{S¹}_{•-1}` and the maps of the model Gysin sequence;
* predicates `IsSerreFibration`, `IsPrincipalBundle`, `IsES1`.

**Statements** (`Prop`-valued definitions in the sections `Statements`/`Statements2`,
never assumed): `DressSquareZero`, `EquivSubcomplex`, `SubdivideChainMap`, `DressQuasiIso`,
`ModelComputesBorel`, `GysinSequence` (8.1.1–8.1.2), `ProductChainMap`, `ProductAssociativity`
(8.4.3), `ProductGysinCompatible` (8.4.4), `Lemma812`, `Lemma813`, `Lemma814` and others.
The Euler class is *not* constructed: `∩e` is pinned as the connecting homomorphism of the model
(`IsGysinConnecting`); see the docstrings and `notes/EQ01.tex`.
-/

open Set Filter Topology
noncomputable section
namespace ImplicitAtlas.Full.EQ

/-! ## Circle actions and the Borel construction (Pardon §8.0–8.1) -/

/-- A continuous action of the circle group `S¹ = Circle` on a topological space. -/
structure Rotation (X : Type) [TopologicalSpace X] where
  /-- The action `t • x`. -/
  act : Circle → X → X
  continuous_act : Continuous fun p : Circle × X => act p.1 p.2
  act_one : ∀ x, act 1 x = x
  act_mul : ∀ s t x, act (s * t) x = act s (act t x)

namespace Rotation

variable {X : Type} [TopologicalSpace X] (a : Rotation X)

/-- The trivial action of `S¹`. -/
def trivial (X : Type) [TopologicalSpace X] : Rotation X where
  act _ x := x
  continuous_act := continuous_snd
  act_one _ := rfl
  act_mul _ _ _ := rfl

/-- `S¹` acts trivially (the hypothesis of Pardon Lemma 8.1.2). -/
def IsTrivial : Prop := ∀ t x, a.act t x = x

/-- The stabilizer `(S¹)_x` of a point. -/
def stabilizer (x : X) : Subgroup Circle where
  carrier := {t | a.act t x = x}
  one_mem' := a.act_one x
  mul_mem' := by
    intro s t hs ht
    have hs' : a.act s x = x := hs
    have ht' : a.act t x = x := ht
    show a.act (s * t) x = x
    rw [a.act_mul, ht', hs']
  inv_mem' := by
    intro t ht
    have ht' : a.act t x = x := ht
    show a.act t⁻¹ x = x
    calc a.act t⁻¹ x = a.act t⁻¹ (a.act t x) := by rw [ht']
      _ = a.act (t⁻¹ * t) x := (a.act_mul _ _ _).symm
      _ = x := by rw [inv_mul_cancel, a.act_one]

/-- The order `#(S¹)_x` of the stabilizer of `x` (zero if it is infinite). -/
def stabilizerOrder (x : X) : ℕ := Nat.card (a.stabilizer x)

/-- The action is *almost free*: every stabilizer is finite (Pardon, footnote 26). -/
def IsAlmostFree : Prop := ∀ x, (a.stabilizer x : Set Circle).Finite

/-- The action is free: all stabilizers are trivial. -/
def IsFree : Prop := ∀ t x, a.act t x = x → t = 1

/-- A subset is `S¹`-invariant. -/
def IsInvariant (A : Set X) : Prop := ∀ t, ∀ x ∈ A, a.act t x ∈ A

/-- The restricted action on an invariant subset. -/
def restrict (A : Set X) (h : a.IsInvariant A) : Rotation ↥A where
  act t x := ⟨a.act t x.1, h t x.1 x.2⟩
  continuous_act :=
    (a.continuous_act.comp (continuous_fst.prod_mk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  act_one x := Subtype.ext (a.act_one x.1)
  act_mul s t x := Subtype.ext (a.act_mul s t x.1)

/-- The diagonal action of `S¹` on a product `X × E` (the action on `X × ES¹`). -/
def prod {E : Type} [TopologicalSpace E] (b : Rotation E) : Rotation (X × E) where
  act t p := (a.act t p.1, b.act t p.2)
  continuous_act := by
    refine Continuous.prod_mk ?_ ?_
    · exact a.continuous_act.comp
        (continuous_fst.prod_mk (continuous_fst.comp continuous_snd))
    · exact b.continuous_act.comp
        (continuous_fst.prod_mk (continuous_snd.comp continuous_snd))
  act_one p := Prod.ext (a.act_one p.1) (b.act_one p.2)
  act_mul s t p := Prod.ext (a.act_mul s t p.1) (b.act_mul s t p.2)

/-- The action on `X × Y` which is `a` on `X` and trivial on the `S¹`-trivial space `Y`
(used for the product map (8.4.2)). -/
def prodTrivial (Y : Type) [TopologicalSpace Y] : Rotation (X × Y) :=
  a.prod (trivial Y)

end Rotation

/-- `φ` is `S¹`-equivariant. -/
def IsEquivariant {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (a : Rotation X) (b : Rotation Y) (φ : X → Y) : Prop :=
  ∀ t x, φ (a.act t x) = b.act t (φ x)

/-- The orbit relation of the diagonal action of `S¹` on `X × E`: `q = t · p` for some `t`.
The quotient by it is the Borel space `(X × E)/S¹` of Pardon §8.4. -/
def diagonalOrbit {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
    (a : Rotation X) (b : Rotation E) : X × E → X × E → Prop :=
  fun p q => ∃ t : Circle, q.1 = a.act t p.1 ∧ q.2 = b.act t p.2

/-- The Borel space `(X × E)/S¹`, where `E` is a model of `ES¹`. -/
def BorelSpace {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
    (a : Rotation X) (b : Rotation E) : Type :=
  Quot (diagonalOrbit a b)

instance {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
    (a : Rotation X) (b : Rotation E) : TopologicalSpace (BorelSpace a b) :=
  inferInstanceAs (TopologicalSpace (Quot (diagonalOrbit a b)))

/-- The principal bundle projection `π : X × E → (X × E)/S¹` of (8.4.6). -/
def borelProjection {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
    (a : Rotation X) (b : Rotation E) : X × E → BorelSpace a b :=
  Quot.mk _

/-- The Dress cut (Pardon (8.4.6)): the elements `z` of `A` such that the component `p z` and
the component `q (d z)` of the boundary both vanish.  With `A`, `B` the chains of total degrees
`n + 1` and `n`, `d` the Dress differential and `p`, `q` the projections to the components of
`q`-degree `< 1`, these are the chains `γ` such that `γ` and `dγ` have no component with
`q`-degree `< 1`. -/
def dressCut {A B C D : Type} [Zero C] [Zero D] (d : A → B) (p : A → C) (q : B → D) :
    Set A :=
  {z | p z = 0 ∧ q (d z) = 0}


/-! ## Simplices, shuffles and singular chains -/

/-- The standard simplex `Δ^p ⊂ ℝ^{p+1}`. -/
abbrev Simplex (p : ℕ) : Type := ↥(stdSimplex ℝ (Fin (p + 1)))

namespace Simplex

/-- The affine map `Δ^m → Δ^n` determined by a map of vertices `φ : [m] → [n]`:
the barycentric coordinate `b` of the image is the sum of the coordinates of the fibre `φ⁻¹ b`. -/
def map {m n : ℕ} (φ : Fin (m + 1) → Fin (n + 1)) : C(Simplex m, Simplex n) where
  toFun x := ⟨fun b => ∑ k ∈ Finset.univ.filter (fun k => φ k = b), x.1 k, by
    refine ⟨fun b => Finset.sum_nonneg fun k _ => x.2.1 k, ?_⟩
    rw [Finset.sum_fiberwise]
    exact x.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun b => ?_) _
    exact continuous_finset_sum _ fun k _ => (continuous_apply k).comp continuous_subtype_val

/-- The `i`-th face map `δ_i : Δ^p → Δ^{p+1}` (the coordinate `i` is zero). -/
def face {p : ℕ} (i : Fin (p + 2)) : C(Simplex p, Simplex (p + 1)) :=
  map i.succAbove

/-- The `b`-th vertex of `Δ^n`. -/
def vertex {n : ℕ} (b : Fin (n + 1)) : Simplex n :=
  ⟨Pi.single b 1, single_mem_stdSimplex ℝ b⟩

end Simplex

/-- The `(p, q)`-shuffles of `n = p + q`: the `p`-element subsets of `Fin n`, recording which
steps of a monotone lattice path in `Δ^p × Δ^q` go in the first direction. -/
abbrev Shuffle (n p : ℕ) : Type := {S : Finset (Fin n) // S.card = p}

namespace Shuffle

variable {n p q : ℕ}

/-- The sign of the shuffle permutation: `(-1)` to the number of pairs `(s, t)` with `s ∈ S`,
`t ∉ S` and `t < s`. -/
def sign (S : Shuffle n p) : ℤ :=
  (-1) ^ ((S.1 ×ˢ S.1ᶜ).filter fun st => st.2 < st.1).card

/-- First coordinate of the `k`-th vertex of the lattice path of `S`. -/
def alpha (S : Shuffle n p) (k : Fin (n + 1)) : Fin (p + 1) :=
  ⟨(S.1.filter fun t => t.1 < k.1).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le S.1 _).trans S.2.le)⟩

/-- Second coordinate of the `k`-th vertex of the lattice path of `S`. -/
def beta (h : p + q = n) (S : Shuffle n p) (k : Fin (n + 1)) : Fin (q + 1) :=
  ⟨((S.1ᶜ).filter fun t => t.1 < k.1).card, Nat.lt_succ_of_le (by
    have hc : (S.1ᶜ).card = q := by
      rw [Finset.card_compl, Fintype.card_fin, S.2]; omega
    exact (Finset.card_filter_le _ _).trans hc.le)⟩

/-- The simplex `Δ^n → Δ^p × Δ^q` of the staircase triangulation of the shuffle `S`. -/
def toProd (h : p + q = n) (S : Shuffle n p) : C(Simplex n, Simplex p × Simplex q) :=
  (Simplex.map S.alpha).prodMk (Simplex.map (S.beta h))

end Shuffle

/-- Singular `n`-chains of `X` with integer coefficients. -/
abbrev SingChain (X : Type) [TopologicalSpace X] (n : ℕ) : Type := C(Simplex n, X) →₀ ℤ

/-- The singular boundary `∂ σ = ∑ (-1)^i σ ∘ δ_i`. -/
def singDiff (X : Type) [TopologicalSpace X] (n : ℕ) : SingChain X (n + 1) →ₗ[ℤ] SingChain X n :=
  Finsupp.linearCombination ℤ fun σ =>
    ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (σ.comp (Simplex.face i)) (1 : ℤ)

/-- The chain map induced by a continuous map. -/
def singMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) :
    SingChain X n →ₗ[ℤ] SingChain Y n :=
  Finsupp.lmapDomain ℤ ℤ fun σ => f.comp σ

/-- The chains of `X` supported in the subspace `A`. -/
def singSub (X : Type) [TopologicalSpace X] (A : Set X) (n : ℕ) : Submodule ℤ (SingChain X n) :=
  Finsupp.supported ℤ ℤ {σ | Set.range σ ⊆ A}

/-! ## Homology of a graded module with a differential and a relative subgroup -/

section PairHomology

variable {R : Type} [CommRing R] {M : ℕ → Type} [∀ n, AddCommGroup (M n)]
  [∀ n, Module R (M n)]

/-- Relative cycles in degree `n`: the chains in `S n` whose boundary lies in the subgroup `N`
(every chain of degree `0`). -/
def pairCycles (d : ∀ n, M (n + 1) →ₗ[R] M n) (S N : ∀ n, Submodule R (M n)) :
    ∀ n, Submodule R (M n)
  | 0 => S 0
  | n + 1 => S (n + 1) ⊓ (N n).comap (d n)

/-- Relative boundaries in degree `n`: boundaries of chains in `S (n+1)` plus the chains of
`N`. -/
def pairBoundaries (d : ∀ n, M (n + 1) →ₗ[R] M n) (S N : ∀ n, Submodule R (M n)) (n : ℕ) :
    Submodule R (M n) :=
  (S (n + 1)).map (d n) ⊔ (S n ⊓ N n)

/-- Homology `H_n(S, S ∩ N)` of the pair: relative cycles modulo relative boundaries.
It is the homology of the cokernel `S/(S ∩ N)` when `d` preserves `S` and `N` and `d² = 0`
(see `DressSquareZero` and `EquivSubcomplex` below); no such property is used in the definition. -/
abbrev pairHomology (d : ∀ n, M (n + 1) →ₗ[R] M n) (S N : ∀ n, Submodule R (M n)) (n : ℕ) :
    Type :=
  ↥(pairCycles d S N n) ⧸ (pairBoundaries d S N n).comap (pairCycles d S N n).subtype

variable {M' : ℕ → Type} [∀ n, AddCommGroup (M' n)] [∀ n, Module R (M' n)]

/-- Compatibility of a linear map `f : M m → M' n` with relative cycles and relative boundaries:
the condition under which `pairHomologyMapAt` is the genuine induced map. -/
def PairMapCompatible (d : ∀ n, M (n + 1) →ₗ[R] M n) (S N : ∀ n, Submodule R (M n))
    (d' : ∀ n, M' (n + 1) →ₗ[R] M' n) (S' N' : ∀ n, Submodule R (M' n)) {m n : ℕ}
    (f : M m →ₗ[R] M' n) : Prop :=
  (∀ x ∈ pairCycles d S N m, f x ∈ pairCycles d' S' N' n) ∧
    (∀ x ∈ pairBoundaries d S N m, f x ∈ pairBoundaries d' S' N' n)

open Classical in
/-- The map `H_m → H'_n` on pair homology induced by a linear map `f : M m → M' n`.  It is the
quotient map of `f` (`Submodule.mapQ`) when `f` carries relative cycles to relative cycles and
relative boundaries to relative boundaries (`PairMapCompatible`), and is `0` otherwise; the
compatibility is stated, never assumed, in the statements below. -/
def pairHomologyMapAt (d : ∀ n, M (n + 1) →ₗ[R] M n) (S N : ∀ n, Submodule R (M n))
    (d' : ∀ n, M' (n + 1) →ₗ[R] M' n) (S' N' : ∀ n, Submodule R (M' n)) (m n : ℕ)
    (f : M m →ₗ[R] M' n) : pairHomology d S N m →ₗ[R] pairHomology d' S' N' n :=
  if h : PairMapCompatible d S N d' S' N' f then
    Submodule.mapQ _ _ (f.restrict h.1) (fun _ hx => h.2 _ hx)
  else 0

end PairHomology


/-! ## Dress chains (Pardon (8.4.5)) -/

section Dress

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] (π : E → B)

/-- A diagram (8.4.5): a map `Δ^p × Δ^q → E` over a map `Δ^p → B`, that is, a commutative square
```
  Δ^p × Δ^q ──→ E
      │          │ π
      ↓          ↓
     Δ^p   ───→  B
```
-/
structure DressSquare (p q : ℕ) where
  /-- The top arrow. -/
  total : C(Simplex p × Simplex q, E)
  /-- The bottom arrow. -/
  base : C(Simplex p, B)
  /-- Commutativity of the square. -/
  comm : ∀ x y, π (total (x, y)) = base x

variable {π}

/-- Restriction to the `i`-th face of the base simplex (the piece `∂Δ^p × Δ^q` of the
boundary). -/
def DressSquare.faceP {p q : ℕ} (i : Fin (p + 2)) (s : DressSquare π (p + 1) q) :
    DressSquare π p q where
  total := s.total.comp ((Simplex.face i).prodMap (ContinuousMap.id _))
  base := s.base.comp (Simplex.face i)
  comm _ _ := s.comm _ _

/-- Restriction to the `j`-th face of the fibre simplex (the piece `Δ^p × ∂Δ^q`). -/
def DressSquare.faceQ {p q : ℕ} (j : Fin (q + 2)) (s : DressSquare π p (q + 1)) :
    DressSquare π p q where
  total := s.total.comp ((ContinuousMap.id _).prodMap (Simplex.face j))
  base := s.base
  comm _ _ := s.comm _ _

variable (π)

/-- A generator of total degree `n` of the double complex: a square of bidegree `(p, q)`
with `p + q = n`. -/
structure DressGen (n : ℕ) where
  p : ℕ
  q : ℕ
  hn : p + q = n
  sq : DressSquare π p q

/-- The total chain group `C_n(π : E → B)` of the Dress complex: the free abelian group on the
generators of total degree `n`. -/
abbrev DressChain (n : ℕ) : Type := DressGen π n →₀ ℤ

variable {π}

/-- The part `d' = ∑ (-1)^i ∂_i` of the boundary of a square, coming from `∂Δ^p × Δ^q`. -/
def horizBoundary (π : E → B) : ∀ (n p q : ℕ), p + q = n + 1 → DressSquare π p q →
    DressChain π n
  | _, 0, _, _, _ => 0
  | n, p + 1, q, h, s =>
      ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        Finsupp.single (⟨p, q, by omega, s.faceP i⟩ : DressGen π n) (1 : ℤ)

/-- The part `(-1)^p d'' = (-1)^p ∑ (-1)^j ∂_j` of the boundary, coming from `Δ^p × ∂Δ^q`. -/
def vertBoundary (π : E → B) : ∀ (n p q : ℕ), p + q = n + 1 → DressSquare π p q →
    DressChain π n
  | _, _, 0, _, _ => 0
  | n, p, q + 1, h, s =>
      ((-1 : ℤ) ^ p) • ∑ j : Fin (q + 2), ((-1 : ℤ) ^ (j : ℕ)) •
        Finsupp.single (⟨p, q, by omega, s.faceQ j⟩ : DressGen π n) (1 : ℤ)

variable (π)

/-- The differential of the total complex `C_•(π : E → B)` of the double complex `C_{•,•}(π)`
whose two differentials correspond to the two pieces of the boundary. -/
def dressDiff (n : ℕ) : DressChain π (n + 1) →ₗ[ℤ] DressChain π n :=
  Finsupp.linearCombination ℤ fun g =>
    horizBoundary π n g.p g.q g.hn g.sq + vertBoundary π n g.p g.q g.hn g.sq

/-- The Eilenberg–Zilber subdivision map `C_•(π) → C_•(E)`: subdivide `Δ^p × Δ^q` into
simplices, with the signs of the shuffles (Pardon, p. 77: "we subdivide `Δ^p × Δ^q` in the
usual way"). -/
def subdivide (n : ℕ) : DressChain π n →ₗ[ℤ] SingChain E n :=
  Finsupp.linearCombination ℤ fun g =>
    ∑ S : Shuffle n g.p,
      S.sign • Finsupp.single (g.sq.total.comp (S.toProd g.hn)) (1 : ℤ)

/-- The component of `q`-degree `0` of a chain: the projection killing all generators with
`q ≥ 1`. -/
def qZeroPart (n : ℕ) : DressChain π n →ₗ[ℤ] DressChain π n :=
  Finsupp.linearCombination ℤ fun g => if g.q = 0 then Finsupp.single g (1 : ℤ) else 0

/-- **Pardon (8.4.6).** `C^{S¹}_k` is the subgroup of `C_{k+1}(π)` (total degree `k + 1`)
of those `γ` such that `γ` and `dγ` have no component of `q`-degree `< 1`; the `q = 0`
components of the chain (total degree `k + 1`) and of its boundary (total degree `k`) are
both eliminated. -/
def equivChain (k : ℕ) : Submodule ℤ (DressChain π (k + 1)) where
  carrier := dressCut (dressDiff π k) (qZeroPart π (k + 1)) (qZeroPart π k)
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' := by
    intro x y hx hy
    refine ⟨by rw [map_add, hx.1, hy.1, add_zero], ?_⟩
    rw [map_add, map_add, hx.2, hy.2, add_zero]
  smul_mem' := by
    intro c x hx
    refine ⟨by rw [map_smul, hx.1, smul_zero], ?_⟩
    rw [map_smul, map_smul, hx.2, smul_zero]

/-- The chains of the Dress complex supported on squares whose total map lands in `A ⊆ E`
(the subcomplex of the subspace `A`, spanned by the generators lying over `A`). -/
def dressSub (A : Set E) (n : ℕ) : Submodule ℤ (DressChain π n) :=
  Finsupp.supported ℤ ℤ {g : DressGen π n | Set.range g.sq.total ⊆ A}

/-- The shifted chain groups `C_{k+1}(π)` of the ambient complex of `C^{S¹}_•`. -/
abbrev DressShift (k : ℕ) : Type := DressChain π (k + 1)

/-- Homology `H_n(C_•(π), C_•(π|_A))` of the Dress complex of the pair `(π, A)`; `A = ∅` gives
the absolute homology. -/
abbrev dressHomology (A : Set E) (n : ℕ) : Type :=
  pairHomology (M := DressChain π) (dressDiff π) (fun _ => ⊤) (dressSub π A) n

/-- Homology `H^{S¹}_k` of the equivariant subcomplex `C^{S¹}_•` (rel `A`): cycles of
`C^{S¹}_k ⊂ C_{k+1}(π)` whose boundary lies in the subcomplex of `A`, modulo boundaries of
`C^{S¹}_{k+1}` and chains of `A`. -/
abbrev equivHomology (A : Set E) (k : ℕ) : Type :=
  pairHomology (M := DressShift π) (fun k => dressDiff π (k + 1)) (equivChain π)
    (fun k => dressSub π A (k + 1)) k

end Dress

/-- Singular homology of the pair `(X, A)` with integer coefficients. -/
abbrev singHomology (X : Type) [TopologicalSpace X] (A : Set X) (n : ℕ) : Type :=
  pairHomology (M := SingChain X) (singDiff X) (fun _ => ⊤) (singSub X A) n

/-! ## Functoriality of the Dress complex -/

section DressMap

variable {E B E' B' : Type} [TopologicalSpace E] [TopologicalSpace B]
  [TopologicalSpace E'] [TopologicalSpace B'] {π : E → B} {π' : E' → B'}

/-- Push a square forward along a commutative square of maps. -/
def DressSquare.map (u : C(E, E')) (ub : C(B, B')) (h : ∀ e, π' (u e) = ub (π e)) {p q : ℕ}
    (s : DressSquare π p q) : DressSquare π' p q where
  total := u.comp s.total
  base := ub.comp s.base
  comm x y := (h _).trans (congrArg ub (s.comm x y))

/-- The chain map `C_•(π) → C_•(π')` of a commutative square. -/
def DressChain.map (u : C(E, E')) (ub : C(B, B')) (h : ∀ e, π' (u e) = ub (π e)) (n : ℕ) :
    DressChain π n →ₗ[ℤ] DressChain π' n :=
  Finsupp.lmapDomain ℤ ℤ fun g => (⟨g.p, g.q, g.hn, g.sq.map u ub h⟩ : DressGen π' n)

end DressMap

/-! ## The Borel model and the Gysin map (8.4.1) -/

section BorelModel

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E]

/-- The map of Borel spaces induced by an equivariant map `φ : X → X'` (`id` on `ES¹`). -/
def borelMap {X' : Type} [TopologicalSpace X'] (a : Rotation X) (a' : Rotation X')
    (b : Rotation E) (φ : C(X, X')) (hφ : IsEquivariant a a' φ) :
    C(BorelSpace a b, BorelSpace a' b) where
  toFun := Quot.lift (fun p : X × E => borelProjection a' b (φ p.1, p.2)) (by
    rintro p q ⟨t, h1, h2⟩
    exact Quot.sound ⟨t, by rw [h1, hφ], h2⟩)
  continuous_toFun := by
    refine continuous_quot_lift _ ?_
    exact continuous_quot_mk.comp (φ.continuous.prodMap continuous_id)

/-- The chain complex `C_•(π : X × ES¹ → (X × ES¹)/S¹)`. -/
abbrev BorelDress (a : Rotation X) (b : Rotation E) (n : ℕ) : Type :=
  DressChain (borelProjection a b) n

/-- **Pardon (8.4.1), the Gysin map `π!`**: the standard subdivision of `Δ^p × Δ^q` into
simplices, followed by the projection `X × ES¹ → X`.  On `C^{S¹}_k ⊂ C_{k+1}(π)` it lands in
`C_{k+1}(X)`. -/
def gysinMap (a : Rotation X) (b : Rotation E) (n : ℕ) :
    DressChain (borelProjection a b) n →ₗ[ℤ] SingChain X n :=
  singMap ContinuousMap.fst n ∘ₗ subdivide (borelProjection a b) n

/-- The subset `A × ES¹` of `X × ES¹` over a subspace `A ⊆ X`. -/
def overSubspace (A : Set X) : Set (X × E) := Prod.fst ⁻¹' A

/-- The Borel space of an invariant subspace `A`, as a subset of the Borel space of `X`. -/
def borelSubspace (a : Rotation X) (b : Rotation E) (A : Set X) : Set (BorelSpace a b) :=
  borelProjection a b '' overSubspace A

/-- The equivariant chain complex `C^{S¹}_•(X rel A)` of the pair `(X, A)` is the cokernel of
`C^{S¹}_•(A) → C^{S¹}_•(X)`; its homology is
`H^{S¹}_k(X, A) = equivHomology (borelProjection a b) (A × ES¹) k`. -/
abbrev borelEquivHomology (a : Rotation X) (b : Rotation E) (A : Set X) (k : ℕ) : Type :=
  equivHomology (borelProjection a b) (overSubspace (E := E) A) k

/-- The map `π! : H^{S¹}_k(X, A) → H_{k+1}(X, A)` on homology induced by the Gysin map. -/
def gysinHomologyMap (a : Rotation X) (b : Rotation E) (A : Set X) (k : ℕ) :
    borelEquivHomology a b A k →ₗ[ℤ] singHomology X A (k + 1) :=
  pairHomologyMapAt (M := DressShift (borelProjection a b))
    (fun k => dressDiff (borelProjection a b) (k + 1)) (equivChain (borelProjection a b))
    (fun k => dressSub (borelProjection a b) (overSubspace A) (k + 1))
    (M' := SingChain X) (singDiff X) (fun _ => ⊤) (singSub X A) k (k + 1)
    (gysinMap a b (k + 1))

end BorelModel


/-! ## The orbit relation and the product (8.4.2) -/

section Product

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E]

/-- The diagonal orbit relation is an equivalence relation. -/
theorem diagonalOrbit_equivalence (a : Rotation X) (b : Rotation E) :
    Equivalence (diagonalOrbit a b) where
  refl p := ⟨1, (a.act_one _).symm, (b.act_one _).symm⟩
  symm := by
    rintro p q ⟨t, h1, h2⟩
    refine ⟨t⁻¹, ?_, ?_⟩
    · rw [h1, ← a.act_mul, inv_mul_cancel, a.act_one]
    · rw [h2, ← b.act_mul, inv_mul_cancel, b.act_one]
  trans := by
    rintro p q r ⟨s, h1, h2⟩ ⟨t, h3, h4⟩
    refine ⟨t * s, ?_, ?_⟩
    · rw [h3, h1, a.act_mul]
    · rw [h4, h2, b.act_mul]

/-- Two points of `X × E` have the same image in the Borel space iff they lie in one orbit. -/
theorem borelProjection_eq_iff (a : Rotation X) (b : Rotation E) (p q : X × E) :
    borelProjection a b p = borelProjection a b q ↔ diagonalOrbit a b p q :=
  ⟨fun h => (Equivalence.eqvGen_iff (diagonalOrbit_equivalence a b)).1 (Quot.eqvGen_exact h),
    fun h => Quot.sound h⟩

/-- The Eilenberg–Zilber shuffle product of singular chains
`C_n(X) ⊗ C_p(Y) → C_{n+p}(X × Y)` (with `h : n + p = m`). -/
def ezSing (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] {n p m : ℕ} (h : n + p = m) :
    SingChain X n →ₗ[ℤ] SingChain Y p →ₗ[ℤ] SingChain (X × Y) m :=
  Finsupp.linearCombination ℤ fun σ => Finsupp.linearCombination ℤ fun τ =>
    ∑ S : Shuffle m n, S.sign • Finsupp.single ((σ.prodMap τ).comp (S.toProd h)) (1 : ℤ)

variable {Y : Type} [TopologicalSpace Y] (a : Rotation X) (b : Rotation E)

/-- The square of bidegree `(p + p', q)` over `Δ^{p+p'} → (X × Y × ES¹)/S¹` produced by
(8.4.2) from a square `s` of bidegree `(p, q)`, a simplex `τ : Δ^{p'} → Y` and a shuffle `S`:
`Δ^{p+p'} × Δ^q → Δ^p × Δ^{p'} × Δ^q → (X × ES¹) × Y → (X × Y) × ES¹`. -/
def ezSquare {p q p' : ℕ} (s : DressSquare (borelProjection a b) p q) (τ : C(Simplex p', Y))
    (S : Shuffle (p + p') p) :
    DressSquare (borelProjection (a.prodTrivial Y) b) (p + p') q where
  total :=
    let ρ := S.toProd rfl
    let w : C(Simplex (p + p') × Simplex q, X × E) :=
      s.total.comp (((ContinuousMap.fst.comp ρ).comp ContinuousMap.fst).prodMk
        ContinuousMap.snd)
    ((ContinuousMap.fst.comp w).prodMk (τ.comp ((ContinuousMap.snd.comp ρ).comp
      ContinuousMap.fst))).prodMk (ContinuousMap.snd.comp w)
  base :=
    let ρ := S.toProd rfl
    let w : C(Simplex (p + p'), X × E) :=
      s.total.comp (((ContinuousMap.fst.comp ρ)).prodMk
        (ContinuousMap.const _ (Simplex.vertex 0)))
    (⟨borelProjection (a.prodTrivial Y) b, continuous_quot_mk⟩ :
      C((X × Y) × E, BorelSpace (a.prodTrivial Y) b)).comp
      (((ContinuousMap.fst.comp w).prodMk (τ.comp (ContinuousMap.snd.comp ρ))).prodMk
        (ContinuousMap.snd.comp w))
  comm u v := by
    have hh := (s.comm ((S.toProd rfl u).1) v).trans
      (s.comm ((S.toProd rfl u).1) (Simplex.vertex 0)).symm
    obtain ⟨t, h1, h2⟩ := (borelProjection_eq_iff a b _ _).1 hh
    exact (borelProjection_eq_iff _ _ _ _).2 ⟨t, Prod.ext h1 rfl, h2⟩

/-- **Pardon (8.4.2), the product `C^{S¹}_•(X) ⊗ C_•(Y) → C^{S¹}_•(X × Y)`**, defined on all of
`C_•(π_X) ⊗ C_•(Y)` (here `h : n + p' = m`): for a square `Δ^p × Δ^q → X × ES¹` and a simplex
`τ : Δ^{p'} → Y`, take `Δ^p × Δ^{p'} × Δ^q → (X × ES¹) × Y ≅ (X × Y) × ES¹` and subdivide
`Δ^p × Δ^{p'}` by shuffles.  The Koszul sign `(-1)^{p' q}` (moving `τ` past the `q`-direction)
is *included in the definition*: it is exactly what makes (8.4.4) hold on the nose and the
product a chain map; the paper's description does not display it. -/
def ezDress {n p' m : ℕ} (h : n + p' = m) :
    DressChain (borelProjection a b) n →ₗ[ℤ] SingChain Y p' →ₗ[ℤ]
      DressChain (borelProjection (a.prodTrivial Y) b) m :=
  Finsupp.linearCombination ℤ fun g => Finsupp.linearCombination ℤ fun τ =>
    ((-1 : ℤ) ^ (p' * g.q)) • ∑ S : Shuffle (g.p + p') g.p, S.sign •
      Finsupp.single (⟨g.p + p', g.q, by have := g.hn; omega, ezSquare a b g.sq τ S⟩ :
        DressGen (borelProjection (a.prodTrivial Y) b) m) (1 : ℤ)

end Product

/-! ## Serre fibrations, principal bundles and `ES¹` -/

section Bundles

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B]

/-- `π` is a Serre fibration: it is continuous and has the homotopy lifting property with
respect to all cubes `[0,1]^n`. -/
def IsSerreFibration (π : E → B) : Prop :=
  Continuous π ∧ ∀ (n : ℕ) (f : C(Fin n → unitInterval, E))
    (H : C(unitInterval × (Fin n → unitInterval), B)), (∀ x, H (0, x) = π (f x)) →
    ∃ H' : C(unitInterval × (Fin n → unitInterval), E),
      (∀ x, H' (0, x) = f x) ∧ ∀ z, π (H' z) = H z

/-- `π : E → B` is a principal `S¹`-bundle for the action `a` on `E`: the action is free, the
fibres of the continuous surjection `π` are the orbits, and `π` admits local sections `s`
over open sets `U` such that `e = c(e) · s(π e)` with `c` continuous (so `(t, u) ↦ t · s u`
is a homeomorphism `S¹ × U ≅ π⁻¹ U`). -/
def IsPrincipalBundle (a : Rotation E) (π : E → B) : Prop :=
  Continuous π ∧ Function.Surjective π ∧ a.IsFree ∧
    (∀ x y, π x = π y ↔ ∃ t, y = a.act t x) ∧
    ∀ u : B, ∃ U : Set B, IsOpen U ∧ u ∈ U ∧ ∃ s : C(U, E), (∀ v, π (s v) = v) ∧
      ∃ c : C(↥(π ⁻¹' U), Circle), ∀ e, a.act (c e) (s ⟨π e.1, e.2⟩) = e.1

/-- The orbit relation of an action. -/
def orbitRel {E : Type} [TopologicalSpace E] (a : Rotation E) : E → E → Prop :=
  fun x y => ∃ t, y = a.act t x

/-- `b` is a model of `ES¹`: a free action on a contractible space such that `E → E/S¹` is a
principal `S¹`-bundle (Pardon: "fix once and for all an `ES¹`"). -/
def IsES1 {E : Type} [TopologicalSpace E] (b : Rotation E) : Prop :=
  b.IsFree ∧ ContractibleSpace E ∧ IsPrincipalBundle b (Quot.mk (orbitRel b))

/-- There exists a model of `ES¹`. -/
def ES1Exists : Prop :=
  ∃ (E : Type) (_ : TopologicalSpace E) (b : Rotation E), IsES1 b

end Bundles

/-! ## Change of ring: the integral definitions tensored up to `R` -/

section BaseChange

variable (R : Type) [CommRing R] {M : ℕ → Type} [∀ n, AddCommGroup (M n)]

open TensorProduct

/-- Homology of the pair complex `R ⊗_ℤ (S, S ∩ N)`: the integral differential and relative
subgroups tensored up to `R` (Pardon: "we can tensor up to any base ring `R`"). -/
abbrev pairHomologyBC (d : ∀ n, M (n + 1) →ₗ[ℤ] M n) (S N : ∀ n, Submodule ℤ (M n)) (n : ℕ) :
    Type :=
  pairHomology (R := R) (M := fun n => R ⊗[ℤ] M n) (fun n => LinearMap.baseChange R (d n))
    (fun n => (S n).baseChange R) (fun n => (N n).baseChange R) n

end BaseChange

/-- Singular homology of the pair `(X, A)` with coefficients in `R`. -/
abbrev singHomologyR (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] (A : Set X)
    (n : ℕ) : Type :=
  pairHomologyBC R (M := SingChain X) (singDiff X) (fun _ => ⊤) (singSub X A) n

/-- Homology of `R ⊗ C^{S¹}_•` (rel `A`). -/
abbrev equivHomologyR (R : Type) [CommRing R] {E B : Type} [TopologicalSpace E]
    [TopologicalSpace B] (π : E → B) (A : Set E) (k : ℕ) : Type :=
  pairHomologyBC R (M := DressShift π) (fun k => dressDiff π (k + 1)) (equivChain π)
    (fun k => dressSub π A (k + 1)) k

/-! ## The Gysin quotient and the maps of the model Gysin sequence -/

section GysinModel

open TensorProduct

/-- The class in `pairHomology d S N n` of a relative cycle. -/
def pairClass {R : Type} [CommRing R] {M : ℕ → Type} [∀ n, AddCommGroup (M n)]
    [∀ n, Module R (M n)] (d : ∀ n, M (n + 1) →ₗ[R] M n) (S N : ∀ n, Submodule R (M n))
    (n : ℕ) (z : M n) (hz : z ∈ pairCycles d S N n) : pairHomology d S N n :=
  Submodule.Quotient.mk ⟨z, hz⟩

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] (π : E → B)

/-- `C^{S¹}_{•-1}` viewed as a subgroup of `C_•(π)` (it is `0` in degree `0`). -/
def equivChainAt : ∀ n, Submodule ℤ (DressChain π n)
  | 0 => ⊥
  | k + 1 => equivChain π k

/-- The subgroup `C^{S¹}_{•-1} + C_•(π|_A)` of `C_•(π)`: the Gysin quotient complex is
`C_•(π) / (C^{S¹}_{•-1} + C_•(π|_A))`. -/
def gysinQuotientSub (A : Set E) (n : ℕ) : Submodule ℤ (DressChain π n) :=
  equivChainAt π n ⊔ dressSub π A n

/-- Homology of the Gysin quotient `C_•(π)/C^{S¹}_{•-1}` (rel `A`).  By the Dress analysis
this computes `H_•((X × ES¹)/S¹) = H^{S¹}_•(X)`: the model for the term `H^{S¹}_•` of (8.1.2). -/
abbrev gysinQuotientHomology (A : Set E) (n : ℕ) : Type :=
  pairHomology (M := DressChain π) (dressDiff π) (fun _ => ⊤) (gysinQuotientSub π A) n

/-- Same with coefficients in `R`. -/
abbrev gysinQuotientHomologyR (R : Type) [CommRing R] (A : Set E) (n : ℕ) : Type :=
  pairHomologyBC R (M := DressChain π) (dressDiff π) (fun _ => ⊤) (gysinQuotientSub π A) n

/-- The inclusion `C^{S¹}_k ⊂ C_{k+1}(π)` on homology: `H^{S¹}_k → H_{k+1}(π)`. -/
def equivInclusion (A : Set E) (k : ℕ) :
    equivHomology π A k →ₗ[ℤ] dressHomology π A (k + 1) :=
  pairHomologyMapAt (M := DressShift π) (fun k => dressDiff π (k + 1)) (equivChain π)
    (fun k => dressSub π A (k + 1)) (M' := DressChain π) (dressDiff π) (fun _ => ⊤)
    (dressSub π A) k (k + 1) LinearMap.id

/-- The quotient map `C_n(π) → C_n(π)/C^{S¹}_{n-1}` on homology. -/
def quotientProjection (A : Set E) (n : ℕ) :
    dressHomology π A n →ₗ[ℤ] gysinQuotientHomology π A n :=
  pairHomologyMapAt (M := DressChain π) (dressDiff π) (fun _ => ⊤) (dressSub π A)
    (M' := DressChain π) (dressDiff π) (fun _ => ⊤) (gysinQuotientSub π A) n n LinearMap.id

/-- **The connecting homomorphism of the model**, characterized (not constructed): `δ` sends the
class of a relative cycle `z` of the Gysin quotient to the class of any `w` of `C^{S¹}_k` with
`d z - w ∈ C_•(π|_A)`.  This is the map `∩e : H^{S¹}_{k+2} → H^{S¹}_k` of (8.1.2):
Pardon identifies the Gysin sequence with the long exact sequence of the pair of the mapping
cone of `π` (Thom class), and the Euler class is not constructed as an element of
`H²_{S¹}(X)` here. -/
def IsGysinConnecting (A : Set E) (k : ℕ)
    (δ : gysinQuotientHomology π A (k + 2) →ₗ[ℤ] equivHomology π A k) : Prop :=
  ∀ (z : DressChain π (k + 2))
    (hz : z ∈ pairCycles (M := DressChain π) (dressDiff π) (fun _ => ⊤)
      (gysinQuotientSub π A) (k + 2))
    (w : DressChain π (k + 1))
    (hw : w ∈ pairCycles (M := DressShift π) (fun k => dressDiff π (k + 1)) (equivChain π)
      (fun k => dressSub π A (k + 1)) k),
    dressDiff π (k + 1) z - w ∈ dressSub π A (k + 1) →
      δ (pairClass (M := DressChain π) (dressDiff π) (fun _ => ⊤) (gysinQuotientSub π A)
          (k + 2) z hz) =
        pairClass (M := DressShift π) (fun k => dressDiff π (k + 1)) (equivChain π)
          (fun k => dressSub π A (k + 1)) k w hw

/-- The Euler-cap operator `∩e` of the model with coefficients in `R` vanishes: whenever `z` is a
relative cycle of the Gysin quotient and `d z - w ∈ R ⊗ C_•(π|_A)` with `w` a relative cycle of
`R ⊗ C^{S¹}_•`, the class of `w` in `H^{S¹}_•` is zero.  (Operational form of `e = 0`.) -/
def EulerCapVanishesR (R : Type) [CommRing R] (A : Set E) : Prop :=
  ∀ (k : ℕ) (z : R ⊗[ℤ] DressChain π (k + 2))
    (_hz : z ∈ pairCycles (R := R) (M := fun n => R ⊗[ℤ] DressChain π n)
      (fun n => LinearMap.baseChange R (dressDiff π n)) (fun _ => ⊤)
      (fun n => (gysinQuotientSub π A n).baseChange R) (k + 2))
    (w : R ⊗[ℤ] DressChain π (k + 1))
    (hw : w ∈ pairCycles (R := R) (M := fun k => R ⊗[ℤ] DressShift π k)
      (fun k => LinearMap.baseChange R (dressDiff π (k + 1)))
      (fun k => (equivChain π k).baseChange R)
      (fun k => (dressSub π A (k + 1)).baseChange R) k),
    LinearMap.baseChange R (dressDiff π (k + 1)) z - w ∈ (dressSub π A (k + 1)).baseChange R →
      pairClass (R := R) (M := fun k => R ⊗[ℤ] DressShift π k)
        (fun k => LinearMap.baseChange R (dressDiff π (k + 1)))
        (fun k => (equivChain π k).baseChange R)
        (fun k => (dressSub π A (k + 1)).baseChange R) k w hw = 0

/-- The chain map `C_•(π) → C_•(B)` onto the base chains: a square of bidegree `(n, 0)` goes
to its bottom arrow `Δ^n → B`, a square with `q > 0` goes to `0`. -/
def dressBase (n : ℕ) : DressChain π n →ₗ[ℤ] SingChain B n :=
  Finsupp.linearCombination ℤ fun g =>
    if h : g.q = 0 then
      Finsupp.single (g.sq.base.comp (Simplex.map (fun k : Fin (n + 1) =>
        (⟨k.1, by have := g.hn; have := k.2; omega⟩ : Fin (g.p + 1))))) (1 : ℤ)
    else 0

end GysinModel

section BorelMaps

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E] (a : Rotation X)
  (b : Rotation E)

/-- The map `H_n(C_•(π), C_•(π|_{A×ES¹})) → H_n(X, A)` induced by `π!` on the whole Dress complex
(subdivision followed by `X × ES¹ → X`); it is the Dress quasi-isomorphism followed by the
equivalence `X × ES¹ ≃ X`. -/
def fstHomology (A : Set X) (n : ℕ) :
    dressHomology (borelProjection a b) (overSubspace A) n →ₗ[ℤ] singHomology X A n :=
  pairHomologyMapAt (M := DressChain (borelProjection a b)) (dressDiff _) (fun _ => ⊤)
    (dressSub _ (overSubspace A)) (M' := SingChain X) (singDiff X) (fun _ => ⊤) (singSub X A)
    n n (gysinMap a b n)

/-- The comparison `H_n(Gysin quotient) → H_n(Borel space)` induced by `dressBase`. -/
def quotientToBorel (A : Set X) (n : ℕ) :
    gysinQuotientHomology (borelProjection a b) (overSubspace A) n →ₗ[ℤ]
      singHomology (BorelSpace a b) (borelSubspace a b A) n :=
  pairHomologyMapAt (M := DressChain (borelProjection a b)) (dressDiff _) (fun _ => ⊤)
    (gysinQuotientSub _ (overSubspace A)) (M' := SingChain (BorelSpace a b)) (singDiff _)
    (fun _ => ⊤) (singSub _ (borelSubspace a b A)) n n (dressBase _ n)

/-- The map `x ↦ [(x, e₀)]` for a base point `e₀ ∈ ES¹`. -/
def basePointMap (e₀ : E) : C(X, BorelSpace a b) :=
  ⟨fun x => borelProjection a b (x, e₀),
    continuous_quot_mk.comp (continuous_id.prod_mk continuous_const)⟩

/-- The map `π_* : H_n(X, A) → H_n((X × ES¹)/S¹, (A × ES¹)/S¹)` of (8.1.2), induced by
`x ↦ [(x, e₀)]`. -/
def piStar (e₀ : E) (A : Set X) (n : ℕ) :
    singHomology X A n →ₗ[ℤ] singHomology (BorelSpace a b) (borelSubspace a b A) n :=
  pairHomologyMapAt (M := SingChain X) (singDiff X) (fun _ => ⊤) (singSub X A)
    (M' := SingChain (BorelSpace a b)) (singDiff _) (fun _ => ⊤)
    (singSub _ (borelSubspace a b A)) n n (singMap (basePointMap a b e₀) n)

end BorelMaps

/-! ## Statements to be proved (none of them is assumed anywhere)

Each definition below is a `Prop`.  They record, with the exact hypotheses of the paper,
what Pardon asserts or uses in §§8.1, 8.4 about the objects defined above; their proofs are
the content of later cards. -/

section Statements

open TensorProduct

/-! ### Well-posedness of the Dress complex and its subcomplex `C^{S¹}` -/

/-- `d² = 0` on the total Dress complex `C_•(π)` (double complex, Pardon (8.4.5)). -/
def DressSquareZero {E B : Type} [TopologicalSpace E] [TopologicalSpace B] (π : E → B) : Prop :=
  ∀ n, dressDiff π n ∘ₗ dressDiff π (n + 1) = 0

/-- The differential preserves `C^{S¹}_• ⊂ C_{•+1}(π)` (8.4.6): `C^{S¹}_•` is a subcomplex. -/
def EquivSubcomplex {E B : Type} [TopologicalSpace E] [TopologicalSpace B] (π : E → B) :
    Prop :=
  ∀ k, ∀ z ∈ equivChain π (k + 1), dressDiff π (k + 1) z ∈ equivChain π k

/-- The EZ subdivision `C_•(π) → C_•(E)` is a chain map. -/
def SubdivideChainMap {E B : Type} [TopologicalSpace E] [TopologicalSpace B] (π : E → B) :
    Prop :=
  ∀ n, singDiff E n ∘ₗ subdivide π (n + 1) = subdivide π n ∘ₗ dressDiff π n

/-- `dressBase` is a chain map `C_•(π) → C_•(B)`. -/
def DressBaseChainMap {E B : Type} [TopologicalSpace E] [TopologicalSpace B] (π : E → B) :
    Prop :=
  ∀ n, singDiff B n ∘ₗ dressBase π (n + 1) = dressBase π n ∘ₗ dressDiff π n

/-- **Dress's theorem (Pardon p. 77).**  For a Serre fibration `π : E → B` (and, for the
relative statement, a Serre fibration `π|_A : A → π(A)`), the subdivision map
`C_•(π, π|_A) → C_•(E, A)` is a quasi-isomorphism: bijective on homology of pairs. -/
def DressQuasiIso {E B : Type} [TopologicalSpace E] [TopologicalSpace B] (π : E → B)
    (A : Set E) : Prop :=
  IsSerreFibration π →
    IsSerreFibration (fun x : ↥A => (⟨π x.1, x.1, x.2, rfl⟩ : ↥(π '' A))) → ∀ n,
    Function.Bijective (pairHomologyMapAt (M := DressChain π) (dressDiff π) (fun _ => ⊤)
      (dressSub π A) (M' := SingChain E) (singDiff E) (fun _ => ⊤) (singSub E A) n n
      (subdivide π n))

/-- A principal `S¹`-bundle is a Serre fibration (used in "a fortiori a Serre fibration"). -/
def PrincipalImpliesSerre : Prop :=
  ∀ (E B : Type) [TopologicalSpace E] [TopologicalSpace B] (a : Rotation E) (π : E → B),
    IsPrincipalBundle a π → IsSerreFibration π

/-- For a model `b` of `ES¹`, `π : X × ES¹ → (X × ES¹)/S¹` is a principal `S¹`-bundle for the
diagonal action ("for any space `X`, the map `π` is a principal `S¹`-bundle", p. 78). -/
def BorelProjectionPrincipal : Prop :=
  ∀ (X E : Type) [TopologicalSpace X] [TopologicalSpace E] (a : Rotation X) (b : Rotation E),
    IsES1 b → IsPrincipalBundle (a.prod b) (borelProjection a b)

/-- (8.4.1) The model maps are well defined: each of them carries relative cycles to relative
cycles and relative boundaries to relative boundaries, so that the `if` in
`pairHomologyMapAt` selects the induced map and not `0`.  Covers `π!` (`gysinHomologyMap`),
the inclusion `C^{S¹} ⊂ C(π)`, the quotient map, `π!` on the whole complex, the comparison
with the Borel space and the pushforward `π_*`. -/
def ModelMapsWellDefined {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
    (a : Rotation X) (b : Rotation E) (e₀ : E) (A : Set X) : Prop :=
  (∀ k, PairMapCompatible (M := DressShift (borelProjection a b))
    (fun k => dressDiff (borelProjection a b) (k + 1)) (equivChain (borelProjection a b))
    (fun k => dressSub (borelProjection a b) (overSubspace A) (k + 1))
    (M' := SingChain X) (singDiff X) (fun _ => ⊤) (singSub X A) (m := k) (n := k + 1)
    (gysinMap a b (k + 1))) ∧
  (∀ k, PairMapCompatible (M := DressShift (borelProjection a b))
    (fun k => dressDiff (borelProjection a b) (k + 1)) (equivChain (borelProjection a b))
    (fun k => dressSub (borelProjection a b) (overSubspace A) (k + 1))
    (M' := DressChain (borelProjection a b)) (dressDiff (borelProjection a b)) (fun _ => ⊤)
    (dressSub (borelProjection a b) (overSubspace A)) (m := k) (n := k + 1) LinearMap.id) ∧
  (∀ n, PairMapCompatible (M := DressChain (borelProjection a b))
    (dressDiff (borelProjection a b)) (fun _ => ⊤)
    (dressSub (borelProjection a b) (overSubspace A))
    (M' := DressChain (borelProjection a b)) (dressDiff (borelProjection a b)) (fun _ => ⊤)
    (gysinQuotientSub (borelProjection a b) (overSubspace A)) (m := n) (n := n) LinearMap.id) ∧
  (∀ n, PairMapCompatible (M := DressChain (borelProjection a b))
    (dressDiff (borelProjection a b)) (fun _ => ⊤)
    (dressSub (borelProjection a b) (overSubspace A))
    (M' := SingChain X) (singDiff X) (fun _ => ⊤) (singSub X A) (m := n) (n := n)
    (gysinMap a b n)) ∧
  (∀ n, PairMapCompatible (M := DressChain (borelProjection a b))
    (dressDiff (borelProjection a b)) (fun _ => ⊤)
    (gysinQuotientSub (borelProjection a b) (overSubspace A))
    (M' := SingChain (BorelSpace a b)) (singDiff _) (fun _ => ⊤)
    (singSub _ (borelSubspace a b A)) (m := n) (n := n) (dressBase _ n)) ∧
  (∀ n, PairMapCompatible (M := SingChain X) (singDiff X) (fun _ => ⊤) (singSub X A)
    (M' := SingChain (BorelSpace a b)) (singDiff _) (fun _ => ⊤)
    (singSub _ (borelSubspace a b A)) (m := n) (n := n) (singMap (basePointMap a b e₀) n))

/-- The Dress model computes equivariant homology: the homology of `C^{S¹}_•` (rel `A`) is
`H^{S¹}_•(X, A) = H_•((X × ES¹)/S¹, (A × ES¹)/S¹)`, via isomorphisms natural in equivariant maps
of pairs (Pardon p. 78: "we conclude that the homology of `C^{S¹}_•(X)` is indeed `H^{S¹}_•(X)`";
the argument is a comparison of the `p`-filtration spectral sequences). The fixed model of ES¹
in (8.4.6) must satisfy `IsES1 b`; arbitrary rotations need not have the indicated fibre.
For the relative cokernel of (8.4.1), both subspaces must be invariant under their
respective actions, so that the restrictions are themselves equivariant spaces and
the supported Dress squares compute the Borel homology of those subspaces. -/
def ModelComputesBorel {E : Type} [TopologicalSpace E] (b : Rotation E) : Prop :=
  IsES1 b →
  ∃ θ : ∀ (X : Type) [TopologicalSpace X] (a : Rotation X) (A : Set X) (hA : a.IsInvariant A) (k : ℕ),
      equivHomology (borelProjection a b) (overSubspace A) k ≃ₗ[ℤ]
        singHomology (BorelSpace a b) (borelSubspace a b A) k,
    ∀ (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (a : Rotation X)
      (a' : Rotation X') (A : Set X) (A' : Set X') (φ : C(X, X')) (hφ : IsEquivariant a a' φ),
      ∀ (hA : a.IsInvariant A) (hA' : a'.IsInvariant A'),
      φ '' A ⊆ A' → ∀ k : ℕ,
      (θ X' a' A' hA' k).toLinearMap ∘ₗ
        pairHomologyMapAt (M := DressShift (borelProjection a b))
          (fun k => dressDiff (borelProjection a b) (k + 1)) (equivChain (borelProjection a b))
          (fun k => dressSub (borelProjection a b) (overSubspace A) (k + 1))
          (M' := DressShift (borelProjection a' b))
          (fun k => dressDiff (borelProjection a' b) (k + 1)) (equivChain (borelProjection a' b))
          (fun k => dressSub (borelProjection a' b) (overSubspace A') (k + 1)) k k
          (DressChain.map (φ.prodMap (ContinuousMap.id E)) (borelMap a a' b φ hφ)
            (fun _ => rfl) (k + 1))
        = pairHomologyMapAt (M := SingChain (BorelSpace a b)) (singDiff _) (fun _ => ⊤)
            (singSub _ (borelSubspace a b A)) (M' := SingChain (BorelSpace a' b)) (singDiff _)
            (fun _ => ⊤) (singSub _ (borelSubspace a' b A')) k k
            (singMap (borelMap a a' b φ hφ) k) ∘ₗ (θ X a A hA k).toLinearMap

/-- **Pardon (8.1.1)–(8.1.2), the Gysin sequence of the model.**  For a model `b` of `ES¹`, an
invariant subspace `A` and a base point `e₀`:
* the model maps are bijective/compatible as follows: `π!` on the full Dress complex
  (`fstHomology`, the Dress quasi-isomorphism followed by `X × ES¹ ≃ X`) and the comparison
  of the Gysin quotient with the Borel space (`quotientToBorel`) are bijective, and
  `π_* = piStar` is `quotientToBorel ∘ quotientProjection ∘ fstHomology⁻¹`;
* the long sequence
  `⋯ → H^{S¹}_{k-1} → H_k(π) → H_k(Gysin quotient) → H^{S¹}_{k-2} → H_{k-1}(π) → ⋯`
  of the short exact sequence `0 → C^{S¹}_{•-1} → C_•(π) → Gysin quotient → 0` is exact, with
  connecting map `δ = ∩e` (characterized by `IsGysinConnecting`); combined with the
  bijections this is the Gysin sequence `⋯ → H^{S¹}_{k-1}(X,A) →π! H_k(X,A) →π_* H^{S¹}_k(X,A)
  →∩e H^{S¹}_{k-2}(X,A) → ⋯`. -/
def GysinSequence {X E : Type} [TopologicalSpace X] [TopologicalSpace E] (a : Rotation X)
    (b : Rotation E) (e₀ : E) (A : Set X) : Prop :=
  IsES1 b → a.IsInvariant A →
    ModelMapsWellDefined a b e₀ A ∧
    (∀ n, Function.Bijective (fstHomology a b A n)) ∧
    (∀ n, Function.Bijective (quotientToBorel a b A n)) ∧
    (∀ n y, quotientToBorel a b A n (quotientProjection (borelProjection a b) (overSubspace A)
        n y) = piStar a b e₀ A n (fstHomology a b A n y)) ∧
    ∃ δ : ∀ k, gysinQuotientHomology (borelProjection a b) (overSubspace A) (k + 2) →ₗ[ℤ]
        equivHomology (borelProjection a b) (overSubspace A) k,
      (∀ k, IsGysinConnecting (borelProjection a b) (overSubspace A) k (δ k)) ∧
      -- exactness at `H_{k+1}(π)`: `H^{S¹}_k → H_{k+1}(π) → H_{k+1}(Gysin quotient)`
      (∀ k, LinearMap.range (equivInclusion (borelProjection a b) (overSubspace A) k) =
        LinearMap.ker (quotientProjection (borelProjection a b) (overSubspace A) (k + 1))) ∧
      -- exactness at `H_{k+2}(Gysin quotient)`: `H_{k+2}(π) → H_{k+2}(Q) →δ H^{S¹}_k`
      (∀ k, LinearMap.range (quotientProjection (borelProjection a b) (overSubspace A)
          (k + 2)) = LinearMap.ker (δ k)) ∧
      -- exactness at `H^{S¹}_k`: `H_{k+2}(Q) →δ H^{S¹}_k → H_{k+1}(π)`
      (∀ k, LinearMap.range (δ k) =
        LinearMap.ker (equivInclusion (borelProjection a b) (overSubspace A) k)) ∧
      -- low degrees: `C^{S¹}_{-1} = 0`
      Function.Injective (quotientProjection (borelProjection a b) (overSubspace A) 0) ∧
      Function.Surjective (quotientProjection (borelProjection a b) (overSubspace A) 0) ∧
      Function.Surjective (quotientProjection (borelProjection a b) (overSubspace A) 1)

end Statements

/-! ## Change of ring for the maps, and the remaining statements -/

section Statements2

open TensorProduct

/-- The map on `R`-coefficient pair homology induced by an integral linear map `f`
(`R ⊗_ℤ f`, via `LinearMap.baseChange`); `0` unless `f` is compatible with the (tensored)
relative cycles and boundaries. -/
def pairHomologyMapBC (R : Type) [CommRing R] {M M' : ℕ → Type} [∀ n, AddCommGroup (M n)]
    [∀ n, AddCommGroup (M' n)] (d : ∀ n, M (n + 1) →ₗ[ℤ] M n) (S N : ∀ n, Submodule ℤ (M n))
    (d' : ∀ n, M' (n + 1) →ₗ[ℤ] M' n) (S' N' : ∀ n, Submodule ℤ (M' n)) (m n : ℕ)
    (f : M m →ₗ[ℤ] M' n) : pairHomologyBC R d S N m →ₗ[R] pairHomologyBC R d' S' N' n :=
  pairHomologyMapAt (R := R) (M := fun n => R ⊗[ℤ] M n) _ _ _
    (M' := fun n => R ⊗[ℤ] M' n) _ _ _ m n (LinearMap.baseChange R f)

variable (R : Type) [CommRing R] {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
  (a : Rotation X) (b : Rotation E)

/-- `π! : H^{S¹}_k(X, A; R) → H_{k+1}(X, A; R)` (the Gysin map (8.4.1) tensored up to `R`). -/
def gysinHomologyMapR (A : Set X) (k : ℕ) :
    equivHomologyR R (borelProjection a b) (overSubspace A) k →ₗ[R] singHomologyR R X A (k + 1) :=
  pairHomologyMapBC R (M := DressShift (borelProjection a b))
    (fun k => dressDiff (borelProjection a b) (k + 1)) (equivChain (borelProjection a b))
    (fun k => dressSub (borelProjection a b) (overSubspace A) (k + 1))
    (M' := SingChain X) (singDiff X) (fun _ => ⊤) (singSub X A) k (k + 1)
    (gysinMap a b (k + 1))

/-- `π_* : H_k(X, A; R) → H_k((X × ES¹)/S¹, (A × ES¹)/S¹; R)` (the map induced by `x ↦ [(x, e₀)]`
tensored up to `R`). -/
def piStarR (e₀ : E) (A : Set X) (k : ℕ) :
    singHomologyR R X A k →ₗ[R]
      singHomologyR R (BorelSpace a b) (borelSubspace a b A) k :=
  pairHomologyMapBC R (M := SingChain X) (singDiff X) (fun _ => ⊤) (singSub X A)
    (M' := SingChain (BorelSpace a b)) (singDiff _) (fun _ => ⊤)
    (singSub _ (borelSubspace a b A)) k k (singMap (basePointMap a b e₀) k)

/-- The Gysin map `π!` tensored up to `R` carries relative cycles to relative cycles and relative
boundaries to relative boundaries, so `gysinHomologyMapR` is the genuine induced map and not the
junk value `0` of `pairHomologyMapAt`. -/
def GysinCompatibleR (A : Set X) : Prop :=
  ∀ k, PairMapCompatible (R := R)
    (M := fun n => R ⊗[ℤ] DressShift (borelProjection a b) n)
    (fun k => LinearMap.baseChange R (dressDiff (borelProjection a b) (k + 1)))
    (fun k => (equivChain (borelProjection a b) k).baseChange R)
    (fun k => (dressSub (borelProjection a b) (overSubspace A) (k + 1)).baseChange R)
    (M' := fun n => R ⊗[ℤ] SingChain X n)
    (fun n => LinearMap.baseChange R (singDiff X n))
    (fun n => (⊤ : Submodule ℤ (SingChain X n)).baseChange R)
    (fun n => (singSub X A n).baseChange R)
    (m := k) (n := k + 1) (LinearMap.baseChange R (gysinMap a b (k + 1)))

/-! ### (8.4.1): functoriality of `C^{S¹}` and relative chains -/

/-- For an invariant subspace `A ⊆ X`, `C_•(π_A) → C_•(π_X)` is injective and its image is the
subcomplex `dressSub π_X (A × ES¹)` used to form relative chains, so that the cokernel
`C^{S¹}_•(X, A)` of (8.4.1) is the quotient by this subcomplex ("`C^{S¹}(A) → C^{S¹}(X)`
injective, relative chains are the cokernel"). -/
def RestrictionInjective : Prop :=
  ∀ (X E : Type) [TopologicalSpace X] [TopologicalSpace E] (a : Rotation X) (b : Rotation E)
    (A : Set X) (hA : a.IsInvariant A) (n : ℕ),
    Function.Injective (DressChain.map (π := borelProjection (a.restrict A hA) b)
      (π' := borelProjection a b)
      ((ContinuousMap.mk Subtype.val continuous_subtype_val).prodMap (ContinuousMap.id E))
      (borelMap (a.restrict A hA) a b (ContinuousMap.mk Subtype.val continuous_subtype_val)
        (fun _ _ => rfl))
      (fun _ => rfl) n) ∧
    LinearMap.range (DressChain.map (π := borelProjection (a.restrict A hA) b)
      (π' := borelProjection a b)
      ((ContinuousMap.mk Subtype.val continuous_subtype_val).prodMap (ContinuousMap.id E))
      (borelMap (a.restrict A hA) a b (ContinuousMap.mk Subtype.val continuous_subtype_val)
        (fun _ _ => rfl))
      (fun _ => rfl) n) = dressSub (borelProjection a b) (overSubspace A) n

/-! ### (8.4.2)–(8.4.4): the product -/

/-- The product `ezDress` preserves `C^{S¹}`: if `z ∈ C^{S¹}_k ⊂ C_{k+1}(π_X)` and `y` is a
singular chain of `Y`, then `z × y ∈ C^{S¹}_{k+p'}(X × Y)` (the `q`-degree is unchanged). -/
def ProductPreservesEquiv : Prop :=
  ∀ (X E Y : Type) [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace Y]
    (a : Rotation X) (b : Rotation E) (k p' : ℕ) (h : k + 1 + p' = k + p' + 1)
    (z : DressChain (borelProjection a b) (k + 1)), z ∈ equivChain (borelProjection a b) k →
    ∀ y : SingChain Y p',
    ezDress a b h z y ∈ equivChain (borelProjection (a.prodTrivial Y) b) (k + p')

/-- The product is a chain map: `d (x × y) = dx × y + (-1)^{|x|} x × ∂y` on `C_•(π_X) ⊗ C_•(Y)`
(Leibniz rule with respect to the total differential of the Dress complex), in the three cases
where both factors have positive degree, `y` has degree `0` and `x` has degree `0`. -/
def ProductChainMap : Prop :=
  ∀ (X E Y : Type) [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace Y]
    (a : Rotation X) (b : Rotation E) (n p' m : ℕ),
    (∀ (h : n + 1 + (p' + 1) = m + 2) (h₁ : n + (p' + 1) = m + 1) (h₂ : n + 1 + p' = m + 1)
      (x : DressChain (borelProjection a b) (n + 1)) (y : SingChain Y (p' + 1)),
      dressDiff (borelProjection (a.prodTrivial Y) b) (m + 1) (ezDress a b h x y) =
        ezDress a b h₁ (dressDiff (borelProjection a b) n x) y +
          ((-1 : ℤ) ^ (n + 1)) • ezDress a b h₂ x (singDiff Y p' y)) ∧
    (∀ (h : n + 1 + 0 = m + 1) (h₁ : n + 0 = m)
      (x : DressChain (borelProjection a b) (n + 1)) (y : SingChain Y 0),
      dressDiff (borelProjection (a.prodTrivial Y) b) m (ezDress a b h x y) =
        ezDress a b h₁ (dressDiff (borelProjection a b) n x) y) ∧
    (∀ (h : 0 + (p' + 1) = m + 1) (h₂ : 0 + p' = m)
      (x : DressChain (borelProjection a b) 0) (y : SingChain Y (p' + 1)),
      dressDiff (borelProjection (a.prodTrivial Y) b) m (ezDress a b h x y) =
        ezDress a b h₂ x (singDiff Y p' y))

/-- The associator `(X × Y) × Z ≃ X × (Y × Z)` as a continuous map. -/
def assocMap (X Y Z : Type) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] :
    C((X × Y) × Z, X × (Y × Z)) :=
  ⟨Homeomorph.prodAssoc X Y Z, (Homeomorph.prodAssoc X Y Z).continuous⟩

/-- **Pardon (8.4.3).**  The two ways of building
`C^{S¹}_•(X) ⊗ C_•(Y) ⊗ C_•(Z) → C^{S¹}_•(X × Y × Z)` coincide: first the Dress product of `x`
with `y`, then with `z`; or the shuffle product of `y` and `z` first, then the Dress product with
`x`.  The two target spaces `(X × Y) × Z` and `X × (Y × Z)` are identified by the associator
(an `S¹`-equivariant homeomorphism for the actions that are trivial on `Y` and `Z`). -/
def ProductAssociativity : Prop :=
  ∀ (X E Y Z : Type) [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace Y]
    [TopologicalSpace Z] (a : Rotation X) (b : Rotation E) {n p p' m₁ m₂ r : ℕ}
    (h₁ : n + p = m₁) (h₂ : m₁ + p' = m₂) (hr : p + p' = r) (h₃ : n + r = m₂)
    (x : DressChain (borelProjection a b) n) (y : SingChain Y p) (z : SingChain Z p'),
    DressChain.map (π := borelProjection ((a.prodTrivial Y).prodTrivial Z) b)
      (π' := borelProjection (a.prodTrivial (Y × Z)) b)
      ((assocMap X Y Z).prodMap (ContinuousMap.id E))
      (borelMap ((a.prodTrivial Y).prodTrivial Z) (a.prodTrivial (Y × Z)) b
        (assocMap X Y Z) (fun _ _ => rfl))
      (fun _ => rfl) m₂
      (ezDress (a.prodTrivial Y) b h₂ (ezDress a b h₁ x y) z) =
    ezDress a b h₃ x (ezSing Y Z hr y z)

/-- **Pardon (8.4.4).**  The Gysin map (8.4.1) and the product (8.4.2) are compatible: the
square
```
  C_n(π_X) ⊗ C_{p'}(Y) ──ezDress──→ C_{n+p'}(π_{X×Y})
       │ π! ⊗ 1                          │ π!
       ↓                                 ↓
  C_n(X)   ⊗ C_{p'}(Y) ──ezSing──→ C_{n+p'}(X × Y)
```
commutes (with the Koszul sign built into `ezDress`). -/
def ProductGysinCompatible : Prop :=
  ∀ (X E Y : Type) [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace Y]
    (a : Rotation X) (b : Rotation E) {n p' m : ℕ} (h : n + p' = m)
    (x : DressChain (borelProjection a b) n) (y : SingChain Y p'),
    gysinMap (a.prodTrivial Y) b m (ezDress a b h x y) =
      ezSing X Y h (gysinMap a b n x) y

/-! ### Lemmas 8.1.2–8.1.4 (exact hypotheses of the paper) -/

/-- **Pardon Lemma 8.1.2.**  Let `X` be a trivial `S¹`-space.  Then `π!` in the Gysin sequence
vanishes and `π_*` is injective, so the Gysin sequence breaks into short exact sequences
`0 → H_•(X) → H^{S¹}_•(X) → H^{S¹}_{•-2}(X) → 0` (surjectivity of `∩e` and exactness follow from
`GysinSequence` and `π! = 0`).  The same holds for relative homology.  The conjunct
`GysinCompatibleR` guarantees that `π! = 0` is a statement about the genuine induced map. -/
def Lemma812 {E : Type} [TopologicalSpace E] (b : Rotation E) (e₀ : E) : Prop :=
  IsES1 b → ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] (a : Rotation X),
    a.IsTrivial → ∀ (A : Set X) (k : ℕ),
      GysinCompatibleR R a b A ∧ gysinHomologyMapR R a b A k = 0 ∧
        Function.Injective (piStarR R a b e₀ A k)

/-- **Pardon Lemma 8.1.3.**  Let `X` be a locally compact Hausdorff `S¹`-space, almost free at
`p ∈ X` (finite stabilizer `(S¹)_p`), with `#(S¹)_p` invertible in `R`.  Then there is an
`S¹`-invariant neighbourhood `K` of the orbit `S¹ p` on which the Euler class vanishes.  Here
"`e(K) = 0`" is recorded in its operational form `EulerCapVanishesR`: the Euler cap operator of
the model of `K` vanishes (the class `e(K) ∈ H²_{S¹}(K)` itself is not constructed). -/
def Lemma813 {E : Type} [TopologicalSpace E] (b : Rotation E) : Prop :=
  IsES1 b → ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] (a : Rotation X) (p : X), (a.stabilizer p : Set Circle).Finite →
    IsUnit ((a.stabilizerOrder p : ℕ) : R) →
    ∃ K : Set X, ∃ hK : a.IsInvariant K, Set.range (fun t => a.act t p) ⊆ interior K ∧
      EulerCapVanishesR (borelProjection (a.restrict K hK) b) R ∅

/-- **Pardon Lemma 8.1.4** (the part of (8.1.4) not involving the orientation local system).
Let `M` be a topological `S¹`-manifold of dimension `d`, almost free near `p`, with `#(S¹)_p`
invertible in `R`, and `O = S¹ p`.  Then `H^{S¹}_k(M, M \ O; R) = 0` for `k ≠ d - 1`, and
`π! : H^{S¹}_{d-1}(M, M \ O) → H_d(M, M \ O)` is an isomorphism ((8.1.7)); the identification
of this group with `H¹(S¹ p; o_M)` (Poincaré duality (8.1.5), twisted coefficients) is not
included. -/
def Lemma814 {E : Type} [TopologicalSpace E] (b : Rotation E) : Prop :=
  IsES1 b → ∀ (R : Type) [CommRing R] (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    (a : Rotation M) (p : M), (∀ᶠ x in 𝓝 p, (a.stabilizer x : Set Circle).Finite) →
    IsUnit ((a.stabilizerOrder p : ℕ) : R) →
    (∀ k : ℕ, k + 1 ≠ d →
      Subsingleton (equivHomologyR R (borelProjection a b)
        (overSubspace (E := E) (Set.range (fun t => a.act t p))ᶜ) k)) ∧
    (∀ k : ℕ, k + 1 = d →
      Function.Bijective (gysinHomologyMapR R a b (Set.range (fun t => a.act t p))ᶜ k))

end Statements2

end ImplicitAtlas.Full.EQ
end
