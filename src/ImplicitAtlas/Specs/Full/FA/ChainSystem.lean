import ImplicitAtlas.Specs.Full.FA.ResolutionData
import ImplicitAtlas.Specs.Full.FA.BoundaryLifting
import ImplicitAtlas.Specs.Full.FA.FlowAtlas

/-!
# Systems of chains (Definition 7.5.1, Remark 7.5.2)

Pardon, *Implicit atlases and integral virtual fundamental classes* (arXiv:1309.2370v6), §7.5,
pp. 62–64 (Definition 7.5.1 and Remark 7.5.2 on p. 63).

* `systemBoundary` is the right hand side `μ` of `dλ = μ` in (7.5.1): the sum of the product terms
  over the vertices `0, …, n` and the middle generators, minus the sum of the inner face terms,
  with the signs `(−1)^{k + gr p}` (`flowSign`).
* `ChainSystem W deg` packages chains `λ_t` of degree `deg t`, the product and face terms in degree
  `deg t + 1`, the equation `dλ = μ` and the parity condition.
* `ChainSystem.IsSystemOfChains` says that the terms of `μ` are the images of the chains under the
  product maps (7.1.1) and the face maps (7.1.2); with `dλ = μ` this is Definition 7.5.1.
* `Rem752Bijection` states Remark 7.5.2: systems of chains are the same as maps of F-modules
  `ℤ[S_W] → W`.

Items (i)–(vi) of Definition 7.5.3 and the statement of Proposition 7.5.5 are provided by
`ResolutionData` and `BoundaryLifting`, which this module imports.  Definitions and statements
only.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA

open CategoryTheory MonoidalCategory
open scoped Classical

/-- The right hand side `μ` of (7.5.1).  `products k` collects the terms `λ_left · λ_right` at the
vertex `k`, indexed by the middle generators (a finitely supported family), `faces k` is the term
of the inner face omitting the vertex `k`, and `g = gr p`. -/
def systemBoundary {M : Type} [AddCommGroup M] {P : ℕ → Type} (n : ℕ) (g : ℤ)
    (products : ∀ k, P k →₀ M) (faces : ℕ → M) : M :=
  (∑ k ∈ Finset.range (n+1), flowSign k g • ((products k).sum fun _ x => x)) -
    (∑ k ∈ Finset.Ico 1 n, flowSign k g • faces k)

universe u

variable {Z : SemiBase.{u}} {P : Generators.{0, u} Z}

/-- The generators which may stand at the vertex `k` of `σ` (empty when `k > dim σ`). -/
abbrev MiddleIndex (t : FlowTriple P) (k : ℕ) : Type :=
  Σ' h : k < t.n + 1, P.gen (Z.vertexAt t.σ ⟨k, h⟩)

/-- `q ∈ P_{σ(k)}` is a middle generator of `t = (σ, p, r)`: both `(σ|[0…k], p, q)` and
`(σ|[k…n], q, r)` are flow triples. -/
def IsMiddleGenerator (t : FlowTriple P) (k : ℕ) (q : MiddleIndex t k) : Prop :=
  (0 < k ∨ P.action _ t.p < P.action _ q.2) ∧ (k < t.n ∨ P.action _ q.2 < P.action _ t.q)

/-- Chains `λ_t ∈ W(t)` of cochain degree `deg t` with the terms of `μ_t` in degree `deg t + 1`,
satisfying `dλ = μ` and the parity condition of Definition 7.5.1. -/
structure ChainSystem (W : FModule (SuperComplex ℤ) P) (deg : FlowTriple P → ℤ) where
  /-- The chains `λ_{σ,p,q}`. -/
  chain : ∀ t : FlowTriple P, (W.obj t).X (deg t)
  /-- The product terms of `μ`, by vertex and middle generator. -/
  products : ∀ (t : FlowTriple P) (k : ℕ), MiddleIndex t k →₀ (W.obj t).X (deg t + 1)
  /-- Only middle generators carry product terms. -/
  products_mem : ∀ (t : FlowTriple P) (k : ℕ), ∀ q ∈ (products t k).support,
    IsMiddleGenerator t k q
  /-- The inner face terms of `μ`, by omitted vertex. -/
  faces : ∀ (t : FlowTriple P), ℕ → (W.obj t).X (deg t + 1)
  /-- Only the inner vertices `0 < k < n` carry face terms. -/
  faces_mem : ∀ (t : FlowTriple P) (k : ℕ), ¬ (0 < k ∧ k < t.n) → faces t k = 0
  /-- (7.5.1): `dλ = μ`. -/
  boundary : ∀ t : FlowTriple P, ((W.obj t).d (deg t) (deg t + 1)).hom (chain t) =
    systemBoundary t.n (P.grade _ t.p) (products t) (faces t)
  /-- The parity of `λ_t` is `gr q − gr p + dim σ − 1`. -/
  parity : FreeResolution.ParityCompatible P deg

namespace ChainSystem

variable {W : FModule (SuperComplex ℤ) P} {deg : FlowTriple P → ℤ}

/-- **Definition 7.5.1**: the terms of `μ` are the products (7.1.1) `λ_left · λ_right` and the
faces (7.1.2) of the chains of the strictly preceding triples.  `hd` records that all these terms
have the degree of `dλ_t`. -/
structure IsSystemOfChains (c : ChainSystem W deg) (hd : FreeResolution.Homogeneous P deg) :
    Prop where
  /-- The product term at `(k, q)` is `λ_{σ|[0…k],p,q} · λ_{σ|[k…n],q,r}`. -/
  products_eq : ∀ (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q),
    c.products t k.val ⟨k.isLt, q⟩ =
      (W.prod t k q hl hr).f (deg t + 1)
        (FreeResolution.tensorElem (W.obj (t.left k q hl)) (W.obj (t.right k q hr))
          (deg (t.left k q hl)) (deg (t.right k q hr)) (deg t + 1) (hd.prod t k q hl hr)
          (c.chain (t.left k q hl)) (c.chain (t.right k q hr)))
  /-- The face term at `k` is the face map applied to `λ_{σ|[0…k̂…n],p,r}`. -/
  faces_eq : ∀ (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n),
    c.faces t k.val =
      (W.face t k h0 hn).f (deg t + 1)
        (((W.obj (t.omit k h0 hn)).XIsoOfEq (hd.face t k h0 hn)).hom.hom
          (c.chain (t.omit k h0 hn)))

end ChainSystem

/-- **Remark 7.5.2** (to be proved): the chains `λ_t = φ(s_top)` of a map `φ : ℤ[S_W] → W` form a
system of chains, and every system of chains comes from exactly one such map.  The finiteness of
`S_W(t)` and the homogeneity and parity of `deg` are part of `F`. -/
def Rem752Bijection {W : FModule (SuperComplex ℤ) P} {deg : FlowTriple P → ℤ}
    (F : FreeResolutionModule ℤ W deg) : Prop :=
  (∀ φ : F.toFModule ⟶ W, ∃ c : ChainSystem W deg,
      c.IsSystemOfChains F.homogeneous ∧ c.chain = F.chainOfFModuleHom φ) ∧
    ∀ c : ChainSystem W deg, c.IsSystemOfChains F.homogeneous →
      ∃! φ : F.toFModule ⟶ W, F.chainOfFModuleHom φ = c.chain

end ImplicitAtlas.Full.FA
end
