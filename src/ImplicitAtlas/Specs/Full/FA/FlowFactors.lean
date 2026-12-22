import ImplicitAtlas.Specs.Full.FA.FlowFactorsCore
import ImplicitAtlas.Specs.Full.FA.DecompositionOrder
import ImplicitAtlas.Specs.Full.FA.FlowFactorsConcat
import ImplicitAtlas.Specs.Full.FA.FlowFactorsFaceLift
import ImplicitAtlas.Specs.Full.FA.FModuleDef
import ImplicitAtlas.Specs.Full.FA.FModuleModels
import ImplicitAtlas.Specs.Full.FA.FModuleBlocks
import ImplicitAtlas.Specs.Full.FA.FModuleStep
import ImplicitAtlas.Specs.Full.FA.FModuleCompose
import ImplicitAtlas.Specs.Full.FA.FModuleStrata
import ImplicitAtlas.Specs.Full.FA.PosetOfStrata
import ImplicitAtlas.Specs.Full.FA.FModuleDiagram

/-!
# FA02 · Pardon, Definitions 7.1.4–7.1.7 (§7.1, pp. 53–54), (7.1.1)–(7.1.7): F-modules, decompositions, support and the stratified boundary map

Pardon, "Implicit atlases and integral virtual fundamental classes" (arXiv:1309.2370v6), §7.1.
This file is the **entry point of §7.1** ("F-modules") for the implicit atlas of §7.2 and the
mapping cylinder of §7.4: it re-exports, without redefining anything, the modules in which the
items of Def. 7.1.4–7.1.7 are already formalised, and records the reading of (7.1.3)–(7.1.6)
against the decomposition data `FlowFactors`.

* **Coefficient category of Def. 7.1.4.**  `AbsorbingInitial C`: a monoidal category with an
  initial object `0` such that `X ⊗ 0 ≅ 0 ≅ 0 ⊗ X` ("`X = 0`" is read as `IsInitialObj X`);
  `FlowFactorsCore`.  The three models are in `FModuleModels`: (i) topological spaces with the
  Cartesian product, (ii) partially ordered sets with the product order, (iii) `ℤ`-graded cochain
  complexes of `R`-modules with the super tensor product carrying the Koszul sign.
* **F-module (Def. 7.1.4), (7.1.1)–(7.1.2) and the pullbacks.**  `FModule C P` with its object
  part `W(σ, p, q)`, the product maps (7.1.1) (splitting `σ = σ' * σ''` at a vertex), the face
  maps (7.1.2) and the pullback maps, subject to the three commutative laws: `FModuleDef`.
* **Decomposition data (7.1.3)–(7.1.5).**  `FlowFactors t`: `0 ≤ ℓ ≤ n`, `1 ≤ m`, the strictly
  increasing chain `j : {0, …, ℓ} → {0, …, n}` with `j_0 = 0`, `j_ℓ = n` (`j_mono`, `j_first`,
  `j_last`), the non-decreasing `a : {0, …, m} → {0, …, ℓ}` with `a_0 = 0`, `a_m = ℓ` (`a_mono`,
  `a_first`, `a_last`), the generators `label i = p_i` with `p_0 = p`, `p_m = q` (`label_first`,
  `label_last`) and the admissibility of each factor (7.1.5): `a_i < a_{i+1}` or the triple
  `(σ|[j_{a_i}, …, j_{a_{i+1}}], p_i, p_{i+1})` is allowed (`admissible`, `factor_allowed`);
  `codim = (m − 1) + (n − ℓ)`.  The `i`-th factor on the left of (7.1.6) is `FlowFactors.factor`;
  the trivial decomposition `s_top` is `FlowFactors.top`.  (`1 ≤ m` is a theorem, not a field:
  `FlowFactors.m_pos`, `Impl/Full/FA/CoarseningOrder.lean`.)
* **The order of Def. 7.1.7 ("formally applying product/face maps").**  `FlowFactors.Coarsens`
  and `FlowFactors.Le` (`FlowFactorsCore`), with the elementary (single product / single face)
  steps `Coarsens.IsProd` / `Coarsens.IsFace` and `exists_elementary`
  (`DecompositionOrder`); the factor-level product and face maps are `FlowFactorsConcat` and
  `FlowFactorsFaceLift`.
* **(7.1.6) and its independence of the order of the steps.**  The ordered tensor product of the
  factors of a decomposition and the map `W(σ, p, q) → ⊗_i W(σ_i, p_i, p_{i+1})`:
  `FModuleBlocks` (block tensors), `FModuleStep` (elementary steps), `FModuleCompose`
  (`compose`, confluence).
* **Support (Def. 7.1.6).**  `FModule.Supp W`: the smallest collection of triples containing the
  `W(σ, p, q) ≠ 0` and closed under (7.1.1) and (7.1.2) (`Supp.minimal`); the paper's
  "equivalently" is `FModule.supp_iff_exists`: some decomposition has all its factors nonzero.
* **The poset `S_W(σ, p, q)` (Def. 7.1.7).**  `FModule.Strata W t`: the decompositions all of whose
  factors lie in the support, ordered by `FlowFactors.Le`, with `Strata.codim`, the top element
  `Strata.top` (defined only for `W.Supp t`, `Strata.nonempty_iff`): `FModuleStrata`.  The posets
  of merges and of faces acting on it: `PosetOfStrata` (`product`, `innerFace`, `factors`).
* **The boundary map (7.1.7).**  `Strata.obj s = ⊗ W(factors of s)`, `Strata.map` for coarsenings,
  the boundary `Strata.Boundary W t h = {s // s ≠ s_top}`, the boundary diagram
  `boundaryDiagram`, the cocone `boundaryCocone` of the composites (7.1.6) and
  `boundaryMap t h : colimit (boundaryDiagram t h) ⟶ W.obj t` (no monomorphism assumption on the
  structure maps): `FModuleDiagram`.

Definitions only; nothing is proved here beyond the unfolding `FlowFactors.codim_def`.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA

namespace FlowFactors
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P} (u : FlowFactors t)

/-- Def. 7.1.5: the codimension of a decomposition `(7.1.3)–(7.1.5)` is `(m − 1) + (n − ℓ)` —
`m − 1` product steps and `n − ℓ` face steps separate `s` from `s_top`. -/
theorem codim_def : u.codim = (u.m - 1) + (t.n - u.ell) := rfl

/-- (7.1.3)–(7.1.4): `j` is strictly increasing and `a` is non-decreasing. -/
theorem j_mono_and_a_mono : StrictMono u.j ∧ Monotone u.a := ⟨u.j_mono, u.a_mono⟩

/-- (7.1.5): every step `i` is either a face step (`a_i < a_{i+1}`) or a product step whose
factor `(σ|[j_{a_i} … j_{a_{i+1}}], p_i, p_{i+1})` is an allowed triple. -/
theorem admissible_def (i : Fin u.m) :
    u.a i.castSucc < u.a i.succ ∨
      P.action _ (u.label i.castSucc) < P.action _ (u.label i.succ) :=
  u.admissible i

end FlowFactors

end ImplicitAtlas.Full.FA
end
