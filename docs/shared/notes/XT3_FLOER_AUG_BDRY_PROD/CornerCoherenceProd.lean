/-
Statement only (card XT3_FLOER_AUG_BDRY_CORNER_COHERENCE, product half; the face half is added by
the FACE worker).  It uses `IsProdValue` from `CornerProd.lean` (when the cards are created, move
`IsProdValue` to a shared definitions module and adjust the import).

(CC, product)  Let `α`, `β` be saturated chains of the two factors ending at the top strata, of
lengths `p_A = codim (α 0)`, `p_B = codim (β 0)`, and `π` a lattice path from `(α 0, β 0)` to the
top pair.  Let `σ` be the chain of `T` which runs through `prodStratum (α a) (β b)` along `π` and
ends at the top stratum of `T` (length `p_A + p_B + 1`).  Then the iterated boundary of `ω_T`
along `σ` is `ε` times the product of the iterated boundaries of `ω_A` along `α` and of `ω_B`
along `β`, where

  `ε = (-1)^{k + gr p} · (-1)^{p_B (vdim A - p_A) + invCount π}`.

It is stated as `IsProdValue c d (α 0) (β 0) .. v_A v_B (ε • v_T)`, with `v_A`, `v_B`, `v_T` the
three `cornerSection`s.

Origin of the sign, step by step (read from the top down, outward normal first):
* first step, from the top of `T` to `top A × top B` (7.2.4):
  `d ω_T = (-1)^{k + gr p} prodIso (ω_A ⊗ ω_B)`;
* a step which moves in the `A` direction: sign `+1`;
* a step which moves in the `B` direction after `i` steps in the `A` direction: sign
  `(-1)^{vdim A - i}` (virtual dimension of the current `A` stratum,
  `∂(a × b) = ∂a × b + (-1)^{dim a} a × ∂b`).
The product of the step signs over the path `π` is `(-1)^{p_B (vdim A - p_A) + invCount π}`
(`invCount π` sums, over the `B` steps of `π`, the number of `A` steps preceding in `π`, which is
read from the deep corner up).

Hand checks.
1. Two intervals, `p_A = p_B = 1`, `vdim = 1`: the two paths give `ε = ± eps` with opposite
   signs (matches `doubleFace`: the two chains through a corner of the square have opposite
   iterated boundaries).  Together with `CornerValueStatement` (value
   `-(-1)^{p(p-1)/2} (-1)^{vdim T}` at codim `p` of `T`, factor values
   `(-1)^{p_A(p_A-1)/2} (-1)^{vdim A}`), the EZ sign `(-1)^{invCount π}` and `prodSignValue`, the
   residue identity of `ProdResidueStatement` with `eps` holds for every `p_A`, `p_B`, `π`.
2. `dim E_A = 1`, `vdim A = 0`, `B` an interval: the germ sign of `IsProdValue` is `-1` in the
   interior of `B` and `+1` at an end point of `B`; with the chart Leibniz sign `-1` of the
   one dimensional left chart this gives the step sign `(-1)^{vdim A} = +1` above.

Extreme cases: `p_A = p_B = 0` is exactly (7.2.4) with `Pinned.prod_value`.

Existence and uniqueness of `V`.  There is no `prodIso` below the top strata, so the statement
returns the product orientation itself (the `∃ V`), for exactly the orientations which occur in the
assembly of `ProdResidueStatement`: the iterated boundaries.  Uniqueness is not used there: `(PV)`
takes `V` as an input and the conclusion is compared with the value of `κ₀` through
`RelValueUniqueStatement`, which is a statement about classes.  Existence for arbitrary `v_A`, `v_B`
(and uniqueness) would be a `prodIso` for all strata, which the assembly does not need.
-/
import ImplicitAtlas.Impl.Full.FA.AugBoundaryProd.CornerProdStatement

open CategoryTheory
open scoped DirectSum Classical TensorProduct

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace ImplicitAtlas.Full.FA.AugBoundaryCornerProd

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue

/-- The sign of the iterated boundary of a product chain along the lattice path `π`. -/
def cornerProdSign (c : GeomContext) {T A B : FlowTriple c.P} (d : ProdDatum T A B)
    {pA pB : ℕ} (π : LatticePath pA pB) : ℤ :=
  SystemLift.eps T d.k.val *
    (((pB : ℤ) * (A.vdim - (pA : ℤ)) + (π.invCount : ℤ)).negOnePow : ℤˣ)

/-- **(CC, product)**: the iterated boundary orientation along a product chain is the product of
the iterated boundary orientations of the factors, with the sign `cornerProdSign`. -/
def CornerCoherenceProdStatement : Prop :=
  ∀ (c : GeomContext) {T A B : FlowTriple c.P} (d : ProdDatum T A B)
    (hT : c.F.X.Supp T) (hA : c.F.X.Supp A) (hB : c.F.X.Supp B)
    (pA pB : ℕ)
    (α : BarFlag (c.F.X.Strata A) pA) (β : BarFlag (c.F.X.Strata B) pB)
    (hα : α (Fin.last pA) = c.top A hA) (hβ : β (Fin.last pB) = c.top B hB),
    (α 0).codim = pA → (β 0).codim = pB →
    ∀ (π : LatticePath pA pB) (σ : BarFlag (c.F.X.Strata T) (pA + pB + 1)),
    (∀ k : Fin (pA + pB + 1),
      σ k.castSucc = prodStratum c.F.X d (α (π.pos k).1) (β (π.pos k).2)) →
    ∀ (hσ : σ (Fin.last (pA + pB + 1)) = c.top T hT)
      (xA : CornerSpace c.F.toFlowCategoryDiagram A (α 0))
      (xB : CornerSpace c.F.toFlowCategoryDiagram B (β 0))
      (z : CornerSpace c.F.toFlowCategoryDiagram T (prodStratum c.F.X d (α 0) (β 0)))
      (z' : CornerSpace c.F.toFlowCategoryDiagram T (σ 0)),
    z.val = c.F.X.toFModuleData.prodMap d
      ((TopCat.tensorHomeo (c.F.X.obj A) (c.F.X.obj B)).symm (xA.val, xB.val)) →
    z'.val = z.val →
    ∃ V : ↥((c.ω.O T (prodStratum c.F.X d (α 0) (β 0))).fiber z),
      HEq V (cornerProdSign c d π • cornerSection c T hT (pA + pB + 1) σ hσ z') ∧
      IsProdValue c d (α 0) (β 0) xA xB z
        (cornerSection c A hA pA α hα xA) (cornerSection c B hB pB β hβ xB) V

end ImplicitAtlas.Full.FA.AugBoundaryCornerProd
end
