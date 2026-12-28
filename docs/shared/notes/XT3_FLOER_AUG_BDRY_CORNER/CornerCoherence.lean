/-
Iterated boundary orientations at corners commute with products (7.2.2) and faces (7.2.3).
Statements of card XT3_FLOER_AUG_BDRY_CORNER_COHERENCE.
`IsProdValue` is a verbatim copy of `AugBoundaryCornerProd.IsProdValue`
(AugBoundaryCorner/Product/Defs.lean), so that this card does not wait for that one; the two
agree by unfolding.
-/
import ImplicitAtlas.Specs.Full.FA.AugCornerTransport

open CategoryTheory
open scoped DirectSum Classical TensorProduct

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section

namespace ImplicitAtlas.Full.FA.AugBoundaryCornerCoherence

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport

/-! ## Products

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
-/

/-- `V` is the exterior product of the orientations `v` (left factor, stratum `sA`) and `v'`
(right factor, stratum `sB`) at the points `x`, `x'` and their image `z` in the stratum
`sA × sB`, read on product charts (the relation of `Pinned.prod_value` at arbitrary layers). -/
def IsProdValue (c : GeomContext) {T A B : FlowTriple c.P} (d : ProdDatum T A B)
    (sA : c.F.X.Strata A) (sB : c.F.X.Strata B)
    (x : CornerSpace c.F.toFlowCategoryDiagram A sA)
    (x' : CornerSpace c.F.toFlowCategoryDiagram B sB)
    (z : CornerSpace c.F.toFlowCategoryDiagram T (prodStratum c.F.X d sA sB))
    (v : ↥((c.ω.O A sA).fiber x)) (v' : ↥((c.ω.O B sB).fiber x'))
    (V : ↥((c.ω.O T (prodStratum c.F.X d sA sB)).fiber z)) : Prop :=
  ∀ (l : HA.RelativeShuffleLeibniz ℤ)
    (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.Atl.index A sA))
    (J : Finset (cornerIndex c.F.toFlowCategoryDiagram c.Atl.index B sB))
    (y : (c.Atl.atlas A sA).atlas.Regular I) (y' : (c.Atl.atlas B sB).atlas.Regular J)
    (foot : GA.Foot (c.Atl.atlas A sA).atlas.transitions ∅ I y.val
      ((c.Atl.atlas A sA).atlas.base x))
    (foot' : GA.Foot (c.Atl.atlas B sB).atlas.transitions ∅ J y'.val
      ((c.Atl.atlas B sB).atlas.base x'))
    (f : C((c.Atl.atlas A sA).atlas.Regular I × (c.Atl.atlas B sB).atlas.Regular J,
      (c.Atl.atlas T (prodStratum c.F.X d sA sB)).atlas.Regular
        ((I.disjSum J).image (prodIdx c.Atl.index d sA sB))))
    (_ : Function.Injective f)
    (_ : ∀ p, (f p).val = c.Atl.identification.prod d sA sB I J (p.1.val, p.2.val))
    (foot₃ : GA.Foot (c.Atl.atlas T (prodStratum c.F.X d sA sB)).atlas.transitions ∅
      ((I.disjSum J).image (prodIdx c.Atl.index d sA sB)) (f (y, y')).val
      ((c.Atl.atlas T (prodStratum c.F.X d sA sB)).atlas.base z))
    (φ : C(GA.E (c.Atl.atlas A sA).atlas.lab I × GA.E (c.Atl.atlas B sB).atlas.lab J,
      GA.E (c.Atl.atlas T (prodStratum c.F.X d sA sB)).atlas.lab
        ((I.disjSum J).image (prodIdx c.Atl.index d sA sB))))
    (_ : ObsMatchesProd (c.Atl.atlas A sA).atlas.lab (c.Atl.atlas B sB).atlas.lab
      (c.Atl.atlas T (prodStratum c.F.X d sA sB)).atlas.lab (prodIdx c.Atl.index d sA sB) I J φ)
    (w : ↥(GA.ObsLine (c.Atl.atlas A sA).atlas.lab I ℤ))
    (w' : ↥(GA.ObsLine (c.Atl.atlas B sB).atlas.lab J ℤ))
    (W : ↥(GA.ObsLine (c.Atl.atlas T (prodStratum c.F.X d sA sB)).atlas.lab
      ((I.disjSum J).image (prodIdx c.Atl.index d sA sB)) ℤ)),
    PushesTo φ (0, 0) 0
        (HA.pointCrossBilinear ℤ l (0 : GA.E (c.Atl.atlas A sA).atlas.lab I)
          (0 : GA.E (c.Atl.atlas B sB).atlas.lab J)
          (GA.dimE _ I) (GA.dimE _ J) w w')
        (m := GA.dimE (c.Atl.atlas T (prodStratum c.F.X d sA sB)).atlas.lab
          ((I.disjSum J).image (prodIdx c.Atl.index d sA sB))) W →
    GermProd l f y y'
      (paritySign ((GA.dimE (c.Atl.atlas A sA).atlas.lab I : ℤ) *
        cornerDim c.F.toFlowCategoryDiagram B sB))
      (c.ω.isOrientation A sA I x y foot v w)
      (c.ω.isOrientation B sB J x' y' foot' v' w')
      (c.ω.isOrientation T (prodStratum c.F.X d sA sB) _ z (f (y, y')) foot₃ V W)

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

/-! ## Faces

(CC, face)  Let `σ` be a saturated chain of strata of `X` of length `p = codim (σ 0)` ending at
the top stratum, and `σ'` the chain of `T` which runs through the face strata of `σ` and ends at
the top stratum of `T` (length `p + 1`).  Then the iterated boundary of `ω_T` along `σ'` is the
transport of the iterated boundary of `ω_X` along `σ`, with the sign `-(-1)^{k + gr p}`,
independent of `p`:

  `V = -(-1)^{k + gr p} · cornerSection T σ'`,  `V` the transport of `cornerSection X σ`.

There is no `faceIso` below the top stratum, so `V` is returned by the `∃`.  "Transport" is the
hypothesis of `FaceVirtualValueStatement`: at one interior chart point over `x` the values
referred to `c.Atl (X, σ 0)` and to `c.Atl (T, face (σ 0))` agree.

`p = 0` is (7.2.5) with `Pinned.face_value`.  Longer chains: `d` commutes with the face
homeomorphism (`Pinned.boundary_value` on both sides), no new sign.  Hand check: together with
`CornerValueStatement` on `T` and on `X` this gives the residue identity of
`FaceResidueStatement` with `eps = (-1)^{k + gr p}` for every `p`.
-/

/-- `V` (orientation of the face stratum of `T`) is the transport of `v` (orientation of the
stratum `s` of `X`): at some interior chart point over `x` the values of `v`, referred to
`c.Atl (X, s)`, and of `V`, referred to `c.Atl (T, face s)` through the face map, agree. -/
def IsFaceValue (c : GeomContext) {T X : FlowTriple c.P} (d : FaceDatum T X)
    (s : c.F.X.Strata X)
    (x : ↥(VA.closedStratum (c.subB.atlas X s).baseStrata ⟨s, le_refl s⟩))
    (x' : CornerSpace c.F.toFlowCategoryDiagram T (faceStratum c.F.X d s))
    (v : ↥((c.ω.O X s).fiber x.val)) (V : ↥((c.ω.O T (faceStratum c.F.X d s)).fiber x')) :
    Prop :=
  ∃ (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index X s))
    (y : (closedA c.data X (le_refl s)).Regular I)
    (_ : GA.Foot (closedA c.data X (le_refl s)).transitions ∅ I y.val
      ((closedA c.data X (le_refl s)).base x))
    (hy : y.val ∉ (closedA c.data X (le_refl s)).charts.bd I),
    ∀ (fP : cornerIndex c.F.toFlowCategoryDiagram c.subB.index X s →
        cornerIndex c.F.toFlowCategoryDiagram c.Atl.index T (faceStratum c.F.X d s))
      (mP : ∀ J : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index X s),
        C((closedA c.data X (le_refl s)).charts.space J,
          (c.Atl.atlas T (faceStratum c.F.X d s)).atlas.charts.space (J.image fP))),
      (∀ a, fP a = Resolution.incIdx c.e T (faceStratum c.F.X d s)
        (faceIdx c.subB.index d s a)) →
      (∀ (J : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index X s))
        (u : (closedA c.data X (le_refl s)).charts.space J),
        HEq (mP J u) (c.hc T (faceStratum c.F.X d s) (J.image (faceIdx c.subB.index d s))
          (c.data.ident.face d s J u.val))) →
      ∀ (w : GA.ObsLine (closedA c.data X (le_refl s)).lab I c.R)
        (l : GA.interiorLine (closedA c.data X (le_refl s)) I y c.R),
        RefValue (closedA c.data X (le_refl s)) c.R (c.Atl.atlas X s).atlas (c.ω.O X s)
            (c.ω.isOrientation X s) (Resolution.incIdx c.e X s)
            (fun J => ⟨fun u => c.hc X s J u.val,
              (c.hc X s J).continuous.comp continuous_subtype_val⟩)
            x.val ((1 : c.R) ⊗ₜ[ℤ] v) I y hy w l ↔
          RefValue (closedA c.data X (le_refl s)) c.R
            (c.Atl.atlas T (faceStratum c.F.X d s)).atlas (c.ω.O T (faceStratum c.F.X d s))
            (c.ω.isOrientation T (faceStratum c.F.X d s)) fP mP
            x' ((1 : c.R) ⊗ₜ[ℤ] V) I y hy w l

/-- **(CC, face)**: the iterated boundary orientation along the face of a chain is the transport
of the iterated boundary orientation of the chain, with the sign `-(-1)^{k + gr p}`. -/
def CornerCoherenceFaceStatement : Prop :=
  ∀ (c : GeomContext) {T X : FlowTriple c.P} (d : FaceDatum T X)
    (hT : c.F.X.Supp T) (hX : c.F.X.Supp X)
    (p : ℕ) (σ : BarFlag (c.F.X.Strata X) p) (hσ : σ (Fin.last p) = c.top X hX),
    (σ 0).codim = p →
    ∀ (σ' : BarFlag (c.F.X.Strata T) (p + 1)),
    (∀ k : Fin (p + 1), σ' k.castSucc = faceStratum c.F.X d (σ k)) →
    ∀ (hσ' : σ' (Fin.last (p + 1)) = c.top T hT)
      (x : ↥(VA.closedStratum (c.subB.atlas X (σ 0)).baseStrata ⟨σ 0, le_refl _⟩)),
      (c.subB.atlas X (σ 0)).baseStrata.level x.val = ⟨σ 0, le_refl _⟩ →
    ∀ (x' : CornerSpace c.F.toFlowCategoryDiagram T (faceStratum c.F.X d (σ 0)))
      (z' : CornerSpace c.F.toFlowCategoryDiagram T (σ' 0)),
      x'.val = c.F.X.toFModuleData.faceMap d x.val.val →
      z'.val = x'.val →
      ∃ V : ↥((c.ω.O T (faceStratum c.F.X d (σ 0))).fiber x'),
        HEq V ((-(SystemLift.eps T d.k.val)) • cornerSection c T hT (p + 1) σ' hσ' z') ∧
        IsFaceValue c d (σ 0) x x' (cornerSection c X hX p σ hσ x.val) V

end ImplicitAtlas.Full.FA.AugBoundaryCornerCoherence
end
