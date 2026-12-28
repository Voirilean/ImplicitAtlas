/-
Statement only (card XT3_FLOER_AUG_BDRY_CORNER_PROD, drafted from XT3_FLOER_AUG_BDRY_PROD).

(PV)  At an interior point of the product stratum `s_A × s_B` — `s_A`, `s_B` arbitrary layers
of the two factors, not only the top ones — the exterior product (7.3.6) of two virtual cochains
with values `v_A`, `v_B` has a value, and it is `(-1)^{vdim A · codim s_B}` times the product
orientation of `v_A` and `v_B`.

Atlases used: the closed-stratum atlases `closedA c.data A (le_refl s_A)`,
`closedA c.data B (le_refl s_B)` and `closedA c.data T (prodStratum_mono _ d (le_refl _) (le_refl _))`,
i.e. `(σ0, σ0)` on every side, which is what `ResiduePointOneFlagStatement` needs.

The product orientation.  The repository has `ω.prodIso` only for the top strata.  No isomorphism
`O_A(s_A) ⊗ O_B(s_B) ≅ O_T(s_A × s_B)` is assumed at lower layers: `IsProdValue` below states that
`V` is the product of `v_A` and `v_B` as a relation on chart germs, copied from the field
`CoherentOrientation.Pinned.prod_value` with the top strata replaced by `s_A`, `s_B`.  Its sign is
`(-1)^{dim E_I · vdim_B(s_B)}` (left factor first).  At the top layers `V = ω.prodIso (v_A ⊗ v_B)`
satisfies it by `c.pinned.prod_value`.

Where the signs come from (to be confirmed by the proof):
* `prodVirtual` already carries `pin.sign = prodSignValue A.vdim s_B.codim`; this is the sign in the
  conclusion.
* In degree `0` the geometric formula `PartialProductFormula` has the sign `(-1)^{E_A · dim_B}`
  (`E_A` = total obstruction dimension of the left atlas, `dim_B = vdim B - codim s_B`); splitting
  `E_A = E_I + E_{Iᶜ}`, the first part is the sign in `IsProdValue` and the second is absorbed by
  moving the obstruction classes of `Iᶜ` past the chart line of the right factor.
* Hand check with `dim E_A = 1` and `B` an interval: at the interior of `B` the germ sign is `-1`,
  at an end point of `B` it is `+1`; together with the chart Leibniz sign `(-1)^{dim X_{A,I}} = -1`
  this gives `d (a × b) = (-1)^{vdim a} a × d b` on the virtual orientations.
-/
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Defs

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

/-- The interior value `sx` for the virtual cochains on the closed stratum `s` of `t`
(the `int` argument of `IsRelValueAt`). -/
def intValueAt (c : GeomContext) (t : FlowTriple c.P) (s : c.F.X.Strata t)
    (x : ↥(VA.closedStratum (c.subB.atlas t s).baseStrata ⟨s, le_refl _⟩))
    (sx : c.R ⊗[ℤ] ↥((c.ω.O t s).fiber x.val)) :=
  fun I y (_ : GA.Foot (closedA c.data t (le_refl s)).transitions ∅ I y.val
      ((closedA c.data t (le_refl s)).base x)) hy w l =>
    ResolutionPinning.IntValue c.data s
      (c.Atl.atlas t s).atlas (c.ω.O t s)
      (c.ω.isOrientation t s) (Resolution.incIdx c.e t s)
      (fun I => ⟨fun y => c.hc t s I y.val,
        (c.hc t s I).continuous.comp continuous_subtype_val⟩) x sx I y hy w l

/-- **(PV)**: the exterior product multiplies point values at interior points of a product
stratum, with the sign `(-1)^{vdim A · codim s_B}`. -/
def CornerProdValueStatement : Prop :=
  ∀ (c : GeomContext) {T A B : FlowTriple c.P} (d : ProdDatum T A B)
    (sA : c.F.X.Strata A) (sB : c.F.X.Strata B)
    (uA : GA.NormalProductLaws (closedA c.data A (le_refl sA)) c.R)
    (uB : GA.NormalProductLaws (closedA c.data B (le_refl sB)) c.R)
    (uT : GA.NormalProductLaws (closedA c.data T
      (le_refl (prodStratum c.F.X d sA sB))) c.R)
    (xA : ↥(VA.closedStratum (c.subB.atlas A sA).baseStrata ⟨sA, le_refl _⟩))
    (xB : ↥(VA.closedStratum (c.subB.atlas B sB).baseStrata ⟨sB, le_refl _⟩))
    (xT : ↥(VA.closedStratum (c.subB.atlas T (prodStratum c.F.X d sA sB)).baseStrata
      ⟨prodStratum c.F.X d sA sB, le_refl _⟩)),
    (c.subB.atlas A sA).baseStrata.level xA.val = ⟨sA, le_refl _⟩ →
    (c.subB.atlas B sB).baseStrata.level xB.val = ⟨sB, le_refl _⟩ →
    xT.val.val = c.F.X.toFModuleData.prodMap d
      ((TopCat.tensorHomeo (c.F.X.obj A) (c.F.X.obj B)).symm (xA.val.val, xB.val.val)) →
    ∀ (vA : ↥((c.ω.O A sA).fiber xA.val)) (vB : ↥((c.ω.O B sB).fiber xB.val))
      (vT : ↥((c.ω.O T (prodStratum c.F.X d sA sB)).fiber xT.val)),
    IsProdValue c d sA sB xA.val xB.val xT.val vA vB vT →
    ∀ (yA : (relV c.data A (le_refl sA)).X 0) (yB : (relV c.data B (le_refl sB)).X 0)
      (zA : ((virtualRel (closedA c.data A (le_refl sA)) c.R
        (c.data.units A sA)).obj (pointK xA)).cycles 0)
      (zB : ((virtualRel (closedA c.data B (le_refl sB)) c.R
        (c.data.units B sB)).obj (pointK xB)).cycles 0),
    (((virtualRel (closedA c.data A (le_refl sA)) c.R (c.data.units A sA)).res
        (fullSupport _) (pointK xA) (Set.subset_univ _)).f 0).hom yA =
      (((virtualRel (closedA c.data A (le_refl sA)) c.R
        (c.data.units A sA)).obj (pointK xA)).iCycles 0).hom zA →
    (((virtualRel (closedA c.data B (le_refl sB)) c.R (c.data.units B sB)).res
        (fullSupport _) (pointK xB) (Set.subset_univ _)).f 0).hom yB =
      (((virtualRel (closedA c.data B (le_refl sB)) c.R
        (c.data.units B sB)).obj (pointK xB)).iCycles 0).hom zB →
    IsRelValueAt (closedA c.data A (le_refl sA)) c.R (c.data.units A sA) uA xA zA
      (intValueAt c A sA xA ((1 : c.R) ⊗ₜ[ℤ] vA)) →
    IsRelValueAt (closedA c.data B (le_refl sB)) c.R (c.data.units B sB) uB xB zB
      (intValueAt c B sB xB ((1 : c.R) ⊗ₜ[ℤ] vB)) →
    ∃ zT : ((virtualRel (closedA c.data T (le_refl (prodStratum c.F.X d sA sB))) c.R
        (c.data.units T (prodStratum c.F.X d sA sB))).obj (pointK xT)).cycles 0,
      (((virtualRel (closedA c.data T (le_refl (prodStratum c.F.X d sA sB))) c.R
          (c.data.units T (prodStratum c.F.X d sA sB))).obj (pointK xT)).iCycles 0).hom zT =
        (((virtualRel (closedA c.data T (le_refl (prodStratum c.F.X d sA sB))) c.R
            (c.data.units T (prodStratum c.F.X d sA sB))).res
              (fullSupport _) (pointK xT) (Set.subset_univ _)).f 0).hom
          (((prodVirtual (c.prods d).input (le_refl sA) (le_refl sB)).f 0).hom
            (HA.tensorIn (relV c.data A (le_refl sA)) (relV c.data B (le_refl sB)) 0 0 0
              (add_zero 0) (yA ⊗ₜ[c.R] yB))) ∧
      IsRelValueAt (closedA c.data T (le_refl (prodStratum c.F.X d sA sB))) c.R
        (c.data.units T (prodStratum c.F.X d sA sB)) uT xT zT
        (intValueAt c T (prodStratum c.F.X d sA sB) xT
          ((1 : c.R) ⊗ₜ[ℤ] (((prodSignValue A.vdim sB.codim : ℤˣ) : ℤ) • vT)))

end ImplicitAtlas.Full.FA.AugBoundaryCornerProd
end
