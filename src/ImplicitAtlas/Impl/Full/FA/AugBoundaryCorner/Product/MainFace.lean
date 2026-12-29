import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product.MainGeom

/-!
# Apply `FaceComponentValueStatement` directly on abstract `y0`
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugConeScalar
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugConePin
open ImplicitAtlas.Full.FA.AugBoundaryCornerProd
open ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Point
open scoped TensorProduct Classical

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 200000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

theorem prod_transport_face (H : FaceComponentValueStatement)
    (c : GeomContext) {T A B : FlowTriple c.P} (d : ProdDatum T A B)
    (sA : c.F.X.Strata A) (sB : c.F.X.Strata B)
    (uP : GA.NormalProductLaws ((c.prods d).input.atlas (le_refl sA) (le_refl sB)) c.R)
    (uT : GA.NormalProductLaws (closedA c.data T (le_refl (prodStratum c.F.X d sA sB))) c.R)
    (xA : ↥(VA.closedStratum (c.subB.atlas A sA).baseStrata ⟨sA, le_refl _⟩))
    (xB : ↥(VA.closedStratum (c.subB.atlas B sB).baseStrata ⟨sB, le_refl _⟩))
    (xTp : prodBase c d sA sB (xA, xB) ∈
      VA.closedStratum (c.subB.atlas T (prodStratum c.F.X d sA sB)).baseStrata
        ⟨prodStratum c.F.X d sA sB, le_refl _⟩)
    (hxA : xA ∉ (closedA c.data A (le_refl sA)).boundary)
    (hxB : xB ∉ (closedA c.data B (le_refl sB)).boundary)
    (sVal : c.R ⊗[ℤ] ↥((c.ω.O T (prodStratum c.F.X d sA sB)).fiber (prodBase c d sA sB (xA, xB))))
    (y0 : ((virtualRel ((c.prods d).input.atlas (le_refl sA) (le_refl sB)) c.R
      ((c.prods d).input.units (le_refl sA) (le_refl sB))).obj (fullSupport _)).X 0)
    (hkey : HasRefValueAt ((c.prods d).input.atlas (le_refl sA) (le_refl sB)) c.R
      ((c.prods d).input.units (le_refl sA) (le_refl sB)) uP
      (c.Atl.atlas T (prodStratum c.F.X d sA sB)).atlas (c.ω.O T (prodStratum c.F.X d sA sB))
      (c.ω.isOrientation T (prodStratum c.F.X d sA sB)) (prodF c d sA sB)
      (fun I => ⟨prodM c d sA sB I, (prodM c d sA sB I).continuous⟩) (xA, xB)
      (prodBase c d sA sB (xA, xB)) sVal y0) :
    HasRefValueAt (closedA c.data T (le_refl (prodStratum c.F.X d sA sB))) c.R
      (c.data.units T (prodStratum c.F.X d sA sB)) uT
      (c.Atl.atlas T (prodStratum c.F.X d sA sB)).atlas (c.ω.O T (prodStratum c.F.X d sA sB))
      (c.ω.isOrientation T (prodStratum c.F.X d sA sB))
      (Resolution.incIdx c.e T (prodStratum c.F.X d sA sB)) (mR c T (prodStratum c.F.X d sA sB))
      ⟨prodBase c d sA sB (xA, xB), xTp⟩ (prodBase c d sA sB (xA, xB)) sVal
      (((faceComponent ((c.prods d).input.atlas (le_refl sA) (le_refl sB))
        (closedA c.data T (le_refl (prodStratum c.F.X d sA sB)))
        ((c.prods d).input.units (le_refl sA) (le_refl sB))
        (c.data.units T (prodStratum c.F.X d sA sB))
        (Set.range (prodIdx c.subB.index d sA sB))
        ((c.prods d).input.valid (le_refl sA) (le_refl sB))
        (fun a => c.data.units T (prodStratum c.F.X d sA sB) a.val)
        ((c.prods d).input.ident (le_refl sA) (le_refl sB))
        ((c.prods d).input.cycle sA sB).val
        ((c.prods d).input.cycle sA sB).closed).f 0).hom y0) := by
  obtain ⟨I0, y0', p0, hy0⟩ := prod_hfoot c d sA sB xA xB hxA hxB
  exact H c.R
    ((c.prods d).input.atlas (le_refl sA) (le_refl sB))
    (closedA c.data T (le_refl (prodStratum c.F.X d sA sB)))
    ((c.prods d).input.units (le_refl sA) (le_refl sB))
    (c.data.units T (prodStratum c.F.X d sA sB))
    (Set.range (prodIdx c.subB.index d sA sB))
    ((c.prods d).input.valid (le_refl sA) (le_refl sB))
    (fun a => c.data.units T (prodStratum c.F.X d sA sB) a.val)
    ((c.prods d).input.ident (le_refl sA) (le_refl sB))
    (ident_homeo c d sA sB)
    ((c.prods d).input.ident_obs (le_refl sA) (le_refl sB))
    ((c.prods d).input.cycle sA sB).val
    ⟨((c.prods d).input.cycle sA sB).closed, ((c.prods d).input.cycle sA sB).fundamental⟩
    (c.Atl.atlas T (prodStratum c.F.X d sA sB)).atlas (c.ω.O T (prodStratum c.F.X d sA sB))
    (c.ω.isOrientation T (prodStratum c.F.X d sA sB))
    (c.ω.orientationCompatible T (prodStratum c.F.X d sA sB))
    (c.ω.locallyOrientable T (prodStratum c.F.X d sA sB))
    (prodF c d sA sB) (fun I => ⟨prodM c d sA sB I, (prodM c d sA sB I).continuous⟩)
    (prodBase c d sA sB) (prodM_isReference c d sA sB)
    (c.Atl.atlas T (prodStratum c.F.X d sA sB)).atlas (c.ω.O T (prodStratum c.F.X d sA sB))
    (c.ω.isOrientation T (prodStratum c.F.X d sA sB))
    (c.ω.orientationCompatible T (prodStratum c.F.X d sA sB))
    (c.ω.locallyOrientable T (prodStratum c.F.X d sA sB))
    (Resolution.incIdx c.e T (prodStratum c.F.X d sA sB)) (mR c T (prodStratum c.F.X d sA sB))
    Subtype.val
    ⟨stratumRef c T (prodStratum c.F.X d sA sB),
      fun I y => (stratumRef_apply c T (prodStratum c.F.X d sA sB) I y).symm,
      stratumRef_isRestriction c T (prodStratum c.F.X d sA sB)⟩
    (prodF c d sA sB) (fun I => ⟨prodM c d sA sB I, (prodM c d sA sB I).continuous⟩)
    (fun a => (congrArg (Resolution.incIdx c.e T (prodStratum c.F.X d sA sB))
      ((c.prods d).input.ident_idx (le_refl sA) (le_refl sB) a)).symm)
    (fun I K h y => (prodM_ident c d sA sB I K h y).trans
      (heq_of_eq (stratumRef_apply c T (prodStratum c.F.X d sA sB) _ _)))
    (xA, xB) ⟨prodBase c d sA sB (xA, xB), xTp⟩ (prod_hbase c d sA sB xA xB xTp)
    sVal sVal ⟨I0, y0', p0, hy0, fun _ _ => Iff.rfl⟩ uP uT y0 hkey

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

end
