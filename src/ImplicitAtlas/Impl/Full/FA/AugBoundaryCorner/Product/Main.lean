import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product.MainFace
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product.MainEq
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.TransportGeneral.Main

/-!
# The corner classes are multiplicative under exterior products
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

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

private theorem proved_of_transport_base (H : FaceComponentValueStatement)
    (c : GeomContext) {T A B : FlowTriple c.P} (d : ProdDatum T A B)
    (sA : c.F.X.Strata A) (sB : c.F.X.Strata B)
    (uA : GA.NormalProductLaws (closedA c.data A (le_refl sA)) c.R)
    (uB : GA.NormalProductLaws (closedA c.data B (le_refl sB)) c.R)
    (uT : GA.NormalProductLaws (closedA c.data T (le_refl (prodStratum c.F.X d sA sB))) c.R)
    (xA : ↥(VA.closedStratum (c.subB.atlas A sA).baseStrata ⟨sA, le_refl _⟩))
    (xB : ↥(VA.closedStratum (c.subB.atlas B sB).baseStrata ⟨sB, le_refl _⟩))
    (xTp : prodBase c d sA sB (xA, xB) ∈
      VA.closedStratum (c.subB.atlas T (prodStratum c.F.X d sA sB)).baseStrata
        ⟨prodStratum c.F.X d sA sB, le_refl _⟩)
    (hlA : (c.subB.atlas A sA).baseStrata.level xA.val = ⟨sA, le_refl _⟩)
    (hlB : (c.subB.atlas B sB).baseStrata.level xB.val = ⟨sB, le_refl _⟩)
    (vA : ↥((c.ω.O A sA).fiber xA.val))
    (vB : ↥((c.ω.O B sB).fiber xB.val))
    (vT : ↥((c.ω.O T (prodStratum c.F.X d sA sB)).fiber (prodBase c d sA sB (xA, xB))))
    (hprod : IsProdValue c d sA sB xA.val xB.val (prodBase c d sA sB (xA, xB)) vA vB vT)
    (yA : (relV c.data A (le_refl sA)).X 0)
    (yB : (relV c.data B (le_refl sB)).X 0)
    (zA : ((virtualRel (closedA c.data A (le_refl sA)) c.R
      (c.data.units A sA)).obj (pointK xA)).cycles 0)
    (zB : ((virtualRel (closedA c.data B (le_refl sB)) c.R
      (c.data.units B sB)).obj (pointK xB)).cycles 0)
    (hzA : (((virtualRel (closedA c.data A (le_refl sA)) c.R (c.data.units A sA)).res
        (fullSupport _) (pointK xA) (Set.subset_univ _)).f 0).hom yA =
      (((virtualRel (closedA c.data A (le_refl sA)) c.R
        (c.data.units A sA)).obj (pointK xA)).iCycles 0).hom zA)
    (hzB : (((virtualRel (closedA c.data B (le_refl sB)) c.R (c.data.units B sB)).res
        (fullSupport _) (pointK xB) (Set.subset_univ _)).f 0).hom yB =
      (((virtualRel (closedA c.data B (le_refl sB)) c.R
        (c.data.units B sB)).obj (pointK xB)).iCycles 0).hom zB)
    (hvA : IsRelValueAt (closedA c.data A (le_refl sA)) c.R (c.data.units A sA) uA xA zA
      (intValueAt c A sA xA ((1 : c.R) ⊗ₜ[ℤ] vA)))
    (hvB : IsRelValueAt (closedA c.data B (le_refl sB)) c.R (c.data.units B sB) uB xB zB
      (intValueAt c B sB xB ((1 : c.R) ⊗ₜ[ℤ] vB))) :
    ∃ zT : ((virtualRel (closedA c.data T (le_refl (prodStratum c.F.X d sA sB))) c.R
        (c.data.units T (prodStratum c.F.X d sA sB))).obj
          (pointK (⟨prodBase c d sA sB (xA, xB), xTp⟩ :
            ↥(VA.closedStratum (c.subB.atlas T (prodStratum c.F.X d sA sB)).baseStrata
              ⟨prodStratum c.F.X d sA sB, le_refl _⟩)))).cycles 0,
      (((virtualRel (closedA c.data T (le_refl (prodStratum c.F.X d sA sB))) c.R
          (c.data.units T (prodStratum c.F.X d sA sB))).obj
            (pointK (⟨prodBase c d sA sB (xA, xB), xTp⟩ :
              ↥(VA.closedStratum (c.subB.atlas T (prodStratum c.F.X d sA sB)).baseStrata
                ⟨prodStratum c.F.X d sA sB, le_refl _⟩)))).iCycles 0).hom zT =
        (((virtualRel (closedA c.data T (le_refl (prodStratum c.F.X d sA sB))) c.R
            (c.data.units T (prodStratum c.F.X d sA sB))).res
            (fullSupport _) (pointK (⟨prodBase c d sA sB (xA, xB), xTp⟩ :
              ↥(VA.closedStratum (c.subB.atlas T (prodStratum c.F.X d sA sB)).baseStrata
                ⟨prodStratum c.F.X d sA sB, le_refl _⟩))) (Set.subset_univ _)).f 0).hom
          (((prodVirtual (c.prods d).input (le_refl sA) (le_refl sB)).f 0).hom
            (HA.tensorIn (relV c.data A (le_refl sA)) (relV c.data B (le_refl sB)) 0 0 0
              (add_zero 0) (yA ⊗ₜ[c.R] yB))) ∧
      IsRelValueAt (closedA c.data T (le_refl (prodStratum c.F.X d sA sB))) c.R
        (c.data.units T (prodStratum c.F.X d sA sB)) uT
        ⟨prodBase c d sA sB (xA, xB), xTp⟩ zT
        (intValueAt c T (prodStratum c.F.X d sA sB) ⟨prodBase c d sA sB (xA, xB), xTp⟩
          ((1 : c.R) ⊗ₜ[ℤ] (((prodSignValue A.vdim sB.codim : ℤˣ) : ℤ) • vT))) := by
  have hxA := notMem_boundary c A sA xA hlA
  have hxB := notMem_boundary c B sB xB hlB
  have uP : GA.NormalProductLaws ((c.prods d).input.atlas (le_refl sA) (le_refl sB)) c.R :=
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.normalProductLaws _ _ _
      ((c.prods d).input.atlas (le_refl sA) (le_refl sB)) c.R
  have key := prod_ref_value c d sA sB uA uB uP xA xB hxA hxB vA vB vT hprod yA yB zA zB hzA hzB
    hvA hvB ((prodSignValue A.vdim sB.codim : ℤˣ) : ℤ)
  have hface := prod_transport_face H c d sA sB uP uT xA xB xTp hxA hxB
    ((1 : c.R) ⊗ₜ[ℤ] (((prodSignValue A.vdim sB.codim : ℤˣ) : ℤ) • vT)) _ key
  have htr1 := hasRefValueAt_of_eq
    (closedA c.data T (le_refl (prodStratum c.F.X d sA sB)))
    (c.data.units T (prodStratum c.F.X d sA sB)) uT
    (c.Atl.atlas T (prodStratum c.F.X d sA sB)).atlas (c.ω.O T (prodStratum c.F.X d sA sB))
    (c.ω.isOrientation T (prodStratum c.F.X d sA sB))
    (Resolution.incIdx c.e T (prodStratum c.F.X d sA sB)) (mR c T (prodStratum c.F.X d sA sB))
    ⟨prodBase c d sA sB (xA, xB), xTp⟩ (prodBase c d sA sB (xA, xB))
    ((1 : c.R) ⊗ₜ[ℤ] (((prodSignValue A.vdim sB.codim : ℤˣ) : ℤ) • vT))
    (prod_face_eq_prodComponent c d sA sB _) hface
  have htr' := hasRefValueAt_of_eq
    (closedA c.data T (le_refl (prodStratum c.F.X d sA sB)))
    (c.data.units T (prodStratum c.F.X d sA sB)) uT
    (c.Atl.atlas T (prodStratum c.F.X d sA sB)).atlas (c.ω.O T (prodStratum c.F.X d sA sB))
    (c.ω.isOrientation T (prodStratum c.F.X d sA sB))
    (Resolution.incIdx c.e T (prodStratum c.F.X d sA sB)) (mR c T (prodStratum c.F.X d sA sB))
    ⟨prodBase c d sA sB (xA, xB), xTp⟩ (prodBase c d sA sB (xA, xB))
    ((1 : c.R) ⊗ₜ[ℤ] (((prodSignValue A.vdim sB.codim : ℤˣ) : ℤ) • vT))
    (prodVirtual_apply_eq c d sA sB yA yB).symm htr1
  obtain ⟨zT, h1, h2⟩ := htr'
  exact ⟨zT, h1, refValue_eq_intValueAt c T (prodStratum c.F.X d sA sB)
    ⟨prodBase c d sA sB (xA, xB), xTp⟩
    ((1 : c.R) ⊗ₜ[ℤ] (((prodSignValue A.vdim sB.codim : ℤˣ) : ℤ) • vT)) ▸ h2⟩

private theorem proved_of_transport_eq (H : FaceComponentValueStatement)
    (c : GeomContext) {T A B : FlowTriple c.P} (d : ProdDatum T A B)
    (sA : c.F.X.Strata A) (sB : c.F.X.Strata B)
    (uA : GA.NormalProductLaws (closedA c.data A (le_refl sA)) c.R)
    (uB : GA.NormalProductLaws (closedA c.data B (le_refl sB)) c.R)
    (uT : GA.NormalProductLaws (closedA c.data T (le_refl (prodStratum c.F.X d sA sB))) c.R)
    (xA : ↥(VA.closedStratum (c.subB.atlas A sA).baseStrata ⟨sA, le_refl _⟩))
    (xB : ↥(VA.closedStratum (c.subB.atlas B sB).baseStrata ⟨sB, le_refl _⟩))
    (hlA : (c.subB.atlas A sA).baseStrata.level xA.val = ⟨sA, le_refl _⟩)
    (hlB : (c.subB.atlas B sB).baseStrata.level xB.val = ⟨sB, le_refl _⟩)
    (vA : ↥((c.ω.O A sA).fiber xA.val))
    (vB : ↥((c.ω.O B sB).fiber xB.val))
    (yA : (relV c.data A (le_refl sA)).X 0)
    (yB : (relV c.data B (le_refl sB)).X 0)
    (zA : ((virtualRel (closedA c.data A (le_refl sA)) c.R
      (c.data.units A sA)).obj (pointK xA)).cycles 0)
    (zB : ((virtualRel (closedA c.data B (le_refl sB)) c.R
      (c.data.units B sB)).obj (pointK xB)).cycles 0)
    (hzA : (((virtualRel (closedA c.data A (le_refl sA)) c.R (c.data.units A sA)).res
        (fullSupport _) (pointK xA) (Set.subset_univ _)).f 0).hom yA =
      (((virtualRel (closedA c.data A (le_refl sA)) c.R
        (c.data.units A sA)).obj (pointK xA)).iCycles 0).hom zA)
    (hzB : (((virtualRel (closedA c.data B (le_refl sB)) c.R (c.data.units B sB)).res
        (fullSupport _) (pointK xB) (Set.subset_univ _)).f 0).hom yB =
      (((virtualRel (closedA c.data B (le_refl sB)) c.R
        (c.data.units B sB)).obj (pointK xB)).iCycles 0).hom zB)
    (hvA : IsRelValueAt (closedA c.data A (le_refl sA)) c.R (c.data.units A sA) uA xA zA
      (intValueAt c A sA xA ((1 : c.R) ⊗ₜ[ℤ] vA)))
    (hvB : IsRelValueAt (closedA c.data B (le_refl sB)) c.R (c.data.units B sB) uB xB zB
      (intValueAt c B sB xB ((1 : c.R) ⊗ₜ[ℤ] vB)))
    (xTp : prodBase c d sA sB (xA, xB) ∈
      VA.closedStratum (c.subB.atlas T (prodStratum c.F.X d sA sB)).baseStrata
        ⟨prodStratum c.F.X d sA sB, le_refl _⟩)
    {xT : ↥(VA.closedStratum (c.subB.atlas T (prodStratum c.F.X d sA sB)).baseStrata
      ⟨prodStratum c.F.X d sA sB, le_refl _⟩)} :
    (⟨prodBase c d sA sB (xA, xB), xTp⟩ :
      ↥(VA.closedStratum (c.subB.atlas T (prodStratum c.F.X d sA sB)).baseStrata
        ⟨prodStratum c.F.X d sA sB, le_refl _⟩)) = xT →
    ∀ (vT : ↥((c.ω.O T (prodStratum c.F.X d sA sB)).fiber xT.val)),
      IsProdValue c d sA sB xA.val xB.val xT.val vA vB vT →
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
  | rfl, vT, hprod =>
    proved_of_transport_base H c d sA sB uA uB uT xA xB xTp hlA hlB vA vB vT hprod yA yB
      zA zB hzA hzB hvA hvB

private theorem res_hom_congr {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]
    (V : HA.KComplex R X) {K₁ K₂ L : KSet X} (hK : K₁ = K₂)
    (h₁ : L.1 ⊆ K₁.1) (h₂ : L.1 ⊆ K₂.1)
    {x₁ : (V.obj K₁).X 0} {x₂ : (V.obj K₂).X 0} (hx : HEq x₁ x₂) :
    ((V.res K₁ L h₁).f 0).hom x₁ = ((V.res K₂ L h₂).f 0).hom x₂ := by
  subst hK
  cases hx
  rfl

set_option pp.explicit true in
theorem proved_of_transport (H : FaceComponentValueStatement) : CornerProdValueStatement :=
  fun c {_ _ _} d sA sB uA uB uT xA xB xT hlA hlB hxT vA vB vT hprod yA yB zA zB hzA hzB hvA hvB => by
    let hb : prodBase c d sA sB (xA, xB) = xT.val :=
      Subtype.ext ((prodBase_spec c d sA sB (xA, xB)).trans hxT.symm)
    obtain ⟨zT, h1, h2⟩ :=
      proved_of_transport_eq H c d sA sB uA uB uT xA xB hlA hlB vA vB yA yB zA zB hzA hzB hvA hvB
        (hb.symm ▸ xT.property) (Subtype.ext hb) vT hprod
    refine ⟨zT, ?_, ?_⟩
    · refine h1.trans (res_hom_congr _ (Subtype.ext rfl) _ _ ?_)
      with_reducible exact HEq.rfl
    · exact h2

theorem proved : CornerProdValueStatement :=
  proved_of_transport ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.TransportGeneral.proved

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

end
