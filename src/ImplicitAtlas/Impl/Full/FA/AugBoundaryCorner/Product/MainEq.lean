import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product.Defs
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Signs
import ImplicitAtlas.Specs.Full.FA.AugCornerTransport

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport
open ImplicitAtlas.Full.FA.AugBoundaryCornerProd
open scoped TensorProduct Classical

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 100000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

private theorem comp3_zsmul_apply_units {R : Type} [CommRing R]
    {C₁ C₂ C₃ C₄ : HA.ComplexOf R}
    (e1 : C₁ ⟶ C₂) (e2 : C₂ ⟶ C₃) (e3 : C₃ ⟶ C₄) (k : ℤˣ) (y : C₁.X 0) :
    (e3.f 0).hom ((k : ℤ) • (e2.f 0).hom ((e1.f 0).hom y)) =
      (((k : ℤ) • (e1 ≫ e2 ≫ e3)).f 0).hom y := by
  rcases Int.units_eq_one_or k with rfl | rfl
  · simp only [Units.val_one, one_zsmul, HomologicalComplex.comp_f, ModuleCat.hom_comp,
      LinearMap.comp_apply]
  · simp only [Units.val_neg, Units.val_one, neg_zsmul, one_zsmul, map_neg,
      HomologicalComplex.neg_f_apply, ModuleCat.hom_neg, LinearMap.neg_apply,
      HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]

private theorem prodComponent_zsmul_apply_any
    {R : Type} [CommRing R]
    {X₁ X₂ Y ι κ μ : Type}
    [TopologicalSpace X₁] [CompactSpace X₁] [T2Space X₁]
    [TopologicalSpace X₂] [CompactSpace X₂] [T2Space X₂]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
    [DecidableEq μ] [Fintype μ]
    {d e f : ℤ}
    (PA : GA.Atlas X₁ ι d) (PB : GA.Atlas X₂ κ e)
    (P : GA.Atlas (X₁ × X₂) (ι ⊕ κ) (d + e))
    (hA : GA.UnitsAt PA.lab R) (hB : GA.UnitsAt PB.lab R) (hP : GA.UnitsAt P.lab R)
    (ext : RelativeExteriorProduct PA PB P hA hB hP)
    (Q : GA.Atlas Y μ f) (hQ : GA.UnitsAt Q.lab R)
    (S : Set μ) [Fintype ↥S] (hS : GA.RestrictionValid Q S)
    (hQS : GA.UnitsAt (Q.restrict S hS).lab R)
    (φ : AtlasMap P (Q.restrict S hS))
    (z : (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset μ)).X 0)
    (hz : ((vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset μ)).d 0 1).hom z = 0)
    (k : ℤˣ)
    (y : (HA.tensorCx ((virtualRel PA R hA).obj (fullSupport X₁))
      ((virtualRel PB R hB).obj (fullSupport X₂))).X 0) :
    ((faceComponent P Q hP hQ S hS hQS φ z hz).f 0).hom
      ((k : ℤ) • ((eqToHom (congrArg (virtualRel P R hP).obj productSupport_fullSupport)).f 0).hom
        ((ext.rel (fullSupport X₁) (fullSupport X₂)).f 0 |>.hom y)) =
    ((((k : ℤ) • prodComponent PA PB P hA hB hP ext Q hQ S hS hQS φ z hz).f 0).hom y) := by
  have hdef : prodComponent PA PB P hA hB hP ext Q hQ S hS hQS φ z hz =
      ext.rel (fullSupport X₁) (fullSupport X₂) ≫
      eqToHom (congrArg (virtualRel P R hP).obj productSupport_fullSupport) ≫
      faceComponent P Q hP hQ S hS hQS φ z hz := rfl
  rw [hdef]
  generalize ext.rel (fullSupport X₁) (fullSupport X₂) = e1
  generalize eqToHom (congrArg (virtualRel P R hP).obj productSupport_fullSupport) = e2
  generalize faceComponent P Q hP hQ S hS hQS φ z hz = e3
  exact comp3_zsmul_apply_units e1 e2 e3 k y

theorem prod_face_eq_prodComponent (c : GeomContext) {T A B : FlowTriple c.P}
    (d : ProdDatum T A B) (sA : c.F.X.Strata A) (sB : c.F.X.Strata B)
    (y : (HA.tensorCx
      ((virtualRel (closedA c.data A (le_refl sA)) c.R (c.data.units A sA)).obj (fullSupport _))
      ((virtualRel (closedA c.data B (le_refl sB)) c.R (c.data.units B sB)).obj
        (fullSupport _))).X 0) :
    ((faceComponent ((c.prods d).input.atlas (le_refl sA) (le_refl sB))
      (closedA c.data T (le_refl (prodStratum c.F.X d sA sB)))
      ((c.prods d).input.units (le_refl sA) (le_refl sB))
      (c.data.units T (prodStratum c.F.X d sA sB))
      (Set.range (prodIdx c.subB.index d sA sB))
      ((c.prods d).input.valid (le_refl sA) (le_refl sB))
      (fun a => c.data.units T (prodStratum c.F.X d sA sB) a.val)
      ((c.prods d).input.ident (le_refl sA) (le_refl sB))
      ((c.prods d).input.cycle sA sB).val
      ((c.prods d).input.cycle sA sB).closed).f 0).hom
      (((prodSignValue A.vdim sB.codim : ℤˣ) : ℤ) •
        ((eqToHom (congrArg (virtualRel ((c.prods d).input.atlas (le_refl sA) (le_refl sB)) c.R
          ((c.prods d).input.units (le_refl sA) (le_refl sB))).obj
            productSupport_fullSupport)).f 0).hom
          ((((c.prods d).input.exterior (le_refl sA) (le_refl sB)).rel (fullSupport _)
            (fullSupport _)).f 0 |>.hom y)) =
    (((((prodSignValue A.vdim sB.codim : ℤˣ) : ℤ) •
      prodComponent (closedA c.data A (le_refl sA)) (closedA c.data B (le_refl sB))
        ((c.prods d).input.atlas (le_refl sA) (le_refl sB))
        (c.data.units A sA) (c.data.units B sB)
        ((c.prods d).input.units (le_refl sA) (le_refl sB))
        ((c.prods d).input.exterior (le_refl sA) (le_refl sB))
        (closedA c.data T (le_refl (prodStratum c.F.X d sA sB)))
        (c.data.units T (prodStratum c.F.X d sA sB))
        (Set.range (prodIdx c.subB.index d sA sB))
        ((c.prods d).input.valid (le_refl sA) (le_refl sB))
        (fun a => c.data.units T (prodStratum c.F.X d sA sB) a.val)
        ((c.prods d).input.ident (le_refl sA) (le_refl sB))
        ((c.prods d).input.cycle sA sB).val
        ((c.prods d).input.cycle sA sB).closed).f 0).hom y) :=
  prodComponent_zsmul_apply_any
    (closedA c.data A (le_refl sA))
    (closedA c.data B (le_refl sB))
    ((c.prods d).input.atlas (le_refl sA) (le_refl sB))
    (c.data.units A sA)
    (c.data.units B sB)
    ((c.prods d).input.units (le_refl sA) (le_refl sB))
    ((c.prods d).input.exterior (le_refl sA) (le_refl sB))
    (closedA c.data T (le_refl (prodStratum c.F.X d sA sB)))
    (c.data.units T (prodStratum c.F.X d sA sB))
    (Set.range (prodIdx c.subB.index d sA sB))
    ((c.prods d).input.valid (le_refl sA) (le_refl sB))
    (fun a => c.data.units T (prodStratum c.F.X d sA sB) a.val)
    ((c.prods d).input.ident (le_refl sA) (le_refl sB))
    ((c.prods d).input.cycle sA sB).val
    ((c.prods d).input.cycle sA sB).closed
    (prodSignValue A.vdim sB.codim)
    y

theorem hasRefValueAt_of_eq {X Z ι ν : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    [DecidableEq ι] [Fintype ι] [DecidableEq ν]
    {d e : ℤ} {R : Type} [CommRing R]
    (A : GA.Atlas X ι d) (hA : GA.UnitsAt A.lab R) (u : GA.NormalProductLaws A R)
    (pA : GA.Atlas Z ν e) (O : GA.OrientationSystem Z ℤ)
    (eA : GA.OrientationIdentification pA ℤ O) (fA : ι → ν)
    (mA : ∀ I : Finset ι, C(A.charts.space I, pA.charts.space (I.image fA)))
    (x : X) (p : Z) (s : R ⊗[ℤ] ↥(O.fiber p))
    {y₁ y₂ : ((virtualRel A R hA).obj (fullSupport X)).X 0}
    (hy : y₁ = y₂)
    (h : HasRefValueAt A R hA u pA O eA fA mA x p s y₁) :
    HasRefValueAt A R hA u pA O eA fA mA x p s y₂ :=
  hy ▸ h

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

end
