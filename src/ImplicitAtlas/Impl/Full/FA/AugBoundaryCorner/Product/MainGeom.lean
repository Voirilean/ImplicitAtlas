import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product.Final

/-!
# Geometric helper lemmas for `Product/Main.lean`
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
set_option maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

theorem prod_hfoot (c : GeomContext) {T A B : FlowTriple c.P}
    (d : ProdDatum T A B) (sA : c.F.X.Strata A) (sB : c.F.X.Strata B)
    (xA : ↥(VA.closedStratum (c.subB.atlas A sA).baseStrata ⟨sA, le_refl _⟩))
    (xB : ↥(VA.closedStratum (c.subB.atlas B sB).baseStrata ⟨sB, le_refl _⟩))
    (hxA : xA ∉ (closedA c.data A (le_refl sA)).boundary)
    (hxB : xB ∉ (closedA c.data B (le_refl sB)).boundary) :
    ∃ (I : Finset _) (y : ((c.prods d).input.atlas (le_refl sA) (le_refl sB)).Regular I)
      (_ : GA.Foot ((c.prods d).input.atlas (le_refl sA) (le_refl sB)).transitions ∅ I y.val
        (((c.prods d).input.atlas (le_refl sA) (le_refl sB)).base (xA, xB))),
      y.val ∉ ((c.prods d).input.atlas (le_refl sA) (le_refl sB)).charts.bd I := by
  obtain ⟨IA, yA0, hrA, pfA⟩ := (closedA c.data A (le_refl sA)).covering xA
  obtain ⟨IB, yB0, hrB, pfB⟩ := (closedA c.data B (le_refl sB)).covering xB
  have hyA : yA0 ∉ (closedA c.data A (le_refl sA)).charts.bd IA := fun hy =>
    hxA (((closedA c.data A (le_refl sA)).compatible.2.2.2.2.2.2 ∅ IA yA0 _ pfA).1 hy)
  have hyB : yB0 ∉ (closedA c.data B (le_refl sB)).charts.bd IB := fun hy =>
    hxB (((closedA c.data B (le_refl sB)).compatible.2.2.2.2.2.2 ∅ IB yB0 _ pfB).1 hy)
  have hcP := ((c.prods d).input.exterior (le_refl sA) (le_refl sB)).isProduct
  let y0 := regProd hcP IA IB (⟨yA0, hrA⟩, ⟨yB0, hrB⟩)
  have hy0v : ((c.prods d).input.exterior (le_refl sA) (le_refl sB)).chart IA IB y0.val =
      (yA0, yB0) :=
    (((c.prods d).input.exterior (le_refl sA) (le_refl sB)).chart IA IB).apply_symm_apply _
  refine ⟨productIndex IA IB, y0, ?_, ?_⟩
  · have key := (hcP.foot ∅ ∅ IA IB y0.val
      (cast (congrArg ((c.prods d).input.atlas (le_refl sA) (le_refl sB)).charts.space
        productIndex_empty.symm)
        (((c.prods d).input.atlas (le_refl sA) (le_refl sB)).base (xA, xB)))).2 (by
      have e1 := hcP.base (xA, xB)
      rw [e1, hy0v]
      exact ⟨pfA, pfB⟩)
    exact foot_cast ((c.prods d).input.atlas (le_refl sA) (le_refl sB)) productIndex_empty
      (cast_heq _ _) key
  · intro h
    rw [hcP.bd IA IB y0.val, hy0v] at h
    exact h.elim hyA hyB

theorem prod_hbase (c : GeomContext) {T A B : FlowTriple c.P}
    (d : ProdDatum T A B) (sA : c.F.X.Strata A) (sB : c.F.X.Strata B)
    (xA : ↥(VA.closedStratum (c.subB.atlas A sA).baseStrata ⟨sA, le_refl _⟩))
    (xB : ↥(VA.closedStratum (c.subB.atlas B sB).baseStrata ⟨sB, le_refl _⟩))
    (xTp : prodBase c d sA sB (xA, xB) ∈
      VA.closedStratum (c.subB.atlas T (prodStratum c.F.X d sA sB)).baseStrata
        ⟨prodStratum c.F.X d sA sB, le_refl _⟩) :
    ∀ h : ∀ a, a ∈ (∅ : Finset _) ↔
        ((c.prods d).input.ident (le_refl sA) (le_refl sB)).idx a ∈ (∅ : Finset _),
      HEq (((c.prods d).input.ident (le_refl sA) (le_refl sB)).chart ∅ ∅ h
          (((c.prods d).input.atlas (le_refl sA) (le_refl sB)).base (xA, xB)))
        ((closedA c.data T (le_refl (prodStratum c.F.X d sA sB))).base
          ⟨prodBase c d sA sB (xA, xB), xTp⟩) := by
  intro h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, bP⟩ := id (prodM_isRestriction c d sA sB)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, bQ⟩ :=
    id (stratumRef_isRestriction c T (prodStratum c.F.X d sA sB))
  have h1 := bP (xA, xB) (prodBase c d sA sB (xA, xB)) rfl
  have h2 := bQ ⟨prodBase c d sA sB (xA, xB), xTp⟩ (prodBase c d sA sB (xA, xB)) rfl
  have h3 := prodM_ident c d sA sB ∅ ∅ h
    (((c.prods d).input.atlas (le_refl sA) (le_refl sB)).base (xA, xB))
  have inj : ∀ (K : Finset _) (_ : K = ∅)
      (a : (closedA c.data T (le_refl (prodStratum c.F.X d sA sB))).charts.space K)
      (b : (closedA c.data T (le_refl (prodStratum c.F.X d sA sB))).charts.space ∅),
      HEq (stratumRef c T (prodStratum c.F.X d sA sB) K a)
        (stratumRef c T (prodStratum c.F.X d sA sB) ∅ b) → HEq a b := by
    intro K e a b hab
    subst e
    exact heq_of_eq ((stratumRef c T (prodStratum c.F.X d sA sB) ∅).injective (eq_of_heq hab))
  exact inj _ (by simp [GA.upSet]) _ _ (h3.symm.trans (h1.trans h2.symm))

theorem prodVirtual_eq_zsmul_prodComponent (c : GeomContext) {T A B : FlowTriple c.P}
    (d : ProdDatum T A B) (sA : c.F.X.Strata A) (sB : c.F.X.Strata B) :
    prodVirtual (c.prods d).input (le_refl sA) (le_refl sB) =
      ((prodSignValue A.vdim sB.codim : ℤˣ) : ℤ) •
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
          ((c.prods d).input.cycle sA sB).closed := by
  unfold prodVirtual ProductInput.sign
  refine congrArg (((prodSignValue A.vdim sB.codim : ℤˣ) : ℤ) • ·) ?_
  convert rfl

theorem prodVirtual_apply_eq (c : GeomContext) {T A B : FlowTriple c.P}
    (d : ProdDatum T A B) (sA : c.F.X.Strata A) (sB : c.F.X.Strata B)
    (yA : (relV c.data A (le_refl sA)).X 0) (yB : (relV c.data B (le_refl sB)).X 0) :
    (((prodVirtual (c.prods d).input (le_refl sA) (le_refl sB)).f 0).hom
      (HA.tensorIn (relV c.data A (le_refl sA)) (relV c.data B (le_refl sB)) 0 0 0
        (add_zero 0) (yA ⊗ₜ[c.R] yB))) =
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
        ((c.prods d).input.cycle sA sB).closed).f 0).hom
      (HA.tensorIn
        ((virtualRel (closedA c.data A (le_refl sA)) c.R (c.data.units A sA)).obj (fullSupport _))
        ((virtualRel (closedA c.data B (le_refl sB)) c.R (c.data.units B sB)).obj (fullSupport _))
        0 0 0 (add_zero 0) (yA ⊗ₜ[c.R] yB))) := by
  rw [prodVirtual_eq_zsmul_prodComponent]
  dsimp only [relV]

theorem refValue_eq_intValueAt (c : GeomContext) (t : FlowTriple c.P)
    (s : c.F.X.Strata t)
    (x : ↥(VA.closedStratum (c.subB.atlas t s).baseStrata ⟨s, le_refl _⟩))
    (sx : c.R ⊗[ℤ] ↥((c.ω.O t s).fiber x.val)) :
    (fun I y (_ : GA.Foot (closedA c.data t (le_refl s)).transitions ∅ I y.val
        ((closedA c.data t (le_refl s)).base x)) hy w l =>
      RefValue (closedA c.data t (le_refl s)) c.R (c.Atl.atlas t s).atlas (c.ω.O t s)
        (c.ω.isOrientation t s) (Resolution.incIdx c.e t s) (mR c t s) x.val sx I y hy w l) =
    intValueAt c t s x sx := rfl

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

end
