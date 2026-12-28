import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product.Final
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

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 8000000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

theorem proved_of_transport (H : FaceComponentValueStatement) : CornerProdValueStatement := by
  intro c T A B d sA sB uA uB uT xA xB xT hlA hlB hxT vA vB vT hprod yA yB zA zB hzA hzB hvA hvB
  have hb : prodBase c d sA sB (xA, xB) = xT.val :=
    Subtype.ext ((prodBase_spec c d sA sB (xA, xB)).trans hxT.symm)
  obtain ⟨xTv, xTp⟩ := xT
  dsimp only at hb vT hprod ⊢
  subst hb
  have hxA := notMem_boundary c A sA xA hlA
  have hxB := notMem_boundary c B sB xB hlB
  let uP := ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.normalProductLaws _ _ _
    ((c.prods d).input.atlas (le_refl sA) (le_refl sB)) c.R
  have key := prod_ref_value c d sA sB uA uB uP xA xB hxA hxB vA vB vT hprod yA yB zA zB hzA hzB
    hvA hvB ((prodSignValue A.vdim sB.codim : ℤˣ) : ℤ)
  -- an interior chart of the product
  have hfoot : ∃ (I : Finset _) (y : ((c.prods d).input.atlas (le_refl sA) (le_refl sB)).Regular I)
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
  have hbase : ∀ h : ∀ a, a ∈ (∅ : Finset _) ↔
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
  obtain ⟨I0, y0, p0, hy0⟩ := hfoot
  obtain ⟨zT, h1, h2⟩ := H c.R ((c.prods d).input.atlas (le_refl sA) (le_refl sB))
    (closedA c.data T (le_refl (prodStratum c.F.X d sA sB)))
    ((c.prods d).input.units (le_refl sA) (le_refl sB))
    (c.data.units T (prodStratum c.F.X d sA sB))
    (Set.range (prodIdx c.subB.index d sA sB)) ((c.prods d).input.valid (le_refl sA) (le_refl sB))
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
    (xA, xB) ⟨prodBase c d sA sB (xA, xB), xTp⟩ hbase
    ((1 : c.R) ⊗ₜ[ℤ] (((prodSignValue A.vdim sB.codim : ℤˣ) : ℤ) • vT))
    ((1 : c.R) ⊗ₜ[ℤ] (((prodSignValue A.vdim sB.codim : ℤˣ) : ℤ) • vT))
    ⟨I0, y0, p0, hy0, fun _ _ => Iff.rfl⟩ uP uT _ key
  refine ⟨zT, h1.trans (congrArg _ ?_), h2⟩
  refine Eq.trans (map_zsmul _ _ _) ?_
  rfl

theorem proved : CornerProdValueStatement :=
  proved_of_transport ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.TransportGeneral.proved

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

end
