import ImplicitAtlas.Specs.Full.EQ.LocalizationStatement
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Regression

/-!
# Regression lemmas for the MF pinning data

* `isPinnedFace_unique`: a face map satisfying `ResolutionPinning.IsPinnedFace` is unique, so
  replacing it by its double (or by zero) violates the pinning.
* `pointC_ne_zero` / `augmentedPush_pointC_ne_zero`: on the point MF-set the canonical
  pushforward of the constant generator is nonzero, hence the zero face map does not satisfy
  the pinned formula.
* Degenerate cases: the pinning fields are vacuous when the stratum poset is empty
  (`isZero_totalDiagram_of_isEmpty`), the boundary/top cases keep the two branches of the
  `if` in `bdTermIso`, and `not_topPair_of_not_topPair` shows that a nontrivial stratum
  transition stays away from the top pair on the source.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.EQ.MFPinning

open CategoryTheory
open ImplicitAtlas.Full
open ImplicitAtlas.Full.EQ
open ImplicitAtlas.Full.EQ.MFChainOps

/-- `IsPinnedFace` determines the face morphism uniquely through the identifications `e`. -/
theorem isPinnedFace_unique {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z}
    {R : Type} [CommRing R] {W : FA.FModule (FA.SuperComplex R) P}
    {K : FA.FlowTriple P → HA.ComplexOf R} {e : ∀ t, W.obj t ≅ K t}
    {T X : FA.FlowTriple P} (d : FA.FaceDatum T X) (f g : K X ⟶ K T)
    (hf : FA.ResolutionPinning.IsPinnedFace W e d f)
    (hg : FA.ResolutionPinning.IsPinnedFace W e d g) : f = g := by
  have h : (e X).hom ≫ f = (e X).hom ≫ g := hf.symm.trans hg
  exact (cancel_epi (e X).hom).mp h

/-- The zero morphism is not pinned when the canonical face morphism is nonzero. -/
theorem zero_not_isPinnedFace {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z}
    {R : Type} [CommRing R] {W : FA.FModule (FA.SuperComplex R) P}
    {K : FA.FlowTriple P → HA.ComplexOf R} {e : ∀ t, W.obj t ≅ K t}
    {T X : FA.FlowTriple P} (d : FA.FaceDatum T X) (f : K X ⟶ K T)
    (hf : FA.ResolutionPinning.IsPinnedFace W e d f) (hne : f ≠ 0) :
    ¬ FA.ResolutionPinning.IsPinnedFace W e d 0 := by
  intro h0
  exact hne (isPinnedFace_unique d f 0 hf h0)

/-- If `2 • x = x` in an additive group then `x = 0`. -/
theorem eq_zero_of_two_smul_eq_self {M : Type*} [AddCommGroup M] {x : M}
    (h : (2 : ℤ) • x = x) : x = 0 := by
  rw [two_zsmul] at h
  exact add_left_cancel (show x + x = x + 0 by simpa using h)

/-- Doubling a nonzero pinned face morphism does not satisfy the pinning, since the doubled
morphism would have to equal the original one. -/
theorem two_smul_not_isPinnedFace {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z}
    {R : Type} [CommRing R] {W : FA.FModule (FA.SuperComplex R) P}
    {K : FA.FlowTriple P → HA.ComplexOf R} {e : ∀ t, W.obj t ≅ K t}
    {T X : FA.FlowTriple P} (d : FA.FaceDatum T X) (f : K X ⟶ K T)
    (hf : FA.ResolutionPinning.IsPinnedFace W e d f) :
    FA.ResolutionPinning.IsPinnedFace W e d ((2 : ℤ) • f) → f = 0 := by
  intro h2
  have hEq : (2 : ℤ) • f = f := isPinnedFace_unique d ((2 : ℤ) • f) f h2 hf
  -- morphisms of complexes form an additive group degreewise
  ext q : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx : ((2 : ℤ) • f).f q x = (f.f q) x := by
    simpa using congrArg (fun m => m.f q x) hEq
  exact eq_zero_of_two_smul_eq_self (M := ↥((K T).X q)) (by simpa using hx)

/-- Point-example regression: the canonical pushforward of `pointC` along a face morphism of
the point MF-set is nonzero. -/
theorem point_face_canonical_ne_zero {A X X' : Type} [TopologicalSpace X]
    [TopologicalSpace X'] (x₀ : X) (τ : C(X, X')) :
    augmentedPush MFChainOps.pointMF MFChainOps.pointMF A X X'
      (FaceIndex.Hom.id MFChainOps.pointMF.toFaceIndex) τ 0
      (MFChainOps.pointC (A := A) x₀) ≠ 0 :=
  MFChainOps.augmentedPush_pointC_ne_zero x₀ τ

end ImplicitAtlas.Impl.Full.EQ.MFPinning
end
