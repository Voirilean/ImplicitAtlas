import Mathlib
import ImplicitAtlas.Specs.Full.GA.OrientationExistence
import ImplicitAtlas.Specs.Full.GA.RelativeExtension
import ImplicitAtlas.Specs.Full.GA.BoundaryRestriction
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.DirectStalk
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.ChartTransport
import ImplicitAtlas.Impl.Full.HA.GermFamily.Main
import ImplicitAtlas.Impl.Full.HA.AroundKernel.Main

/-!
# Pardon (4.4.2), Remark 4.4.1 · the boundary restriction as a map of sheaves

The boundary transport `τ` of VO02DTR (Pardon Def. 4.1.3, (A.6.3)) sends a section of `o_X`
over `U` to a family of germs of `o_{∂X}` on `i⁻¹U` which is locally represented
(`chartTransport`).  Since `o_{∂X}` is a sheaf, this family is the family of germs of a unique
section `ψ_U(a)` of `i_* o_{∂X}` over `U`; the assignment `a ↦ ψ_U(a)` is linear and natural in
`U`, hence a map of sheaves `ψ : o_X → i_* o_{∂X}`.  The stalk identification `σ` of VO02DST
(`directStalk`) identifies the stalk of `i_* o_{∂X}` at a boundary point with the stalk of
`o_{∂X}`, and on germs `σ_x ∘ ψ_x = τ_x`; hence `ψ_x` is bijective at boundary points, and the
chart formula of `chartTransport` reads as `BoundaryRestrictionEven`.  No surjectivity of the
maps on sections over an arbitrary open is claimed.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full.HA

noncomputable section
namespace ImplicitAtlas.Full.GA.Impl.BoundaryExact

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]

/-- Two sections of a sheaf with the same germs at every point coincide. -/
private theorem germ_ext' {F : OpenModule R X} (hF : OpenSheafCondition F) {U : Opens X}
    {a b : F.obj U}
    (e : ∀ x : U, openGerm F U x.val x.property a = openGerm F U x.val x.property b) : a = b := by
  apply (HA.Impl.GermFamily.germFamilyMap_bijective hF U).injective
  apply Subtype.ext
  funext x
  exact e x

/-- The map on around-stalks is computed on germs. -/
private theorem aroundStalkMap_germ {F G : OpenModule R X} (u : F.Hom G) (x : X) (V : Opens X)
    (hx : x ∈ V) (b : F.obj V) :
    ⇑(aroundStalkMap u {x}) (openGerm F V x hx b) = openGerm G V x hx (u.app (op V) b) :=
  ConcreteCategory.congr_hom (aroundStalkMap_ι u {x} (op ⟨V, Set.singleton_subset_iff.mpr hx⟩)) b

/-- **Pardon (4.4.2), Remark 4.4.1**: the boundary restriction as a map of sheaves
`o_X → i_* o_{∂X}`, with the stalk identification of `i_* o_{∂X}` and the chartwise
comparison of orientation lines, such that the restriction is even on charts and bijective
on the stalks at boundary points. -/
theorem boundaryArrow {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ}
    (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (O : OrientationSystem X R)
    (Obd : OrientationSystem ↥A.boundary R) (e : OrientationIdentification A R O)
    (he : CompatibleIdentification A R O e)
    (eb : OrientationIdentification (boundaryAtlas A h) R Obd)
    (heb : CompatibleIdentification (boundaryAtlas A h) R Obd eb) :
    ∃ (ψ : O.openModule.Hom (HA.directOpen (boundaryInclusion A) Obd.openModule))
      (σ : ∀ x : ↥A.boundary,
        HA.openStalk (HA.directOpen (boundaryInclusion A) Obd.openModule) x.val ≃ₗ[R]
          Obd.fiber x)
      (β : ∀ (I : Finset ι) (y' : (boundaryAtlas A h).Regular I),
        chartLine A I ⟨y'.val.val, y'.property⟩ R ≃ₗ[R] chartLine (boundaryAtlas A h) I y' R),
      BoundaryStalkId A Obd σ ∧ BoundaryRestrictionEven A h O Obd e eb ψ σ β ∧
      (∀ x : ↥A.boundary, Function.Bijective ⇑(HA.aroundStalkMap ψ {x.val})) := by
  obtain ⟨τ, β, hsec, hβ⟩ := chartTransport A h O Obd e he eb heb
  obtain ⟨σ, hσ⟩ := directStalk A Obd
  -- sections of `o_{∂X}` are identified with their locally represented families of germs
  let hglue : ∀ V : Opens ↥A.boundary,
      Obd.openModule.obj V ≃ₗ[R] ↥(germSections Obd.openModule V) :=
    fun V => LinearEquiv.ofBijective _ (HA.Impl.GermFamily.germFamilyMap_bijective Obd.sheaf V)
  have hglue_symm : ∀ (V : Opens ↥A.boundary) (s : ↥(germSections Obd.openModule V)),
      germFamilyMap Obd.openModule V ((hglue V).symm s) = s :=
    fun V s => (hglue V).apply_symm_apply s
  -- the transported germs form a locally represented family (VO02DTR)
  have hfam : ∀ (U : Opens X) (a : O.openModule.obj U),
      LocallyRepresented Obd.openModule (Opens.comap (boundaryInclusion A) U)
        (fun x : ↥(Opens.comap (boundaryInclusion A) U) =>
          τ x.val (openGerm O.openModule U x.val.val x.property a)) :=
    fun U a => hsec U a
  -- the transported family, as a linear map into the locally represented families
  let toFam : ∀ U : Opens X, O.openModule.obj U →ₗ[R]
      ↥(germSections Obd.openModule (Opens.comap (boundaryInclusion A) U)) :=
    fun U => LinearMap.codRestrict _ (LinearMap.pi fun x : ↥(Opens.comap (boundaryInclusion A) U) =>
      (τ x.val).toLinearMap ∘ₗ (openGerm O.openModule U x.val.val x.property).hom) (hfam U)
  -- the section of `i_* o_{∂X}` over `U` with these germs
  let sec : ∀ U : Opens X, O.openModule.obj U →ₗ[R]
      (HA.directOpen (boundaryInclusion A) Obd.openModule).obj U :=
    fun U => (hglue (Opens.comap (boundaryInclusion A) U)).symm.toLinearMap ∘ₗ toFam U
  have hsection_germ : ∀ (U : Opens X) (a : O.openModule.obj U) (x : ↥A.boundary) (hx : x.val ∈ U),
      openGerm Obd.openModule (Opens.comap (boundaryInclusion A) U) x hx (sec U a)
        = τ x (openGerm O.openModule U x.val hx a) := by
    intro U a x hx
    exact congrFun (congrArg Subtype.val (hglue_symm _ (toFam U a))) ⟨x, hx⟩
  -- the boundary restriction is natural in `U`
  obtain ⟨ψ, hψapp⟩ : ∃ ψ : O.openModule.Hom (HA.directOpen (boundaryInclusion A) Obd.openModule),
      ∀ (V : Opens X) (b : O.openModule.obj V), ⇑(ψ.app (op V)) b = sec V b :=
    ⟨{ app := fun U => ModuleCat.ofHom (sec U.unop)
       naturality := by
         intro U V i
         have h : V.unop ≤ U.unop := leOfHom i.unop
         apply ModuleCat.hom_ext
         apply LinearMap.ext
         intro a
         apply germ_ext' Obd.sheaf
         intro y
         have e1 := openGerm_res Obd.openModule
           (OrderHomClass.mono (Opens.comap (boundaryInclusion A)) h) y.val y.property
           (sec U.unop a)
         have e2 := hsection_germ U.unop a y (h y.property)
         have e4 := openGerm_res O.openModule h y.val y.property a
         have e3 := hsection_germ V.unop (O.openModule.res U.unop V.unop h a) y y.property
         exact (e3.trans (congrArg ⇑(τ y) e4)).trans (e1.trans e2).symm },
     fun V b => rfl⟩
  -- on stalks at a boundary point, `σ_x ∘ ψ_x = τ_x`
  have hgerm : ∀ (x : ↥A.boundary) (v : O.fiber x.val),
      ⇑(σ x) (⇑(aroundStalkMap ψ {x.val}) v) = ⇑(τ x) v := by
    intro x v
    obtain ⟨V, hV, b, hv⟩ := HA.Impl.AroundKernel.exists_rep (F := O.openModule) (S := {x.val}) v
    have hx : x.val ∈ V := Set.singleton_subset_iff.mp hV
    subst hv
    have h1 := aroundStalkMap_germ ψ x.val V hx b
    rw [hψapp] at h1
    have h2 := hσ x V hx (sec V b)
    have h3 := hsection_germ V b x hx
    exact (congrArg ⇑(σ x) h1).trans (h2.trans h3)
  refine ⟨ψ, σ, β, hσ, ?_, ?_⟩
  · intro x I y' hf hfb L
    rw [hgerm x ((e I x.val ⟨y'.val.val, y'.property⟩ hf).symm L)]
    exact hβ x I y' hf hfb L
  · intro x
    constructor
    · intro v w hvw
      apply (τ x).injective
      rw [← hgerm x v, ← hgerm x w, hvw]
    · intro u
      refine ⟨(τ x).symm ((σ x) u), ?_⟩
      have h1 := hgerm x ((τ x).symm ((σ x) u))
      rw [LinearEquiv.apply_symm_apply] at h1
      exact (σ x).injective h1

end ImplicitAtlas.Full.GA.Impl.BoundaryExact
end
