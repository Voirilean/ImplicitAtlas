import ImplicitAtlas.Impl.Full.GA.BoundaryRestriction

/-!
Pardon (A.6.3), (4.4.2). Keep the *specific* comparison of local homology
lines, not just the existence of an isomorphism of free modules. A family
of fibre maps comes from at most one morphism and must carry sections to
sections. This is where the section clause of VO02DTRS is used.
-/
open CategoryTheory TopologicalSpace Opposite
open ImplicitAtlas.Full.HA

noncomputable section
namespace ImplicitAtlas.Full.GA.Impl.RelativeVirtualOrientation

variable {X Y R : Type} [TopologicalSpace X] [TopologicalSpace Y] [CommRing R]
  (i : C(Y, X)) (O : OrientationSystem X R) (P : OrientationSystem Y R)
  (τ : ∀ y : Y, O.fiber (i y) ≃ₗ[R] P.fiber y)

/-- The germwise equation determining the restriction. -/
def Realizes (ψ : O.openModule.Hom (directOpen i P.openModule)) : Prop :=
  ∀ (U : Opens X) (a : O.openModule.obj U) (y : Y) (hy : i y ∈ U),
    openGerm P.openModule (Opens.comap i U) y hy (ψ.app (op U) a) =
      τ y (openGerm O.openModule U (i y) hy a)

private theorem sep {V : Opens Y} {u v : P.openModule.obj V}
    (e : ∀ y : ↥V, openGerm P.openModule V y.val y.property u =
      openGerm P.openModule V y.val y.property v) : u = v :=
  (HA.Impl.GermFamily.germFamilyMap_bijective P.sheaf V).injective
    (Subtype.ext (funext e))

/-- Reconstruct a unique restriction from a fibrewise comparison preserving sections. -/
theorem glue (hs : ∀ (U : Opens X) (a : O.openModule.obj U),
    IsSection P (i ⁻¹' U.1) (fun y => τ y.val (openGerm O.openModule U (i y.val) y.property a))) :
    ∃! ψ : O.openModule.Hom (directOpen i P.openModule), Realizes i O P τ ψ := by
  let glueV (V : Opens Y) := LinearEquiv.ofBijective _
    (HA.Impl.GermFamily.germFamilyMap_bijective P.sheaf V)
  let germs (U : Opens X) : O.openModule.obj U →ₗ[R]
      ↥(germSections P.openModule (Opens.comap i U)) :=
    LinearMap.codRestrict _ (LinearMap.pi fun y : ↥(Opens.comap i U) =>
      (τ y.val).toLinearMap ∘ₗ (openGerm O.openModule U (i y.val) y.property).hom) (hs U)
  let f (U : Opens X) := (glueV (Opens.comap i U)).symm.toLinearMap ∘ₗ germs U
  have hf (U : Opens X) (a : O.openModule.obj U) (y : Y) (hy : i y ∈ U) :
      openGerm P.openModule (Opens.comap i U) y hy (f U a) =
        τ y (openGerm O.openModule U (i y) hy a) :=
    congrFun (congrArg Subtype.val ((glueV (Opens.comap i U)).apply_symm_apply
      (germs U a))) ⟨y, hy⟩
  let ψ : O.openModule.Hom (directOpen i P.openModule) :=
    { app := fun U => ModuleCat.ofHom (f U.unop)
      naturality := by
        intro U V j
        have hv : V.unop ≤ U.unop := leOfHom j.unop
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        apply sep P (V := Opens.comap i V.unop)
        intro y
        have e1 := openGerm_res P.openModule (OrderHomClass.mono (Opens.comap i) hv)
          y.val y.property (f U.unop a)
        have e2 := openGerm_res O.openModule hv (i y.val) y.property a
        exact ((hf V.unop (O.openModule.res U.unop V.unop hv a) y.val y.property).trans
          (congrArg (τ y.val) e2)).trans
            (e1.trans (hf U.unop a y.val (hv y.property))).symm }
  refine ⟨ψ, hf, ?_⟩
  intro χ hχ
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply sep P (V := Opens.comap i U.unop)
  intro y
  exact (hχ U.unop a y.val y.property).trans (hf U.unop a y.val y.property).symm

end ImplicitAtlas.Full.GA.Impl.RelativeVirtualOrientation
end
