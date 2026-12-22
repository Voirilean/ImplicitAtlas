import ImplicitAtlas.Specs.Full.GA.RelativeExtension
import ImplicitAtlas.Impl.Full.HA.StalkKernel
import ImplicitAtlas.Impl.Full.HA.GermFamily.Main
import ImplicitAtlas.Impl.Full.HA.ExtensionCounit.Main
import ImplicitAtlas.Impl.Full.HA.ExtensionStalk.Main

/-! Pardon, Definition 4.1.3 and (4.4.2). Sections of the relative
orientation sheaf on opens and the first map on interior stalks. -/

open CategoryTheory TopologicalSpace Opposite
open ImplicitAtlas.Full.HA

noncomputable section
namespace ImplicitAtlas.Full.GA.Impl.BoundaryExact

variable {X Y R : Type} [TopologicalSpace X] [TopologicalSpace Y] [CommRing R]

/-- If a section vanishes locally off the image, its pullback has the
support condition required for extension by zero. -/
private theorem pullback_support (j : C(Y, X)) (F : OpenModule R X)
    (U : Opens X) (t : F.obj U)
    (ht : ∀ y ∈ U, y ∉ Set.range j →
      ∃ (V : Opens X) (_ : y ∈ V) (h : V ≤ U), F.res U V h t = 0) :
    zeroNearOutside j (inverseOpen j F) U
      (inverseOpenSection j F (Opens.comap j U) U (Set.image_preimage_subset j U.1) t) := by
  intro y hy ho
  obtain ⟨V, hyV, h, hz⟩ := ht y hy ho
  refine ⟨V, hyV, h, ?_⟩
  have hc : Opens.comap j V ≤ Opens.comap j U := fun _ hv => h hv
  have e :
      (directOpen j (inverseOpen j F)).res U V h
          (inverseOpenSection j F (Opens.comap j U) U (Set.image_preimage_subset j U.1) t) =
        inverseOpenSection j F (Opens.comap j V) V (Set.image_preimage_subset j V.1)
          (F.res U V h t) :=
    (ConcreteCategory.congr_hom
      (inverseOpenSection_res j F hc U (Set.image_preimage_subset j U.1)) t).trans
    (ConcreteCategory.congr_hom
      (inverseOpenSection_representative j F (Opens.comap j V) h
        (Set.image_preimage_subset j V.1)) t).symm
  rw [e, hz, map_zero]

/-- The first arrow of (4.4.2) identifies the relative sections and is
bijective on stalks away from the boundary. -/
theorem openSections {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ}
    (A : Atlas X ι d) (O : OrientationSystem X R) :
    ∃ φ : (relativeOpen A O).Hom O.openModule,
      RelativeOpenSections A O φ ∧
      (∀ x : X, x ∉ A.boundary → Function.Bijective ⇑(aroundStalkMap φ {x})) := by
  obtain ⟨φ, hφ⟩ := HA.Impl.ExtensionCounit.exists_counit
    (interiorInclusion_isOpenEmbedding A) O.sheaf
  refine ⟨φ, ⟨?_, ?_⟩, ?_⟩
  · intro U a
    refine ⟨isSection_germFamilyMap O U (φ.app (op U) a), ?_⟩
    intro x hx
    have ho : x.val ∉ Set.range (interiorInclusion A) := by
      rintro ⟨y, hy⟩
      exact y.property (show interiorInclusion A y ∈ A.boundary from hy.symm ▸ hx)
    exact (HA.Impl.StalkKernel.openGerm_eq_zero_iff O.openModule U x.val x.property
      (φ.app (op U) a)).mpr (((hφ U a _).mp rfl).2 x.val x.property ho)
  · intro U s hs
    obtain ⟨t, ht⟩ := (HA.Impl.GermFamily.germFamilyMap_bijective O.sheaf U).surjective
      ⟨s, hs.1⟩
    have hg (x : ↥U.1) : openGerm O.openModule U x.val x.property t = s x :=
      congrFun (congrArg Subtype.val ht) x
    have hv : ∀ y ∈ U, y ∉ Set.range (interiorInclusion A) →
        ∃ (V : Opens X) (_ : y ∈ V) (h : V ≤ U), O.openModule.res U V h t = 0 := by
      intro y hy ho
      have hb : y ∈ A.boundary := by
        by_contra h
        exact ho ⟨⟨y, h⟩, rfl⟩
      exact (HA.Impl.StalkKernel.openGerm_eq_zero_iff O.openModule U y hy t).mp
        ((hg ⟨y, hy⟩).trans (hs.2 ⟨y, hy⟩ hb))
    let a : (relativeOpen A O).obj U :=
      ⟨_, pullback_support (interiorInclusion A) O.openModule U t hv⟩
    have he := (hφ U a t).mpr ⟨rfl, hv⟩
    refine ⟨a, fun x => ?_⟩
    exact (congrArg (fun v => openGerm O.openModule U x.val x.property v) he).trans (hg x)
  · intro x hx
    exact HA.Impl.ExtensionStalk.stalk_bijective
      (interiorInclusion_isOpenEmbedding A) O.sheaf φ hφ ⟨⟨x, hx⟩, rfl⟩

end ImplicitAtlas.Full.GA.Impl.BoundaryExact
end
