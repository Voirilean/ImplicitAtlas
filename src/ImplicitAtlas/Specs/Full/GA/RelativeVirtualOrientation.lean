import ImplicitAtlas.Impl.Full.GA.RelativeVirtualOrientation.Transport

/-!
# Pardon Definitions 4.1.2–3, (4.4.2) and Remark 4.4.1

The chosen restriction is pinned down by the local homology map of the
boundary chart, including compatibility with the sheaf topology. Both
orientation systems and their comparisons are explicit arguments, so
constructing the map does not discharge the separate existence statements
`OrientationExists` and `BoundaryOrientationExists` re-exported here.
-/
open CategoryTheory TopologicalSpace Opposite
open ImplicitAtlas.Full.HA

noncomputable section
namespace ImplicitAtlas.Full.GA
open Impl.BoundaryExact Impl.RelativeVirtualOrientation

variable {X R : Type} [TopologicalSpace X] [CommRing R]
  {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ}
  (A : Atlas X ι d) (h : BoundaryRestrictionValid A)
  (O : OrientationSystem X R) (Obd : OrientationSystem ↥A.boundary R)
  (e : OrientationIdentification A R O) (he : CompatibleIdentification A R O e)
  (eb : OrientationIdentification (boundaryAtlas A h) R Obd)
  (heb : CompatibleIdentification (boundaryAtlas A h) R Obd eb)

/-- First arrow of (4.4.2). Fix the actual counit, so in the interior
pulling back the result recovers the original section, not just its span. -/
def relativeInclusion : (relativeOpen A O).Hom O.openModule :=
  (HA.Impl.ExtensionCounit.exists_counit (interiorInclusion_isOpenEmbedding A) O.sheaf).choose

theorem relativeInclusion_iff (U : Opens X) (a : (relativeOpen A O).obj U)
    (t : O.openModule.obj U) :
    (relativeInclusion A O).app (op U) a = t ↔
      inverseOpenSection (interiorInclusion A) O.openModule
        (Opens.comap (interiorInclusion A) U) U (Set.image_preimage_subset _ U.1) t = a.val ∧
      ∀ y ∈ U, y ∉ Set.range (interiorInclusion A) →
        ∃ (V : Opens X) (_ : y ∈ V) (h : V ≤ U), O.openModule.res U V h t = 0 :=
  (HA.Impl.ExtensionCounit.exists_counit (interiorInclusion_isOpenEmbedding A) O.sheaf).choose_spec U a t

theorem relativeInclusion_interior (x : X) (hx : x ∉ A.boundary) :
    Function.Bijective ⇑(aroundStalkMap (relativeInclusion A O) {x}) :=
  HA.Impl.ExtensionStalk.stalk_bijective (interiorInclusion_isOpenEmbedding A)
    O.sheaf (relativeInclusion A O) (relativeInclusion_iff A O) ⟨⟨x, hx⟩, rfl⟩

theorem relativeInclusion_open : RelativeOpenSections A O (relativeInclusion A O) := by
  constructor
  · intro U a
    refine ⟨isSection_germFamilyMap O U _, ?_⟩
    intro x hx
    have ho : x.val ∉ Set.range (interiorInclusion A) := by
      rintro ⟨y, hy⟩
      exact y.property (show interiorInclusion A y ∈ A.boundary from hy.symm ▸ hx)
    exact (HA.Impl.StalkKernel.openGerm_eq_zero_iff O.openModule U x.val x.property _).mpr
      (((relativeInclusion_iff A O U a _).mp rfl).2 x.val x.property ho)
  · intro U s hs
    obtain ⟨t, ht⟩ := (HA.Impl.GermFamily.germFamilyMap_bijective O.sheaf U).surjective ⟨s, hs.1⟩
    have hg (x : ↥U.1) : openGerm O.openModule U x.val x.property t = s x :=
      congrFun (congrArg Subtype.val ht) x
    let j := interiorInclusion A
    have hv : ∀ y ∈ U, y ∉ Set.range j →
        ∃ (V : Opens X) (_ : y ∈ V) (h : V ≤ U), O.openModule.res U V h t = 0 := by
      intro y hy ho
      have hb : y ∈ A.boundary := Classical.byContradiction fun hn => ho ⟨⟨y, hn⟩, rfl⟩
      exact (HA.Impl.StalkKernel.openGerm_eq_zero_iff O.openModule U y hy t).mp
        ((hg ⟨y, hy⟩).trans (hs.2 ⟨y, hy⟩ hb))
    let b := inverseOpenSection j O.openModule (Opens.comap j U) U (Set.image_preimage_subset j U.1) t
    have hb : zeroNearOutside j (inverseOpen j O.openModule) U b := by
      intro y hy ho
      obtain ⟨V, hyV, h, hz⟩ := hv y hy ho
      have hc : Opens.comap j V ≤ Opens.comap j U := fun _ hV => h hV
      have eq : (directOpen j (inverseOpen j O.openModule)).res U V h b =
          inverseOpenSection j O.openModule (Opens.comap j V) V (Set.image_preimage_subset j V.1)
            (O.openModule.res U V h t) :=
        (ConcreteCategory.congr_hom
          (inverseOpenSection_res j O.openModule hc U (Set.image_preimage_subset j U.1)) t).trans
        (ConcreteCategory.congr_hom (inverseOpenSection_representative j O.openModule
          (Opens.comap j V) h (Set.image_preimage_subset j V.1)) t).symm
      exact ⟨V, hyV, h, by rw [eq, hz, map_zero]⟩
    let a : (relativeOpen A O).obj U := ⟨b, hb⟩
    refine ⟨a, fun x => ?_⟩
    rw [(relativeInclusion_iff A O U a t).mpr ⟨rfl, hv⟩]
    exact hg x

theorem relativeInclusion_sections :
    RelativeOpenSections A O (relativeInclusion A O) ∧
    RelativeCompactSections A O (relativeInclusion A O) :=
  ⟨relativeInclusion_open A O, relativeCompactSections_of_open A O _ (relativeInclusion_open A O)⟩

/-- Comparison of a stalk of the closed direct image with the original boundary stalk. -/
def boundaryDirectIso (x : ↥A.boundary) :
    openStalk (directOpen (boundaryInclusion A) Obd.openModule) x.val ≃ₗ[R] Obd.fiber x :=
  (directStalk A Obd).choose x

theorem boundaryDirectIso_germ : BoundaryStalkId A Obd (boundaryDirectIso A Obd) :=
  (directStalk A Obd).choose_spec

/-- (A.6.3) in the relative-cycle model. The boundary part of a cycle
is transferred through the identification of the two boundary charts. -/
def boundaryFiber (x : ↥A.boundary) : O.fiber x.val ≃ₗ[R] Obd.fiber x :=
  (stalkIso A h O Obd e he eb heb).choose x

theorem boundaryFiber_chart (x : ↥A.boundary) (I : Finset ι)
    (y : (boundaryAtlas A h).Regular I)
    (p : Foot (boundaryAtlas A h).transitions ∅ I y.val ((boundaryAtlas A h).base x)) :
    boundaryFiber A h O Obd e he eb heb x = viaEdge A h O Obd e eb x I y p :=
  (stalkIso A h O Obd e he eb heb).choose_spec.1 x I y p

/-- Unique morphism inducing the boundary transports on germs of open sections. -/
theorem boundaryRestriction_unique :
    ∃! ψ : O.openModule.Hom (directOpen (boundaryInclusion A) Obd.openModule),
      Realizes (boundaryInclusion A) O Obd (boundaryFiber A h O Obd e he eb heb) ψ :=
  glue (boundaryInclusion A) O Obd _ (stalkIso A h O Obd e he eb heb).choose_spec.2

/-- Last nonzero arrow of (4.4.2), with the normal line suppressed. -/
def boundaryRestriction :
    O.openModule.Hom (directOpen (boundaryInclusion A) Obd.openModule) :=
  (boundaryRestriction_unique A h O Obd e he eb heb).exists.choose

theorem boundaryRestriction_germs :
    Realizes (boundaryInclusion A) O Obd (boundaryFiber A h O Obd e he eb heb)
      (boundaryRestriction A h O Obd e he eb heb) :=
  (boundaryRestriction_unique A h O Obd e he eb heb).exists.choose_spec

theorem boundaryRestriction_stalk (x : ↥A.boundary) (a : O.fiber x.val) :
    boundaryDirectIso A Obd x
      (aroundStalkMap (boundaryRestriction A h O Obd e he eb heb) {x.val} a) =
        boundaryFiber A h O Obd e he eb heb x a := by
  obtain ⟨U, hu, b, rfl⟩ :=
    HA.Impl.AroundKernel.exists_rep (F := O.openModule) (S := {x.val}) a
  have hx : x.val ∈ U := Set.singleton_subset_iff.mp hu
  let ψ := boundaryRestriction A h O Obd e he eb heb
  have eq : aroundStalkMap ψ {x.val} (openGerm O.openModule U x.val hx b) =
      openGerm (directOpen (boundaryInclusion A) Obd.openModule) U x.val hx (ψ.app (op U) b) :=
    ConcreteCategory.congr_hom (aroundStalkMap_ι ψ {x.val}
      (op ⟨U, Set.singleton_subset_iff.mpr hx⟩)) b
  exact (congrArg (boundaryDirectIso A Obd x) eq).trans
    ((boundaryDirectIso_germ A Obd x U hx (ψ.app (op U) b)).trans
      (boundaryRestriction_germs A h O Obd e he eb heb U b x hx))

/-- Remark 4.4.1, in the normal-trivialized chart convention of VO02C.
The comparison is the actual point-homology map, and the obstruction
factor stays in place. There is no extra sign in this equation. -/
theorem boundaryRestrictionEven :
    BoundaryRestrictionEven A h O Obd e eb (boundaryRestriction A h O Obd e he eb heb)
      (boundaryDirectIso A Obd) (edgeLine A h R) := by
  intro x I y hf hfb L
  rw [boundaryRestriction_stalk, boundaryFiber_chart A h O Obd e he eb heb x I y hfb]
  unfold viaEdge
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    (e I x.val ⟨y.val.val, y.property⟩ hf).apply_symm_apply]
  exact (eb I x y hfb).apply_symm_apply
    (LinearEquiv.arrowCongr (LinearEquiv.refl R (ObsLine A.lab I R)) (edgeLine A h R I y) L)

/-- Grading convention of Remark 4.4.1. Removing the normal orientation
line gives the odd arrow d ↦ d−1. Retaining it on the right restores
degree zero. This index calculation applies to negative dimensions too. -/
theorem boundaryRestriction_degree (n : ℤ) :
    ((n - 1 : ℤ) : ZMod 2) - (n : ZMod 2) = 1 ∧
    ((n - 1 : ℤ) : ZMod 2) + 1 = (n : ZMod 2) := by
  push_cast
  constructor
  · rw [sub_right_comm, sub_self, zero_sub]
    decide
  · exact sub_add_cancel _ _

/-- Short exactness is on stalks. In particular no lifting over an
arbitrary open set is asserted. -/
theorem boundaryRestriction_exact :
    RelativeStalkExact A O Obd (relativeInclusion A O) (boundaryRestriction A h O Obd e he eb heb) := by
  intro x
  by_cases hx : x ∈ A.boundary
  · let z : ↥A.boundary := ⟨x, hx⟩
    haveI : Subsingleton (aroundSections (relativeOpen A O) {x}) := relativeOpen_stalk_boundary A O hx
    have hb : Function.Bijective ⇑(aroundStalkMap (boundaryRestriction A h O Obd e he eb heb) {x}) := by
      have eq : ⇑(aroundStalkMap (boundaryRestriction A h O Obd e he eb heb) {x}) =
          ⇑((boundaryFiber A h O Obd e he eb heb z).trans (boundaryDirectIso A Obd z).symm) := by
        funext v
        exact (boundaryDirectIso A Obd z).eq_symm_apply.mpr
          (boundaryRestriction_stalk A h O Obd e he eb heb z v)
      rw [eq]
      exact LinearEquiv.bijective _
    refine ⟨fun _ _ _ => Subsingleton.elim _ _, ?_, hb.2⟩
    intro b
    constructor
    · intro hz
      exact ⟨0, (map_zero _).trans (hb.1 ((map_zero _).trans hz.symm))⟩
    · rintro ⟨a, rfl⟩
      rw [show a = 0 from Subsingleton.elim _ _, map_zero, map_zero]
  · haveI : Subsingleton (aroundSections (directOpen (boundaryInclusion A) Obd.openModule) {x}) :=
      boundaryDirect_stalk_interior A Obd hx
    have hi := relativeInclusion_interior A O x hx
    exact ⟨hi.1, fun b => ⟨fun _ => hi.2 b, fun _ => Subsingleton.elim _ _⟩,
      fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

/-- The complete result for these same arrows and the fixed geometric
line comparison. Neither existence nor uniqueness of the two systems is
needed to use this statement with given identifications. -/
theorem relativeOrientationSequence :
    RelativeStalkExact A O Obd (relativeInclusion A O)
      (boundaryRestriction A h O Obd e he eb heb) ∧
    RelativeOpenSections A O (relativeInclusion A O) ∧
    RelativeCompactSections A O (relativeInclusion A O) ∧
    BoundaryStalkId A Obd (boundaryDirectIso A Obd) ∧
    BoundaryRestrictionEven A h O Obd e eb (boundaryRestriction A h O Obd e he eb heb)
      (boundaryDirectIso A Obd) (edgeLine A h R) :=
  ⟨boundaryRestriction_exact A h O Obd e he eb heb, (relativeInclusion_sections A O).1,
   (relativeInclusion_sections A O).2, boundaryDirectIso_germ A Obd,
   boundaryRestrictionEven A h O Obd e he eb heb⟩

/-- Application of Definition 4.1.3 to the boundary atlas, with the
coefficient hypothesis displayed. In particular this does not derive
invertibility of group orders from a conditional existence statement. -/
theorem boundaryOrientation_of_units (hu : UnitsAt A.lab R)
    (hex : OrientationExists (boundaryAtlas A h) R) :
    BoundaryOrientationExists A R h := by
  intro _ hloc
  exact hex hu hloc

end ImplicitAtlas.Full.GA
end
