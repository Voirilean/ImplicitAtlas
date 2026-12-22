import ImplicitAtlas.Specs.Full.GA.VirtualOrientation
import ImplicitAtlas.Specs.Full.GA.RelativeVirtualOrientation
import ImplicitAtlas.Specs.Full.VA.InvariantComplex

/-!
# Supporting constructions for the VA04 specification

The subsheaf of sections of the orientation sheaf vanishing on a set (this is `j_! j^* o`),
its identification with the image of `GA.relativeInclusion`, the vanishing of the boundary
restriction on it, and the evaluation of fixed twisted chains at a class of the obstruction
orientation line.
-/

open CategoryTheory TopologicalSpace Opposite
open scoped TensorProduct
noncomputable section

namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

section Coefficients
variable {X R : Type} [TopologicalSpace X] [CommRing R] (O : GA.OrientationSystem X R)

/-- Sections over `U` whose germs vanish at the points of `B`. -/
def vanishingSubmodule (B : Set X) (U : Opens X) : Submodule R (O.openModule.obj U) where
  carrier := {a | ∀ (x : X) (hx : x ∈ U), x ∈ B → HA.openGerm O.openModule U x hx a = 0}
  zero_mem' := fun x hx _ => map_zero _
  add_mem' := fun ha hb x hx hB => by rw [map_add, ha x hx hB, hb x hx hB, add_zero]
  smul_mem' := fun r a ha x hx hB => by rw [map_smul, ha x hx hB, smul_zero]

theorem vanishing_res (B : Set X) {U V : Opens X} (h : V ≤ U) (a : O.openModule.obj U)
    (ha : a ∈ vanishingSubmodule O B U) :
    O.openModule.res U V h a ∈ vanishingSubmodule O B V := by
  intro x hx hB
  exact (HA.openGerm_res O.openModule h x hx a).trans (ha x (h hx) hB)

/-- The subsheaf of the orientation sheaf of sections vanishing on `B`. For closed `B` this
is `j_! j^* o` for the open embedding `j` of the complement. -/
def vanishingOpen (B : Set X) : HA.OpenModule R X where
  obj U := ModuleCat.of R (vanishingSubmodule O B U)
  res U V h := ModuleCat.ofHom
    (((O.openModule.res U V h).hom.comp (vanishingSubmodule O B U).subtype).codRestrict
      (vanishingSubmodule O B V) (fun a => vanishing_res O B h a.val a.property))
  res_id U := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (O.openModule.res_id U) s.val
  res_comp U V W h k := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (O.openModule.res_comp U V W h k) s.val

def vanishingIncl (B : Set X) : (vanishingOpen O B).Hom O.openModule where
  app U := ModuleCat.ofHom (vanishingSubmodule O B U.unop).subtype
  naturality _ _ _ := rfl

/-- Vanishing on a larger set gives a subsheaf of vanishing on a smaller one. -/
def coeffInclusion {B B' : Set X} (h : B' ⊆ B) : (vanishingOpen O B).Hom (vanishingOpen O B') where
  app U := ModuleCat.ofHom (Submodule.inclusion (show vanishingSubmodule O B U.unop ≤
    vanishingSubmodule O B' U.unop from fun _ ha x hx hB => ha x hx (h hB)))
  naturality _ _ _ := rfl

end Coefficients

section Local
variable {R : Type} [CommRing R] {ι : Type} (L : GA.Labels.{0,0} ι) (J : Finset ι)
  (C : ChainComplex (ModuleCat.{0} R) ℕ) (ρ : GA.Gamma L J → (C ⟶ C))

/-- Evaluate the coefficient `o_E^∨` of a fixed twisted chain at `ω ∈ o_E`. -/
def evalChains (ω : GA.ObsLine L J R) : fixedChains R L J C ρ ⟶ C where
  f n := ModuleCat.ofHom (X := (fixedChains R L J C ρ).X n) (Y := C.X n)
    ((TensorProduct.rid R (C.X n)).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id (Module.Dual.eval R (GA.ObsLine L J R) ω) ∘ₗ
    fixedVal R L J C ρ n)
  comm' n m _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change (C.d n m).hom ((TensorProduct.rid R (C.X n))
        (TensorProduct.map LinearMap.id (Module.Dual.eval R (GA.ObsLine L J R) ω)
          (fixedVal R L J C ρ n z))) =
      (TensorProduct.rid R (C.X m))
        (TensorProduct.map LinearMap.id (Module.Dual.eval R (GA.ObsLine L J R) ω)
          (fixedVal R L J C ρ m (((fixedChains R L J C ρ).d n m).hom z)))
    rw [fixedD]
    generalize fixedVal R L J C ρ n z = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul c φ => simp
    | add a b ha hb => simp only [map_add, ha, hb]

end Local

section Pair
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (O : GA.OrientationSystem X R)

/-- The relative coefficient is `j_! j^* o_X` for the interior `j`. -/
theorem mem_vanishing_boundary_iff (U : Opens X) (t : O.openModule.obj U) :
    t ∈ vanishingSubmodule O A.boundary U ↔
      ∃ a : (GA.relativeOpen A O).obj U, (GA.relativeInclusion A O).app (op U) a = t := by
  constructor
  · intro ht
    obtain ⟨a, ha⟩ := (GA.relativeInclusion_open A O).2 U
      (fun x => HA.openGerm O.openModule U x.val x.property t)
      ⟨fun x => ⟨U, x.property, t, fun _ _ => rfl⟩, fun x hx => ht x.val x.property hx⟩
    refine ⟨a, (HA.Impl.GermFamily.germFamilyMap_bijective O.sheaf U).injective ?_⟩
    apply Subtype.ext
    funext x
    exact ha x
  · rintro ⟨a, rfl⟩ x hx hB
    exact ((GA.relativeInclusion_open A O).1 U a).2 ⟨x, hx⟩ hB

variable (hb : GA.BoundaryRestrictionValid A) (Obd : GA.OrientationSystem ↥A.boundary R)
  (e : GA.OrientationIdentification A R O) (he : GA.CompatibleIdentification A R O e)
  (eb : GA.OrientationIdentification (GA.boundaryAtlas A hb) R Obd)
  (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb) R Obd eb)

theorem boundaryRestriction_vanishing (U : Opens X) (t : O.openModule.obj U)
    (ht : t ∈ vanishingSubmodule O A.boundary U) :
    (GA.boundaryRestriction A hb O Obd e he eb heb).app (op U) t = 0 := by
  let V : Opens ↥A.boundary := ⟨(GA.boundaryInclusion A) ⁻¹' U.1,
    U.2.preimage (GA.boundaryInclusion A).continuous⟩
  let s : Obd.openModule.obj V := (GA.boundaryRestriction A hb O Obd e he eb heb).app (op U) t
  show s = 0
  apply (HA.Impl.GermFamily.germFamilyMap_bijective Obd.sheaf V).injective
  rw [map_zero]
  apply Subtype.ext
  funext x
  change HA.openGerm Obd.openModule V x.val x.property s = 0
  have key := GA.boundaryRestriction_germs A hb O Obd e he eb heb U t x.val x.property
  refine key.trans ?_
  have hz : HA.openGerm O.openModule U x.val.val x.property t = 0 :=
    ht x.val.val x.property x.val.property
  exact (congrArg _ hz).trans (map_zero _)

end Pair

end ImplicitAtlas.Full.VA
end
