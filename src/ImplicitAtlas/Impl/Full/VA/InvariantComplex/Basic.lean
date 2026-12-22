import ImplicitAtlas.Specs.Full.GA.StabilizerOrientation

/-! The algebra common to Pardon (4.2.3) and (4.2.4), before reindexing.
The fixed module is an intersection of equalizers, not an averaged image. -/
open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.VA
variable (R : Type) [CommRing R]

/-- The common fixed vectors, with their original coefficients. -/
def fixedTerm (M L : ModuleCat.{0} R) (G : Type)
    (ρ : G → (M ⊗[R] Module.Dual R L) →ₗ[R] (M ⊗[R] Module.Dual R L)) :
    Submodule R (M ⊗[R] Module.Dual R L) where
  carrier := {z | ∀ g, ρ g z = z}
  zero_mem' := fun g => map_zero (ρ g)
  add_mem' := by
    intro x y hx hy g
    rw [map_add, hx g, hy g]
  smul_mem' := by
    intro a x hx g
    rw [map_smul, hx g]

/-- Bundle a submodule without changing its underlying subtype. -/
def asModule {W : Type} [AddCommMonoid W] [Module R W] (S : Submodule R W) :
    ModuleCat.{0} R :=
  letI : AddCommGroup ↥S := Module.addCommMonoidToAddCommGroup R
  ModuleCat.of R ↥S

namespace Twisted
variable (T : ModuleCat.{0} R) {M N P : ModuleCat.{0} R}

/-- Tensor a chain component with the identity of the dual orientation line. -/
def onLeft (f : M ⟶ N) :
    (M ⊗[R] Module.Dual R T) →ₗ[R] (N ⊗[R] Module.Dual R T) :=
  TensorProduct.map f.hom LinearMap.id

theorem onLeft_id (z : M ⊗[R] Module.Dual R T) :
    onLeft R T (𝟙 M) z = z := by
  rw [onLeft, ModuleCat.hom_id, TensorProduct.map_id]
  rfl

theorem onLeft_zero (z : M ⊗[R] Module.Dual R T) :
    onLeft R T (0 : M ⟶ N) z = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul x y => simp [onLeft]
  | add x y hx hy => rw [map_add, hx, hy, add_zero]

theorem onLeft_comp (f : M ⟶ N) (g : N ⟶ P) (z : M ⊗[R] Module.Dual R T) :
    onLeft R T g (onLeft R T f z) = onLeft R T (f ≫ g) z := by
  unfold onLeft
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, ModuleCat.hom_comp]
  rfl

/-- The same intertwining identity works both for differentials and for chain maps. -/
theorem interchange (a : M ⟶ M) (b : N ⟶ N) (t : Module.End R (Module.Dual R T))
    (f : M ⟶ N) (h : a ≫ f = f ≫ b) (z : M ⊗[R] Module.Dual R T) :
    TensorProduct.map b.hom t (onLeft R T f z) =
      onLeft R T f (TensorProduct.map a.hom t z) := by
  unfold onLeft
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← TensorProduct.map_comp, ← TensorProduct.map_comp,
      ← ModuleCat.hom_comp, ← ModuleCat.hom_comp, h]
  rfl

/-- Restrict the tensor map to the two fixed submodules. -/
def restrict {G : Type} (a : G → (M ⟶ M)) (b : G → (N ⟶ N))
    (t : G → Module.End R (Module.Dual R T)) (f : M ⟶ N)
    (h : ∀ g, a g ≫ f = f ≫ b g) :
    asModule R (fixedTerm R M T G (fun g => TensorProduct.map (a g).hom (t g))) ⟶
      asModule R (fixedTerm R N T G (fun g => TensorProduct.map (b g).hom (t g))) :=
  letI : AddCommGroup ↥(fixedTerm R M T G (fun g => TensorProduct.map (a g).hom (t g))) :=
    Module.addCommMonoidToAddCommGroup R
  letI : AddCommGroup ↥(fixedTerm R N T G (fun g => TensorProduct.map (b g).hom (t g))) :=
    Module.addCommMonoidToAddCommGroup R
  ModuleCat.ofHom ((onLeft R T f).restrict
    (p := fixedTerm R M T G (fun g => TensorProduct.map (a g).hom (t g)))
    (q := fixedTerm R N T G (fun g => TensorProduct.map (b g).hom (t g)))
    (by
      intro z hz g
      rw [interchange R T (a g) (b g) (t g) f (h g), hz g]))

end Twisted
end ImplicitAtlas.Full.VA
end
