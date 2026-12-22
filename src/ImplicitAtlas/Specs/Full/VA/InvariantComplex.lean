import ImplicitAtlas.Impl.Full.VA.InvariantComplex.Basic

/-! Pardon, Definitions 4.2.4 and 4.2.5. The unshifted twisted chain functor. -/
open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.VA
variable (R : Type) [CommRing R] {ι : Type} (L : GA.Labels.{0,0} ι) (I : Finset ι)
variable (C : ChainComplex (ModuleCat.{0} R) ℕ) (ρ : GA.Gamma L I → (C ⟶ C))

/-- The contragredient action on the dual of the actual obstruction orientation line. -/
def dualObs (g : GA.Gamma L I) : Module.End R (Module.Dual R (GA.ObsLine L I R)) :=
  (GA.obsLineAction (R := R) L I g⁻¹).hom.dualMap

theorem dualObs_one : dualObs R L I 1 = LinearMap.id := by
  rw [dualObs, inv_one, GA.obsLineAction_one, ModuleCat.hom_id]
  rfl

theorem dualObs_mul (g h : GA.Gamma L I) :
    dualObs R L I (g * h) = dualObs R L I g ∘ₗ dualObs R L I h := by
  unfold dualObs
  rw [mul_inv_rev, GA.obsLineAction_mul, ModuleCat.hom_comp]
  rfl

/-- Simultaneous action on the chains and their orientation coefficient. -/
def diagonal (n : ℕ) (g : GA.Gamma L I) :
    Module.End R (C.X n ⊗[R] Module.Dual R (GA.ObsLine L I R)) :=
  TensorProduct.map ((ρ g).f n).hom (dualObs R L I g)

theorem diagonal_one (h1 : ρ 1 = 𝟙 C) (n : ℕ) :
    diagonal R L I C ρ n 1 = LinearMap.id := by
  rw [diagonal, h1, HomologicalComplex.id_f, ModuleCat.hom_id, dualObs_one,
    TensorProduct.map_id]

theorem diagonal_mul (hm : ∀ g h, ρ (g * h) = ρ h ≫ ρ g) (n : ℕ) (g h : GA.Gamma L I) :
    diagonal R L I C ρ n (g * h) =
      diagonal R L I C ρ n g ∘ₗ diagonal R L I C ρ n h := by
  unfold diagonal
  rw [hm, HomologicalComplex.comp_f, ModuleCat.hom_comp, dualObs_mul,
    TensorProduct.map_comp]

/-- The twisted fixed submodule in ordinary chain degree n. -/
abbrev fixedPart (n : ℕ) :=
  fixedTerm R (C.X n) (GA.ObsLine L I R) (GA.Gamma L I) (diagonal R L I C ρ n)

/-- Restriction of the differential tensor the identity, before any degree shift. -/
def fixedChains : ChainComplex (ModuleCat.{0} R) ℕ where
  X n := asModule R (fixedPart R L I C ρ n)
  d n m := Twisted.restrict R (GA.ObsLine L I R) (fun g => (ρ g).f n)
    (fun g => (ρ g).f m) (dualObs R L I) (C.d n m) (fun g => (ρ g).comm n m)
  shape := by
    intro n m h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change Twisted.onLeft R (GA.ObsLine L I R) (C.d n m) z.val = 0
    rw [C.shape n m h, Twisted.onLeft_zero]
  d_comp_d' := by
    intro i j k _ _
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change Twisted.onLeft R (GA.ObsLine L I R) (C.d j k)
      (Twisted.onLeft R (GA.ObsLine L I R) (C.d i j) z.val) = 0
    rw [Twisted.onLeft_comp, C.d_comp_d, Twisted.onLeft_zero]

theorem fixedX (n : ℕ) : (fixedChains R L I C ρ).X n =
    asModule R (fixedPart R L I C ρ n) := rfl

/-- The canonical inclusion of a fixed chain. -/
def fixedVal (n : ℕ) : (fixedChains R L I C ρ).X n →ₗ[R]
    (C.X n ⊗[R] Module.Dual R (GA.ObsLine L I R)) :=
  (fixedPart R L I C ρ n).subtype

theorem fixedVal_injective (n : ℕ) : Function.Injective (fixedVal R L I C ρ n) :=
  Subtype.val_injective

theorem fixedVal_range (n : ℕ) :
    LinearMap.range (fixedVal R L I C ρ n) = fixedPart R L I C ρ n :=
  Submodule.range_subtype _

theorem fixedVal_invariant (n : ℕ) (z : (fixedChains R L I C ρ).X n) (g : GA.Gamma L I) :
    diagonal R L I C ρ n g (fixedVal R L I C ρ n z) = fixedVal R L I C ρ n z :=
  z.property g

theorem fixedD (n m : ℕ) (z : (fixedChains R L I C ρ).X n) :
    fixedVal R L I C ρ m (((fixedChains R L I C ρ).d n m).hom z) =
      TensorProduct.map (C.d n m).hom (LinearMap.id (M := Module.Dual R (GA.ObsLine L I R)))
        (fixedVal R L I C ρ n z) := rfl

variable (D : ChainComplex (ModuleCat.{0} R) ℕ) (σ : GA.Gamma L I → (D ⟶ D))
variable (f : C ⟶ D) (h : ∀ g, ρ g ≫ f = f ≫ σ g)

/-- Equivariant maps descend degreewise and commute with the restricted boundary. -/
def fixedMap (hf : ∀ g, ρ g ≫ f = f ≫ σ g) :
    fixedChains R L I C ρ ⟶ fixedChains R L I D σ where
  f n := Twisted.restrict R (GA.ObsLine L I R) (fun g => (ρ g).f n)
    (fun g => (σ g).f n) (dualObs R L I) (f.f n)
    (fun g => congrArg (fun k : C ⟶ D => k.f n) (hf g))
  comm' := by
    intro n m _
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply fixedVal_injective R L I D σ m
    change Twisted.onLeft R (GA.ObsLine L I R) (D.d n m)
        (Twisted.onLeft R (GA.ObsLine L I R) (f.f n) z.val) =
      Twisted.onLeft R (GA.ObsLine L I R) (f.f m)
        (Twisted.onLeft R (GA.ObsLine L I R) (C.d n m) z.val)
    rw [Twisted.onLeft_comp, Twisted.onLeft_comp, f.comm]

theorem fixedMap_val (n : ℕ) (z : (fixedChains R L I C ρ).X n) :
    fixedVal R L I D σ n (((fixedMap R L I C ρ D σ f h).f n).hom z) =
      TensorProduct.map (f.f n).hom (LinearMap.id (M := Module.Dual R (GA.ObsLine L I R)))
        (fixedVal R L I C ρ n z) := rfl

theorem fixedMap_id :
    fixedMap R L I C ρ C ρ (𝟙 C) (by intro g; simp) = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply fixedVal_injective R L I C ρ n
  exact Twisted.onLeft_id R (GA.ObsLine L I R) (fixedVal R L I C ρ n z)

theorem fixedMap_comp (E : ChainComplex (ModuleCat.{0} R) ℕ)
    (τ : GA.Gamma L I → (E ⟶ E)) (u : D ⟶ E) (hu : ∀ g, σ g ≫ u = u ≫ τ g) :
    fixedMap R L I C ρ D σ f h ≫ fixedMap R L I D σ E τ u hu =
      fixedMap R L I C ρ E τ (f ≫ u) (by
        intro g
        rw [← Category.assoc, h g, Category.assoc, hu g, Category.assoc]) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply fixedVal_injective R L I E τ n
  exact Twisted.onLeft_comp R (GA.ObsLine L I R) (f.f n) (u.f n) (fixedVal R L I C ρ n z)

end ImplicitAtlas.Full.VA
end
