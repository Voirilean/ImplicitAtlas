import Mathlib
import ImplicitAtlas.Specs.Full.GA.OrientationSheafIdentification

/-! Transport of the homology classes used in the boundary component of (A.6.7). -/
open CategoryTheory HomologicalComplex
noncomputable section
namespace ImplicitAtlas.Full.GA.Impl.BoundaryExact

variable {R : Type} [CommRing R]

theorem down_next_eq (k : ℕ) : (ComplexShape.down ℕ).next k = k - 1 := by
  cases k with
  | zero => exact (ComplexShape.down ℕ).next_eq_self 0 (by simp [ComplexShape.down_Rel])
  | succ m => exact (ComplexShape.down ℕ).next_eq' (by simp [ComplexShape.down_Rel])

theorem chainClass_map {P Q : ChainComplex (ModuleCat.{0} R) ℕ} (φ : P ⟶ Q) (k : ℕ)
    (b : ↥(P.X k)) (hb : P.d k ((ComplexShape.down ℕ).next k) b = 0)
    (hb' : Q.d k ((ComplexShape.down ℕ).next k) (φ.f k b) = 0) :
    (homologyMap φ k).hom (chainClass P k b hb) =
      chainClass Q k (φ.f k b) hb' := by
  let a := ModuleCat.ofHom (LinearMap.toSpanSingleton R ↥(P.X k) b)
  let a' := ModuleCat.ofHom (LinearMap.toSpanSingleton R ↥(Q.X k) (φ.f k b))
  let j := (ComplexShape.down ℕ).next k
  have ha : a ≫ P.d k j = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    simp [a, j, hb]
  have ha' : a' ≫ Q.d k j = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    simp [a', j, hb']
  have hcycles : P.liftCycles a j rfl ha ≫ cyclesMap φ k = Q.liftCycles a' j rfl ha' := by
    rw [← cancel_mono (Q.iCycles k), Category.assoc, cyclesMap_i,
      ← Category.assoc, liftCycles_i, liftCycles_i]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    simp [a, a']
  have h : P.liftCycles a j rfl ha ≫ P.homologyπ k ≫ homologyMap φ k =
      Q.liftCycles a' j rfl ha' ≫ Q.homologyπ k := by
    rw [homologyπ_naturality, ← Category.assoc, hcycles]
  exact congrArg (fun f => f.hom (1 : R)) h

theorem isClassOf_map {P Q : ChainComplex (ModuleCat.{0} R) ℕ} (φ : P ⟶ Q) {k : ℕ}
    {b : ↥(P.X k)} {v : ↥(P.homology k)} (hv : IsClassOf P k b v) :
    IsClassOf Q k (φ.f k b) ((homologyMap φ k).hom v) := by
  obtain ⟨hb, rfl⟩ := hv
  have hb' : Q.d k ((ComplexShape.down ℕ).next k) (φ.f k b) = 0 := by
    rw [← ModuleCat.comp_apply, φ.comm, ModuleCat.comp_apply, hb, map_zero]
  exact ⟨hb', chainClass_map φ k b hb hb'⟩

theorem isClassOf_cast_degree {P : ChainComplex (ModuleCat.{0} R) ℕ} {k k' : ℕ} (hk : k = k')
    {b : ↥(P.X k)} {v : ↥(P.homology k)} (hv : IsClassOf P k b v) :
    IsClassOf P k' (Eq.mpr (congrArg (fun n => ↥(P.X n)) hk.symm) b)
      (Eq.mpr (congrArg (fun n => ↥(P.homology n)) hk.symm) v) := by
  subst k'
  exact hv

end ImplicitAtlas.Full.GA.Impl.BoundaryExact
end
