import Mathlib
import ImplicitAtlas.Specs.Full.GA.OrientationSheafIdentification
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeClass

open CategoryTheory TopologicalSpace
noncomputable section
namespace ImplicitAtlas.Full.GA
variable {R : Type} [CommRing R]

example (k : ℕ) : (ComplexShape.down ℕ).next k = k - 1 := Impl.BoundaryExact.down_next_eq k

example {P Q : ChainComplex (ModuleCat.{0} R) ℕ} (φ : P ⟶ Q) (k : ℕ)
    (b : ↥(P.X k)) (hb : P.d k ((ComplexShape.down ℕ).next k) b = 0)
    (hb' : Q.d k ((ComplexShape.down ℕ).next k) (φ.f k b) = 0) :
    (HomologicalComplex.homologyMap φ k).hom (chainClass P k b hb) =
      chainClass Q k (φ.f k b) hb' :=
  Impl.BoundaryExact.chainClass_map φ k b hb hb'

example {P Q : ChainComplex (ModuleCat.{0} R) ℕ} (φ : P ⟶ Q) {k : ℕ}
    {b : ↥(P.X k)} {v : ↥(P.homology k)} (hv : IsClassOf P k b v) :
    IsClassOf Q k (φ.f k b) ((HomologicalComplex.homologyMap φ k).hom v) :=
  Impl.BoundaryExact.isClassOf_map φ hv

example {P : ChainComplex (ModuleCat.{0} R) ℕ} {k k' : ℕ} (hk : k = k')
    {b : ↥(P.X k)} {v : ↥(P.homology k)} (hv : IsClassOf P k b v) :
    IsClassOf P k' (Eq.mpr (congrArg (fun n => ↥(P.X n)) hk.symm) b)
      (Eq.mpr (congrArg (fun n => ↥(P.homology n)) hk.symm) v) :=
  Impl.BoundaryExact.isClassOf_cast_degree hk hv

end ImplicitAtlas.Full.GA
end
