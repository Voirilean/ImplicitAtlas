import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.GA.StabilizerOrientation
import ImplicitAtlas.Specs.Full.VA.EquivariantDeformation
import ImplicitAtlas.Specs.Full.HA.PureDiagramGluing
import ImplicitAtlas.Specs.Full.HA.RelativeShuffle
import ImplicitAtlas.Specs.Full.VA.VectorFundamental

open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 1000000
variable (R : Type) [CommRing R] {ι : Type} (L : GA.Labels.{0,0} ι) (I : Finset ι)

example : vectorChains R L I =
    fixedChains R L I (HA.singularPair R ({0}ᶜ : Set (GA.E L I)))
      (fun g => HA.pairMap R _ _ (GA.rhoMap L I g) (GA.rhoMap_mapsTo L I g)) := rfl
example : vectorMinus R L I =
    (HA.regradeFunctor R (GA.dimE L I : ℤ)).obj (vectorChains R L I) := rfl
example (x : (vectorChains R L I).homology (GA.dimE L I)) :
    IsVectorFundamental R L I x ↔ ∀ v : GA.ObsLine L I R, (HomologicalComplex.homologyMap
      (vectorEval R L I v) (GA.dimE L I)).hom x = v := Iff.rfl
example : VectorClassStatement R L I ↔
    (GA.UnitsAt L R → (∃! x, IsVectorFundamental R L I x) ∧
      (∀ x, IsVectorFundamental R L I x → Function.Bijective (fun r : R => r • x)) ∧
      (∀ n : ℕ, n ≠ GA.dimE L I → Subsingleton ↥((vectorChains R L I).homology n))) := Iff.rfl
example (v : GA.ObsLine L I R) (n : ℕ) (z : (vectorChains R L I).X n) :
    ((vectorEval R L I v).f n).hom z =
      TensorProduct.rid R ((HA.singularPair R ({0}ᶜ : Set (GA.E L I))).X n)
        (TensorProduct.map LinearMap.id (Module.Dual.eval R (GA.ObsLine L I R) v)
          (fixedVal R L I (HA.singularPair R ({0}ᶜ : Set (GA.E L I)))
            (fun g => HA.pairMap R _ _ (GA.rhoMap L I g) (GA.rhoMap_mapsTo L I g)) n z)) := vectorEval_apply R L I v n z

end ImplicitAtlas.Full.VA
end
