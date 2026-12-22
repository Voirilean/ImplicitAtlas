import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.GW.TameGeometry
import ImplicitAtlas.Specs.Full.GW.MarkedNodes
import ImplicitAtlas.Specs.Full.DM.CurveIsomorphismClasses

noncomputable section
namespace ImplicitAtlas.Full.DM

example {A : Type} {n : ℕ} (R : MarkedRelation A n) (a b : A) :
    coarsePoint R a = coarsePoint R b ↔
      ∃ f : R.curve a ≃ R.curve b, f ∈ R.iso a b ∧ ∀ i, f (R.mark a i) = R.mark b i :=
  coarsePoint_eq R a b

end ImplicitAtlas.Full.DM
end
