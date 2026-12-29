import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Place
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Route
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence Enlarge FaceObs

set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 70000
variable (R : Type) [CommRing R]
variable {R}

theorem slot_place {U : Type} [TopologicalSpace U] [CompactSpace U] [T2Space U]
    {α : Type} [DecidableEq α] [Fintype α] {k : ℤ}
    (B : GA.Atlas U α k) (hb : GA.UnitsAt B.lab R)
    {p : ℕ} (σ : HA.BarFlag (Finset α) p) {I J : Finset α}
    (hi : σ 0 = I) (hj : σ (Fin.last p) = J) (h : I ≤ J) (n : ℤ)
    (x : (partialCx R B I J).X (n+p)) :
    slot (relDiagram B R hb (fullSupport U)) σ hi hj h n x = place B hb σ hi hj n x := by
  subst I J
  rfl

end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
