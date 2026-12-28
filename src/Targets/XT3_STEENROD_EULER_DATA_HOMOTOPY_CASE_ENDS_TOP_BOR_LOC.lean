import ImplicitAtlas.Specs.Full.SA.CylinderTopComparison
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Boundary.LocalCycle




open CategoryTheory TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.GA.Impl.ReliefStalk ImplicitAtlas.Full.HA.Impl.LocalExcision
open scoped TensorProduct
noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

namespace BoundaryVerification

open ImplicitAtlas.Specs.Full.SA.CylinderTopComparison (gamma)

variable (R : Type) [CommRing R]

variable {M : Type} [TopologicalSpace M] [hT2 : T2Space M] {B : Set M}
include hT2

theorem verify_exists_local_cycle (V : Set ↥B) (hV : IsOpen V) (x : ↥V) (m : ℕ)
    (a : singularChain R ↥B m) :
    ∃ aV : singularChain R ↥V m,
      ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel R ({x}ᶜ : Set ↥V) m aV ∧
      (ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel R ({x.1}ᶜ : Set ↥B) m a →
        cl R ({x.1}ᶜ : Set ↥B) m (push R m (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, ↥B)) aV) =
          cl R ({x.1}ᶜ : Set ↥B) m a) :=
  ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Boundary.exists_local_cycle R V hV x m a

end BoundaryVerification
