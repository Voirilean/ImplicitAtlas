import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.ExtensionByZero.Proof
open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR
namespace ImplicitAtlas.Full.XP
theorem verify_pr_ha_cech_extzero :
    ∀ {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
      {j : C(X, Y)} (hj : Topology.IsOpenEmbedding j) (F : OpenModule R X),
      ExtensionByZeroStatement (j := j) (hj := hj) (F := F) :=
  cech_extension_by_zero
end ImplicitAtlas.Full.XP
