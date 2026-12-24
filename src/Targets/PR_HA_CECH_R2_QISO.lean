import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedQuasiIso.Proof

open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR
namespace ImplicitAtlas.Full.XP
theorem verify_pr_ha_cech_r2_qiso :
    ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
      CompactCech.QuasiIsoInvarianceStatement R X :=
  cech_norm_quasi_iso
end ImplicitAtlas.Full.XP
