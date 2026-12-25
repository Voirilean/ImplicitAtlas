import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedPureComparison.TotalMaps.Proof

noncomputable section
open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR ImplicitAtlas.Full.HA.CompactCech
namespace ImplicitAtlas.Full.XP
theorem verify_pr_ha_cech_r2_pure_total_maps :
  ∀ (R X : Type) [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X],
    ∀ (A B : KColumns R X) (φ : KColumnsHom A B) (n : ℕ),
     ((∀ p : ℕ, p ≤ n → objectwiseIso (φ.app p)) → objectwiseIso (φ.totalMap n)) ∧
     ((∀ p : ℕ, p ≤ n → stalkQuasiIso (φ.app p)) → stalkQuasiIso (φ.totalMap n)) :=
  pure_total_maps

end ImplicitAtlas.Full.XP
