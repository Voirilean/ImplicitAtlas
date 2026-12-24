import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedQuasiIso.Finite
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedQuasiIso.Limit

open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR
namespace ImplicitAtlas.Full.XP

/-- Pardon Lemma A.4.12: the actual coefficient map on compact Čech cohomology
preserves objectwise quasi-isomorphisms, for arbitrary commutative rings. -/
theorem cech_norm_quasi_iso :
    ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
      CompactCech.QuasiIsoInvarianceStatement R X := by
  intro R _ X _ _ _ F G u hu q
  exact CompactCech.NormalizedQuasiIso.coefficient_bijective u
    (fun n C => CompactCech.NormalizedQuasiIso.finiteCoverQuasiIso C u hu) q

end ImplicitAtlas.Full.XP
