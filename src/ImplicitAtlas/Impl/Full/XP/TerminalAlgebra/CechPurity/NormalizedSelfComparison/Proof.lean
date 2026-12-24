import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedSelfComparison.ModuleZero

open CategoryTheory
open ImplicitAtlas.Full.HA
namespace ImplicitAtlas.Full.XP

theorem cech_norm_self :
    ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
      CompactCech.HomotopySheafSelfStatement R X ∧ CompactCech.ModuleZeroStatement R X := by
  intro R _ X _ _ _
  exact ⟨CompactCech.SelfProof.homotopySheafSelf, CompactCech.SelfProof.moduleZero⟩

end ImplicitAtlas.Full.XP
