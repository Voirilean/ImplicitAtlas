import ImplicitAtlas.Specs.Full.EL.NormalizedElliptic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Stability.Proof

open ImplicitAtlas.Full.EL

theorem verify_XT3_FA_ELL_COMPACT_STAB :
    CompactPerturbationStable ∧ FiniteDimensionalExtensionStable ∧ ClosedFiniteCodimRestrictionStable :=
  ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Stability.proved
