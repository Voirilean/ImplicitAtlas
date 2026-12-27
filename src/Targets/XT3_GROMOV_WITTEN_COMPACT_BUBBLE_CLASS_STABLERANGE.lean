import ImplicitAtlas.Specs.Full.DM.GromovBasis
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassStableRange.Basic
open ImplicitAtlas.Full ImplicitAtlas.Full.DM
theorem verify_XT3_GROMOV_WITTEN_COMPACT_BUBBLE_CLASS_STABLERANGE :
    ∀ {g m : ℕ} (A : DM.StableMarked g m),
      Subsingleton (DM.automorphismGroup (DM.markedRelation g m) A.val) →
      DM.stableRange g m :=
  @ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassStableRange.Basic.proved
