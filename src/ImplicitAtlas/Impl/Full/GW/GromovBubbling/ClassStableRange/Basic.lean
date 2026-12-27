import ImplicitAtlas.Specs.Full.DM.GromovBasis
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Choice
import Batteries.Tactic.OpenPrivate

/-! A rigid marked curve lies in the stable range `2g + m ≥ 3`. -/

open ImplicitAtlas.Full ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassStableRange.Basic

open private stableRange_of_rigid from ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Choice

theorem proved : ∀ {g m : ℕ} (A : DM.StableMarked g m),
    Subsingleton (DM.automorphismGroup (DM.markedRelation g m) A.val) →
    DM.stableRange g m :=
  fun A hr => stableRange_of_rigid A.val hr

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassStableRange.Basic
