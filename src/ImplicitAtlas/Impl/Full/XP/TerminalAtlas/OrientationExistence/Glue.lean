import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Forward.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Backward.Basic

/-!
# The orientation sheaf glued from the actual fibres (Pardon, Def. 4.1.3, A.1, A.6)

Assembly of the glued orientation system `gluedSystem`, its stalk identification
`gluedStalk` with the algebraic fibres, and both directions of `SheafIdentification`.
-/

open ImplicitAtlas.Full ImplicitAtlas.Full.GA
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence

/-- The algebraic fibres of any orientation fibre datum are realized by an actual orientation
sheaf whose stalk identifications satisfy `SheafIdentification` in both directions. -/
theorem allOrientationGlue : AllOrientationGlue := by
  intro ι _ X _ _ _ d A R _ hU hO hm hlines u hF F
  refine ⟨Sheaf.gluedSystem A R hU hO hm hlines u hF F,
    Stalk.gluedStalk A R hU hO hm hlines u hF F, ?_⟩
  intro I S hS
  exact ⟨fun s hs => Forward.gluedForward A R hU hO hm hlines u hF F I S hS s hs,
    fun t ht => Backward.gluedBackward A R hU hO hm hlines u hF F I S hS t ht⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence

end
