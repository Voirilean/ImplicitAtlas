import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugBoundarySigned.Main

namespace ImplicitAtlas.Full.FA.AugmentedCoherence

/-- One induction step for the augmented system in Pardon (7.5.1).
The cone representative is `(-μ, x)`; both the predecessor classes and the
new class carry the virtual-dimension sign of `pair_class`. -/
alias augLambdaStep := augBoundaryExtendSigned

end ImplicitAtlas.Full.FA.AugmentedCoherence
