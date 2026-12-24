import ImplicitAtlas.Impl.Full.DM.ForgetReduction.Basic
import ImplicitAtlas.Impl.Full.DM.StableComponents.Basic

/-! The locked single-forgetting reduction (Pardon Def. 9.1.1; Knudsen 1983, Prop. 2.1): the
combinatorial classification, with its hypothesis that stable curves have no unstable rational
component discharged. -/

namespace ImplicitAtlas.Full.DM.Impl.UniversalProjection

/-- For every stabilization after forgetting one marking, either the contraction is an
isomorphism, or it is the elementary collapse of the branch carrying the last marking. -/
theorem singleForgetReduction : SingleForgetReduction :=
  ForgetReduction.singleForgetReduction_of_noUnstable
    StableComponents.noUnstableRational_of_isStable

end ImplicitAtlas.Full.DM.Impl.UniversalProjection
