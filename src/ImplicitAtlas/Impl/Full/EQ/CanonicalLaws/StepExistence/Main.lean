import ImplicitAtlas.Specs.Full.EQ.StepExistenceSpec
import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepExistence.Fixed.Basic
import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepExistence.Prod.Basic

namespace ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepExistence

/-- Existence of the pinned fixed-chain step formula, from the fixed child card. -/
theorem fixed :
    ImplicitAtlas.Full.EQ.StepExistenceSpec.Stmt_FIXED :=
  ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepExistence.Fixed.proved

/-- Existence of the pinned product step formula, from the product child card. -/
theorem prod :
    ImplicitAtlas.Full.EQ.StepExistenceSpec.Stmt_PROD :=
  ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepExistence.Prod.proved

end ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepExistence
