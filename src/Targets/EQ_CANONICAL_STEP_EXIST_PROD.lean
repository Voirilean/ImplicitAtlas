import ImplicitAtlas.Specs.Full.EQ.StepExistenceSpec
import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepExistence.Prod.Basic

noncomputable section
open CategoryTheory Set
open scoped TensorProduct Classical

namespace Verify_EQ_CANONICAL_STEP_EXIST_PROD

theorem verify_EQ_CANONICAL_STEP_EXIST_PROD :
    ImplicitAtlas.Full.EQ.StepExistenceSpec.Stmt_PROD :=
  ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepExistence.Prod.proved

end Verify_EQ_CANONICAL_STEP_EXIST_PROD

end
