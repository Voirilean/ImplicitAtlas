import ImplicitAtlas.Specs.Full.EQ.StepExistenceSpec
import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepExistence.Fixed.Basic

noncomputable section
open CategoryTheory Set
open scoped TensorProduct Classical

namespace Verify_EQ_CANONICAL_STEP_EXIST_FIXED

theorem verify_EQ_CANONICAL_STEP_EXIST_FIXED :
    ImplicitAtlas.Full.EQ.StepExistenceSpec.Stmt_FIXED :=
  ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepExistence.Fixed.proved

end Verify_EQ_CANONICAL_STEP_EXIST_FIXED

end
