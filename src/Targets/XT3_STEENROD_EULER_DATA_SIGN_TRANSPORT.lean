import ImplicitAtlas.Specs.Full.SA.SectionEulerSignReduction
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.Transport

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

theorem verify_XT3_STEENROD_EULER_DATA_SIGN_TRANSPORT :
  ∀ sign : ℕ → ℕ → ℤˣ, SectionSignTransport sign :=
  ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.Transport.proved
