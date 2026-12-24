import ImplicitAtlas.Specs.Full.EL.SobolevBundle
import ImplicitAtlas.Impl.Full.EL.MovingIntersectionIFT.TangentKernel

open ImplicitAtlas.Full.EL

theorem verify_PRA01_IF_TAN {ι : Type} [Fintype ι]
    (r : ℕ) (D : Set (ι → ℝ)) (a : ι → ℝ) :
    TrueTangentSpaceIsKernel r (Fin 2) D a :=
  ImplicitAtlas.Full.EL.Impl.MovingIntersectionIFT.definingSubmersionTangent r D a
