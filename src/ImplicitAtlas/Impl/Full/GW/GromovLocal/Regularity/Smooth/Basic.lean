import ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth.Main
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth.Cauchy

/-!
# Interior smoothness of `C¹` solutions of `∂ₜv = A(v) ∂ₛv`

`Main` reduces the statement to the existence of solution operators for `∂̄` on compactly
supported Hölder maps (`CauchyOps`); `Cauchy` constructs them.
-/

namespace ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth

theorem Basic.proved : ImplicitAtlas.Full.GW.C1SolutionSmooth :=
  smooth_of_ops cauchyOps

end ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth
