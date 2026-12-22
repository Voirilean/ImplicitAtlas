import ImplicitAtlas.Specs.Full.EL.IntegralOrientation

noncomputable section
namespace ImplicitAtlas.Full.EL
open scoped TensorProduct
example : Prop := IntegralOrientationAnalysis
example {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (h : Module.finrank ℝ V = 1) (v : V) (hv : v ≠ 0) (f : ↥(orientationLattice V)) :
    orientationEvalEquiv h v hv f = f.val v := orientationEvalEquiv_apply h v hv f

end ImplicitAtlas.Full.EL
end
