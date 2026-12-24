import ImplicitAtlas.Impl.Full.DM.Deformation.Osgood.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

theorem verify_PRC02A1_OSGOOD (d : ℕ) (U : Set (Fin d → ℂ)) (hU : IsOpen U) (f : (Fin d → ℂ) → (Fin d → ℂ))
    (hf : DifferentiableOn ℂ f U) (hi : Set.InjOn f U) :
    ∀ x ∈ U, Function.Bijective (fderiv ℂ f x) :=
  ImplicitAtlas.Full.DM.Impl.Deformation.osgood d U hU f hf hi

end
