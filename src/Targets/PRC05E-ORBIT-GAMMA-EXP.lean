import ImplicitAtlas.Impl.Full.DM.HolomorphicFlowOrbit.DiscreteSubgroup.ExponentialFibers

theorem verify_PRC05E_ORBIT_GAMMA_EXP :
    ∃ f : ℂ → ℂˣ, Continuous f ∧ IsOpenMap f ∧ Function.Surjective f ∧
      ∀ z u : ℂ, f z = f u ↔
        ∃ n : ℤ, z - u = (n : ℂ) * ((2 * (Real.pi : ℂ)) * Complex.I) :=
  ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.orbitGammaExpFibers
