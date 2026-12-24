import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereRigidity.Basic

open scoped Manifold ContDiff Topology

theorem verify_PRC05S_RIGID
    (φ : ImplicitAtlas.Full.AN.RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ ImplicitAtlas.Full.AN.RiemannSphere)
    (a b c : ImplicitAtlas.Full.AN.RiemannSphere) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ha : φ a = a) (hb : φ b = b) (hc : φ c = c) (z : ImplicitAtlas.Full.AN.RiemannSphere) :
    φ z = z :=
  ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity.riemannSphere_aut_fix_three
    φ a b c hab hbc hac ha hb hc z