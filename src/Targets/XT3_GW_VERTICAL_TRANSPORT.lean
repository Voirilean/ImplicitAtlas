import ImplicitAtlas.Impl.Full.GW.VerticalRegularity.Charts
import ImplicitAtlas.Impl.Full.GW.VerticalTransport.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open scoped Manifold ContDiff

theorem verify_XT3_GW_VERTICAL_TRANSPORT
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X]
    [CompactSpace X] [T2Space X]
    (J : ∀ x : X, TangentSpace 𝓘(ℝ, V) x →L[ℝ] TangentSpace 𝓘(ℝ, V) x)
    (sq : ∀ x v, J x (J x v) = -v)
    (hJ : ContMDiff 𝓘(ℝ, V).tangent 𝓘(ℝ, V).tangent ∞
      (fun v : TangentBundle 𝓘(ℝ, V) X => (⟨v.1, J v.1 v.2⟩ : TangentBundle 𝓘(ℝ, V) X)))
    (exp : ∀ x : X, TangentSpace 𝓘(ℝ, V) x → X) (based : ∀ x, exp x 0 = x)
    (smooth : ∀ x, ContMDiffAt 𝓘(ℝ, V).tangent 𝓘(ℝ, V) ∞
      (fun t : TangentBundle 𝓘(ℝ, V) X => exp t.1 t.2) ⟨x, 0⟩) :
    ∃ transport : ∀ x (v : TangentSpace 𝓘(ℝ, V) x),
        TangentSpace 𝓘(ℝ, V) (exp x v) ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, V) x,
      (∀ x v w, transport x v (J (exp x v) w) = J x (transport x v w)) ∧
      (∀ x w, transport x 0 w = (w : V)) ∧
      ∀ x : X, ∀ w : V, ContMDiffAt
        (𝓘(ℝ, V).tangent.prod 𝓘(ℝ, V)) 𝓘(ℝ, V).tangent ∞
        (fun r : TangentBundle 𝓘(ℝ, V) X × V =>
          (⟨r.1.1, transport r.1.1 r.1.2
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x).symm
            ((chartAt V x) (exp r.1.1 r.1.2)) r.2)⟩ :
              TangentBundle 𝓘(ℝ, V) X)) (⟨x, 0⟩, w) :=
  ImplicitAtlas.Full.GW.Vertical.exists_complexTransport J sq hJ exp based smooth
