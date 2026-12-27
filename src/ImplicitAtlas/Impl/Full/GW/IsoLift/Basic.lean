import ImplicitAtlas.Specs.Full.GW.MarkedNodes

/-!
# Uniqueness of the lift of an isomorphism of marked nodal curves (Def. 9.1.1, §B.1)

An isomorphism of marked nodal curves is determined by its descent to the curves.
-/

open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Impl.Full.GW.IsoLift.Basic

open ImplicitAtlas.Full.GW

/-- A space charted on `ℂ` has no isolated points. -/
theorem neBot_punctured (N : Type) [TopologicalSpace N] [ChartedSpace ℂ N] (x : N) :
    (𝓝[≠] x).NeBot := by
  refine ⟨fun h => ?_⟩
  have hx : IsOpen ({x} : Set N) := (isOpen_singleton_iff_punctured_nhds x).2 h
  have himg : IsOpen (chartAt ℂ x '' {x}) :=
    (chartAt ℂ x).isOpen_image_of_subset_source hx
      (Set.singleton_subset_iff.2 (mem_chart_source ℂ x))
  rw [Set.image_singleton] at himg
  exact not_isOpen_singleton _ himg

/-- Only finitely many points of the normalization lie over nodes. -/
theorem finite_preimage_nodes (Γ : NodalCurve) : (Γ.ν ⁻¹' Γ.nodes).Finite := by
  refine Set.Finite.preimage' Γ.nodes_finite fun c hc => ?_
  refine Set.finite_of_ncard_ne_zero ?_
  rw [Γ.fibre_ncard_of_mem_nodes hc]
  decide

/-- Two lifts of the same map of curves agree away from the preimage of the nodes. -/
theorem lift_eq_of_not_mem_nodes {g n : ℕ} {Γ Γ' : MarkedCurve g n}
    (e₁ e₂ : MarkedCurve.Iso Γ Γ') (h : e₁.hom = e₂.hom) (a : Γ.curve.N)
    (ha : Γ.curve.ν a ∉ Γ.curve.nodes) : e₁.lift a = e₂.lift a := by
  by_contra hne
  apply ha
  refine (e₁.mem_nodes_iff _).1 ⟨e₁.lift a, e₂.lift a, hne, (e₁.hom_ν a).symm, ?_⟩
  rw [h]
  exact (e₂.hom_ν a).symm

/-- An isomorphism of marked curves is determined by its descent to the curves. -/
theorem proved : ImplicitAtlas.Full.GW.IsoLiftUniqueStatement := by
  intro g n Γ Γ' e₁ e₂ h
  have : ∀ x : Γ.curve.N, (𝓝[≠] x).NeBot := neBot_punctured Γ.curve.N
  have hdense : Dense (Set.univ \ Γ.curve.ν ⁻¹' Γ.curve.nodes) :=
    dense_univ.diff_finite (finite_preimage_nodes Γ.curve)
  have heq : (e₁.lift : Γ.curve.N → Γ'.curve.N) = e₂.lift :=
    Continuous.ext_on hdense e₁.lift.continuous e₂.lift.continuous fun a ha =>
      lift_eq_of_not_mem_nodes e₁ e₂ h a ha.2
  exact Diffeomorph.ext fun a => congrFun heq a

end ImplicitAtlas.Impl.Full.GW.IsoLift.Basic
