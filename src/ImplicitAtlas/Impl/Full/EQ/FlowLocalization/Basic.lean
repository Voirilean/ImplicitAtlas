import ImplicitAtlas.Specs.Full.EQ.FlowLocalization

/-! Regression and consumer lemmas for the repaired Section 8 closure.
These lemmas do not assert any unproved geometric statement. -/

noncomputable section
namespace ImplicitAtlas.Full.EQ
namespace FlowLocalization

/-- The trivial circle action on a point is not an ES¹ model. -/
theorem trivial_point_not_ES1 : ¬ IsES1 (Rotation.trivial PUnit) := by
  intro h
  let t : Circle := ⟨(-1 : ℂ), by change dist (-1 : ℂ) 0 = 1; simp [dist_eq_norm]⟩
  have hh := h.1 t PUnit.unit rfl
  have he := congrArg (fun z : Circle => (z : ℂ)) hh
  change (-1 : ℂ) = 1 at he
  norm_num at he

/-- The old EQ08 counterexample is outside the domain of the comparison theorem:
the repaired conditional proposition holds on that non-ES¹ rotation without
claiming that its Dress and singular homologies agree. -/
theorem trivial_point_comparison_guard : ModelComputesBorel (Rotation.trivial PUnit) := by
  intro h
  exact (trivial_point_not_ES1 h).elim

/-- A consumer of the Borel comparison must provide both a genuine ES¹ model
and an invariant relative subspace. -/
theorem invariant_pair_comparison {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    (b : Rotation E) (a : Rotation X) (A : Set X) (hES : IsES1 b)
    (hA : a.IsInvariant A) (h : ModelComputesBorel b) (k : ℕ) :
    Nonempty (equivHomology (borelProjection a b) (overSubspace A) k ≃ₗ[ℤ]
      singHomology (BorelSpace a b) (borelSubspace a b A) k) := by
  obtain ⟨θ, _⟩ := h hES
  exact ⟨θ X a A hA k⟩

/-- The localization conclusion is the fifth conjunct of the public section
statement, not an independent axiom. -/
theorem localization_of_section (h : CircleLocalization) :
    CircleLocalizationStatement := (circleLocalization_iff.mp h).2.2.2.2

end FlowLocalization
end ImplicitAtlas.Full.EQ
end
