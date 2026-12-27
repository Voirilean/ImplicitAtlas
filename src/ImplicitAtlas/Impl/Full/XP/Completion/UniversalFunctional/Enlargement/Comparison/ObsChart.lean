import ImplicitAtlas.Specs.Full.GA.StabilizerOrientation

/-! # A global Euclidean chart of the obstruction space -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Comparison.ObsChart

open ImplicitAtlas.Full

/-- The obstruction space `E_I` is Hausdorff and has a Euclidean chart at the origin. -/
theorem exists_obs_chart {ι : Type} [DecidableEq ι] (L : GA.Labels.{0, 0} ι) (I : Finset ι) :
    ∃ _ : T2Space (GA.E L I),
      ∃ f : PartialHomeomorph (GA.E L I) (EuclideanSpace ℝ (Fin (GA.dimE L I))),
        (0 : GA.E L I) ∈ f.source := by
  have hfin : Module.finrank ℝ (GA.E L I) = GA.dimE L I := by
    rw [Module.finrank_pi_fintype ℝ]
    exact Finset.sum_coe_sort I (fun a => L.dim a)
  let f : GA.E L I ≃L[ℝ] EuclideanSpace ℝ (Fin (GA.dimE L I)) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hfin, finrank_euclideanSpace_fin])
  exact ⟨inferInstance, f.toHomeomorph.toPartialHomeomorph, Set.mem_univ _⟩

end ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Comparison.ObsChart
end
