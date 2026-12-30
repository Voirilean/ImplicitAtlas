import ImplicitAtlas.Impl.Full.AT.ClosedSymplecticForm.Basic

/-! From the chartwise data of AT01 to the tangent form of AN, for the
closed symplectic target of Pardon §§9–10. -/

noncomputable section
open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Full.AT.ArnoldLocalToGW

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

private theorem target_eq (p : X) :
    (extChartAt 𝓘(ℝ, E) p).target = (chartAt E p).target := by
  rw [extChartAt_target, ModelWithCorners.range_eq_univ, Set.inter_univ]
  rfl

/-- The tangent space at each point uses its own preferred chart. -/
private def center (form : LocalTwoForm E X) :
    ∀ x : X, LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, E) x) :=
  fun x => form x (chartAt E x x)

/-- The derivative of the inverse chart, expressed at its image, is exactly
the transition differential appearing in the overlap law. -/
private theorem pullback_center [IsManifold 𝓘(ℝ, E) ∞ X] (form : LocalTwoForm E X)
    (h : symplecticInCharts E form) (p : X) (y : E) (hy : y ∈ (chartAt E p).target)
    (u v : E) :
    AN.chartTwoForm 𝓘(ℝ, E) X (center form) p y u v = form p y u v := by
  have hy' : y ∈ (extChartAt 𝓘(ℝ, E) p).target := by rwa [target_eq]
  have ho : IsOpen (extChartAt 𝓘(ℝ, E) p).target := isOpen_extChartAt_target p
  have hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm y :=
    ((contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt (ho.mem_nhds hy')).mdifferentiableAt
      (by simp)
  let x := (chartAt E p).symm y
  have hg := symplecticInCharts.glue' E form h p x x
    ((chartAt E p).map_target hy) (mem_chart_source E x) u v
  have hx : chartAt E p x = y := (chartAt E p).right_inv hy
  rw [hx] at hg
  unfold AN.chartTwoForm
  dsimp only
  rw [mfderivWithin_of_isOpen ho hy', hd.mfderiv, ModelWithCorners.range_eq_univ,
    fderivWithin_univ]
  exact hg.symm

/-- Assemble the global symplectic structure without imposing any convention
on the values of the local coefficients outside the chart targets. -/
theorem proved (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (form : LocalTwoForm E X) :
    LocalToGW E X form := by
  intro hX h
  letI : IsManifold 𝓘(ℝ, E) ∞ X := hX.2.1
  have hf (x : X) : GW.symplecticFiber (form x (chartAt E x x)) :=
    symplecticInCharts.fiber E form h x ((chartAt E x).map_source (mem_chart_source E x))
  have germ (p : X) (y : E) (hy : y ∈ (chartAt E p).target) (v w : E) :
      (fun z => AN.chartTwoForm 𝓘(ℝ, E) X (center form) p z v w) =ᶠ[𝓝 y]
        (fun z => form p z v w) := by
    filter_upwards [(chartAt E p).open_target.mem_nhds hy] with z hz
    exact pullback_center form h p z hz v w
  refine ⟨{
    manifold := hX.2.1
    finite := hX.1
    omega := center form
    skew := fun x => symplecticFiber_skew (hf x)
    nondegenerate := fun x => (hf x).2
    smooth := ?_
    closed := ?_
  }, fun _ _ _ => rfl, pullback_center form h⟩
  · intro p v w
    rw [target_eq]
    intro y hy
    exact ((symplecticInCharts.smooth E form h p hy v w).congr_of_eventuallyEq
      (germ p y hy v w)).contDiffWithinAt
  · intro p
    rw [target_eq]
    intro y hy u v w
    unfold AN.extDeriv
    simp only [fderivWithin_of_isOpen (chartAt E p).open_target hy,
      (germ p y hy v w).fderiv_eq (𝕜 := ℝ), (germ p y hy w u).fderiv_eq (𝕜 := ℝ),
      (germ p y hy u v).fderiv_eq (𝕜 := ℝ)]
    exact symplecticInCharts.closed E form h p hy u v w

end ImplicitAtlas.Full.AT.ArnoldLocalToGW
end
