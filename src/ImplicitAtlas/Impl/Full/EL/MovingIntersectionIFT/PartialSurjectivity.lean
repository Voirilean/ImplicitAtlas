import ImplicitAtlas.Specs.Full.EL.SectionMovingIntersection

open Filter
open scoped ContDiff Topology

namespace ImplicitAtlas.Full.EL.Impl.MovingIntersectionIFT

/-- A surjective plane derivative remains surjective near the base point of a jointly
`C¹` family. -/
theorem eventuallySurjectivePlaneDerivative
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (r : ℕ) (hr : 1 ≤ r) (F : W → PlaneCoord → Fin 2 → ℝ)
    (w : W) (z : PlaneCoord)
    (hF : ContDiffAt ℝ (r : ℕ) (fun t : W × PlaneCoord => F t.1 t.2) (w, z))
    (hsurj : Function.Surjective (fderiv ℝ (F w) z)) :
    ∀ᶠ t : W × PlaneCoord in nhds (w, z),
      Function.Surjective (fderiv ℝ (F t.1) t.2) := by
  let Y := Fin 2 → ℝ
  let G : W × PlaneCoord → Y := fun t => F t.1 t.2
  let i₂ : PlaneCoord →L[ℝ] (W × PlaneCoord) :=
    (0 : PlaneCoord →L[ℝ] W).prod (ContinuousLinearMap.id ℝ PlaneCoord)
  let B : W × PlaneCoord → PlaneCoord →L[ℝ] Y := fun t => (fderiv ℝ G t).comp i₂
  have hG : ContDiffAt ℝ 1 G (w, z) := hF.of_le (by exact_mod_cast hr)
  have hslice (t : W × PlaneCoord) (ht : DifferentiableAt ℝ G t) :
      fderiv ℝ (F t.1) t.2 = B t := by
    have hi : HasFDerivAt (fun y : PlaneCoord => (t.1, y)) i₂ t.2 :=
      (hasFDerivAt_const t.1 t.2).prod (hasFDerivAt_id t.2)
    exact (ht.hasFDerivAt.comp t.2 hi).fderiv
  have hD : ContinuousAt (fderiv ℝ G) (w, z) :=
    (hG.fderiv_right (m := 0) (by simp)).continuousAt
  have hB : ContinuousAt B (w, z) :=
    ((ContinuousLinearMap.compL ℝ PlaneCoord (W × PlaneCoord) Y).flip i₂).continuous.continuousAt.comp hD
  have hbase : Function.Surjective (B (w, z)) := by
    rw [← hslice (w, z) (hG.differentiableAt le_rfl)]
    exact hsurj
  have hdim : Module.finrank ℝ PlaneCoord = Module.finrank ℝ Y := by
    simp [PlaneCoord, Y]
  have hinj : Function.Injective (B (w, z)) := by
    change Function.Injective (B (w, z)).toLinearMap
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hbase
  let e := ContinuousLinearEquiv.ofBijective (B (w, z))
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hbase)
  have hopen : IsOpen (Set.range (fun e : PlaneCoord ≃L[ℝ] Y => e.toContinuousLinearMap)) :=
    ContinuousLinearEquiv.isOpen
  have hev : ∀ᶠ t in nhds (w, z),
      B t ∈ Set.range (fun e : PlaneCoord ≃L[ℝ] Y => e.toContinuousLinearMap) :=
    hB (hopen.mem_nhds ⟨e, rfl⟩)
  filter_upwards [hG.eventually (by simp), hev] with t ht hIso
  rw [hslice t (ht.differentiableAt le_rfl)]
  obtain ⟨e', he'⟩ := hIso
  rw [← he']
  exact e'.surjective

end ImplicitAtlas.Full.EL.Impl.MovingIntersectionIFT
