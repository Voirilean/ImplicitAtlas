import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryLocal.Model.ComplexStruct

/-!
Linearized operator `D₀`, complex-linear projection `C₀`, and exact first-order symbol cancellation
in the anti-linear part `modelAU = D_U + K₀ ∘ D_U ∘ J_U` on each chart core `M.H.core ic`.
-/

noncomputable section
set_option maxHeartbeats 1200000

open scoped Manifold ContDiff ENNReal Topology BigOperators
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryLocalStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.LocalPert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryLocal.Model

section SymbolCancel

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}

/-- Extended linearized operator `D₀ (u, v, e, t) = fderiv ℝ b.F b.center (v, e)`. -/
def modelD₀ (M : Vertical.Model a k p) (b : Vertical.Chart M) :
    (Base g n × M.U × M.E × M.E) →L[ℝ] M.Y :=
  (fderiv ℝ b.F b.center).comp
    (((ContinuousLinearMap.fst ℝ M.U (M.E × M.E)).prod
      ((ContinuousLinearMap.fst ℝ M.E M.E).comp
        (ContinuousLinearMap.snd ℝ M.U (M.E × M.E)))).comp
      (ContinuousLinearMap.snd ℝ (Base g n) (M.U × M.E × M.E)))

/-- Complex-linear part `C₀ = (1/2) • (D₀ - K₀ ∘ D₀ ∘ J₀)`. -/
def modelC₀ (M : Vertical.Model a k p) (b : Vertical.Chart M) :
    (Base g n × M.U × M.E × M.E) →L[ℝ] M.Y :=
  let D₀ := modelD₀ (g := g) (n := n) M b
  let J₀ := (modelProductComplexStruct (g := g) (n := n) M).1
  let K₀ := (modelTargetComplexStruct M).1
  (1 / 2 : ℝ) • (D₀ - K₀.J.toContinuousLinearMap.comp (D₀.comp J₀.J.toContinuousLinearMap))

theorem modelD₀_apply (M : Vertical.Model a k p) (b : Vertical.Chart M)
    (u : Base g n) (v : M.U) (e t : M.E) :
    modelD₀ (g := g) (n := n) M b (u, v, e, t) = fderiv ℝ b.F b.center (v, e) := rfl

theorem modelC₀_spec (M : Vertical.Model a k p) (b : Vertical.Chart M)
    (w : Base g n × M.U × M.E × M.E) :
    (2 : ℝ) • modelC₀ (g := g) (n := n) M b w =
      modelD₀ (g := g) (n := n) M b w -
        (modelTargetComplexStruct M).1.J
          (modelD₀ (g := g) (n := n) M b ((modelProductComplexStruct (g := g) (n := n) M).1.J w)) := by
  dsimp only [modelC₀]
  rw [ContinuousLinearMap.smul_apply, smul_smul]
  norm_num

/-- Anti-linear part on `M.U`: `A_U = D_U + K₀ ∘ D_U ∘ J_U`. -/
def modelAU (M : Vertical.Model a k p) (b : Vertical.Chart M) : M.U →L[ℝ] M.Y :=
  let D_U : M.U →L[ℝ] M.Y := (fderiv ℝ b.F b.center).comp (ContinuousLinearMap.inl ℝ M.U M.E)
  D_U + (modelTargetComplexStruct M).1.J.toContinuousLinearMap.comp
    (D_U.comp (modelSourceComplexStruct M).1.J.toContinuousLinearMap)

/-- Product rule for `M.H.source (M.ξ (J_U u)) ic j` on `coverFitSet M.H ic`. -/
private theorem fderiv_source_J_eq (M : Vertical.Model a k p) (u : M.U)
    (ic : Fin M.H.count) (j : Fin M.H.dim) {y : PlaneCoord} (hy : y ∈ coverFitSet M.H ic)
    (d : PlaneCoord) :
    fderiv ℝ (M.H.source (M.ξ ((modelSourceComplexStruct M).1.J u)) ic j) y d =
      ∑ j' : Fin M.H.dim,
        (fderiv ℝ (fun y' => jMat M ic y' j j') y d * M.H.source (M.ξ u) ic j' y +
          jMat M ic y j j' * fderiv ℝ (M.H.source (M.ξ u) ic j') y d) := by
  have hev : M.H.source (M.ξ ((modelSourceComplexStruct M).1.J u)) ic j =ᶠ[𝓝 y]
      fun y' => ∑ j' : Fin M.H.dim, jMat M ic y' j j' * M.H.source (M.ξ u) ic j' y' := by
    filter_upwards [(isOpen_coverFitSet M.H ic).mem_nhds hy] with y' hy'
    rw [show M.ξ ((modelSourceComplexStruct M).1.J u) = fun x => J.ac.endo (a.u x) (M.ξ u x)
      from funext ((modelSourceComplexStruct M).2 u)]
    exact components_J_eq M (fun z => M.ξ u (a.domain.curve.ν z)) ic j hy'
  have hdj : ∀ j' : Fin M.H.dim, DifferentiableAt ℝ (fun y' => jMat M ic y' j j') y := fun j' =>
    (((contDiffOn_pi.1 ((contDiffOn_pi.1 (contDiffOn_jMat M ic 1)) j)) j').contDiffAt
      ((isOpen_coverFitSet M.H ic).mem_nhds hy)).differentiableAt le_rfl
  have hdw : ∀ j' : Fin M.H.dim, DifferentiableAt ℝ (M.H.source (M.ξ u) ic j') y := fun j' =>
    ((contDiffOn_source_fitSet M u ic j').contDiffAt
      ((isOpen_coverFitSet M.H ic).mem_nhds hy)).differentiableAt le_rfl
  have hfd : HasFDerivAt
      (fun y' => ∑ j' : Fin M.H.dim, jMat M ic y' j j' * M.H.source (M.ξ u) ic j' y')
      (∑ j' : Fin M.H.dim,
        (M.H.source (M.ξ u) ic j' y • fderiv ℝ (fun y' => jMat M ic y' j j') y +
          jMat M ic y j j' • fderiv ℝ (M.H.source (M.ξ u) ic j') y)) y :=
    HasFDerivAt.sum fun j' _ => by
      simpa [add_comm] using (hdj j').hasFDerivAt.mul (hdw j').hasFDerivAt
  rw [hev.fderiv_eq, hfd.fderiv]
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j' _ => by ring

/-- Exact cancellation of first-order derivatives in `M.H.target (M.η (modelAU M b u))`. -/
theorem target_A_U_eq (M : Vertical.Model a k p) (b : Vertical.Chart M) (u : M.U)
    (l : Fin 2) (ic : Fin M.H.count) (j : Fin M.H.dim) {y : PlaneCoord} (hy : y ∈ M.H.core ic)
    (hpert₁ : ∀ i : ι, DifferentiableAt ℝ
      (fun s : ℝ => pertComp b.toCoordinates b.φ i (a.param i) l ic j (s • u) y) 0)
    (hpert₂ : ∀ r : Fin M.H.dim, ∀ i : ι, DifferentiableAt ℝ
      (fun s : ℝ => pertComp b.toCoordinates b.φ i (a.param i) l ic r
        (s • (modelSourceComplexStruct M).1.J u) y) 0) :
    M.H.target (M.η (modelAU M b u)) l ic j y =
      (1 / 2 : ℝ) * ∑ r : Fin M.H.dim, jMat M ic y j r *
        ∑ j' : Fin M.H.dim,
          fderiv ℝ (fun y' => jMat M ic y' r j') y (planeDir l) * M.H.source (M.ξ u) ic j' y -
      (1 / 2 : ℝ) * ∑ m : Fin 2, jDomChart M ic l y m *
        ∑ j' : Fin M.H.dim,
          fderiv ℝ (fun y' => jMat M ic y' j j') y (planeDir m) * M.H.source (M.ξ u) ic j' y +
      ∑ j' : Fin M.H.dim, dbarLinA M b.toCoordinates ic l j j' y * M.H.source (M.ξ u) ic j' y +
      ∑ r : Fin M.H.dim, jMat M ic y j r *
        ∑ j' : Fin M.H.dim, dbarLinA M b.toCoordinates ic l r j' y *
          M.H.source (M.ξ ((modelSourceComplexStruct M).1.J u)) ic j' y +
      ∑ i : ι, deriv (fun s : ℝ => pertComp b.toCoordinates b.φ i (a.param i) l ic j (s • u) y) 0 +
      ∑ r : Fin M.H.dim, jMat M ic y j r *
        ∑ i : ι, deriv (fun s : ℝ => pertComp b.toCoordinates b.φ i (a.param i) l ic r
          (s • (modelSourceComplexStruct M).1.J u) y) 0 := by
  have hyf : y ∈ coverFitSet M.H ic := (relCompact_core_fitSet M.H ic).2 (subset_closure hy)
  set D_U : M.U →L[ℝ] M.Y := (fderiv ℝ b.F b.center).comp (ContinuousLinearMap.inl ℝ M.U M.E)
  set ju := (modelSourceComplexStruct M).1.J u
  have hadd : M.H.target (M.η (modelAU M b u)) l ic j y =
      M.H.target (M.η (D_U u)) l ic j y +
        M.H.target (M.η ((modelTargetComplexStruct M).1.J (D_U ju))) l ic j y := by
    change M.H.target (M.η (D_U u + (modelTargetComplexStruct M).1.J (D_U ju))) l ic j y = _
    unfold Cover.target; rw [map_add]
    exact Impl.components_add M.H _ _ ic j y
  have hK : M.H.target (M.η ((modelTargetComplexStruct M).1.J (D_U ju))) l ic j y =
      ∑ r : Fin M.H.dim, jMat M ic y j r * M.H.target (M.η (D_U ju)) l ic r y := by
    have hfun : M.η ((modelTargetComplexStruct M).1.J (D_U ju)) =
        fun z w => J.ac.endo (a.u (a.domain.curve.ν z)) (M.η (D_U ju) z w) := by
      funext z w; exact (modelTargetComplexStruct M).2 (D_U ju) z w
    rw [hfun]
    exact components_J_eq M
      (fun z => M.η (D_U ju) z (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord ic).symm y (planeDir l)))
      ic j hyf
  have hsq_entry : ∀ j' : Fin M.H.dim,
      ∑ r : Fin M.H.dim, jMat M ic y j r * jMat M ic y r j' = if j = j' then -1 else 0 := by
    intro j'
    have h := congrFun (congrFun (jMat_mul_self M ic hyf) j) j'
    simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply] at h
    rw [h]; split_ifs <;> ring
  have h1 := target_fderiv_eq M b u l ic j hy hpert₁
  have h2 := fun r => target_fderiv_eq M b ju l ic r hy (hpert₂ r)
  have hcancel1 : ∑ r : Fin M.H.dim, jMat M ic y j r *
      fderiv ℝ (M.H.source (M.ξ ju) ic r) y (planeDir l) =
      (∑ r : Fin M.H.dim, jMat M ic y j r *
        ∑ j' : Fin M.H.dim, fderiv ℝ (fun y' => jMat M ic y' r j') y (planeDir l) *
          M.H.source (M.ξ u) ic j' y) -
      fderiv ℝ (M.H.source (M.ξ u) ic j) y (planeDir l) := by
    have hexp : ∀ r, fderiv ℝ (M.H.source (M.ξ ju) ic r) y (planeDir l) =
        (∑ j' : Fin M.H.dim, fderiv ℝ (fun y' => jMat M ic y' r j') y (planeDir l) *
          M.H.source (M.ξ u) ic j' y) +
        (∑ j' : Fin M.H.dim, jMat M ic y r j' *
          fderiv ℝ (M.H.source (M.ξ u) ic j') y (planeDir l)) := fun r => by
      rw [fderiv_source_J_eq M u ic r hyf (planeDir l), Finset.sum_add_distrib]
    simp_rw [hexp, mul_add, Finset.sum_add_distrib]
    congr 1
    calc ∑ r : Fin M.H.dim, jMat M ic y j r *
          ∑ j' : Fin M.H.dim, jMat M ic y r j' *
            fderiv ℝ (M.H.source (M.ξ u) ic j') y (planeDir l)
        = ∑ j' : Fin M.H.dim, (∑ r : Fin M.H.dim, jMat M ic y j r * jMat M ic y r j') *
            fderiv ℝ (M.H.source (M.ξ u) ic j') y (planeDir l) := by
          simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j' _ => by rw [Finset.sum_mul]
      _ = ∑ j' : Fin M.H.dim, (if j = j' then -1 else 0) *
            fderiv ℝ (M.H.source (M.ξ u) ic j') y (planeDir l) := by
          simp_rw [hsq_entry]
      _ = -fderiv ℝ (M.H.source (M.ξ u) ic j) y (planeDir l) := by
          simp [ite_mul, Finset.sum_ite_eq]
  have hcancel2 : ∑ r : Fin M.H.dim, jMat M ic y j r *
      (∑ m : Fin 2, jDomChart M ic l y m *
        ∑ j' : Fin M.H.dim, jMat M ic y r j' *
          fderiv ℝ (M.H.source (M.ξ ju) ic j') y (planeDir m)) =
      -(∑ m : Fin 2, jDomChart M ic l y m *
        ∑ j' : Fin M.H.dim, fderiv ℝ (fun y' => jMat M ic y' j j') y (planeDir m) *
          M.H.source (M.ξ u) ic j' y) -
      (∑ m : Fin 2, jDomChart M ic l y m *
        ∑ j' : Fin M.H.dim, jMat M ic y j j' *
          fderiv ℝ (M.H.source (M.ξ u) ic j') y (planeDir m)) := by
    have hswap : ∑ r : Fin M.H.dim, jMat M ic y j r *
        (∑ m : Fin 2, jDomChart M ic l y m *
          ∑ j' : Fin M.H.dim, jMat M ic y r j' *
            fderiv ℝ (M.H.source (M.ξ ju) ic j') y (planeDir m)) =
        ∑ m : Fin 2, jDomChart M ic l y m *
          ∑ j' : Fin M.H.dim, (∑ r : Fin M.H.dim, jMat M ic y j r * jMat M ic y r j') *
            fderiv ℝ (M.H.source (M.ξ ju) ic j') y (planeDir m) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [hswap]
    simp_rw [hsq_entry, ite_mul, neg_one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have hfdm : ∀ m : Fin 2, fderiv ℝ (M.H.source (M.ξ ju) ic j) y (planeDir m) =
        (∑ j' : Fin M.H.dim, fderiv ℝ (fun y' => jMat M ic y' j j') y (planeDir m) *
          M.H.source (M.ξ u) ic j' y) +
        (∑ j' : Fin M.H.dim, jMat M ic y j j' *
          fderiv ℝ (M.H.source (M.ξ u) ic j') y (planeDir m)) := fun m => by
      rw [fderiv_source_J_eq M u ic j hyf (planeDir m), Finset.sum_add_distrib]
    simp_rw [mul_neg, Finset.sum_neg_distrib, hfdm, mul_add, Finset.sum_add_distrib]
    ring
  rw [hadd, hK]
  change M.H.target (M.η (fderiv ℝ b.F b.center (u, 0))) l ic j y +
    ∑ r : Fin M.H.dim, jMat M ic y j r *
      M.H.target (M.η (fderiv ℝ b.F b.center (ju, 0))) l ic r y = _
  rw [h1]
  simp_rw [h2, mul_add, Finset.sum_add_distrib]
  have hA : ∑ r : Fin M.H.dim, jMat M ic y j r *
      ((1 / 2 : ℝ) * fderiv ℝ (M.H.source (M.ξ ju) ic r) y (planeDir l)) =
      (1 / 2 : ℝ) * ∑ r : Fin M.H.dim, jMat M ic y j r *
        fderiv ℝ (M.H.source (M.ξ ju) ic r) y (planeDir l) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
  have hB : ∑ r : Fin M.H.dim, jMat M ic y j r *
      ((1 / 2 : ℝ) * ∑ m : Fin 2, jDomChart M ic l y m *
        ∑ j' : Fin M.H.dim, jMat M ic y r j' *
          fderiv ℝ (M.H.source (M.ξ ju) ic j') y (planeDir m)) =
      (1 / 2 : ℝ) * ∑ r : Fin M.H.dim, jMat M ic y j r *
        (∑ m : Fin 2, jDomChart M ic l y m *
          ∑ j' : Fin M.H.dim, jMat M ic y r j' *
            fderiv ℝ (M.H.source (M.ξ ju) ic j') y (planeDir m)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
  rw [hA, hB, hcancel1, hcancel2]
  ring

end SymbolCancel

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryLocal.Model
end
