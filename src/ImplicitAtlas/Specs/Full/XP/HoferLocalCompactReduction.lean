import ImplicitAtlas.Specs.Full.EL.FloerPathIndependenceSplit

open scoped Manifold ContDiff

noncomputable section

namespace ImplicitAtlas.Full.EL

open ImplicitAtlas.Full.AN

/-- **Zeroth-order compactness between two Floer stages.**

Let `st₀`, `st₁` be two Floer stages for the same target, ends, order and weight,
whose Hamiltonians, almost complex structures and maps agree outside a bounded axial
strip `|s| ≤ C`.  Let `σ` be a field of fibrewise linear isomorphisms of `T.E` which is
`1`-periodic in time, smooth in the chart coordinates of the two maps, complex linear for
the two almost complex structures, symplectic, and equal to the identity outside the strip.
If `A` and `A'` realize the Floer derivatives of `st₀` and `st₁` on models whose
representatives are matched by `σ` through isomorphisms `e`, `f`, then the conjugated
difference `f⁻¹ ∘ A' ∘ e - A` is a compact operator.  This is the zeroth-order
compactness step of [FH93, Theorem 2] (Pardon, arXiv:1309.2370v6, §C.13.2). -/
def FloerStagePairCompact : Prop :=
  ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ δ' : ℝ) (R : ℕ)
    (st₀ : FloerStage T p q k δ R) (st₁ : FloerStage T p q k δ' R),
    δ' = δ →
    ∀ (C : ℝ),
    (∀ y : PlaneCoord, C ≤ |y 1| →
      st₀.path.H (y 1) = st₁.path.H (y 1) ∧
      st₀.path.J (y 1) = st₁.path.J (y 1) ∧
      floerPoint st₀.map y = floerPoint st₁.map y) →
    ∀ (W Y W' Y' : Type)
      [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      [NormedAddCommGroup W'] [NormedSpace ℝ W'] [CompleteSpace W']
      [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']
      (ms : FloerSourceModel st₀.includeData.1 W)
      (mt : FloerTargetModel st₀.includeData.1 Y) (A : W →L[ℝ] Y),
      RealizesFloerDerivativeOn ms mt A →
      ∀ (ms' : FloerSourceModel st₁.includeData.1 W')
      (mt' : FloerTargetModel st₁.includeData.1 Y') (A' : W' →L[ℝ] Y'),
      RealizesFloerDerivativeOn ms' mt' A' →
      ∀ (e : W ≃L[ℝ] W') (f : Y ≃L[ℝ] Y')
      (σ : PlaneCoord → (T.E ≃L[ℝ] T.E)),
      (∀ y : PlaneCoord, σ (y + planeDir 0) = σ y) →
      (∀ (x₁ x₂ : T.M), ContDiffOn ℝ ∞
        (fun y : PlaneCoord =>
          floerFibreCoord x₁ x₂ (floerPoint st₀.map y) (floerPoint st₁.map y)
            (σ y : T.E →L[ℝ] T.E))
        {y | floerPoint st₀.map y ∈ (extChartAt T.I x₁).source ∧
          floerPoint st₁.map y ∈ (extChartAt T.I x₂).source}) →
      (∀ y : PlaneCoord, ∀ v : T.E,
        σ y ((st₀.path.J (y 1)).endo (floerPoint st₀.map y) v) =
          (st₁.path.J (y 1)).endo (floerPoint st₁.map y) (σ y v)) →
      (∀ y : PlaneCoord, ∀ v w : T.E,
        T.σ.omega (floerPoint st₁.map y) (σ y v) (σ y w) =
          T.σ.omega (floerPoint st₀.map y) v w) →
      (∀ y : PlaneCoord, C ≤ |y 1| → σ y = ContinuousLinearEquiv.refl ℝ T.E) →
      (∀ (w : W) (ξ : PlaneCoord → T.E), ms.rel w ξ →
        ms'.rel (e w) (fun y => σ y (ξ y))) →
      (∀ (w : Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), mt.rel w η →
        mt'.rel (f w) (fun y => (σ y : T.E →L[ℝ] T.E).comp (η y))) →
      IsCompactOperator (fun w : W =>
        (((f.symm : Y' →L[ℝ] Y).comp
          ((A' : W' →L[ℝ] Y').comp (e : W →L[ℝ] W'))) - A) w)

/-- The base point of the operator path of a `FloerUnitaryLoop` is the base operator. -/
def FloerUnitaryLoopBasepoint : Prop :=
  ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ)
    (m : FloerModelledDatum T p q k δ) (L : FloerUnitaryLoop m),
    (L.path 0).val = m.op

end ImplicitAtlas.Full.EL
