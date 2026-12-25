import ImplicitAtlas.Specs.Full.EL.WeightedInclusion

/-! Coordinate and representative compatibility for the vertical inclusions of (B.5.7). -/
noncomputable section
namespace ImplicitAtlas.Full.EL

theorem norm_bubbleParam (dir : EndDirection) (N : ℝ) (y : PlaneCoord) :
    ‖bubbleParam dir N y‖ = Real.exp (-(dir.region N).distance y) := by
  let r := Real.exp (-(dir.region N).distance y)
  let θ := -dir.outwardSign * (2 * Real.pi) * y 0
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]
  change Real.sqrt ((r * Real.cos θ)^2 + (r * Real.sin θ)^2) = r
  rw [mul_pow, mul_pow, ← mul_add, add_comm (Real.cos θ ^ 2), Real.sin_sq_add_cos_sq,
    mul_one, Real.sqrt_sq (Real.exp_pos _).le]

theorem bubbleParam_mem (dir : EndDirection) (N : ℝ) (y : PlaneCoord)
    (hy : y ∈ (dir.region N).strip) :
    bubbleParam dir N y ∈ bubbleDisc ∧ bubbleParam dir N y ≠ 0 := by
  have hd : 0 < (dir.region N).distance y := by
    cases dir
    · exact sub_pos.mpr hy
    · exact sub_pos.mpr hy
  constructor
  · rw [bubbleDisc, Metric.mem_ball, dist_zero_right, norm_bubbleParam, Real.exp_lt_one_iff]
    exact neg_neg_of_pos hd
  · intro h
    have h' := norm_bubbleParam dir N y
    rw [h, norm_zero] at h'
    exact (Real.exp_pos _).ne' h'.symm

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Both local Sobolev conditions in the restored chart are the very
conditions on the corresponding core of the compact normalization. -/
theorem normalized_disc_conditions {Surf A : Type} [Fintype A]
    (B : CompactNormalizedBundle Surf A ι) (a : A) (ha : B.S.core a = bubbleDisc)
    (k : ℕ) (u η : SectionFamily A ι)
    (hu : IsSobolevSection B.S B.T k 2 u) (hη : IsSobolevSection B.S B.F (k-1) 2 η) :
    IsChartSobolevVec bubbleDisc k 2 (u a) ∧
    IsChartSobolevVec bubbleDisc (k-1) 2 (η a) := by
  rw [← ha]
  exact ⟨hu.2 a, hη.2 a⟩

variable (D : CylindricalEllipticData ι) (δb δm : ℝ)

/-- Undoing conjugation and restoring the free mode recovers the actual
ordinary function on the punctured chart, also for a negative end. -/
theorem srcEndExpr_incSrcRep (u : OrdinaryTuple D) (e : D.E) :
    srcEndExpr D δb δm (incSrcRep D δb δm u) e = ordinarySrcExpr D δb δm u e := by
  funext y
  cases h : (D.endData e).spectral with
  | main m =>
    simp [srcEndExpr, incSrcRep, ordinarySrcExpr, ordinaryEndModel,
      comparisonWeights, CylindricalEllipticData.endWeight, h, EndSpectralData.weight]
  | bubble J A =>
    simp only [srcEndExpr, incSrcRep, ordinarySrcExpr, ordinaryEndModel,
      comparisonWeights, CylindricalEllipticData.endWeight, h, EndSpectralData.weight]
    rw [smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero,
      one_smul, add_sub_cancel]

/-- Since the compatibility migration the ordinary weak equation is, by
definition, the weak equation of the cylindrical model on the actual
representatives `incSrcRep D δb δm u`, `incTgtRep D η`. -/
theorem ordinaryWeakImage_iff (u η : OrdinaryTuple D) :
    IsOrdinaryWeakImage D δb δm u η ↔
      IsWeakImage D δb δm (incSrcRep D δb δm u) (incTgtRep D η) :=
  Iff.rfl

/-- Regression for the former explicit definition of `IsOrdinaryWeakImage`.
The core part is the actual weak equation `IsWeakImage` of the cylindrical
model on the representatives `incSrcRep D δb δm u`, `incTgtRep D η`, kept as
is so that it follows whatever the model imposes on the core; the end part
is spelled out independently, through `srcEndExpr_incSrcRep`, on the
ordinary source expression in cylinder coordinates on the strips. -/
theorem ordinaryWeakImage_iff_explicit (u η : OrdinaryTuple D) :
    IsOrdinaryWeakImage D δb δm u η ↔
      IsWeakImage D δb δm (incSrcRep D δb δm u) (incTgtRep D η) ∧
      ∀ e, (D.endData e).op.WeakEquation (D.endData e).region.strip
        (ordinarySrcExpr D δb δm u e) ((incTgtRep D η).2 e) := by
  simp only [IsOrdinaryWeakImage]
  constructor
  · intro h
    refine ⟨h, fun e => ?_⟩
    have hEnd := h.2 e
    rw [srcEndExpr_incSrcRep] at hEnd
    exact hEnd
  · exact fun h => h.1

/-- On representatives the top-row weak equation follows from the
bottom-row equation by substitution into the cylinder chart. -/
theorem ComparisonRealization.ordinary_image_weighted {k : ℕ}
    (R : ComparisonRealization D k δb δm) (x : R.XsOrd) (u η : OrdinaryTuple D)
    (hu : R.relSOrd x u) (hη : R.relTOrd (R.opOrd x) η) :
    IsWeakImage D δb δm (incSrcRep D δb δm u) (incTgtRep D η) :=
  (ordinaryWeakImage_iff D δb δm u η).mp (R.realizesOrd x u η hu hη)

end ImplicitAtlas.Full.EL
end
