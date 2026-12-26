import ImplicitAtlas.Specs.Full.EL.FloerDerivative
import ImplicitAtlas.Impl.Full.EL.EllipticFredholm.RowComparison
import ImplicitAtlas.Impl.Full.EL.CylindricalElliptic.FloerDictionaryRegression

/-!
# Regression: nodes with bubble end branches, and the Floer test section

* At a node joining two bubble ends the weighted row imposes `c_{e'} = glue · c_e` on the free
  constants, the ordinary row imposes the same condition on the centre values of the disc
  representatives, and `incSrcRep` carries the second to the first.
* The test section of `FloerLocalCoefficients` does not depend on the integer part of the lift,
  so no continuity of the lift modulo the period is needed.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.EL.PuncturedTargetRegression

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : CylindricalEllipticData ι}
  {k : ℕ} {δb δm : ℝ}

/-! ### 1. The vertical map on end values -/

theorem ordinaryEndModel_of_not_isMain (e : D.E) (h : ¬ (D.endData e).spectral.isMain) :
    ordinaryEndModel D δb δm e = none := by
  unfold ordinaryEndModel
  cases hs : (D.endData e).spectral with
  | bubble J A => rfl
  | main m => exact absurd (by rw [hs]; trivial) h

/-- At a bubble end the vertical map turns the centre value into the free constant. -/
theorem incSrcRep_const_of_not_isMain (u : OrdinaryTuple D) (e : D.E)
    (h : ¬ (D.endData e).spectral.isMain) :
    (incSrcRep D δb δm u).2.1 e = u.2 e 0 := by
  simp only [incSrcRep, ordinaryEndModel_of_not_isMain (δb := δb) (δm := δm) e h]

/-- The vertical map preserves the value at every node branch. -/
theorem isValue_incSrcRep (b : RowNodeBranch D) (u : OrdinaryTuple D) (v : ι → ℝ) :
    b.IsValue (weightedTrace D (incSrcRep D δb δm u)).1
        (weightedTrace D (incSrcRep D δb δm u)).2 v ↔
      b.IsValue (ordinaryTrace D u).1 (ordinaryTrace D u).2 v := by
  cases b with
  | core pt chart mem inCore => exact Iff.rfl
  | bubbleEnd e notMain =>
    change v = (incSrcRep D δb δm u).2.1 e ↔ v = u.2 e 0
    rw [incSrcRep_const_of_not_isMain u e notMain]

/-- The vertical map carries the ordinary matching of two bubble ends into the weighted one. -/
theorem incSrcRep_match_bubbleEnds (u : OrdinaryTuple D) {e e' : D.E}
    (h : ¬ (D.endData e).spectral.isMain) (h' : ¬ (D.endData e').spectral.isMain)
    (g : Matrix ι ι ℝ) (hu : u.2 e' 0 = g.mulVec (u.2 e 0)) :
    (incSrcRep D δb δm u).2.1 e' = g.mulVec ((incSrcRep D δb δm u).2.1 e) := by
  rw [incSrcRep_const_of_not_isMain u e h, incSrcRep_const_of_not_isMain u e' h']
  exact hu

/-! ### 2. The constraint at a node of two bubble ends -/

section Node

variable {L : LinearizedDatum ι} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {T : Type} {rep : X → T → Prop} {trace : T → SectionFamily L.data.A ι × (L.data.E → ι → ℝ)}
  {I : Type} {n : I → RowNode L.data}

/-- At a node of two bubble ends the constraint of a row is `c_{e'} = glue · c_e` on the end
values of any representative. -/
theorem node_bubbleEnds_iff (E : RowEvaluations L X rep trace n) (i : I) {e e' : L.data.E}
    {h : ¬ (L.data.endData e).spectral.isMain} {h' : ¬ (L.data.endData e').spectral.isMain}
    (hp : (n i).plus = .bubbleEnd e h) (hm : (n i).minus = .bubbleEnd e' h')
    (x : X) (u : T) (hu : rep x u) :
    Matrix.mulVec (n i).glue (E.plus i x) = E.minus i x ↔
      (trace u).2 e' = Matrix.mulVec (n i).glue ((trace u).2 e) := by
  have h1 := E.plus_spec i x u hu
  have h2 := E.minus_spec i x u hu
  rw [hp] at h1
  rw [hm] at h2
  change E.plus i x = (trace u).2 e at h1
  change E.minus i x = (trace u).2 e' at h2
  rw [h1, h2, eq_comm]

end Node

section Rows

variable {L : LinearizedDatum ι} {I : Type} {n : I → RowNode L.data}

/-- The weighted row: the condition is on the free constants. -/
theorem weighted_node_bubbleEnds_iff (R : ComparisonRealization L.data k δb δm)
    (E : RowEvaluations L R.XsW (wRep L k δb δm R) (weightedTrace L.data) n) (i : I)
    {e e' : L.data.E} {h : ¬ (L.data.endData e).spectral.isMain}
    {h' : ¬ (L.data.endData e').spectral.isMain}
    (hp : (n i).plus = .bubbleEnd e h) (hm : (n i).minus = .bubbleEnd e' h')
    (x : R.XsW) (s : SrcTuple L.data) (hs : R.relSW x s) :
    Matrix.mulVec (n i).glue (E.plus i x) = E.minus i x ↔
      s.2.1 e' = Matrix.mulVec (n i).glue (s.2.1 e) :=
  node_bubbleEnds_iff E i hp hm x s hs

/-- The ordinary row: the same condition on the centre values of the disc representatives. -/
theorem ordinary_node_bubbleEnds_iff (R : ComparisonRealization L.data k δb δm)
    (E : RowEvaluations L R.XsOrd (ordRep L k δb δm R) (ordinaryTrace L.data) n) (i : I)
    {e e' : L.data.E} {h : ¬ (L.data.endData e).spectral.isMain}
    {h' : ¬ (L.data.endData e').spectral.isMain}
    (hp : (n i).plus = .bubbleEnd e h) (hm : (n i).minus = .bubbleEnd e' h')
    (x : R.XsOrd) (u : OrdinaryTuple L.data) (hu : R.relSOrd x u) :
    Matrix.mulVec (n i).glue (E.plus i x) = E.minus i x ↔
      u.2 e' 0 = Matrix.mulVec (n i).glue (u.2 e 0) :=
  node_bubbleEnds_iff E i hp hm x u hu

end Rows

/-! ### 3. The test section of `FloerLocalCoefficients` -/

section TestSection

variable {X : FloerCylinderInput}

theorem liftMap_add_zsmul_planeDir (y : PlaneCoord) (m : ℤ) :
    X.liftMap (y + (m : ℝ) • planeDir 0) = X.liftMap y := by
  have h : Function.Periodic X.liftMap (planeDir 0) := fun y => liftMap_add_period X y
  rw [Int.cast_smul_eq_zsmul ℝ]
  exact h.zsmul m y

/-- The test section does not see the integer part of `lift b`. -/
theorem floerTest_modPeriod (P : FloerPatch X) (lift : PlaneCoord → PlaneCoord)
    (m : PlaneCoord → ℤ) (S : PlaneCoord → ((ι → ℝ) ≃L[ℝ] X.target.E))
    (g : PlaneCoord → X.target.E) :
    (fun b => (S b).symm (X.fromCoords P.base
      (P.uCoord (lift b + (m b : ℝ) • planeDir 0)) (g b))) =
    fun b => (S b).symm (X.fromCoords P.base (P.uCoord (lift b)) (g b)) := by
  funext b
  have h : P.uCoord (lift b + (m b : ℝ) • planeDir 0) = P.uCoord (lift b) := by
    show X.localChart P.base (X.liftMap (lift b + (m b : ℝ) • planeDir 0)) =
      X.localChart P.base (X.liftMap (lift b))
    rw [liftMap_add_zsmul_planeDir]
  rw [h]

end TestSection

end ImplicitAtlas.Impl.Full.EL.PuncturedTargetRegression
end
