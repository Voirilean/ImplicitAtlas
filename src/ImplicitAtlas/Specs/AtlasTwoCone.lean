import ImplicitAtlas.Specs.TwoChartFootprints
import ImplicitAtlas.Specs.TwoChartCone

/-!
# The two-chart cone of an atlas

Pardon §2.3.4 (2.3.11)–(2.3.16), pp. 22–23.  The ordered indices α, β
are represented by false, true.  Both outer charts retain the free factor.
-/

open CategoryTheory
noncomputable section
namespace ImplicitAtlas

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {d : ℤ} (A : Atlas X Bool d)

/-- Obstruction projection from the left outer chart. -/
def pairP : C(A.charts.space {false} × VFC.Rn (A.charts.dim true),
    VFC.Rn (A.charts.dim false) × VFC.Rn (A.charts.dim true)) where
  toFun x := (outerCoord A false x.1, x.2)
  continuous_toFun := by fun_prop

/-- Obstruction projection from the right outer chart. -/
def pairQ : C(VFC.Rn (A.charts.dim false) × A.charts.space {true},
    VFC.Rn (A.charts.dim false) × VFC.Rn (A.charts.dim true)) where
  toFun x := (x.1, outerCoord A true x.2)
  continuous_toFun := by fun_prop

/-- The footprint inclusion (2.3.13) at t = 1, with the β factor free. -/
def pairU : C(↥{z | pairCoord A true z = 0} × VFC.Rn (A.charts.dim true),
    A.charts.space {false} × VFC.Rn (A.charts.dim true)) where
  toFun x := (pairLeg A false x.1, x.2)
  continuous_toFun := by fun_prop

/-- The footprint inclusion (2.3.16) at t = 0, with the α factor free. -/
def pairV : C(VFC.Rn (A.charts.dim false) × ↥{z | pairCoord A false z = 0},
    VFC.Rn (A.charts.dim false) × A.charts.space {true}) where
  toFun x := (x.1, pairLeg A true x.2)
  continuous_toFun := by fun_prop

/-- Both legs at t = 1 preserve the same obstruction vector. -/
theorem pairHU : (pairP A).comp (pairU A) =
    (obstruction (pairCoord A false) (pairCoord A true)).comp
      (atOne (pairCoord A false) (pairCoord A true)) := by
  apply ContinuousMap.ext
  intro x
  exact Prod.ext (outerCoord_pairLeg A false x.1) rfl

/-- Both legs at t = 0 preserve the same obstruction vector. -/
theorem pairHV : (pairQ A).comp (pairV A) =
    (obstruction (pairCoord A false) (pairCoord A true)).comp
      (atZero (pairCoord A false) (pairCoord A true)) := by
  apply ContinuousMap.ext
  intro x
  exact Prod.ext rfl (outerCoord_pairLeg A true x.2)

/-- Cone of the signed relative chain arrow (2.3.12) in the common grading. -/
abbrev atlasTwoCone : CochainComplex (ModuleCat.{0} ℚ) ℤ :=
  twoCone (pairCoord A false) (pairCoord A true) (pairP A) (pairQ A)
    (pairU A) (pairV A) (pairHU A) (pairHV A)
    (d + (A.charts.dim false : ℤ) + (A.charts.dim true : ℤ))

/-- Push on the three target terms, extended by zero on the shifted source. -/
def atlasTwoPush : atlasTwoCone A ⟶
    (chainRegrade (d + (A.charts.dim false : ℤ) + (A.charts.dim true : ℤ))).obj
      (relativeChains {w : VFC.Rn (A.charts.dim false) × VFC.Rn (A.charts.dim true) | w ≠ 0}) :=
  twoConePush (pairCoord A false) (pairCoord A true) (pairP A) (pairQ A)
    (pairU A) (pairV A) (pairHU A) (pairHV A)
    (d + (A.charts.dim false : ℤ) + (A.charts.dim true : ℤ))

end ImplicitAtlas
end
