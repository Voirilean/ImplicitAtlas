import Mathlib
import ImplicitAtlas.Specs.Full.GA.OrientationExistenceParts
import ImplicitAtlas.Impl.Full.GA.LineRank.Basic
import ImplicitAtlas.Impl.Full.GA.ScalarOrient.Basic
import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Basic
import ImplicitAtlas.Impl.Full.HA.LocalExcision.Basic
import ImplicitAtlas.Impl.Full.HA.ShuffleLeibniz.Basic
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic

/-!
# Orientation lines: the five facts of Pardon 4.1.1--4.1.2 and A.6.2--A.6.5, A.6.7

This module assembles `AllOrientationLineFacts` (card `PRATLAS-ORI-LINES`) from the six
completed building blocks:

* `ImplicitAtlas.Full.GA.Impl.LineRank.lineRanks` (`PRATLAS-ORI-LINES-RANK`): the obstruction
  line `ObsLine A.lab I R` and the actual chart lines `chartLine A I y R` (interior and boundary
  branches) are free of rank one over `R`, and every chart point carries a Euclidean chart of
  the stated dimension.
* `ImplicitAtlas.Full.GA.Impl.ScalarOrient.scalarExtension` (`PRATLAS-ORI-LINES-ORIENT`):
  `LocallyOrientableOver A R`.
* `ImplicitAtlas.Full.HA.Impl.LocalExcision.pointExcision` (`PRATLAS-ORI-LINES-EXC`): the real
  singular point excision.
* `ImplicitAtlas.Full.HA.Impl.ShuffleLeibniz.relativeShuffleLeibniz` (`PRATLAS-ORI-LINES-SHUF`):
  the relative shuffle Leibniz rule.
* `ImplicitAtlas.Full.HA.Impl.LocalCross.pointCrossLocalIso` (`PRATLAS-ORI-LINES-CROSS`): the
  actual point cross product is bijective at any pair of points carrying Euclidean charts.
* `ImplicitAtlas.Full.GA.Impl.ReliefStalk.stalkByRelief` (`PRATLAS-ORI-LINES-RELIEF`): the
  stalk identification by relief cycles.

The only new ingredient is `euclid_chart`: every finite-dimensional real normed space carries a
Euclidean chart at every point (the chart of a basis).  It transports the bijectivity of the
point cross product from Euclidean spaces to the model spaces `E_I` and `E_{J \ I}`, whose
origins are the factors of the three cross products in `NormalProductLaws`.
-/

open CategoryTheory
open ImplicitAtlas.Full
open ImplicitAtlas.Full.GA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence

/-- The dimension of the model space `E L I` is the sum of the label dimensions (`dimE L I`). -/
theorem finrank_E {ι : Type} (L : Labels.{0, 0} ι) (I : Finset ι) :
    Module.finrank ℝ (E L I) = dimE L I := by
  rw [Module.finrank_pi_fintype]
  exact Finset.sum_coe_sort I (fun a => L.dim a)

/-- Every finite-dimensional real normed space has a Euclidean chart based at any prescribed
point: a partial homeomorphism onto `EuclideanSpace ℝ (Fin n)` whose source contains the point.
It is the chart defined by a basis of `V`. -/
theorem euclid_chart (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (n : ℕ) (hn : Module.finrank ℝ V = n) (v : V) :
    ∃ e : PartialHomeomorph V (EuclideanSpace ℝ (Fin n)), v ∈ e.source := by
  have b : Basis (Fin n) ℝ V := Module.finBasisOfFinrankEq ℝ V hn
  have b' : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    Module.finBasisOfFinrankEq ℝ (EuclideanSpace ℝ (Fin n)) finrank_euclideanSpace_fin
  have c : V ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (b.equivFun.trans b'.equivFun.symm).toContinuousLinearEquiv
  refine ⟨c.toHomeomorph.toPartialHomeomorph, ?_⟩
  rw [Homeomorph.toPartialHomeomorph_source]
  exact Set.mem_univ v

/-- The Euclidean chart of the model space `E L I` at the origin, of dimension `dimE L I`. -/
theorem euclid_chart_zero {ι : Type} (L : Labels.{0, 0} ι) (I : Finset ι) :
    ∃ e : PartialHomeomorph (E L I) (EuclideanSpace ℝ (Fin (dimE L I))),
      (0 : E L I) ∈ e.source :=
  euclid_chart (E L I) (dimE L I) (finrank_E L I) 0

/-- **Obstruction cross product** (Pardon A.6.2): at the origins of the model spaces `E_I` and
`E_{J \ I}` the real point cross product is bijective. -/
theorem cross_obs (ι : Type) [DecidableEq ι] (X : Type) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (d : ℤ) (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R] (I J : Finset ι) :
    Function.Bijective (HA.pointCross R (HA.Impl.ShuffleLeibniz.relativeShuffleLeibniz R)
      (0 : E A.lab I) (0 : E A.lab (J \ I)) (dimE A.lab I) (dimE A.lab (J \ I))) := by
  obtain ⟨e, he⟩ := euclid_chart_zero A.lab I
  obtain ⟨f, hf⟩ := euclid_chart_zero A.lab (J \ I)
  exact HA.Impl.LocalCross.pointCrossLocalIso R _ _ _ _ _ e f he hf

/-- **Interior cross product** (Pardon A.6.3): at an interior regular point `y` of the chart `I`
and the origin of `E_{J \ I}`, with the Euclidean chart of `lineRanks`. -/
theorem cross_interior (ι : Type) [DecidableEq ι] (X : Type) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (d : ℤ) (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R] (I J : Finset ι)
    (y : A.Regular I) (hy : y.val ∉ A.charts.bd I) :
    Function.Bijective (HA.pointCross R (HA.Impl.ShuffleLeibniz.relativeShuffleLeibniz R)
      (y : A.Regular I) (0 : E A.lab (J \ I)) (regDim A I) (dimE A.lab (J \ I))) := by
  obtain ⟨e, he⟩ := (GA.Impl.LineRank.lineRanks ι X d A R).2.2.1 I y hy
  obtain ⟨f, hf⟩ := euclid_chart_zero A.lab (J \ I)
  exact HA.Impl.LocalCross.pointCrossLocalIso R _ _ _ _ _ e f he hf

/-- **Boundary cross product** (Pardon A.6.3): at a boundary point `y` of the chart `I` and the
origin of `E_{J \ I}`, with the Euclidean chart of `lineRanks`. -/
theorem cross_boundary (ι : Type) [DecidableEq ι] (X : Type) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (d : ℤ) (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R] (I J : Finset ι)
    (y : A.Regular I) (hy : y.val ∈ A.charts.bd I) :
    Function.Bijective (HA.pointCross R (HA.Impl.ShuffleLeibniz.relativeShuffleLeibniz R)
      (⟨y, hy⟩ : BoundaryRegular A I) (0 : E A.lab (J \ I)) (regDim A I - 1)
      (dimE A.lab (J \ I))) := by
  obtain ⟨e, he⟩ := (GA.Impl.LineRank.lineRanks ι X d A R).2.2.2 I y hy
  obtain ⟨f, hf⟩ := euclid_chart_zero A.lab (J \ I)
  exact HA.Impl.LocalCross.pointCrossLocalIso R _ _ _ _ _ e f he hf

/-- The normal product laws of Pardon A.6.2--A.6.3 for an atlas, built from the real point
excision, the relative shuffle Leibniz rule and the real point cross product.  In each of the
three cross products the second factor is the origin of `E_{J \ I}`, and the first factor is
respectively the origin of `E_I`, an interior regular point `y`, or a boundary point `y`; the
Euclidean charts are those of `euclid_chart` and those produced by `lineRanks`. -/
theorem normalProductLaws (ι : Type) [DecidableEq ι] (X : Type) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (d : ℤ) (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R] :
    NormalProductLaws A R :=
  ⟨HA.Impl.LocalExcision.pointExcision R, HA.Impl.ShuffleLeibniz.relativeShuffleLeibniz R,
    fun I J _ => cross_obs ι X d A R I J,
    fun I J _ y _ _ _ hy => cross_interior ι X d A R I J y hy,
    fun I J _ y _ _ _ hy => cross_boundary ι X d A R I J y hy⟩

/-- **All orientation line facts** (Pardon, Definitions 4.1.1--4.1.2 and A.6.2--A.6.5, A.6.7):
for a compact Hausdorff atlas whose labels carry integral units and which is locally orientable,
the obstruction lines and the actual chart lines are free of rank one over any commutative ring,
the atlas is locally orientable over that ring, the normal product laws hold for the real
singular theory, and the stalks of the regular locus are identified by relief cycles. -/
theorem allOrientationLineFacts : AllOrientationLineFacts := by
  intro ι instDecι X instTopX instCompX instT2X d A R instCommR hU hL
  exact ⟨(GA.Impl.LineRank.lineRanks ι X d A R).1, (GA.Impl.LineRank.lineRanks ι X d A R).2.1,
    GA.Impl.ScalarOrient.scalarExtension ι X d A R hU hL, normalProductLaws ι X d A R,
    GA.Impl.ReliefStalk.stalkByRelief ι X d A R⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence
