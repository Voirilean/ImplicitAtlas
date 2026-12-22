import ImplicitAtlas.Impl.Full.VA.WeightedIntervals.Order
import ImplicitAtlas.Specs.Full.VA.TwistedPartial
import ImplicitAtlas.Specs.Full.HA.IntervalTotalization

/-! # Pardon, Definition 4.2.6, equations (4.2.8)–(4.2.10)

The raw maps are those of the partial complexes. Weighting an interval
diagram leaves every object unchanged, including all boundary-cone signs.
-/
open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

section Weighting
variable {ι : Type} [DecidableEq ι] [Fintype ι] (L : GA.Labels.{0,0} ι)
  (R : Type) [CommRing R] (h : GA.UnitsAt L R)

/-- Weight the right endpoint only. Thus a face increasing the left
endpoint and fixing the right endpoint retains its original map. -/
def weightRight (F : HA.Diagram R (Finset ι)) : HA.Diagram R (Finset ι) where
  obj := F.obj
  map {_ J _ J'} e e' a b := transitionWeight L R h J J' • F.map e e' a b
  map_id e := by simp only [transitionWeight_self, one_smul, F.map_id]
  map_comp e e' e'' a b c d := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul,
      transitionWeight_comp L R h _ _ _ d b, F.map_comp]

theorem weightRight_left (F : HA.Diagram R (Finset ι)) {I I' J : Finset ι}
    (e : I ≤ J) (e' : I' ≤ J) (a : I ≤ I') :
    (weightRight L R h F).map e e' a le_rfl = F.map e e' a le_rfl := by
  dsimp only [weightRight]
  rw [transitionWeight_self, one_smul]

end Weighting

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
  (K : KSet X)

/-- The unweighted relative diagram from (4.2.8). -/
def rawRelDiagram : HA.Diagram R (Finset ι) where
  obj I J _ := (partialRel A R I J).obj K
  map {I J _ _} _ e' a b := (relTransfer A R I J a e' b).app K
  map_id {I J} e := by
    exact congrArg (fun f => f.app K) (relTransfer_id A R I J e)
  map_comp {I J _ _ _ _} _ e' e'' a b c f := by
    exact congrArg (fun u => u.app K) (relTransfer_comp A R I J a e' b c e'' f)

/-- Normalized interval diagram for (4.2.10). -/
def relDiagram : HA.Diagram R (Finset ι) :=
  weightRight A.lab R h (rawRelDiagram A R K)

theorem relDiagram_obj (I J : Finset ι) (e : I ≤ J) :
    (relDiagram A R h K).obj I J e = (partialRel A R I J).obj K := rfl

theorem relDiagram_map (I J I' J' : Finset ι) (e : I ≤ J) (e' : I' ≤ J')
    (a : I ≤ I') (b : J' ≤ J) :
    (relDiagram A R h K).map e e' a b =
      transitionWeight A.lab R h J J' • (relTransfer A R I J a e' b).app K := rfl

theorem relDiagram_map_f (I J I' J' : Finset ι) (e : I ≤ J) (e' : I' ≤ J')
    (a : I ≤ I') (b : J' ≤ J) (q : ℤ) :
    ((relDiagram A R h K).map e e' a b).f q =
      transitionWeight A.lab R h J J' • ((relTransfer A R I J a e' b).app K).f q := rfl

/-- The unweighted absolute diagram from (4.2.8). -/
def rawAbsDiagram : HA.Diagram R (Finset ι) where
  obj I J _ := (partialAbs A R I J).obj K
  map {I J _ _} _ e' a b := (absTransfer A R I J a e' b).app K
  map_id {I J} e := by
    exact congrArg (fun f => f.app K) (absTransfer_id A R I J e)
  map_comp {I J _ _ _ _} _ e' e'' a b c f := by
    exact congrArg (fun u => u.app K) (absTransfer_comp A R I J a e' b c e'' f)

/-- Normalized interval diagram for (4.2.9). -/
def absDiagram : HA.Diagram R (Finset ι) :=
  weightRight A.lab R h (rawAbsDiagram A R K)

theorem absDiagram_obj (I J : Finset ι) (e : I ≤ J) :
    (absDiagram A R h K).obj I J e = (partialAbs A R I J).obj K := rfl

theorem absDiagram_map (I J I' J' : Finset ι) (e : I ≤ J) (e' : I' ≤ J')
    (a : I ≤ I') (b : J' ≤ J) :
    (absDiagram A R h K).map e e' a b =
      transitionWeight A.lab R h J J' • (absTransfer A R I J a e' b).app K := rfl

theorem absDiagram_map_f (I J I' J' : Finset ι) (e : I ≤ J) (e' : I' ≤ J')
    (a : I ≤ I') (b : J' ≤ J) (q : ℤ) :
    ((absDiagram A R h K).map e e' a b).f q =
      transitionWeight A.lab R h J J' • ((absTransfer A R I J a e' b).app K).f q := rfl

/-- Multiplying both arrows by the same right-end scalar preserves
the square with the canonical relative-to-absolute inclusion (4.2.6). -/
theorem weighted_incl_transfer (I J I' J' : Finset ι) (e : I ≤ J) (e' : I' ≤ J')
    (a : I ≤ I') (b : J' ≤ J) :
    (partialIncl A R I J).app K ≫ (absDiagram A R h K).map e e' a b =
      (relDiagram A R h K).map e e' a b ≫ (partialIncl A R I' J').app K := by
  rw [absDiagram_map, relDiagram_map, Linear.comp_smul, Linear.smul_comp,
      incl_transfer]

end ImplicitAtlas.Full.VA
end
