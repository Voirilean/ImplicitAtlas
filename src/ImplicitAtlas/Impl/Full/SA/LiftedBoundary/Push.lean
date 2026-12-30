import ImplicitAtlas.Impl.Full.SA.LiftedBoundary.Trace
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.ClassExist.Basic

/-! Pardon (4.4.1) and (4.2.12) at the chain level. -/
open CategoryTheory
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.BoundaryId
open ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.BdStalk
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.BdPushAux
noncomputable section
namespace ImplicitAtlas.Full.SA.LiftedBoundary
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 1000000

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)

abbrev Rel := (virtualRel A R h).obj (fullSupport X)

/-- The top-degree component of the virtual pushforward with the offset made explicit. -/
def pushAt : (Rel A R h).X d →ₗ[R] (vectorMinus R A.lab Finset.univ).X 0 :=
  ((VA.virtualPush A R h).f 0).hom.comp ((Rel A R h).XIsoOfEq (add_zero d).symm).hom.hom

theorem pushAt_boundary (t : (vectorMinus R A.lab Finset.univ).X 0 →ₗ[R] R)
    (hz : ∀ z, t ((vectorMinus R A.lab Finset.univ).d (-1) 0 z) = 0)
    (z : (Rel A R h).X (d-1)) : t (pushAt A R h ((Rel A R h).d (d-1) d z)) = 0 := by
  change t ((VA.virtualPush A R h).f 0 (((Rel A R h).XIsoOfEq (add_zero d).symm).hom
    ((Rel A R h).d (d-1) d z))) = 0
  rw [translate_d_cast]
  exact (congrArg t (ConcreteCategory.congr_hom ((VA.virtualPush A R h).comm (-1) 0)
    (((Rel A R h).XIsoOfEq (show d-1 = d + -1 by omega)).hom z)).symm).trans (hz _)

/-- (4.4.1), evaluated on a cochain of the boundary atlas. -/
def deltaAt : (Rel (dA A) R h).X (d-1) →ₗ[R] (Rel A R h).X d :=
  (((Rel A R h).XIsoOfEq (sub_add_cancel d 1)).hom.hom).comp
    ((((virtualBoundaryArrow A R h).app (fullSupport X)).f (d-1+1)).hom.comp
      (((bdIso A R h (fullSupport X)).inv.f (d-1)).hom))

theorem xcast_heq {S : Type} [CommRing S] (P : DR.Cochains S) {i j : ℤ}
    (e : i = j) (x : P.X i) : HEq ((P.XIsoOfEq e).hom x) x := by
  subst e
  rfl

/-- The equality holds before imposing any cocycle condition on the input. -/
theorem pushAt_delta (z : (Rel (dA A) R h).X (d-1)) :
    pushAt A R h (deltaAt A R h z) =
      (-HA.shiftSign R d) • pushAt (dA A) R h z := by
  let K := fullSupport X
  let x := bwd A R h K (d-1) z
  have ha : ((Rel A R h).XIsoOfEq (add_zero d).symm).hom (deltaAt A R h z) =
      sumCast (relDiagram A R h K) (by omega : d-1+1 = d+0)
        (HA.flagSumMap (bdDiagramArrow A R h K) (d-1+1) x) := by
    apply eq_of_heq
    refine (xcast_heq _ _ _).trans ?_
    refine HEq.trans ?_ (sumCast_heq _ _ _).symm
    exact xcast_heq (Rel A R h) (sub_add_cancel d 1)
      (HA.flagSumMap (bdDiagramArrow A R h K) (d-1+1) x)
  have hb : ((Rel (dA A) R h).XIsoOfEq (add_zero (d-1)).symm).hom z =
      sumCast (relDiagram (dA A) R h (bdK A K)) (add_zero (d-1)).symm
        (fwd A R h K (d-1) x) := by
    dsimp only [x]
    rw [fwd_bwd]
    exact eq_of_heq ((xcast_heq _ _ _).trans (sumCast_heq _ _ _).symm)
  have hs : -HA.shiftSign R d = sg R (d-1) := by
    have eq := sg_succ R (d-1)
    rw [sub_add_cancel] at eq
    rw [VA.BdClassAux.shiftSign_eq_sg, eq, neg_neg]
  unfold pushAt
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hs]
  exact (congrArg ((VA.virtualPush A R h).f 0).hom ha).trans
    ((push_total A R h (by omega) (add_zero (d-1)).symm x).trans
      (congrArg (sg R (d-1) • ·)
        (congrArg ((VA.virtualPush (dA A) R h).f 0).hom hb.symm)))

end ImplicitAtlas.Full.SA.LiftedBoundary
