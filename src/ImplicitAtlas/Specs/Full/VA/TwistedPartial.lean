import ImplicitAtlas.Impl.Full.VA.TwistedPartial.Projection
import ImplicitAtlas.Impl.Full.VA.TwistedPartial.Offset

/-! # Partial virtual cochains for a finite atlas (Pardon 4.2.2–5)

The obstruction projection is defined on the relative complex for all of X.
The transfers in this file are those of (4.2.8), before weighting the diagram.
-/
open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 1000000
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (I J : Finset ι)

/-- (4.2.7) in the displayed indexing. Its component at q goes from virtual
degree d+q to vector cochain degree q, both in ordinary chain degree dim E-q. -/
def partialPush :
    Offset.translate d ((partialRel A R I J).obj (fullSupport X)) ⟶
      vectorMinus R A.lab Finset.univ :=
  Offset.map d (GA.dimE A.lab Finset.univ : ℤ) (twistedObstruction A R I J)

/-- Original integer indexing of the virtual cochains, convenient for a
diagram of such maps with common codomain. -/
def partialPushUnshifted :
    (partialRel A R I J).obj (fullSupport X) ⟶
      (HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).obj
        (vectorChains R A.lab Finset.univ) :=
  (HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).map
    (twistedObstruction A R I J)

theorem partialPush_component (q : ℤ) (h : q ≤ (GA.dimE A.lab Finset.univ : ℤ)) :
    (partialPush A R I J).f q =
      ((twistedChains A R I J (fullSupport X)).extendXIso
        (chainIndex (d + (GA.dimE A.lab Finset.univ : ℤ))) (Offset.sourceEq d _ h)).hom ≫
      (twistedObstruction A R I J).f ((GA.dimE A.lab Finset.univ : ℤ)-q).toNat ≫
      ((vectorChains R A.lab Finset.univ).extendXIso
        (chainIndex (GA.dimE A.lab Finset.univ : ℤ)) (Offset.targetEq _ h)).inv := by
  exact dif_pos h

theorem partialPush_zero (q : ℤ) (h : (GA.dimE A.lab Finset.univ : ℤ) < q) :
    (partialPush A R I J).f q = 0 :=
  (vectorMinus_zero R A.lab Finset.univ q (by omega)).eq_of_tgt _ _

variable {I' J' : Finset ι} (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J)

/-- The triangle (4.2.8), (4.2.7) commutes on the entire cochain complex. -/
theorem relTransfer_partialPush :
    Offset.translateMap d ((relTransfer A R I J a b c).app (fullSupport X)) ≫
      partialPush A R I' J' = partialPush A R I J := by
  dsimp only [relTransfer, partialPush]
  rw [Offset.map_precomp, transfer_obstruction]

theorem relTransfer_partialPushUnshifted :
    (relTransfer A R I J a b c).app (fullSupport X) ≫ partialPushUnshifted A R I' J' =
      partialPushUnshifted A R I J := by
  dsimp only [relTransfer, partialPushUnshifted]
  rw [← Functor.map_comp, transfer_obstruction]

/-- Equivalent compatibility, expressed with the original components. -/
theorem relTransfer_partialPush_f (q : ℤ) :
    ((relTransfer A R I J a b c).app (fullSupport X)).f (d+q) ≫
      (partialPush A R I' J').f q = (partialPush A R I J).f q :=
  congrArg (fun f => f.f q) (relTransfer_partialPush A R I J a b c)

/-- Scalar bookkeeping at an edge: a later weighting of the transfer
also multiplies its composite with the vertex projection by the same factor.
There is no invertibility or averaging in this identity. -/
theorem weighted_transfer_push_apply (q : ℤ) (w t : R)
    (x : ((partialRel A R I J).obj (fullSupport X)).X (d+q)) :
    t • ((partialPush A R I' J').f q).hom
      (w • (((relTransfer A R I J a b c).app (fullSupport X)).f (d+q)).hom x) =
      (t * w) • ((partialPush A R I J).f q).hom x := by
  rw [map_smul, smul_smul]
  exact congrArg (fun z => (t * w) • z)
    (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (relTransfer_partialPush_f A R I J a b c q)) x)

/-- (4.2.6) is a transformation of the two unweighted diagrams over compacta. -/
theorem partialIncl_transfer :
    HA.KArrow.comp (partialIncl A R I J) (absTransfer A R I J a b c) =
      HA.KArrow.comp (relTransfer A R I J a b c) (partialIncl A R I' J') := by
  apply HA.KArrow.ext
  exact incl_transfer A R I J a b c

end ImplicitAtlas.Full.VA
end
