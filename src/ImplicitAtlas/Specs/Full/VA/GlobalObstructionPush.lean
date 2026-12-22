import ImplicitAtlas.Impl.Full.VA.GlobalObstructionPush.RawPush

/-! # The global obstruction projection in locked coordinates
(Pardon v6 pp. 34–37, (4.2.7), (4.2.12), footnote 17)

Only `X rel ∂` is treated.  Pardon defines the structure maps of the hocolim as
`(#Γ_{J∖J'})⁻¹ ·` the transfer (4.2.8) and states that (4.2.12) is given by (4.2.7) on
the `p = 0` part and is zero on the rest.  In these weighted coordinates the literal
formula is not a chain map: on a strict edge `I < J` its boundary is
`(1 - w(J,I)) ·` the original projection (`raw_edge_defect`).  We therefore take
(4.2.7) literally on the isomorphic unweighted diagram (`weightedRawIso`) and pull it
back, so the locked vertex component is `w(I,∅) • partialPush`, `w(I,∅) = 1/#Γ_I`.
-/
open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)

/-- (4.2.12) on the normalized relative hocolim, in the locked coordinates. -/
def virtualPush :
    Offset.translate d ((virtualRel A R h).obj (fullSupport X)) ⟶
      vectorMinus R A.lab Finset.univ :=
  Offset.translateMap d (weightedRawIso A R h (fullSupport X)).hom ≫ rawPush A R

/-- The vertex component: `w(I,∅) = 1/#Γ_I` times (4.2.7). -/
theorem virtualPush_vertex (I : Finset ι) :
    Offset.translateMap d (HA.vertexIncl (relDiagram A R h (fullSupport X)) I) ≫
        virtualPush A R h =
      transitionWeight A.lab R h I ∅ • partialPush A R I I := by
  have hv : HA.vertexIncl (relDiagram A R h (fullSupport X)) I ≫
        HA.totalMap (toRawHom A R h (fullSupport X)) =
      (toRawHom A R h (fullSupport X)).app I I le_rfl ≫
        HA.vertexIncl (rawRelDiagram A R (fullSupport X)) I :=
    (HA.vertexIncl_naturality (toRawHom A R h (fullSupport X)) I).symm
  have hw : (toRawHom A R h (fullSupport X)).app I I le_rfl =
      transitionWeight A.lab R h I ∅ •
        𝟙 ((rawRelDiagram A R (fullSupport X)).obj I I le_rfl) := rfl
  have hcomp : ∀ {K L M : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ L) (g : L ⟶ M),
      Offset.translateMap d f ≫ Offset.translateMap d g = Offset.translateMap d (f ≫ g) :=
    fun f g => rfl
  have hsmul : ∀ {K L : CochainComplex (ModuleCat.{0} R) ℤ} (c : R) (f : K ⟶ L),
      Offset.translateMap d (c • f) = c • Offset.translateMap d f := by
    intro K L c f
    apply HomologicalComplex.Hom.ext
    rfl
  have h3 : HA.vertexIncl (relDiagram A R h (fullSupport X)) I ≫
        HA.totalMap (toRawHom A R h (fullSupport X)) =
      transitionWeight A.lab R h I ∅ •
        HA.vertexIncl (rawRelDiagram A R (fullSupport X)) I := by
    rw [hv, hw, Linear.smul_comp]
    exact congrArg (fun f => transitionWeight A.lab R h I ∅ • f) (Category.id_comp _)
  unfold virtualPush
  change Offset.translateMap d (HA.vertexIncl (relDiagram A R h (fullSupport X)) I) ≫
      Offset.translateMap d (HA.totalMap (toRawHom A R h (fullSupport X))) ≫ rawPush A R = _
  rw [← Category.assoc, hcomp, h3, hsmul, Linear.smul_comp]
  exact congrArg (fun f => transitionWeight A.lab R h I ∅ • f) (rawPush_vertex A R I)

/-- Equivalently, the vertex inclusion scaled by `#Γ_I` recovers (4.2.7). -/
theorem virtualPush_scaled_vertex (I : Finset ι) :
    (Nat.card (GA.Gamma A.lab I) : R) •
        (Offset.translateMap d (HA.vertexIncl (relDiagram A R h (fullSupport X)) I) ≫
          virtualPush A R h) =
      partialPush A R I I := by
  rw [virtualPush_vertex, smul_smul, mul_comm, weight_empty_mul_card, one_smul]

/-- The projection vanishes on every column of positive length. -/
theorem virtualPush_positive (q : ℤ) (p : ℕ)
    (x : HA.flagColumn (relDiagram A R h (fullSupport X)) (p+1) (d+q+((p+1 : ℕ) : ℤ))) :
    (virtualPush A R h).f q
      (HA.flagSumIn (relDiagram A R h (fullSupport X)) (p+1) (d+q) x) = 0 := by
  change (rawPush A R).f q
      (HA.flagSumMap (toRawHom A R h (fullSupport X)) (d+q)
        (HA.flagSumIn (relDiagram A R h (fullSupport X)) (p+1) (d+q) x)) = 0
  rw [HA.flagSumMap_in]
  exact rawPush_positive A R q p _

/-- First-order boundary cancellation on a strict edge in the locked coordinates:
the two weighted faces cancel after applying the weighted vertex components. -/
theorem weighted_edge_cancel (I J : Finset ι) (e : I ⊆ J) (q : ℤ)
    (x : ((partialRel A R I J).obj (fullSupport X)).X (d+q)) :
    transitionWeight A.lab R h J ∅ •
        ((partialPush A R J J).f q).hom
          ((((relTransfer A R I J e (Finset.Subset.refl J) (Finset.Subset.refl J)).app
            (fullSupport X)).f (d+q)).hom x) -
      transitionWeight A.lab R h I ∅ •
        ((partialPush A R I I).f q).hom
          (transitionWeight A.lab R h J I •
            ((((relTransfer A R I J (Finset.Subset.refl I) (Finset.Subset.refl I) e).app
              (fullSupport X)).f (d+q)).hom x)) = 0 := by
  have h1 : ((partialPush A R J J).f q).hom
        ((((relTransfer A R I J e (Finset.Subset.refl J) (Finset.Subset.refl J)).app
          (fullSupport X)).f (d+q)).hom x) = ((partialPush A R I J).f q).hom x :=
    congrArg (fun f => f.hom x) (relTransfer_partialPush_f A R I J e
      (Finset.Subset.refl J) (Finset.Subset.refl J) q)
  have h2 : ((partialPush A R I I).f q).hom
        ((((relTransfer A R I J (Finset.Subset.refl I) (Finset.Subset.refl I) e).app
          (fullSupport X)).f (d+q)).hom x) = ((partialPush A R I J).f q).hom x :=
    congrArg (fun f => f.hom x) (relTransfer_partialPush_f A R I J
      (Finset.Subset.refl I) (Finset.Subset.refl I) e q)
  rw [map_smul, h1, h2, smul_smul, mul_comm (transitionWeight A.lab R h I ∅),
    transitionWeight_comp A.lab R h ∅ I J (Finset.empty_subset _) e, sub_self]

/-- Applying the original projections literally to a weighted edge leaves the
boundary `(1 - w(J,I)) ·` (4.2.7); it is not assumed to vanish. -/
theorem raw_edge_defect (I J : Finset ι) (e : I ⊆ J) (q : ℤ)
    (x : ((partialRel A R I J).obj (fullSupport X)).X (d+q)) :
    ((partialPush A R J J).f q).hom
        ((((relTransfer A R I J e (Finset.Subset.refl J) (Finset.Subset.refl J)).app
          (fullSupport X)).f (d+q)).hom x) -
      ((partialPush A R I I).f q).hom
        (transitionWeight A.lab R h J I •
          ((((relTransfer A R I J (Finset.Subset.refl I) (Finset.Subset.refl I) e).app
            (fullSupport X)).f (d+q)).hom x)) =
      (1 - transitionWeight A.lab R h J I) • ((partialPush A R I J).f q).hom x := by
  have h1 : ((partialPush A R J J).f q).hom
        ((((relTransfer A R I J e (Finset.Subset.refl J) (Finset.Subset.refl J)).app
          (fullSupport X)).f (d+q)).hom x) = ((partialPush A R I J).f q).hom x :=
    congrArg (fun f => f.hom x) (relTransfer_partialPush_f A R I J e
      (Finset.Subset.refl J) (Finset.Subset.refl J) q)
  have h2 : ((partialPush A R I I).f q).hom
        ((((relTransfer A R I J (Finset.Subset.refl I) (Finset.Subset.refl I) e).app
          (fullSupport X)).f (d+q)).hom x) = ((partialPush A R I J).f q).hom x :=
    congrArg (fun f => f.hom x) (relTransfer_partialPush_f A R I J
      (Finset.Subset.refl I) (Finset.Subset.refl I) e q)
  rw [map_smul, h1, h2, sub_smul, one_smul]

/-- Exact vanishing criterion of the literal boundary defect:
it vanishes on an element iff `#Γ_{J∖I} - 1` kills its original projection. -/
theorem raw_edge_defect_eq_zero_iff (I J : Finset ι) (q : ℤ)
    (x : ((partialRel A R I J).obj (fullSupport X)).X (d+q)) :
    (1 - transitionWeight A.lab R h J I) • ((partialPush A R I J).f q).hom x = 0 ↔
      ((Nat.card (GA.Gamma A.lab (J \ I)) : R) - 1) • ((partialPush A R I J).f q).hom x = 0 := by
  have hwc := transitionWeight_spec A.lab R h J I
  generalize ((partialPush A R I J).f q).hom x = y
  have e1 : (Nat.card (GA.Gamma A.lab (J \ I)) : R) * (1 - transitionWeight A.lab R h J I) =
      (Nat.card (GA.Gamma A.lab (J \ I)) : R) - 1 := by
    rw [mul_sub, mul_one, mul_comm _ (transitionWeight A.lab R h J I), hwc]
  have e2 : transitionWeight A.lab R h J I * ((Nat.card (GA.Gamma A.lab (J \ I)) : R) - 1) =
      1 - transitionWeight A.lab R h J I := by
    rw [mul_sub, mul_one, hwc]
  constructor
  · intro H
    rw [← e1, mul_smul, H, smul_zero]
  · intro H
    rw [← e2, mul_smul, H, smul_zero]

/-- The defect vanishes when the added groups are trivial. -/
theorem raw_edge_defect_eq_zero_of_card_one (I J : Finset ι) (q : ℤ)
    (x : ((partialRel A R I J).obj (fullSupport X)).X (d+q))
    (hc : Nat.card (GA.Gamma A.lab (J \ I)) = 1) :
    (1 - transitionWeight A.lab R h J I) • ((partialPush A R I J).f q).hom x = 0 := by
  rw [raw_edge_defect_eq_zero_iff, hc, Nat.cast_one, sub_self, zero_smul]

end ImplicitAtlas.Full.VA
end
