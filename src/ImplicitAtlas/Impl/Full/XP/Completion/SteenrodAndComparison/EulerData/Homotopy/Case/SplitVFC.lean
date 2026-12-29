import Mathlib
import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union.Additivity
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Push.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.Proof
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.Subatlas.Restrict
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass.Lifting
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.ReindexVFC

/-!
# Additivity of `VA.IsVFCWith` on any finite atlas split into two clopen `Piece`s

Direct generalization of `VirtualCycle.Boundary.Union.proved` (Lemma 5.2.3) from a literal
`Sum` atlas `P.union Q` to any finite atlas `GA.Atlas.ofPre S hS` decomposed by two pieces
`A : Union.Piece P S` and `B : Union.Piece Q S` satisfying `Union.Splits A B`.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

section SplitPiece

variable {R : Type} [CommRing R] {ι : Type} [DecidableEq ι] [Fintype ι]
  {lab : GA.Labels.{0,0} ι} {d : ℤ}
  {X Y Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
  {P : GA.PreAtlas X lab} {Q : GA.PreAtlas Y lab} {S : GA.PreAtlas Z lab}
  (hP : P.Valid d) (hQ : Q.Valid d) (hS : S.Valid d)

/-- Restrict a `Union.Piece` to the subatlas of all indices `T : Set ι`. -/
def pieceRestrict (A : Union.Piece P S) (T : Set ι) :
    Union.Piece ((GA.Atlas.ofPre P hP).restrictPre T) ((GA.Atlas.ofPre S hS).restrictPre T) where
  E :=
    { f := fun I => A.E.f (GA.upSet T I)
      emb := fun I => A.E.emb (GA.upSet T I)
      opn := fun I => A.E.opn (GA.upSet T I)
      reg := fun I z => A.E.reg (GA.upSet T I) z
      coord := fun I a z =>
        A.E.coord (GA.upSet T I) ⟨a.val.val, GA.mem_upSet.2 ⟨a.val.property, a.property⟩⟩ z
      act := fun I g z => A.E.act (GA.upSet T I) (GA.gammaUp g) z
      foot := fun I J z y' =>
        (GA.foot_restrict_iff (GA.Atlas.ofPre S hS).transitions I J (A.E.f (GA.upSet T J) z) y').trans
          ((A.E.foot (GA.upSet T I) (GA.upSet T J) z y').trans
            (exists_congr fun y => and_congr_right fun _ =>
              (GA.foot_restrict_iff (GA.Atlas.ofPre P hP).transitions I J z y).symm)) }
  j := A.j
  hj := A.hj
  base := A.base
  bd := fun I z => A.bd (GA.upSet T I) z

theorem splits_restrict (A : Union.Piece P S) (B : Union.Piece Q S)
    (W : Union.Splits A B) (T : Set ι) :
    Union.Splits (pieceRestrict hP hS A T) (pieceRestrict hQ hS B T) where
  disj J := W.disj (GA.upSet T J)
  cover J := W.cover (GA.upSet T J)

theorem framesPiece_restrict (A : Union.Piece P S) (T : Set ι)
    (hvP : GA.RestrictionValid (GA.Atlas.ofPre P hP) T)
    (hvS : GA.RestrictionValid (GA.Atlas.ofPre S hS) T)
    (OA : GA.OrientationSystem X R) (OC : GA.OrientationSystem Z R)
    (φ : ∀ x, OC.fiber (A.j x) →ₗ[R] OA.fiber x)
    (eA : GA.OrientationIdentification (GA.Atlas.ofPre P hP) R OA)
    (eC : GA.OrientationIdentification (GA.Atlas.ofPre S hS) R OC)
    (hL : A.FramesPiece hP hS OA OC φ eA eC) :
    (pieceRestrict hP hS A T).FramesPiece hvP hvS OA OC φ
      (VA.restrictFrames (GA.Atlas.ofPre P hP) T hvP R OA eA)
      (VA.restrictFrames (GA.Atlas.ofPre S hS) T hvS R OC eC) := by
  intro I x y p p' s w
  let yA : (GA.Atlas.ofPre P hP).Regular (GA.upSet T I) := y
  let b := eA (GA.upSet T I) x yA (VA.restrict_foot (GA.Atlas.ofPre P hP) T hvP p) (φ x s)
    (VA.obsReindex lab T I R w)
  let a := (eqToIso (VA.chartLine_restrict (GA.Atlas.ofPre P hP) T hvP R I y)).toLinearEquiv.symm b
  have hab : HEq a b := shrinkAssembly_symm_heq _ _
  have key := Union.chartPush_restrict_heq R (GA.Atlas.ofPre P hP) (GA.Atlas.ofPre S hS) T
    hvP hvS I ((pieceRestrict hP hS A T).reg hvP hvS I)
    ((pieceRestrict hP hS A T).reg_injective hvP hvS I)
    ((pieceRestrict hP hS A T).reg_bd hvP hvS I) rfl rfl y a b hab
  change (eqToIso (VA.chartLine_restrict (GA.Atlas.ofPre S hS) T hvS R I
      ((pieceRestrict hP hS A T).reg hvP hvS I y))).toLinearEquiv.symm
    (eC (GA.upSet T I) (A.j x) (A.reg hP hS (GA.upSet T I) yA)
      (VA.restrict_foot (GA.Atlas.ofPre S hS) T hvS p') s (VA.obsReindex lab T I R w)) =
    VA.chartPush ((GA.Atlas.ofPre P hP).restrict T hvP) ((GA.Atlas.ofPre S hS).restrict T hvS)
      R I ((pieceRestrict hP hS A T).reg hvP hvS I)
      ((pieceRestrict hP hS A T).reg_injective hvP hvS I)
      ((pieceRestrict hP hS A T).reg_bd hvP hvS I) rfl y a
  refine eq_of_heq ((shrinkAssembly_symm_heq _ _).trans (HEq.trans ?_ key.symm))
  exact heq_of_eq (hL (GA.upSet T I) x yA (VA.restrict_foot (GA.Atlas.ofPre P hP) T hvP p)
    (VA.restrict_foot (GA.Atlas.ofPre S hS) T hvS p') s (VA.obsReindex lab T I R w))

/-- If `GA.Atlas.ofPre S hS` splits into two clopen pieces `A : Piece P S` and `B : Piece Q S`,
then `[Z]^vir = [X]^vir ⊕ [Y]^vir` on classes corresponding via `PushCorresponds`. -/
theorem vfc_add_of_splits
    (A : Union.Piece P S) (B : Union.Piece Q S) (W : Union.Splits A B)
    (h : GA.UnitsAt lab R)
    (OA : GA.OrientationSystem X R) (OB : GA.OrientationSystem Y R) (OC : GA.OrientationSystem Z R)
    (eA : GA.OrientationIdentification (GA.Atlas.ofPre P hP) R OA)
    (eB : GA.OrientationIdentification (GA.Atlas.ofPre Q hQ) R OB)
    (eC : GA.OrientationIdentification (GA.Atlas.ofPre S hS) R OC)
    (hloA : GA.LocallyOrientable (GA.Atlas.ofPre P hP))
    (hloB : GA.LocallyOrientable (GA.Atlas.ofPre Q hQ))
    (hcA : GA.CompatibleIdentification (GA.Atlas.ofPre P hP) R OA eA)
    (hcB : GA.CompatibleIdentification (GA.Atlas.ofPre Q hQ) R OB eB)
    (θA : (VA.vanishingOpen OC (GA.Atlas.ofPre S hS).boundary).Hom
      (HA.directOpen A.j (VA.vanishingOpen OA (GA.Atlas.ofPre P hP).boundary)))
    (θB : (VA.vanishingOpen OC (GA.Atlas.ofPre S hS).boundary).Hom
      (HA.directOpen B.j (VA.vanishingOpen OB (GA.Atlas.ofPre Q hQ).boundary)))
    (φA : ∀ x, OC.fiber (A.j x) →ₗ[R] OA.fiber x)
    (φB : ∀ y, OC.fiber (B.j y) →ₗ[R] OB.fiber y)
    (hφA : ∀ (U : Opens Z) (x : X) (hx : A.j x ∈ U)
      (a : (VA.vanishingOpen OC (GA.Atlas.ofPre S hS).boundary).obj U),
      φA x (HA.openGerm OC.openModule U (A.j x) hx a.1) =
        HA.openGerm OA.openModule (Opens.comap A.j U) x hx ((θA.app (op U)).hom a).1)
    (hφB : ∀ (U : Opens Z) (y : Y) (hy : B.j y ∈ U)
      (a : (VA.vanishingOpen OC (GA.Atlas.ofPre S hS).boundary).obj U),
      φB y (HA.openGerm OC.openModule U (B.j y) hy a.1) =
        HA.openGerm OB.openModule (Opens.comap B.j U) y hy ((θB.app (op U)).hom a).1)
    (hLA : A.FramesPiece hP hS OA OC φA eA eC)
    (hLB : B.FramesPiece hQ hS OB OC φB eB eC)
    (vA : HA.compactCechH (VA.orientationComplex OA (GA.Atlas.ofPre P hP).boundary) d →ₗ[R] R)
    (vB : HA.compactCechH (VA.orientationComplex OB (GA.Atlas.ofPre Q hQ).boundary) d →ₗ[R] R)
    (vC : HA.compactCechH (VA.orientationComplex OC (GA.Atlas.ofPre S hS).boundary) d →ₗ[R] R)
    (hvA : VA.IsVFCWith (GA.Atlas.ofPre P hP) R h OA eA vA)
    (hvB : VA.IsVFCWith (GA.Atlas.ofPre Q hQ) R h OB eB vB)
    (hvC : VA.IsVFCWith (GA.Atlas.ofPre S hS) R h OC eC vC)
    (aC : HA.compactCechH (VA.orientationComplex OC (GA.Atlas.ofPre S hS).boundary) d)
    (aA : HA.compactCechH (VA.orientationComplex OA (GA.Atlas.ofPre P hP).boundary) d)
    (aB : HA.compactCechH (VA.orientationComplex OB (GA.Atlas.ofPre Q hQ).boundary) d)
    (haA : VA.PushCorresponds A.j (VA.vanishingOpen OA (GA.Atlas.ofPre P hP).boundary) d
      (HA.coefficient (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap θA)) d aC) aA)
    (haB : VA.PushCorresponds B.j (VA.vanishingOpen OB (GA.Atlas.ofPre Q hQ).boundary) d
      (HA.coefficient (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap θB)) d aC) aB) :
    vC aC = vA aA + vB aB := by
  let T : Finset ι := Finset.univ
  have tA : GA.CoversBy (GA.Atlas.ofPre P hP) (↑T : Set ι) := by
    rw [Finset.coe_univ]; exact GA.isSubatlas_univ _
  have tB : GA.CoversBy (GA.Atlas.ofPre Q hQ) (↑T : Set ι) := by
    rw [Finset.coe_univ]; exact GA.isSubatlas_univ _
  have tC : GA.CoversBy (GA.Atlas.ofPre S hS) (↑T : Set ι) := by
    rw [Finset.coe_univ]; exact GA.isSubatlas_univ _
  obtain ⟨hvA', uA, jA, cA, τA, hjA, sqA, hτA, rfl⟩ := hvA.2.2 T tA
  obtain ⟨hvB', uB, jB, cB, τB, hjB, sqB, hτB, rfl⟩ := hvB.2.2 T tB
  obtain ⟨hvC', uC, jC, cC, τC, hjC, sqC, hτC, rfl⟩ := hvC.2.2 T tC
  have h' := VA.unitsAt_restrict (GA.Atlas.ofPre S hS) (↑T : Set ι) hvC' R h
  have WT := splits_restrict hP hQ hS A B W (↑T : Set ι)
  have hloA' := GA.UniversalIdent.locallyOrientable_restrict hvA' hloA
  have hloB' := GA.UniversalIdent.locallyOrientable_restrict hvB' hloB
  have heA' := GA.UniversalIdent.compatible_restrict hvA' OA eA hcA
  have heB' := GA.UniversalIdent.compatible_restrict hvB' OB eB hcB
  have pureA : HA.comparison (VA.virtualRel ((GA.Atlas.ofPre P hP).restrict (↑T : Set ι) hvA') R h') :=
    ImplicitAtlas.Full.XP.cech_purity_proved.2.2 R X _
      (ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass.virtualRel_pure
        ((GA.Atlas.ofPre P hP).restrict (↑T : Set ι) hvA') R h' OA hloA' uA _ heA')
  have pureB : HA.comparison (VA.virtualRel ((GA.Atlas.ofPre Q hQ).restrict (↑T : Set ι) hvB') R h') :=
    ImplicitAtlas.Full.XP.cech_purity_proved.2.2 R Y _
      (ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass.virtualRel_pure
        ((GA.Atlas.ofPre Q hQ).restrict (↑T : Set ι) hvB') R h' OB hloB' uB _ heB')
  have starA := (pieceRestrict hP hS A (↑T : Set ι)).zerothMap_rho hvA' hvC' OA OC θA φA hφA
    h' jC uA uC _ _ (pieceRestrict hQ hS B (↑T : Set ι)) hvB' WT hloA' heA' jA hjA hjC
    (framesPiece_restrict hP hS A (↑T : Set ι) hvA' hvC' OA OC φA eA eC hLA)
  have starB := (pieceRestrict hQ hS B (↑T : Set ι)).zerothMap_rho hvB' hvC' OB OC θB φB hφB
    h' jC uB uC _ _ (pieceRestrict hP hS A (↑T : Set ι)) hvA' WT.symm hloB' heB' jB hjB hjC
    (framesPiece_restrict hQ hS B (↑T : Set ι) hvB' hvC' OB OC φB eB eC hLB)
  have trA := (pieceRestrict hP hS A (↑T : Set ι)).transfer hvA' hvC'
    (pieceRestrict hQ hS B (↑T : Set ι)) hvB' h' OA OC θA jA jC WT starA cA cC sqA sqC pureA
    aC aA haA
  have trB := (pieceRestrict hQ hS B (↑T : Set ι)).transfer hvB' hvC'
    (pieceRestrict hP hS A (↑T : Set ι)) hvA' h' OB OC θB jB jC WT.symm starB cB cC sqB sqC pureB
    aC aB haB
  have sum := (pieceRestrict hP hS A (↑T : Set ι)).pushClass_add hvA' hvC'
    (pieceRestrict hQ hS B (↑T : Set ι)) hvB' h' WT (cC.symm aC)
  have eA_eq : cA.symm aA = _ := cA.symm_apply_eq.mpr trA.symm
  have eB_eq : cB.symm aB = _ := cB.symm_apply_eq.mpr trB.symm
  have tA' : τA = τC := trace_unique _ h' hτA hτC
  have tB' : τB = τC := trace_unique _ h' hτB hτC
  change τC (VA.virtualPushClass ((GA.Atlas.ofPre S hS).restrict (↑T : Set ι) hvC') R h' (cC.symm aC)) =
    τA (VA.virtualPushClass ((GA.Atlas.ofPre P hP).restrict (↑T : Set ι) hvA') R h' (cA.symm aA)) +
      τB (VA.virtualPushClass ((GA.Atlas.ofPre Q hQ).restrict (↑T : Set ι) hvB') R h' (cB.symm aB))
  rw [eA_eq, eB_eq, tA', tB']
  exact (congrArg τC sum).trans (map_add τC _ _)

end SplitPiece

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

end
