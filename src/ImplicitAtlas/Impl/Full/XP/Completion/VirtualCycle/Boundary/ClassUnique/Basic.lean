import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedConeSequence.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.SheafEquivalence
import ImplicitAtlas.Impl.Full.VA.PartialOrientation.Rel.Basic

/-!
# The connecting relation on compact Čech cohomology is single valued

For a short sequence `0 → F → G → H → 0` of compact modules, a datum for `CechConnects`
gives the class `(-φ, γ)` in the Čech cohomology of `cone(u)`. It maps to `a` under
`cone(u) → H`, which is injective on `Ȟ` (Pardon, Lemma A.4.20), and its projection to
`F[1]` represents `-b`.
-/

open CategoryTheory ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.CompactCech
open ImplicitAtlas.Full.HA.CompactCech.NormConeSeq
open scoped Classical

noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

/- The generic lemmas live below `HA.CompactCech`, so that the compact Čech names take priority
over the older root-namespace ones. -/
namespace ImplicitAtlas.Full.HA.CompactCech.BoundaryClassUnique

variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- Column refinement commutes with the identification of the internal degree of a shift. -/
theorem refineCol_shift {n m : ℕ} (C : CompactCover X n) (D : CompactCover X m)
    (f : Fin m → Fin n) (h : C.Refines D f) (F : KComplex R X) (p : ℕ) {i j : ℤ}
    (e : i + 1 = j) (x : CechColumn C (objectwiseShift F 1) p i) :
    castL D F p e (refineCol C D f h (objectwiseShift F 1) p i x) =
      refineCol C D f h F p j (castL C F p e x) := by
  subst e
  rw [castL_self, castL_self]
  rfl

/-- The shift identification of total complexes commutes with refinement. -/
theorem shiftGradedTo_refine {n m : ℕ} (C : CompactCover X n) (D : CompactCover X m)
    (f : Fin m → Fin n) (h : C.Refines D f) (F : KComplex R X) (q : ℤ)
    (x : CechGraded C (objectwiseShift F 1) q) :
    shiftGradedTo D F q ((cechRefine C D f h (objectwiseShift F 1)).f q x) =
      (cechRefine C D f h F).f (q + 1) (shiftGradedTo C F q x) := by
  funext p
  have e : (q - (p : ℤ)) + 1 = (q + 1) - (p : ℤ) := by omega
  change ((-1 : R) ^ p) • castL D F p e
      (refineCol C D f h (objectwiseShift F 1) p (q - (p : ℤ)) (x p)) =
    refineCol C D f h F p ((q + 1) - (p : ℤ)) (((-1 : R) ^ p) • castL C F p e (x p))
  rw [map_smul, refineCol_shift]

/-- A `CechConnects` datum gives a cone cocycle over the same cover. -/
theorem cone_datum (S : KShortComplex R X) (q : ℤ)
    (a : compactCechH (moduleKComplex S.H) q)
    (b : compactCechH (moduleKComplex S.F) (q + 1))
    (H : CechConnects R S q a b) :
    ∃ (n : ℕ) (C : CompactCover X n)
      (c : (compactTotal C (kCone (moduleKArrow S.u))).cycles q)
      (φ : (compactTotal C (moduleKComplex S.F)).cycles (q + 1)),
      coefficient S.coneMap q ((refinementRelations (kCone (moduleKArrow S.u)) q).mkQ
          (coverIn (kCone (moduleKArrow S.u)) q C
            ((compactTotal C (kCone (moduleKArrow S.u))).homologyπ q c))) = a ∧
      b = (refinementRelations (moduleKComplex S.F) (q + 1)).mkQ
          (coverIn (moduleKComplex S.F) (q + 1) C
            ((compactTotal C (moduleKComplex S.F)).homologyπ (q + 1) φ)) ∧
      shiftGradedTo C (moduleKComplex S.F) q
          ((cechCoeffMap C (kConeProj (moduleKArrow S.u))).f q
            ((compactTotal C (kCone (moduleKArrow S.u))).iCycles q c)) =
        -((compactTotal C (moduleKComplex S.F)).iCycles (q + 1) φ) := by
  obtain ⟨n, C, η, γ, φ, hγ, hφ, ha, hb⟩ := H
  let iφ : CechGraded C (moduleKComplex S.F) (q + 1) :=
    (compactTotal C (moduleKComplex S.F)).iCycles (q + 1) φ
  let g : CechGraded C (moduleKComplex S.G) q := γ
  let w : CechGraded C (moduleKComplex S.F) (q + 1) × CechGraded C (moduleKComplex S.G) q :=
    (-iφ, g)
  let z : CechGraded C (kCone (moduleKArrow S.u)) q :=
    coneGradedFrom C (moduleKArrow S.u) q w
  have hcl : (compactTotal C (moduleKComplex S.F)).d (q + 1) (q + 1 + 1) iφ = 0 :=
    cycle_closed_int (compactTotal C (moduleKComplex S.F)) (q + 1) φ
  have hφ' : (cechCoeffMap C (moduleKArrow S.u)).f (q + 1) iφ =
      (compactTotal C (moduleKComplex S.G)).d q (q + 1) g := hφ
  have hD : coneD (cechCoeffMap C (moduleKArrow S.u)) q w = 0 := by
    change coneD (cechCoeffMap C (moduleKArrow S.u)) q (-iφ, g) = 0
    rw [coneD_apply]
    apply Prod.ext
    · change shiftSign R 1 • (compactTotal C (moduleKComplex S.F)).d (q + 1) (q + 1 + 1) (-iφ) = 0
      rw [map_neg, hcl, neg_zero, smul_zero]
    · change (cechCoeffMap C (moduleKArrow S.u)).f (q + 1) (-iφ) +
        (compactTotal C (moduleKComplex S.G)).d q (q + 1) g = 0
      rw [map_neg, hφ', neg_add_cancel]
  have hz : (compactTotal C (kCone (moduleKArrow S.u))).d q (q + 1) z = 0 := by
    rw [cechTotal_d]
    change cechD C (kCone (moduleKArrow S.u)) q (coneGradedFrom C (moduleKArrow S.u) q w) = 0
    rw [coneTotalFrom_comm, hD]
    exact LinearMap.map_zero _
  obtain ⟨c, hc⟩ := ImplicitAtlas.Full.DR.HomProduct.lift_exists
    (compactTotal C (kCone (moduleKArrow S.u))) q z hz
  refine ⟨n, C, c, φ, ?_, hb, ?_⟩
  · have hmap : HomologicalComplex.homologyMap (cechCoeffMap C S.coneMap) q
        ((compactTotal C (kCone (moduleKArrow S.u))).homologyπ q c) =
        (compactTotal C (moduleKComplex S.H)).homologyπ q η := by
      rw [map_class_int]
      congr 1
      apply (ModuleCat.mono_iff_injective
        ((compactTotal C (moduleKComplex S.H)).iCycles q)).1 inferInstance
      rw [map_cycle_int, hc, ← hγ]
      funext p T
      rw [cechCoeffMap_apply, cechCoeffMap_apply]
      rfl
    rw [cechHMap_in, hmap, ha]
  · rw [hc]
    have h1 : (coneGradedTo C (moduleKArrow S.u) q z).1 = -iφ :=
      congrArg Prod.fst (coneGraded_right_inv C (moduleKArrow S.u) q w)
    have h2 : ∀ p, (cechCoeffMap C (kConeProj (moduleKArrow S.u))).f q z p =
        coneColFirst (C := C) (u := moduleKArrow S.u) (z p) :=
      fun p => funext fun T => cechCoeffMap_kConeProj_apply C (moduleKArrow S.u) q z p T
    change _ = -iφ
    rw [← h1]
    funext p
    rw [coneGradedTo_fst, ← h2 p]
    rfl

/-- The connecting relation determines the class in `Ȟ^{q+1}(F)`. -/
theorem connects_unique (S : KShortComplex R X) (q : ℤ)
    (hκ : Function.Bijective (coefficient S.coneMap q))
    (a : compactCechH (moduleKComplex S.H) q)
    (b b' : compactCechH (moduleKComplex S.F) (q + 1))
    (H : CechConnects R S q a b) (H' : CechConnects R S q a b') : b = b' := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  obtain ⟨n, C, c, φ, ha, hb, hs⟩ := cone_datum S (m + 1) a b H
  obtain ⟨n', C', c', φ', ha', hb', hs'⟩ := cone_datum S (m + 1) a b' H'
  have hpr := congrArg (coefficient (kConeProj (moduleKArrow S.u)) (m + 1))
    (hκ.1 (ha.trans ha'.symm))
  rw [cechHMap_in, cechHMap_in] at hpr
  let F := moduleKComplex S.F
  let P := objectwiseShift F 1
  let I : CoverIndex X := ⟨n, C⟩
  let I' : CoverIndex X := ⟨n', C'⟩
  let x : (compactTotal C P).homology (m + 1) :=
    HomologicalComplex.homologyMap (cechCoeffMap C (kConeProj (moduleKArrow S.u))) (m + 1)
      ((compactTotal C (kCone (moduleKArrow S.u))).homologyπ (m + 1) c)
  let x' : (compactTotal C' P).homology (m + 1) :=
    HomologicalComplex.homologyMap (cechCoeffMap C' (kConeProj (moduleKArrow S.u))) (m + 1)
      ((compactTotal C' (kCone (moduleKArrow S.u))).homologyπ (m + 1) c')
  have h1 : (coverSys P (m + 1)).ι I x = (coverSys P (m + 1)).ι I' x' := by
    apply (eqvH P (m + 1)).symm.injective
    rw [eqvH_symm_ι, eqvH_symm_ι]
    exact hpr
  obtain ⟨E, f, g, hfg⟩ : ∃ (E : CoverIndex X) (f : Rf I E) (g : Rf I' E),
      (coverSys P (m + 1)).T I E f x = (coverSys P (m + 1)).T I' E g x' := by
    obtain ⟨D, ⟨f⟩, ⟨g⟩⟩ := (coverSys P (m + 1)).dir I I'
    have h0 : (coverSys P (m + 1)).ι D ((coverSys P (m + 1)).T I D f x -
        (coverSys P (m + 1)).T I' D g x') = 0 := by
      rw [map_sub, Sys.ι_T, Sys.ι_T, h1, sub_self]
    obtain ⟨E, k, hk⟩ := (coverSys P (m + 1)).zero_exact D _ h0
    obtain ⟨u, hu⟩ := (coverSys P (m + 1)).comp _ _ _ f k
    obtain ⟨v, hv⟩ := (coverSys P (m + 1)).comp _ _ _ g k
    refine ⟨E, u, v, ?_⟩
    rw [hu, hv, LinearMap.comp_apply, LinearMap.comp_apply]
    rw [map_sub, sub_eq_zero] at hk
    exact hk
  let r := cechRefine C E.2 f.1 f.2 P
  let r' := cechRefine C' E.2 g.1 g.2 P
  let pr := cechCoeffMap C (kConeProj (moduleKArrow S.u))
  let pr' := cechCoeffMap C' (kConeProj (moduleKArrow S.u))
  have hfg' : (compactTotal E.2 P).homologyπ (m + 1)
        (HomologicalComplex.cyclesMap r (m + 1) (HomologicalComplex.cyclesMap pr (m + 1) c)) =
      (compactTotal E.2 P).homologyπ (m + 1)
        (HomologicalComplex.cyclesMap r' (m + 1) (HomologicalComplex.cyclesMap pr' (m + 1) c')) := by
    rw [← map_class_int, ← map_class_int, ← map_class_int, ← map_class_int]
    exact hfg
  obtain ⟨y, hy⟩ := (homologyπ_eq_iff_boundary_succ (compactTotal E.2 P) m _ _).1 hfg'
  rw [map_cycle_int, map_cycle_int, map_cycle_int, map_cycle_int] at hy
  have key : (compactTotal E.2 F).d (m + 1) (m + 1 + 1) (shiftGradedTo E.2 F m y) =
      (cechRefine C E.2 f.1 f.2 F).f (m + 1 + 1)
          ((compactTotal C F).iCycles (m + 1 + 1) φ) -
        (cechRefine C' E.2 g.1 g.2 F).f (m + 1 + 1)
          ((compactTotal C' F).iCycles (m + 1 + 1) φ') := by
    have hcomm : (shiftComplex (compactTotal E.2 F) 1).d m (m + 1) (shiftGradedTo E.2 F m y) =
        shiftGradedTo E.2 F (m + 1) ((compactTotal E.2 P).d m (m + 1) y) := by
      rw [cechTotal_d]
      exact shiftTotalTo_comm E.2 F m y
    rw [shiftComplex_d_one_apply] at hcomm
    have hR : shiftGradedTo E.2 F (m + 1) ((compactTotal E.2 P).d m (m + 1) y) =
        -((cechRefine C E.2 f.1 f.2 F).f (m + 1 + 1)
            ((compactTotal C F).iCycles (m + 1 + 1) φ)) -
          -((cechRefine C' E.2 g.1 g.2 F).f (m + 1 + 1)
            ((compactTotal C' F).iCycles (m + 1 + 1) φ')) := by
      rw [hy]
      refine (LinearMap.map_sub (shiftGradedTo E.2 F (m + 1)) _ _).trans ?_
      have t1 : shiftGradedTo E.2 F (m + 1) (r.f (m + 1) (pr.f (m + 1)
            ((compactTotal C (kCone (moduleKArrow S.u))).iCycles (m + 1) c))) =
          -((cechRefine C E.2 f.1 f.2 F).f (m + 1 + 1)
            ((compactTotal C F).iCycles (m + 1 + 1) φ)) := by
        refine (shiftGradedTo_refine C E.2 f.1 f.2 F (m + 1) _).trans ?_
        refine (congrArg _ hs).trans ?_
        exact LinearMap.map_neg ((cechRefine C E.2 f.1 f.2 F).f (m + 1 + 1)).hom _
      have t2 : shiftGradedTo E.2 F (m + 1) (r'.f (m + 1) (pr'.f (m + 1)
            ((compactTotal C' (kCone (moduleKArrow S.u))).iCycles (m + 1) c'))) =
          -((cechRefine C' E.2 g.1 g.2 F).f (m + 1 + 1)
            ((compactTotal C' F).iCycles (m + 1 + 1) φ')) := by
        refine (shiftGradedTo_refine C' E.2 g.1 g.2 F (m + 1) _).trans ?_
        refine (congrArg _ hs').trans ?_
        exact LinearMap.map_neg ((cechRefine C' E.2 g.1 g.2 F).f (m + 1 + 1)).hom _
      exact congrArg₂ (· - ·) t1 t2
    have h3 := hcomm.trans hR
    rw [neg_sub_neg, neg_eq_iff_eq_neg, neg_sub] at h3
    exact h3
  have hφE : (compactTotal E.2 F).homologyπ (m + 1 + 1)
        (HomologicalComplex.cyclesMap (cechRefine C E.2 f.1 f.2 F) (m + 1 + 1) φ) =
      (compactTotal E.2 F).homologyπ (m + 1 + 1)
        (HomologicalComplex.cyclesMap (cechRefine C' E.2 g.1 g.2 F) (m + 1 + 1) φ') := by
    refine (homologyπ_eq_iff_boundary_succ (compactTotal E.2 F) (m + 1) _ _).2
      ⟨shiftGradedTo E.2 F m y, ?_⟩
    rw [map_cycle_int, map_cycle_int]
    exact key
  have hT : (coverSys F (m + 1 + 1)).T I E f
        ((compactTotal C F).homologyπ (m + 1 + 1) φ) =
      (coverSys F (m + 1 + 1)).T I' E g
        ((compactTotal C' F).homologyπ (m + 1 + 1) φ') := by
    change HomologicalComplex.homologyMap (cechRefine C E.2 f.1 f.2 F) (m + 1 + 1)
        ((compactTotal C F).homologyπ (m + 1 + 1) φ) =
      HomologicalComplex.homologyMap (cechRefine C' E.2 g.1 g.2 F) (m + 1 + 1)
        ((compactTotal C' F).homologyπ (m + 1 + 1) φ')
    rw [map_class_int, map_class_int]
    exact hφE
  have hι : (coverSys F (m + 1 + 1)).ι I ((compactTotal C F).homologyπ (m + 1 + 1) φ) =
      (coverSys F (m + 1 + 1)).ι I' ((compactTotal C' F).homologyπ (m + 1 + 1) φ') := by
    rw [← (coverSys F (m + 1 + 1)).ι_T f, ← (coverSys F (m + 1 + 1)).ι_T g, hT]
  have h4 := congrArg (eqvH F (m + 1 + 1)).symm hι
  rw [eqvH_symm_ι, eqvH_symm_ι] at h4
  exact hb.trans (h4.trans hb'.symm)

end ImplicitAtlas.Full.HA.CompactCech.BoundaryClassUnique

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.ClassUnique

/-- The boundary class is determined by the class on the boundary. -/
theorem proved :
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
      [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (_h : GA.UnitsAt A.lab R)
      (O : GA.OrientationSystem X R) (hb : GA.BoundaryRestrictionValid A)
      (Obd : GA.OrientationSystem ↥A.boundary R) (e : GA.OrientationIdentification A R O)
      (he : GA.CompatibleIdentification A R O e)
      (eb : GA.OrientationIdentification (GA.boundaryAtlas A hb) R Obd)
      (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb) R Obd eb),
      GA.LocallyOrientable A →
      ∀ (q : ℤ)
        (a : HA.compactCechH (HA.CompactCech.moduleKComplex
          (orientationShortComplex A R O hb Obd e he eb heb).H) q)
        (b b' : HA.compactCechH (HA.CompactCech.moduleKComplex
          (orientationShortComplex A R O hb Obd e he eb heb).F) (q + 1)),
        CechConnects R (orientationShortComplex A R O hb Obd e he eb heb) q a b →
        CechConnects R (orientationShortComplex A R O hb Obd e he eb heb) q a b' → b = b' := by
  intro X _ _ _ ι _ _ d A R _ _ O hb Obd e he eb heb _ q a b b' H H'
  have les : LongExactSequenceStatement R X :=
    (ImplicitAtlas.Full.XP.cech_purity_proved.2.1 R X).2.2.2.2.2.2.2.1
  obtain ⟨hκ, _⟩ := les (orientationShortComplex A R O hb Obd e he eb heb)
    (ImplicitAtlas.Full.XP.SheafImages.compact_shKOne _
      (ImplicitAtlas.Impl.Full.VA.PartialOrientation.Rel.vanishing_sheaf O A.boundary))
    (ImplicitAtlas.Full.XP.SheafImages.compact_shKOne _
      (ImplicitAtlas.Impl.Full.VA.PartialOrientation.Rel.vanishing_sheaf O ∅))
    (ImplicitAtlas.Full.XP.SheafImages.compact_shKOne _
      (HA.openSheafCondition_directOpen (GA.boundaryInclusion A) Obd.sheaf))
    (ImplicitAtlas.Full.XP.SheafImages.compact_shKThree _)
    (ImplicitAtlas.Full.XP.SheafImages.compact_shKThree _)
    (ImplicitAtlas.Full.XP.SheafImages.compact_shKThree _)
    (ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.orientationShortComplex_stalkExact
      A R O hb Obd e he eb heb) q
  exact ImplicitAtlas.Full.HA.CompactCech.BoundaryClassUnique.connects_unique _ q hκ a b b' H H'

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.ClassUnique
