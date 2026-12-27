import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement
import ImplicitAtlas.Impl.Full.HA.CompactCechComparison.Functoriality
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Class.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Push.Basic

/-!
# Pardon, arXiv:1309.2370v6, Lemmas 5.2.3–5.2.5 and Remark 5.2.7: the boundary

* Lemma 5.2.4 is `Boundary.Class.proved`; Lemma 5.2.3 is `Boundary.Union.proved`; the
  correspondence of Lemma A.4.8 is `Boundary.Push.proved`.
* Lemma 5.2.5: for a class `c` of `o_X`, its restriction to `∂X` is connected to `0` by `δ`
  (the class `c` itself is the lift), so Lemma 5.2.4 gives `0 = ±[∂X]^vir (i^*c)`.
* Remark 5.2.7: the sum of the two extensions by zero has the sum of the two pushforwards, so
  Lemma 5.2.5 gives the vanishing of the sum of the two parts of `[∂X]^vir`.
-/

noncomputable section

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
  CategoryTheory

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary

set_option maxHeartbeats 1000000

section Generic
variable {X R : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [CommRing R]

/-- Morphisms of K-presheaves of modules compose as morphisms in degree zero. -/
theorem moduleKArrow_comp {F G H : HA.CompactModule R X} (u : F.Hom G) (v : G.Hom H) :
    HA.KArrow.comp (HA.CompactCech.moduleKArrow u) (HA.CompactCech.moduleKArrow v) =
      HA.CompactCech.moduleKArrow (u ≫ v) :=
  HA.KArrow.ext _ _ fun K =>
    ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map_comp
      (u.app (Opposite.op K)) (v.app (Opposite.op K))).symm

/-- A class in the middle term lifts its own image, so the connecting class of that image is
zero. -/
theorem connects_zero (S : HA.CompactCech.KShortComplex R X) (q : ℤ)
    (c : HA.compactCechH (HA.CompactCech.moduleKComplex S.G) q) :
    CechConnects R S q (HA.coefficient (HA.CompactCech.moduleKArrow S.v) q c) 0 := by
  obtain ⟨n, C, x, rfl⟩ := Push.cover_rep (HA.CompactCech.moduleKComplex S.G) q c
  have hπ : Function.Surjective
      ((HA.compactTotal C (HA.CompactCech.moduleKComplex S.G)).homologyπ q).hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  obtain ⟨z, rfl⟩ := hπ x
  refine ⟨n, C,
    (HomologicalComplex.cyclesMap
      (HA.CompactCech.cechCoeffMap C (HA.CompactCech.moduleKArrow S.v)) q).hom z,
    ((HA.compactTotal C (HA.CompactCech.moduleKComplex S.G)).iCycles q).hom z, 0,
    ?_, ?_, ?_, ?_⟩
  · exact (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
      (HA.CompactCech.cechCoeffMap C (HA.CompactCech.moduleKArrow S.v)) q) z).symm
  · rw [map_zero, map_zero]
    exact (ConcreteCategory.congr_hom
      ((HA.compactTotal C (HA.CompactCech.moduleKComplex S.G)).iCycles_d q (q + 1)) z).symm
  · refine (HA.CompactCech.cechHMap_in (HA.CompactCech.moduleKArrow S.v) C q _).trans ?_
    exact congrArg (fun y => (HA.refinementRelations (HA.CompactCech.moduleKComplex S.H) q).mkQ
        (HA.CompactCech.coverIn _ q C y))
      (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
        (HA.CompactCech.cechCoeffMap C (HA.CompactCech.moduleKArrow S.v)) q) z)
  · simp only [map_zero]

end Generic

section Atlas
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R)
  (hb : GA.BoundaryRestrictionValid A) (Obd : GA.OrientationSystem ↥A.boundary R)
  (e : GA.OrientationIdentification A R O) (he : GA.CompatibleIdentification A R O e)
  (eb : GA.OrientationIdentification (GA.boundaryAtlas A hb) R Obd)
  (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb) R Obd eb)

/-- Lemma 5.2.5. -/
theorem pushZero :
    BoundaryPushZeroStatement (A := A) (R := R) (h := h) (O := O) (hb := hb) (Obd := Obd)
      (e := e) (he := he) (eb := eb) (heb := heb) := by
  intro hlo w hw c a hpush
  obtain ⟨v, hv, -⟩ := (Functional.proved A R h O).1 hlo e he
  have hconn := connects_zero (orientationShortComplex A R O hb Obd e he eb heb) (d - 1) c
  have hzero : ∀ q q' : ℤ, q = q' →
      HEq (0 : HA.compactCechH (orientationComplex O A.boundary) q)
        (0 : HA.compactCechH (orientationComplex O A.boundary) q') := by
    rintro q _ rfl
    rfl
  have key := Class.proved A R h O hb Obd e he eb heb hlo v w hv hw a _ 0 0 hpush hconn
    (hzero _ _ (by omega))
  rw [map_zero] at key
  unfold HA.shiftSign at key
  split_ifs at key
  · simpa using key.symm
  · simpa using key.symm

/-- Extending by zero from a smaller coefficient system does not change the image in all of
`o_{∂X}`. -/
theorem fromVanishing_coeffInclusion {B C : Set ↥A.boundary} (hBC : B ⊆ C) (q : ℤ)
    (b : HA.compactCechH (orientationComplex Obd C) q) :
    fromVanishing A R Obd B q (HA.coefficient (HA.CompactCech.moduleKArrow
      (HA.alphaToCompactMap (coeffInclusion Obd hBC))) q b) =
      fromVanishing A R Obd C q b := by
  have e0 : coeffInclusion Obd hBC ≫ vanishingIncl Obd B = vanishingIncl Obd C := by
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    rfl
  have e1 : HA.KArrow.comp
      (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap (coeffInclusion Obd hBC)))
      (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap (vanishingIncl Obd B))) =
      HA.CompactCech.moduleKArrow (HA.alphaToCompactMap (vanishingIncl Obd C)) := by
    rw [moduleKArrow_comp, ← HA.alphaToCompactMap_comp, e0]
  unfold fromVanishing
  rw [← e1, HA.CompactCech.coefficient_comp]
  rfl

/-- Remark 5.2.7. -/
theorem cobordism :
    CobordismStatement (A := A) (R := R) (h := h) (O := O) (hb := hb) (Obd := Obd)
      (e := e) (he := he) (eb := eb) (heb := heb) := by
  intro hlo w hw P Q _ _ hP hQ c aP aQ hpush
  have hz := pushZero A R h O hb Obd e he eb heb hlo w hw c
    (HA.coefficient (HA.CompactCech.moduleKArrow
        (HA.alphaToCompactMap (coeffInclusion Obd hQ))) (d - 1) aP +
      HA.coefficient (HA.CompactCech.moduleKArrow
        (HA.alphaToCompactMap (coeffInclusion Obd hP))) (d - 1) aQ)
    (by
      rw [map_add, fromVanishing_coeffInclusion A R Obd hQ,
        fromVanishing_coeffInclusion A R Obd hP]
      exact hpush)
  rw [map_add] at hz
  exact eq_neg_of_add_eq_zero_left hz

end Atlas

/-- Lemmas 5.2.3–5.2.5, Remark 5.2.7 and the correspondence of Lemma A.4.8. -/
theorem proved :
    (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
      [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
      (O : GA.OrientationSystem X R) (hb : GA.BoundaryRestrictionValid A)
      (Obd : GA.OrientationSystem ↥A.boundary R) (e : GA.OrientationIdentification A R O)
      (he : GA.CompatibleIdentification A R O e)
      (eb : GA.OrientationIdentification (GA.boundaryAtlas A hb) R Obd)
      (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb) R Obd eb),
      BoundaryClassStatement (A := A) (R := R) (h := h) (O := O) (hb := hb) (Obd := Obd)
        (e := e) (he := he) (eb := eb) (heb := heb) ∧
      BoundaryPushZeroStatement (A := A) (R := R) (h := h) (O := O) (hb := hb) (Obd := Obd)
        (e := e) (he := he) (eb := eb) (heb := heb) ∧
      CobordismStatement (A := A) (R := R) (h := h) (O := O) (hb := hb) (Obd := Obd)
        (e := e) (he := he) (eb := eb) (heb := heb)) ∧
    (∀ (R : Type) [CommRing R],
      DisjointUnionStatement (R := R) ∧ PushCorrespondenceStatement (R := R)) := by
  refine ⟨?_, fun R _ => ⟨Union.proved R, Push.proved R⟩⟩
  intro X _ _ _ ι _ _ d A R _ h O hb Obd e he eb heb
  exact ⟨Class.proved A R h O hb Obd e he eb heb, pushZero A R h O hb Obd e he eb heb,
    cobordism A R h O hb Obd e he eb heb⟩

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary

end
