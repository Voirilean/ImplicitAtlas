import Mathlib
import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Impl.Full.EQ.OrbitComparison.Naturality

/-!
Scratch check of the sign in Lemma 5.2.4 (conjunct 8 of `VirtualCycle`).  Not for the main line.

`virtualBoundary = objectwiseShift virtualBd 1` carries the differential `-∂`; the boundary atlas
carries `+∂`.  `signArrow` is the isomorphism `(-1)^q` between them.  The pair connecting map of
`PairSequenceStatement`, read through the `+∂` identification of `∂X`, is `(-1)^q` times the chain
inclusion.
-/

open CategoryTheory TopologicalSpace Opposite

noncomputable section
namespace ImplicitAtlas.Full.VA.BoundarySignCheck

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000

variable {R : Type} [CommRing R]

/-- Reindexing by one without any sign on the differential. -/
def upComplex (C : HA.ComplexOf R) : HA.ComplexOf R :=
  CochainComplex.of (fun i => C.X (i + 1)) (fun i => C.d (i + 1) (i + 1 + 1))
    (fun i => C.d_comp_d _ _ _)

theorem upComplex_d (C : HA.ComplexOf R) (i : ℤ) :
    (upComplex C).d i (i + 1) = C.d (i + 1) (i + 1 + 1) :=
  CochainComplex.of_d _ _ _ i

def upMap {C D : HA.ComplexOf R} (u : C ⟶ D) : upComplex C ⟶ upComplex D where
  f i := u.f (i + 1)
  comm' i j hij := by
    have h : i + 1 = j := hij
    subst h
    rw [upComplex_d, upComplex_d]
    exact u.comm _ _

theorem sign_sq (q : ℤ) : HA.shiftSign R q * HA.shiftSign R q = 1 := by
  unfold HA.shiftSign
  split_ifs <;> simp

theorem sign_succ (q : ℤ) : HA.shiftSign R (q + 1) = -HA.shiftSign R q :=
  HA.shiftSign_succ q

/-- The components `(-1)^i`. -/
def signHom (C : HA.ComplexOf R) : HA.shiftComplex C 1 ⟶ upComplex C where
  f i := HA.scalarHom (HA.shiftSign R i) (C.X (i + 1))
  comm' i j hij := by
    have h : i + 1 = j := hij
    subst h
    rw [upComplex_d, HA.shiftComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change C.d (i + 1) (i + 1 + 1) (HA.shiftSign R i • (x : C.X (i + 1))) =
      HA.shiftSign R (i + 1) • (HA.shiftSign R 1 • C.d (i + 1) (i + 1 + 1) x)
    rw [map_smul, HA.shiftSign_one, sign_succ, neg_smul, neg_one_smul, smul_neg, neg_neg]

def signInv (C : HA.ComplexOf R) : upComplex C ⟶ HA.shiftComplex C 1 where
  f i := HA.scalarHom (HA.shiftSign R i) (C.X (i + 1))
  comm' i j hij := by
    have h : i + 1 = j := hij
    subst h
    rw [upComplex_d, HA.shiftComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change HA.shiftSign R 1 • C.d (i + 1) (i + 1 + 1) (HA.shiftSign R i • (x : C.X (i + 1))) =
      HA.shiftSign R (i + 1) • C.d (i + 1) (i + 1 + 1) x
    rw [map_smul, HA.shiftSign_one, sign_succ, neg_one_smul, neg_smul]

theorem signHom_signInv (C : HA.ComplexOf R) : signHom C ≫ signInv C = 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun i => ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change HA.shiftSign R i • (HA.shiftSign R i • (x : C.X (i + 1))) = x
  rw [smul_smul, sign_sq, one_smul]

theorem signInv_signHom (C : HA.ComplexOf R) : signInv C ≫ signHom C = 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun i => ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change HA.shiftSign R i • (HA.shiftSign R i • (x : C.X (i + 1))) = x
  rw [smul_smul, sign_sq, one_smul]

section K
variable {X : Type} [TopologicalSpace X]

def upK (F : HA.KComplex R X) : HA.KComplex R X where
  obj K := upComplex (F.obj K)
  res K L h := upMap (F.res K L h)
  res_id K := by
    refine HomologicalComplex.hom_ext _ _ fun i => ?_
    change (F.res K K (Set.Subset.refl K.1)).f (i + 1) = 𝟙 _
    rw [F.res_id]
    rfl
  res_comp K L M h g := by
    refine HomologicalComplex.hom_ext _ _ fun i => ?_
    change (F.res K L h).f (i + 1) ≫ (F.res L M g).f (i + 1) = (F.res K M _).f (i + 1)
    rw [← F.res_comp K L M h g]
    rfl

def signArrow (F : HA.KComplex R X) : HA.KArrow (HA.objectwiseShift F 1) (upK F) where
  app K := signHom (F.obj K)
  naturality K L h := by
    refine HomologicalComplex.hom_ext _ _ fun i => ?_
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change HA.shiftSign R i • ((F.res K L h).f (i + 1)).hom x =
      ((F.res K L h).f (i + 1)).hom (HA.shiftSign R i • x)
    rw [map_smul]

def signArrowInv (F : HA.KComplex R X) : HA.KArrow (upK F) (HA.objectwiseShift F 1) where
  app K := signInv (F.obj K)
  naturality K L h := by
    refine HomologicalComplex.hom_ext _ _ fun i => ?_
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change HA.shiftSign R i • ((F.res K L h).f (i + 1)).hom x =
      ((F.res K L h).f (i + 1)).hom (HA.shiftSign R i • x)
    rw [map_smul]

/-- The degree zero identification of `virtualBoundary`, carried to the `+∂` complex. -/
def upIdent (F : HA.KComplex R X) {G : HA.KComplex R X}
    (j : HA.KArrow (HA.degreeZero (HA.objectwiseShift F 1)) G) :
    HA.KArrow (HA.degreeZero (upK F)) G :=
  HA.KArrow.comp (HA.CompactCech.zeroKMap (signArrowInv F)) j

variable [CompactSpace X] [T2Space X]

/-- A comparison of the `+∂` complex gives one of `virtualBoundary` by precomposing `(-1)^q`. -/
theorem square_shift (F : HA.KComplex R X) {G : HA.KComplex R X}
    (j : HA.KArrow (HA.degreeZero (HA.objectwiseShift F 1)) G) (q : ℤ)
    (cp : ((upK F).obj ⟨Set.univ, isCompact_univ⟩).homology q ≃ₗ[R] HA.compactCechH G q)
    (hc : comparisonSquare (upK F) G (upIdent F j) q cp)
    (c : ((HA.objectwiseShift F 1).obj ⟨Set.univ, isCompact_univ⟩).homology q ≃ₗ[R]
      HA.compactCechH G q)
    (hcp : ∀ z, c z = cp (HomologicalComplex.homologyMap
      ((signArrow F).app ⟨Set.univ, isCompact_univ⟩) q z)) :
    comparisonSquare (HA.objectwiseShift F 1) G j q c := by
  intro z
  obtain ⟨w, hw1, hw2⟩ := hc (HomologicalComplex.homologyMap
    ((signArrow F).app ⟨Set.univ, isCompact_univ⟩) q z)
  refine ⟨HA.CompactCech.coefficient (HA.CompactCech.zeroKMap (signArrowInv F)) q w, ?_, ?_⟩
  · have hz : HomologicalComplex.homologyMap
        ((signArrowInv F).app ⟨Set.univ, isCompact_univ⟩) q
        (HomologicalComplex.homologyMap
          ((signArrow F).app ⟨Set.univ, isCompact_univ⟩) q z) = z := by
      have e : (signArrow F).app ⟨Set.univ, isCompact_univ⟩ ≫
          (signArrowInv F).app ⟨Set.univ, isCompact_univ⟩ = 𝟙 _ :=
        signHom_signInv (F.obj ⟨Set.univ, isCompact_univ⟩)
      have e' : HomologicalComplex.homologyMap
            ((signArrow F).app ⟨Set.univ, isCompact_univ⟩ ≫
              (signArrowInv F).app ⟨Set.univ, isCompact_univ⟩) q =
          HomologicalComplex.homologyMap (𝟙 _) q := by rw [e]
      rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id] at e'
      exact congrArg (fun φ => φ.hom z) e'
    have s1 := LinearMap.congr_fun (HA.CompactCech.coefficient_comp
      (HA.CompactCech.zeroKMap (signArrowInv F))
      (HA.CompactCech.zeroArrow (HA.objectwiseShift F 1)) q) w
    have s2 := LinearMap.congr_fun (HA.CompactCech.coefficient_comp
      (HA.CompactCech.zeroArrow (upK F)) (HA.CompactCech.truncKMap (signArrowInv F)) q) w
    have s3 := LinearMap.congr_fun (HA.CompactCech.coefficient_comp
      (HA.CompactCech.truncArrow (upK F)) (HA.CompactCech.truncKMap (signArrowInv F)) q)
      (HA.CompactCech.augment (upK F) q (HomologicalComplex.homologyMap
        ((signArrow F).app ⟨Set.univ, isCompact_univ⟩) q z))
    have s4 := LinearMap.congr_fun (HA.CompactCech.coefficient_comp
      (signArrowInv F) (HA.CompactCech.truncArrow (HA.objectwiseShift F 1)) q)
      (HA.CompactCech.augment (upK F) q (HomologicalComplex.homologyMap
        ((signArrow F).app ⟨Set.univ, isCompact_univ⟩) q z))
    rw [ImplicitAtlas.Full.EQ.zeroArrow_natural (signArrowInv F)] at s1
    rw [← ImplicitAtlas.Full.EQ.truncArrow_natural (signArrowInv F)] at s3
    have s5 := ImplicitAtlas.Full.EQ.augment_natural (signArrowInv F) q
      (HomologicalComplex.homologyMap
        ((signArrow F).app ⟨Set.univ, isCompact_univ⟩) q z)
    rw [hz] at s5
    simp only [LinearMap.comp_apply] at s1 s2 s3 s4
    rw [← s1, s2, hw1, ← s3, s4, s5]
  · have s := LinearMap.congr_fun (HA.CompactCech.coefficient_comp
      (HA.CompactCech.zeroKMap (signArrowInv F)) j q) w
    simp only [LinearMap.comp_apply] at s
    exact s.symm.trans (hw2.trans (hcp z).symm)

end K

section Pair
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (O : GA.OrientationSystem X R)
  (hb : GA.BoundaryRestrictionValid A) (Obd : GA.OrientationSystem ↥A.boundary R)
  (e : GA.OrientationIdentification A R O) (he : GA.CompatibleIdentification A R O e)
  (eb : GA.OrientationIdentification (GA.boundaryAtlas A hb) R Obd)
  (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb) R Obd eb)
  (h : GA.UnitsAt A.lab R)

theorem cechConnects_smul (S : HA.CompactCech.KShortComplex R X) (q : ℤ) (l : R)
    (a : HA.compactCechH (HA.CompactCech.moduleKComplex S.H) q)
    (b : HA.compactCechH (HA.CompactCech.moduleKComplex S.F) (q + 1))
    (hab : CechConnects R S q a b) : CechConnects R S q (l • a) (l • b) := by
  obtain ⟨n, C, η, γ, φ, h1, h2, h3, h4⟩ := hab
  refine ⟨n, C, l • η, l • γ, l • φ, ?_, ?_, ?_, ?_⟩
  · rw [map_smul, map_smul, h1]
  · rw [map_smul, map_smul, map_smul, h2]
  · rw [map_smul, map_smul, map_smul, ← h3]
  · rw [map_smul, map_smul, map_smul, ← h4]

/-- **The sign.** With `φ`, `jb` as delivered by `PairSequenceStatement`, for every comparison
`cp` of the `+∂` boundary complex and every boundary cycle `y`, the Čech connecting map sends
`cp [y]` to `(-1)^q` times the class of the chain inclusion of `y`. -/
theorem connecting_up
    (hpair : PairSequenceStatement (A := A) (R := R) (O := O) (hb := hb) (Obd := Obd) (e := e)
      (he := he) (eb := eb) (heb := heb) (h := h))
    (hlo : GA.LocallyOrientable A) (u : GA.NormalProductLaws A R)
    (jr : HA.KArrow (HA.degreeZero (virtualRel A R h)) (orientationComplex O A.boundary))
    (ja : HA.KArrow (HA.degreeZero (virtualAbs A R h)) (orientationComplex O ∅))
    (hjr : IsRelativeOrientationIdentification A R h O u e jr)
    (hja : IsAbsoluteOrientationIdentification A R h O u e ja) :
    ∃ jb : HA.KArrow (HA.degreeZero (virtualBoundary A R h))
        (HA.CompactCech.moduleKComplex (boundarySections A R Obd)),
      IsBoundaryOrientationIdentification A R O hb Obd e he eb heb h u jb ∧
      ∀ (q : ℤ)
        (cr : ((virtualRel A R h).obj ⟨Set.univ, isCompact_univ⟩).homology (q + 1) ≃ₗ[R]
          HA.compactCechH (orientationComplex O A.boundary) (q + 1))
        (_ : comparisonSquare (virtualRel A R h) (orientationComplex O A.boundary) jr (q + 1) cr)
        (cp : ((upK (virtualBd A R h)).obj ⟨Set.univ, isCompact_univ⟩).homology q ≃ₗ[R]
          HA.compactCechH (HA.CompactCech.moduleKComplex (boundarySections A R Obd)) q)
        (_ : comparisonSquare (upK (virtualBd A R h))
          (HA.CompactCech.moduleKComplex (boundarySections A R Obd))
          (upIdent (virtualBd A R h) jb) q cp)
        (y : ((upK (virtualBd A R h)).obj ⟨Set.univ, isCompact_univ⟩).cycles q)
        (r : ((virtualRel A R h).obj ⟨Set.univ, isCompact_univ⟩).cycles (q + 1)),
        (((virtualRel A R h).obj ⟨Set.univ, isCompact_univ⟩).iCycles (q + 1)).hom r =
          (((virtualBoundaryArrow A R h).app ⟨Set.univ, isCompact_univ⟩).f (q + 1)).hom
            ((((upK (virtualBd A R h)).obj ⟨Set.univ, isCompact_univ⟩).iCycles q).hom y) →
        CechConnects R (orientationShortComplex A R O hb Obd e he eb heb) q
          (cp ((((upK (virtualBd A R h)).obj ⟨Set.univ, isCompact_univ⟩).homologyπ q).hom y))
          (HA.shiftSign R q •
            cr ((((virtualRel A R h).obj ⟨Set.univ, isCompact_univ⟩).homologyπ (q + 1)).hom r)) := by
  obtain ⟨φ, jb, hjb, hex, -, -, -, -, hmain⟩ := hpair hlo u jr ja hjr hja
  refine ⟨jb, hjb, ?_⟩
  intro q cr hcr cp hcp y r hr
  classical
  -- the comparison of `virtualBoundary` in degree `q` obtained from `cp`
  let iso : (virtualBoundary A R h).obj ⟨Set.univ, isCompact_univ⟩ ≅
      (upK (virtualBd A R h)).obj ⟨Set.univ, isCompact_univ⟩ :=
    { hom := (signArrow (virtualBd A R h)).app ⟨Set.univ, isCompact_univ⟩
      inv := (signArrowInv (virtualBd A R h)).app ⟨Set.univ, isCompact_univ⟩
      hom_inv_id := signHom_signInv ((virtualBd A R h).obj ⟨Set.univ, isCompact_univ⟩)
      inv_hom_id := signInv_signHom ((virtualBd A R h).obj ⟨Set.univ, isCompact_univ⟩) }
  let cbq : ((virtualBoundary A R h).obj ⟨Set.univ, isCompact_univ⟩).homology q ≃ₗ[R]
      HA.compactCechH (HA.CompactCech.moduleKComplex (boundarySections A R Obd)) q :=
    (((HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℤ) q).mapIso
      iso).toLinearEquiv).trans cp
  have hcbq0 : comparisonSquare (virtualBoundary A R h)
      (HA.CompactCech.moduleKComplex (boundarySections A R Obd)) jb q cbq :=
    square_shift (virtualBd A R h) jb q cp hcp cbq (fun z => rfl)
  -- comparisons in all degrees, the two given ones inserted in degrees `q + 1` and `q`
  have crx : ∀ m : ℤ, ∃ c : ((virtualRel A R h).obj ⟨Set.univ, isCompact_univ⟩).homology m ≃ₗ[R]
      HA.compactCechH (orientationComplex O A.boundary) m,
      comparisonSquare (virtualRel A R h) (orientationComplex O A.boundary) jr m c ∧
      ∀ hm : m = q + 1, HEq c cr := by
    intro m
    by_cases hm : m = q + 1
    · subst hm
      exact ⟨cr, hcr, fun _ => HEq.rfl⟩
    · obtain ⟨c, hc⟩ := (hex m).1
      exact ⟨c, hc, fun h' => absurd h' hm⟩
  have cbx : ∀ m : ℤ, ∃ c : ((virtualBoundary A R h).obj
        ⟨Set.univ, isCompact_univ⟩).homology m ≃ₗ[R]
      HA.compactCechH (HA.CompactCech.moduleKComplex (boundarySections A R Obd)) m,
      comparisonSquare (virtualBoundary A R h)
        (HA.CompactCech.moduleKComplex (boundarySections A R Obd)) jb m c ∧
      ∀ hm : m = q, HEq c cbq := by
    intro m
    by_cases hm : m = q
    · subst hm
      exact ⟨cbq, hcbq0, fun _ => HEq.rfl⟩
    · obtain ⟨c, hc⟩ := (hex m).2.2
      exact ⟨c, hc, fun h' => absurd h' hm⟩
  choose crf hcrf hcrq using crx
  choose cbf hcbf hcbq using cbx
  have caf : ∀ m : ℤ, ∃ c : ((virtualAbs A R h).obj ⟨Set.univ, isCompact_univ⟩).homology m ≃ₗ[R]
      HA.compactCechH (orientationComplex O ∅) m,
      comparisonSquare (virtualAbs A R h) (orientationComplex O ∅) ja m c := fun m => (hex m).2.1
  choose ca hca using caf
  have key := (hmain crf ca cbf hcrf hca hcbf q).2.2
  -- the boundary cycle in `virtualBoundary`
  let x := HomologicalComplex.cyclesMap iso.inv q y
  have hx : (((virtualBoundary A R h).obj ⟨Set.univ, isCompact_univ⟩).iCycles q).hom x =
      HA.shiftSign R q •
        ((((upK (virtualBd A R h)).obj ⟨Set.univ, isCompact_univ⟩).iCycles q).hom y) := by
    have hi := congrArg (fun φ => φ.hom y) (HomologicalComplex.cyclesMap_i iso.inv q)
    exact hi
  have hr' : (((virtualRel A R h).obj ⟨Set.univ, isCompact_univ⟩).iCycles (q + 1)).hom
        (HA.shiftSign R q • r) =
      (((virtualBoundaryArrow A R h).app ⟨Set.univ, isCompact_univ⟩).f (q + 1)).hom
        (HA.shiftSign R q •
          ((((upK (virtualBd A R h)).obj ⟨Set.univ, isCompact_univ⟩).iCycles q).hom y)) := by
    rw [map_smul]
    exact (congrArg (HA.shiftSign R q • ·) hr).trans (map_smul _ _ _).symm
  have hcon := key x _ (HA.shiftSign R q • r) (heq_of_eq hx) hr'
  have e1 : cbf q ((((virtualBoundary A R h).obj
        ⟨Set.univ, isCompact_univ⟩).homologyπ q).hom x) =
      cp ((((upK (virtualBd A R h)).obj ⟨Set.univ, isCompact_univ⟩).homologyπ q).hom y) := by
    have h1 := eq_of_heq (hcbq q rfl)
    rw [h1]
    change cp (HomologicalComplex.homologyMap iso.hom q
      ((((virtualBoundary A R h).obj ⟨Set.univ, isCompact_univ⟩).homologyπ q).hom x)) = _
    congr 1
    have n1 := congrArg (fun φ => φ.hom x) (HomologicalComplex.homologyπ_naturality iso.hom q)
    refine n1.trans ?_
    have n2 : HomologicalComplex.cyclesMap iso.hom q x = y := by
      have c2 : HomologicalComplex.cyclesMap (iso.inv ≫ iso.hom) q =
          HomologicalComplex.cyclesMap (𝟙 _) q := by rw [iso.inv_hom_id]
      rw [HomologicalComplex.cyclesMap_comp, HomologicalComplex.cyclesMap_id] at c2
      exact congrArg (fun φ => φ.hom y) c2
    exact congrArg (fun t => (((upK (virtualBd A R h)).obj
      ⟨Set.univ, isCompact_univ⟩).homologyπ q).hom t) n2
  have e2 : crf (q + 1) ((((virtualRel A R h).obj ⟨Set.univ, isCompact_univ⟩).homologyπ (q + 1)).hom
        (HA.shiftSign R q • r))
      = HA.shiftSign R q • cr ((((virtualRel A R h).obj
          ⟨Set.univ, isCompact_univ⟩).homologyπ (q + 1)).hom r) := by
    have h1 := eq_of_heq (hcrq (q + 1) rfl)
    rw [h1, map_smul, map_smul]
  rw [e1, e2] at hcon
  exact hcon

/-- **Lemma 5.2.4 with the sign.** `hbridge` is what the identification of the boundary atlas
with the `+∂` boundary complex has to supply: comparisons `cr`, `cp` and, for each `a`, a cycle
`y` representing `a'` whose inclusion pushes forward to `w a`.  Then `a'` has a connecting class
`b` with `v b = (-1)^(d-1) w a`. -/
theorem boundary_class_signed
    (hpair : PairSequenceStatement (A := A) (R := R) (O := O) (hb := hb) (Obd := Obd) (e := e)
      (he := he) (eb := eb) (heb := heb) (h := h))
    (hlo : GA.LocallyOrientable A) (u : GA.NormalProductLaws A R)
    (jr : HA.KArrow (HA.degreeZero (virtualRel A R h)) (orientationComplex O A.boundary))
    (ja : HA.KArrow (HA.degreeZero (virtualAbs A R h)) (orientationComplex O ∅))
    (hjr : IsRelativeOrientationIdentification A R h O u e jr)
    (hja : IsAbsoluteOrientationIdentification A R h O u e ja)
    {P : Type} (a' : P → HA.compactCechH
      (HA.CompactCech.moduleKComplex (boundarySections A R Obd)) (d - 1))
    (v : HA.compactCechH (orientationComplex O A.boundary) (d - 1 + 1) →ₗ[R] R) (w : P → R)
    (hbridge : ∀ jb : HA.KArrow (HA.degreeZero (virtualBoundary A R h))
        (HA.CompactCech.moduleKComplex (boundarySections A R Obd)),
      IsBoundaryOrientationIdentification A R O hb Obd e he eb heb h u jb →
      ∃ (cr : ((virtualRel A R h).obj ⟨Set.univ, isCompact_univ⟩).homology (d - 1 + 1) ≃ₗ[R]
          HA.compactCechH (orientationComplex O A.boundary) (d - 1 + 1))
        (cp : ((upK (virtualBd A R h)).obj ⟨Set.univ, isCompact_univ⟩).homology (d - 1) ≃ₗ[R]
          HA.compactCechH (HA.CompactCech.moduleKComplex (boundarySections A R Obd)) (d - 1)),
        comparisonSquare (virtualRel A R h) (orientationComplex O A.boundary) jr (d - 1 + 1) cr ∧
        comparisonSquare (upK (virtualBd A R h))
          (HA.CompactCech.moduleKComplex (boundarySections A R Obd))
          (upIdent (virtualBd A R h) jb) (d - 1) cp ∧
        ∀ p : P, ∃ (y : ((upK (virtualBd A R h)).obj ⟨Set.univ, isCompact_univ⟩).cycles (d - 1))
          (r : ((virtualRel A R h).obj ⟨Set.univ, isCompact_univ⟩).cycles (d - 1 + 1)),
          (((virtualRel A R h).obj ⟨Set.univ, isCompact_univ⟩).iCycles (d - 1 + 1)).hom r =
            (((virtualBoundaryArrow A R h).app ⟨Set.univ, isCompact_univ⟩).f (d - 1 + 1)).hom
              ((((upK (virtualBd A R h)).obj
                ⟨Set.univ, isCompact_univ⟩).iCycles (d - 1)).hom y) ∧
          cp ((((upK (virtualBd A R h)).obj
            ⟨Set.univ, isCompact_univ⟩).homologyπ (d - 1)).hom y) = a' p ∧
          v (cr ((((virtualRel A R h).obj
            ⟨Set.univ, isCompact_univ⟩).homologyπ (d - 1 + 1)).hom r)) = w p)
    (p : P) :
    ∃ b, CechConnects R (orientationShortComplex A R O hb Obd e he eb heb) (d - 1) (a' p) b ∧
      v b = HA.shiftSign R (d - 1) * w p := by
  obtain ⟨jb, hjb, hsign⟩ := connecting_up A R O hb Obd e he eb heb h hpair hlo u jr ja hjr hja
  obtain ⟨cr, cp, hcr, hcp, hp⟩ := hbridge jb hjb
  obtain ⟨y, r, hr, hy, hv⟩ := hp p
  refine ⟨_, hy ▸ hsign (d - 1) cr hcr cp hcp y r hr, ?_⟩
  rw [map_smul, hv, smul_eq_mul]

end Pair

end ImplicitAtlas.Full.VA.BoundarySignCheck
end

#print axioms ImplicitAtlas.Full.VA.BoundarySignCheck.boundary_class_signed
#print axioms ImplicitAtlas.Full.VA.BoundarySignCheck.connecting_up
