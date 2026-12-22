import Mathlib
import ImplicitAtlas.Specs.Full.EQ.CircleVirtual
import ImplicitAtlas.Specs.Full.HA.HomotopyDescent
import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Impl.Full.EQ.OrbitComparison.Naturality

/-!
# Pardon §8.5–8.6: Čech comparison on `X/S¹` and vanishing of `π_*[X]^vir`

arXiv:1309.2370v6, Lemma 8.5.1, Proposition 8.5.2, Theorem 8.5.3, Theorem 8.6.1 and
Corollary 8.6.2 (pp. 79–81).  `π : X → X/S¹` is `orbitProjection`; `π_*` is `orbitPullback` on
K-complexes and `orbitModulePush` on module K-presheaves; `π^*` is `orbitCechPull`.

**How the statements of §8.5 are quantified.**  `CirclePartial` / `CircleVirtual` (EQ03) record
the maps and compatibilities of Def. 8.4.2, but do not pin the complexes down to the
`S¹`-equivariant chains (8.4.7) (for instance all terms may be zero).  Lemma 8.5.1,
Proposition 8.5.2 and Theorem 8.5.3 are therefore *properties of a given model* `P`, `v`, to be
proved for the model of Def. 8.4.2; they are false for degenerate data and are never asserted for
all `P`.  Theorem 8.6.1 and Corollary 8.6.2 do not mention the model and are closed statements.

Nothing here assumes a conclusion of §8.5–8.6.  The theorems below are formal consequences of the
stated hypotheses.  The equivariant lift of Remark 8.6.3 is an outlook and is not stated.
-/

open CategoryTheory TopologicalSpace

noncomputable section

namespace ImplicitAtlas.Full.EQ

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 800000

/-! ## Target-level definitions -/

/-- `(π^*)^∨`, the pushforward `π_*` of functionals in Theorem 8.6.1. -/
def orbitDualPush {R U V : Type} [CommRing R] [AddCommGroup U] [Module R U] [AddCommGroup V]
    [Module R V] (pull : U →ₗ[R] V) (v : V →ₗ[R] R) : U →ₗ[R] R := v ∘ₗ pull

/-- The shape of a square of Theorem 8.5.3: `c` is an isomorphism, `g` the Gysin comparison
(8.4.9) on cohomology, `p = π^*`, `o` the isomorphism of Theorem 4.3.4, and `p ∘ c = o ∘ g`. -/
def orbitComparisonLaw {A B C D : Type} (c : A → B) (g : A → C) (p : B → D) (o : C → D) : Prop :=
  Function.Bijective c ∧ ∀ z, p (c z) = o (g z)

/-! ## Lemma 8.5.1 and Proposition 8.5.2: purity and the degree-zero sheaves -/

section Model

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  {A : GA.Atlas X ι d} {C : CircleAtlas A}
  {R : Type} [CommRing R] {h : GA.UnitsAt A.lab R}
  {hcmp : ∀ K : KSet (Orbits C.base), IsCompact (orbitSupport C.base K.1)}
  (P : CirclePartial A C R h hcmp)

/-- **Lemma 8.5.1, purity.**  For an almost free `X` and a locally `S¹`-orientable atlas the
IJ-terms `CS^{S¹,vir}(− rel ∂;A)^{IJ}` and `CS^{S¹,vir}(−;A)^{IJ}` are pure homotopy
`K`-sheaves on `X/S¹`. -/
def OrbitPartialPurityStatement : Prop :=
  C.coefficients R Set.univ → ∀ (O : GA.OrientationSystem X R)
    (e : GA.OrientationIdentification A R O), C.LocallyCircleOrientable e →
    ∀ I J : Finset ι, I ≤ J → HA.pureK (P.rel I J) ∧ HA.pureK (P.abs I J)

/-- **Lemma 8.5.1, (8.5.8)–(8.5.9).**  The Gysin comparisons of the IJ-terms are isomorphisms
`H⁰ CS^{S¹,vir} → π_* H⁰_vir`, on every compact subset of `X/S¹`. -/
def OrbitPartialZerothStatement : Prop :=
  C.coefficients R Set.univ → ∀ (O : GA.OrientationSystem X R)
    (e : GA.OrientationIdentification A R O), C.LocallyCircleOrientable e →
    ∀ I J : Finset ι, I ≤ J → ∀ L : KSet (Orbits C.base),
      Function.Bijective (HomologicalComplex.homologyMap ((P.compareRel I J).app L) 0) ∧
      Function.Bijective (HomologicalComplex.homologyMap ((P.compareAbs I J).app L) 0)

/-- **Proposition 8.5.2, purity.**  The homotopy colimits (8.4.8) are pure homotopy `K`-sheaves
on `X/S¹`. -/
def OrbitPurityStatement : Prop :=
  C.coefficients R Set.univ → ∀ (O : GA.OrientationSystem X R)
    (e : GA.OrientationIdentification A R O), C.LocallyCircleOrientable e →
    HA.pureK (circleVirtualRel P) ∧ HA.pureK (circleVirtualAbs P)

/-- **Proposition 8.5.2, (8.5.10)–(8.5.11) on `H⁰`.**  The comparisons (8.4.9) on the homotopy
colimits, relative and absolute, are isomorphisms `H⁰ → π_* H⁰_vir`. -/
def OrbitZerothStatement (v : CircleVirtual P) : Prop :=
  C.coefficients R Set.univ → ∀ (O : GA.OrientationSystem X R)
    (e : GA.OrientationIdentification A R O), C.LocallyCircleOrientable e →
    ∀ L : KSet (Orbits C.base),
      Function.Bijective (HomologicalComplex.homologyMap (v.compareVirtualRel.app L) 0) ∧
      Function.Bijective (HomologicalComplex.homologyMap ((circleCompareVirtualAbs P).app L) 0)

/-- **(8.5.1)–(8.5.2).**  Composing (8.5.8)–(8.5.9) with `π_*` of the local identifications of
§4.3 (which exist by `VA.PartialZerothStatement`) identifies `H⁰` of the IJ-terms with
`π_* j_! j^* o_{X rel ∂}` and `π_* j_! j^* o_X`, `j : V_I ∩ V_J ↪ X`. -/
theorem orbitPartialIdentification (hP : OrbitPartialZerothStatement P)
    (hc : C.coefficients R Set.univ) (O : GA.OrientationSystem X R)
    (e : GA.OrientationIdentification A R O) (he : C.LocallyCircleOrientable e)
    (I J : Finset ι) (hIJ : I ≤ J)
    (jr : HA.KArrow (HA.degreeZero (VA.partialRel A R I J))
      (VA.orientationComplex O (VA.outsideFoot A I J ∪ A.boundary)))
    (hjr : VA.ZerothIso (G := VA.orientationSections O (VA.outsideFoot A I J ∪ A.boundary)) jr)
    (ja : HA.KArrow (HA.degreeZero (VA.partialAbs A R I J))
      (VA.orientationComplex O (VA.outsideFoot A I J)))
    (hja : VA.ZerothIso (G := VA.orientationSections O (VA.outsideFoot A I J)) ja) :
    VA.ZerothIso (orbitIdentification C.base R
        (G := VA.orientationSections O (VA.outsideFoot A I J ∪ A.boundary))
        (P.compareRel I J) jr) ∧
      VA.ZerothIso (orbitIdentification C.base R
        (G := VA.orientationSections O (VA.outsideFoot A I J)) (P.compareAbs I J) ja) :=
  ⟨orbitIdentification_zerothIso C.base R _ _ (fun L => (hP hc O e he I J hIJ L).1) hjr,
    orbitIdentification_zerothIso C.base R _ _ (fun L => (hP hc O e he I J hIJ L).2) hja⟩

/-- **(8.5.10)–(8.5.11).**  The canonical composite `H⁰ → π_* H⁰_vir → π_* o` identifies `H⁰` of
`CS^{S¹,vir}(− rel ∂;A)` with `π_* o_{X rel ∂}` and `H⁰` of `CS^{S¹,vir}(−;A)` with `π_* o_X`. -/
theorem orbitGlobalIdentification (v : CircleVirtual P) (hv : OrbitZerothStatement P v)
    (hc : C.coefficients R Set.univ) (O : GA.OrientationSystem X R)
    (u : GA.NormalProductLaws A R) (e : GA.OrientationIdentification A R O)
    (he : C.LocallyCircleOrientable e)
    (jr : HA.KArrow (HA.degreeZero (VA.virtualRel A R h)) (VA.orientationComplex O A.boundary))
    (hjr : VA.IsRelativeOrientationIdentification A R h O u e jr)
    (ja : HA.KArrow (HA.degreeZero (VA.virtualAbs A R h)) (VA.orientationComplex O ∅))
    (hja : VA.IsAbsoluteOrientationIdentification A R h O u e ja) :
    VA.ZerothIso (orbitIdentification C.base R
        (G := VA.orientationSections O A.boundary) v.compareVirtualRel jr) ∧
      VA.ZerothIso (orbitIdentification C.base R
        (G := VA.orientationSections O ∅) (circleCompareVirtualAbs P) ja) :=
  ⟨orbitIdentification_zerothIso C.base R _ _ (fun L => (hv hc O e he L).1) hjr.1,
    orbitIdentification_zerothIso C.base R _ _ (fun L => (hv hc O e he L).2) hja.1⟩

end Model

/-! ## Theorem 8.5.3: the two squares -/

section Squares

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (a : Rotation X)
  (R : Type) [CommRing R]
  {hcmp : ∀ L : KSet (Orbits a), IsCompact (orbitSupport a L.1)}
  {V : HA.KComplex R (Orbits a)} {F : HA.KComplex R X} {G : HA.CompactModule R X}

/-- A square of Theorem 8.5.3 in degree `q`, for a comparison `u : V → π_*F` of (8.4.9) and an
identification `j : H⁰F → G` of §4.3.  `c` and `o` are the composites of (A.5.3) (augmentation,
truncation, inverse of the degree-zero embedding) followed by the identifications; the right
edge is `π^*` and the left edge is the Gysin comparison. -/
def OrbitSquare (u : HA.KArrow V (orbitPullback a R F hcmp))
    (j : HA.KArrow (HA.degreeZero F) (HA.CompactCech.moduleKComplex G)) (q : ℤ) : Prop :=
  ∃ (c : (V.obj ⟨Set.univ, isCompact_univ⟩).homology q ≃ₗ[R]
      HA.CompactCech.compactCechH (orbitPullback a R (HA.CompactCech.moduleKComplex G) hcmp) q)
    (o : (F.obj ⟨Set.univ, isCompact_univ⟩).homology q ≃ₗ[R]
      HA.CompactCech.compactCechH (HA.CompactCech.moduleKComplex G) q),
    VA.comparisonSquare V (orbitPullback a R (HA.CompactCech.moduleKComplex G) hcmp)
        (orbitIdentification a R u j) q c ∧
    VA.comparisonSquare F (HA.CompactCech.moduleKComplex G) j q o ∧
    orbitComparisonLaw c
      (fun z => (HomologicalComplex.homologyMap (u.app ⟨Set.univ, isCompact_univ⟩) q).hom z)
      (orbitCechPull a R (HA.CompactCech.moduleKComplex G) hcmp q) o

/-- Once the two (A.5.3) comparisons exist, the square commutes, provided the degree-zero
embedding of (A.5.3) is injective upstairs. -/
theorem orbitSquare_of_comparisons (u : HA.KArrow V (orbitPullback a R F hcmp))
    (j : HA.KArrow (HA.degreeZero F) (HA.CompactCech.moduleKComplex G)) (q : ℤ)
    (h3 : Function.Injective (HA.CompactCech.coefficient (HA.CompactCech.zeroArrow F) q))
    (c : (V.obj ⟨Set.univ, isCompact_univ⟩).homology q ≃ₗ[R]
      HA.CompactCech.compactCechH (orbitPullback a R (HA.CompactCech.moduleKComplex G) hcmp) q)
    (o : (F.obj ⟨Set.univ, isCompact_univ⟩).homology q ≃ₗ[R]
      HA.CompactCech.compactCechH (HA.CompactCech.moduleKComplex G) q)
    (hc : VA.comparisonSquare V (orbitPullback a R (HA.CompactCech.moduleKComplex G) hcmp)
      (orbitIdentification a R u j) q c)
    (ho : VA.comparisonSquare F (HA.CompactCech.moduleKComplex G) j q o) :
    OrbitSquare a R u j q :=
  ⟨c, o, hc, ho, c.bijective, orbitSquare_commute a R u j q h3 c o hc ho⟩

/-- **The proof of Theorem 8.5.3 from its inputs.**  If `V` is pure (Proposition 8.5.2), `F` is
pure (§4.3), `u` is bijective on `H⁰` ((8.5.10)) and `j` identifies `H⁰F` (Theorem 4.3.4), then
Proposition A.5.4 gives both isomorphisms and the square commutes. -/
theorem orbitSquare_of_pure
    (hY : HA.CompactCech.PureComparisonStatement R (Orbits a))
    (hX : HA.CompactCech.PureComparisonStatement R X)
    (u : HA.KArrow V (orbitPullback a R F hcmp))
    (j : HA.KArrow (HA.degreeZero F) (HA.CompactCech.moduleKComplex G))
    (hV : HA.pureK V) (hF : HA.pureK F)
    (hu : ∀ L : KSet (Orbits a), Function.Bijective (HomologicalComplex.homologyMap (u.app L) 0))
    (hj : VA.ZerothIso j) (q : ℤ) : OrbitSquare a R u j q := by
  obtain ⟨a1, a2, a3⟩ := hY V hV q
  obtain ⟨b1, b2, b3⟩ := hX F hF q
  have J : Function.Bijective (HA.CompactCech.coefficient (orbitIdentification a R u j) q) :=
    coefficient_bijective_of_zerothIso _ (orbitIdentification_zerothIso a R u j hu hj) q
  have Jx : Function.Bijective (HA.CompactCech.coefficient j q) :=
    coefficient_bijective_of_zerothIso j hj q
  let c := (LinearEquiv.ofBijective (HA.CompactCech.augment V q) a1).trans
    ((LinearEquiv.ofBijective _ a2).trans
      ((LinearEquiv.ofBijective _ a3).symm.trans (LinearEquiv.ofBijective _ J)))
  let o := (LinearEquiv.ofBijective (HA.CompactCech.augment F q) b1).trans
    ((LinearEquiv.ofBijective _ b2).trans
      ((LinearEquiv.ofBijective _ b3).symm.trans (LinearEquiv.ofBijective _ Jx)))
  refine orbitSquare_of_comparisons a R u j q b3.1 c o (fun z => ?_) (fun z => ?_)
  · exact ⟨(LinearEquiv.ofBijective _ a3).symm
        (HA.CompactCech.coefficient (HA.CompactCech.truncArrow V) q
          (HA.CompactCech.augment V q z)),
      (LinearEquiv.ofBijective _ a3).apply_symm_apply _, rfl⟩
  · exact ⟨(LinearEquiv.ofBijective _ b3).symm
        (HA.CompactCech.coefficient (HA.CompactCech.truncArrow F) q
          (HA.CompactCech.augment F q z)),
      (LinearEquiv.ofBijective _ b3).apply_symm_apply _, rfl⟩

end Squares

section Comparison

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  {A : GA.Atlas X ι d} {C : CircleAtlas A}
  {R : Type} [CommRing R] {h : GA.UnitsAt A.lab R}
  {hcmp : ∀ K : KSet (Orbits C.base), IsCompact (orbitSupport C.base K.1)}
  (P : CirclePartial A C R h hcmp)

/-- **Theorem 8.5.3.**  For the canonical identifications of Theorem 4.3.4, in every degree the
relative square (`CS^{S¹,vir}(X/S¹ rel ∂) ≅ Ȟ(X/S¹; π_* o_{X rel ∂})`) and the absolute square
(`CS^{S¹,vir}(X/S¹) ≅ Ȟ(X/S¹; π_* o_X)`) exist and commute. -/
def OrbitComparisonStatement (v : CircleVirtual P) : Prop :=
  C.coefficients R Set.univ → ∀ (O : GA.OrientationSystem X R) (u : GA.NormalProductLaws A R)
    (e : GA.OrientationIdentification A R O), C.LocallyCircleOrientable e →
    (∀ jr : HA.KArrow (HA.degreeZero (VA.virtualRel A R h))
        (VA.orientationComplex O A.boundary),
      VA.IsRelativeOrientationIdentification A R h O u e jr → ∀ q : ℤ,
        OrbitSquare C.base R (G := VA.orientationSections O A.boundary)
          v.compareVirtualRel jr q) ∧
    (∀ ja : HA.KArrow (HA.degreeZero (VA.virtualAbs A R h)) (VA.orientationComplex O ∅),
      VA.IsAbsoluteOrientationIdentification A R h O u e ja → ∀ q : ℤ,
        OrbitSquare C.base R (G := VA.orientationSections O ∅)
          (circleCompareVirtualAbs P) ja q)

/-- Theorem 8.5.3 follows from Proposition 8.5.2, the purity of the ordinary virtual cochains
(§4.3) and the comparison of Proposition A.5.4, exactly as in the paper. -/
theorem orbitComparison_of_purity (v : CircleVirtual P)
    (hY : HA.CompactCech.PureComparisonStatement R (Orbits C.base))
    (hX : HA.CompactCech.PureComparisonStatement R X)
    (hP : OrbitPurityStatement P) (hZ : OrbitZerothStatement P v)
    (hVA : HA.pureK (VA.virtualRel A R h) ∧ HA.pureK (VA.virtualAbs A R h)) :
    OrbitComparisonStatement P v := by
  intro hc O u e he
  refine ⟨fun jr hjr q => ?_, fun ja hja q => ?_⟩
  · exact orbitSquare_of_pure C.base R (G := VA.orientationSections O A.boundary) hY hX
      v.compareVirtualRel jr (hP hc O e he).1 hVA.1 (fun L => (hZ hc O e he L).1) hjr.1 q
  · exact orbitSquare_of_pure C.base R (G := VA.orientationSections O ∅) hY hX
      (circleCompareVirtualAbs P) ja (hP hc O e he).2 hVA.2 (fun L => (hZ hc O e he L).2) hja.1 q

end Comparison

/-! ## §8.6: vanishing of the pushforward of the virtual fundamental class -/

section Vanishing

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] {d : ℤ} {A : GA.Atlas X ι d} (C : CircleAtlas A)
  (R : Type) [CommRing R]

/-- **Theorem 8.6.1.**  Let `X` be almost free with a locally `S¹`-orientable `S¹`-equivariant
implicit atlas with boundary `A` (not necessarily finite).  Then `π_* [X]^vir = 0`, where
`π_* = (π^*)^∨` and `[X]^vir` is the functional of Definition 5.1.1, characterised through the
pushforwards `s_*` of all finite covering subatlases. -/
def OrbitVFCVanishingStatement : Prop :=
  ∀ (hc : C.coefficients R Set.univ) (O : GA.OrientationSystem X R)
    (e : GA.OrientationIdentification A R O), C.LocallyCircleOrientable e →
    ∀ v : HA.CompactCech.compactCechH (VA.orientationComplex O A.boundary) d →ₗ[R] R,
      VA.IsVFCWith A R hc.1 O e v →
      orbitDualPush (orbitCechPull C.base R (VA.orientationComplex O A.boundary)
        (orbitSupport_isCompact C.base) d) v = 0

/-- The input of Corollary 8.6.2: `π^* : Ȟ⁰(X/S¹; π_* o_{X rel ∂}) → Ȟ⁰(X; o_{X rel ∂})` is an
isomorphism. -/
def OrbitPullZeroStatement : Prop :=
  ∀ O : GA.OrientationSystem X R,
    Function.Bijective (orbitCechPull C.base R (VA.orientationComplex O A.boundary)
      (orbitSupport_isCompact C.base) 0)

/-- **Corollary 8.6.2.**  If moreover the virtual dimension is zero, then `[X]^vir = 0`. -/
def OrbitVFCZeroStatement : Prop :=
  d = 0 → ∀ (hc : C.coefficients R Set.univ) (O : GA.OrientationSystem X R)
    (e : GA.OrientationIdentification A R O), C.LocallyCircleOrientable e →
    ∀ v : HA.CompactCech.compactCechH (VA.orientationComplex O A.boundary) d →ₗ[R] R,
      VA.IsVFCWith A R hc.1 O e v → v = 0

/-- Corollary 8.6.2 follows from Theorem 8.6.1 and the degree-zero isomorphism `π^*`. -/
theorem orbitVFCZero_of_vanishing (h1 : OrbitVFCVanishingStatement C R)
    (h2 : OrbitPullZeroStatement C R) : OrbitVFCZeroStatement C R := by
  intro hd hc O e he v hv
  subst hd
  have h := h1 hc O e he v hv
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (h2 O).2 x
  exact LinearMap.congr_fun h y

end Vanishing

end ImplicitAtlas.Full.EQ

end
