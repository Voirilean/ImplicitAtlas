import Mathlib
import ImplicitAtlas.Specs.Full.XP.GeneralComparison

/-!
# Unfolding laws for `GeneralComparison`

Everything below is a *consequence* of the definitions in
`ImplicitAtlas.Specs.Full.XP.GeneralComparison`; nothing is assumed here. The four
components are projections of `GeneralComparison`, and they imply the corresponding
conjuncts of `VA.VirtualCycle` (C4: `VA.pureComparison`, C7: `VA.functionalExistence`)
together with the closed form of Pardon's Definition 5.1.1 ((5.1.1)–(5.1.4), p. 41).
-/

noncomputable section
namespace ImplicitAtlas.Full.XP

/-! ## Projections -/

theorem GeneralComparison.pureComparisonAll (H : GeneralComparison) : pureComparisonAll := H.1

theorem GeneralComparison.atlasAndLine (H : GeneralComparison) : atlasAndLine := H.2.1

theorem GeneralComparison.absoluteAndRelative (H : GeneralComparison) : absoluteAndRelative :=
  H.2.2.1

theorem GeneralComparison.universalFunctional (H : GeneralComparison) : universalFunctional :=
  H.2.2.2

theorem generalComparison_iff :
    GeneralComparison ↔
      pureComparisonAll ∧ atlasAndLine ∧ absoluteAndRelative ∧ universalFunctional :=
  Iff.rfl

/-! ## Proposition A.5.4 for every ring -/

/-- Component form of `pureComparisonAll`: Proposition A.5.4 (A.5.1) for a given ring and space. -/
theorem pureComparisonAll.claim (H : pureComparisonAll) (R : Type) [CommRing R]
    (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    HA.pureComparisonClaim R X := H R X

/-- Proposition A.5.4 (A.5.1) for a given pure homotopy K-sheaf `F`. -/
theorem pureComparisonAll.comparison (H : pureComparisonAll) (R : Type) [CommRing R]
    (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (F : HA.KComplex R X)
    (hF : HA.pureK F) : HA.comparison F := H.claim R X F hF

/-! ## Finite covering subatlas and orientation for an arbitrary atlas -/

/-- Definition 5.1.1: the finite covering subatlas of an arbitrary compact atlas. -/
theorem atlasAndLine.finiteSubatlas (H : atlasAndLine) {X : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d) :
    GA.FiniteSubatlasExists A := (H X ι d A).1

/-- Definitions 4.1.2–4.1.3: the virtual orientation sheaf exists over every ring. -/
theorem atlasAndLine.orientationExists (H : atlasAndLine) {X : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d)
    (R : Type) [CommRing R] : GA.OrientationExists A R := (H X ι d A).2 R

/-- Definitions 4.1.2–4.1.3: on a locally orientable atlas with `#Γ_α` invertible in `R`
there is a virtual orientation sheaf `O` together with a compatible identification `e`. -/
theorem atlasAndLine.identification (H : atlasAndLine) {X : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d)
    (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (hlo : GA.LocallyOrientable A) :
    ∃ (O : GA.OrientationSystem X R) (e : GA.ChartIdentification A R O),
      GA.CompatibleIdentification A R O e :=
  (H X ι d A).2 R h hlo

/-! ## Theorem 4.3.4 for finite atlases -/

/-- Component form of `absoluteAndRelative`: the `VA.pureComparison` conjunct of
`VA.VirtualCycle` (C4). -/
theorem absoluteAndRelative.pureComparison (H : absoluteAndRelative) {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι]
    {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) :
    VA.pureComparison A R h := H X ι d A R h

/-! ## Definition 5.1.1: the virtual fundamental class functional -/

/-- Component form of `universalFunctional`: the `VA.functionalExistence` conjunct of
`VA.VirtualCycle` (C7), with no finiteness assumption on the index type. -/
theorem universalFunctional.existence (H : universalFunctional) {X : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d)
    (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R) :
    VA.functionalExistence (A := A) (R := R) (h := h) (O := O) := H X ι d A R h O

/-- `IsVFCWith` componentwise: the identification is compatible, a finite covering subatlas
exists, and every finite covering subatlas `S` yields `v` as the composite (5.1.1). -/
theorem isVFCWith_iff {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type}
    [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
    (O : GA.OrientationSystem X R) (e : GA.ChartIdentification A R O)
    (v : HA.compactCechH (VA.orientationComplex O A.boundary) d →ₗ[R] R) :
    VA.IsVFCWith A R h O e v ↔
      GA.CompatibleIdentification A R O e ∧ GA.FiniteSubatlasExists A ∧
        ∀ (S : Finset ι) (hS : GA.CoversBy A (↑S : Set ι)), VA.finiteFormula A R h O e S hS v :=
  Iff.rfl

/-- Definition 5.1.1 (5.1.1)–(5.1.4) in closed form: for every locally orientable atlas with
`#Γ_α` invertible in `R` there are a virtual orientation sheaf `O`, a compatible
identification `e`, and a functional `v : Ȟ^d(X; o_{X rel ∂}) → R`, unique for this `O`, `e`. -/
theorem GeneralComparison.vfc (H : GeneralComparison) {X : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d)
    (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (hlo : GA.LocallyOrientable A) :
    ∃ (O : GA.OrientationSystem X R) (e : GA.ChartIdentification A R O)
      (v : HA.compactCechH (VA.orientationComplex O A.boundary) d →ₗ[R] R),
      GA.CompatibleIdentification A R O e ∧ VA.IsVFCWith A R h O e v ∧
        ∀ v', VA.IsVFCWith A R h O e v' → v' = v := by
  obtain ⟨O, e, he⟩ := H.atlasAndLine.identification A R h hlo
  obtain ⟨v, hv, huniq⟩ := H.universalFunctional X ι d A R h O hlo e he
  exact ⟨O, e, v, he, hv, huniq⟩

/-- Definition 5.1.1 (5.1.2)–(5.1.3): with `O` and `e` fixed, every finite covering
subatlas `S` yields the *same* composite (5.1.1). -/
theorem universalFunctional.subatlas (H : universalFunctional) {X : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d)
    (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R)
    (hlo : GA.LocallyOrientable A) (e : GA.ChartIdentification A R O)
    (he : GA.CompatibleIdentification A R O e) :
    ∃ v : HA.compactCechH (VA.orientationComplex O A.boundary) d →ₗ[R] R,
      ∀ (S : Finset ι) (hS : GA.CoversBy A (↑S : Set ι)), VA.finiteFormula A R h O e S hS v := by
  obtain ⟨v, hv, -⟩ := H X ι d A R h O hlo e he
  refine ⟨v, fun S hS => ?_⟩
  have hv' := (isVFCWith_iff A R h O e v).1 hv
  exact hv'.2.2 S hS

/-! ## Bridge to `VA.VirtualCycle` -/

/-- `GeneralComparison` implies the `VA.pureComparison` conjunct of `VA.VirtualCycle` (C4)
for finite atlases. -/
theorem GeneralComparison.pureComparison (H : GeneralComparison) {X : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
    (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) :
    VA.pureComparison A R h := H.absoluteAndRelative X ι d A R h

/-- `GeneralComparison` implies the `VA.functionalExistence` conjunct of `VA.VirtualCycle` (C7). -/
theorem GeneralComparison.functionalExistence (H : GeneralComparison) {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι]
    {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
    (O : GA.OrientationSystem X R) :
    VA.functionalExistence (A := A) (R := R) (h := h) (O := O) :=
  H.universalFunctional X ι d A R h O

/-- The part of `VA.VirtualCycle` (the first conjuncts of C4 and of C7) that follows from
`GeneralComparison`; the remaining conjuncts are not consequences of this card. -/
theorem GeneralComparison.virtualCycleCore (H : GeneralComparison) {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι]
    {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) :
    VA.pureComparison A R h ∧
      ∀ O : GA.OrientationSystem X R, VA.functionalExistence (A := A) (R := R) (h := h) (O := O) :=
  ⟨H.pureComparison A R h, fun O => H.functionalExistence A R h O⟩

end ImplicitAtlas.Full.XP
end
