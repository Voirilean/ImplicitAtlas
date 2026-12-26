import ImplicitAtlas.Specs.Full.SA.DerivedVirtualClass
import ImplicitAtlas.Specs.Full.SA.SectionEuler
import ImplicitAtlas.Specs.Full.SA.NeighborhoodShadow
import ImplicitAtlas.Specs.Full.SA.SectionComparisonCore

/-!
# SA08B · SA01–07 的总验收陈述

`SteenrodAndComparison` is the single summary proposition of the cards SA01–SA07 and SA08A.
Each of its leaves is the universal closure, over **exactly** its own parameters, of a statement
locked by one of those cards; no hypothesis of a leaf is added, dropped or reordered:

* `SteenrodModelStatement` (SA03/SA04): `SteenrodChainsStatement ℚ`, the rigid Čech model
  (A.9.1)–(A.9.8), the partition nerve (A.9.9)–(A.9.10) and the Steenrod chain complex with its
  finite CW identification (A.9.11), with rational coefficients.
* `DerivedDualityStatement` (SA05): Def. A.9.11 and Lemma A.9.12 — `DualSetupExistsStatement`,
  `LemmaA912Statement`, `PairSetupExistsStatement` with `RelativeDualityStatement` (the
  closed-pair version, (A.9.17)) — and the virtual input `VirtualInputStatement`.
* `VirtualClassLiftStatement` (SA05): Def. 5.4.2, (5.1.1) and Remark 5.4.1 — `VirtualClassStatement`
  with `ProjectionStatement` — and `Remark541Statement`.
* `LiftedInvarianceStatement` (SA05): §5.2.1–5.2.6 lifted to the Steenrod virtual class
  (`IndependenceStatement`, `LiftedSubatlasStatement`, `LiftedShrinkStatement`,
  `ClassNaturalityStatement`, `ClassAdditivityStatement`, `DisjointUnionVirtualStatement`,
  `LiftedBoundaryStatement`, `CoefficientChangeStatement`).
* `SectionEulerSummary` (SA06): §5.3.1–5.3.4 — `CanonicalOrientationStatement`,
  `SmoothEulerClassStatement`, `VirtualEulerDataStatement`, `VirtualHomotopyStatement`,
  `VirtualEulerSignStatement`.
* `NeighborhoodShadowSummary` (SA07 and SA08A): (5.0.1)–(5.0.2) — `NeighborhoodShadowStatement` —
  followed by the section comparison `SectionComparisonStatement` and the sign convention
  `KernelSignIdentification` of §5.3.1, §5.4.2 and Prop. 5.3.4.  The name of this last conjunct
  is fixed by the locked target; the two SA08A items are appended inside it so that the
  projections `h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2` of the target keep
  their meaning, and they are the right-nested last conjuncts
  (`h.2.2.2.2.2.2.1` and `h.2.2.2.2.2.2.2`).

All existence statements (comparison maps, lifts, sign functions) are conclusions; nothing that
is to be proved is packaged as a hypothesis.
-/

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct

noncomputable section
namespace ImplicitAtlas.Full.SA

/-- (A.9.9)–(A.9.11) and the finite CW identification, with rational coefficients (SA03, SA04). -/
def SteenrodModelStatement : Prop := SteenrodChainsStatement ℚ

/-- Def. A.9.11 and Lemma A.9.12 (pp.129–135): the descent datum for the dual sheaf, the
K-projective resolution (A.9.17), the chain duality, the closed-pair version, and the virtual
input of Def. 5.4.2.  Each conjunct is the universal closure of the SA05 statement over compact
Hausdorff spaces (the standing assumption of Pardon Appendix A.9); `PairSetupExistsStatement` is
false without compactness.  `RelativeDualityStatement` also needs the closed subspace compact. -/
def DerivedDualityStatement : Prop :=
  (∀ (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      (F : HA.CompactModule R X) (M : ModuleCat.{0} R), DualSetupExistsStatement F M) ∧
  (∀ (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      (F : HA.CompactModule R X) (M : ModuleCat.{0} R) (S : DualSetup F M), LemmaA912Statement S) ∧
  (∀ (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
      (F : HA.CompactModule R X) (M : ModuleCat.{0} R) (p : DR.ClosedPair F) (S : DualSetup F M),
      (∀ [CompactSpace X] [T2Space X], PairSetupExistsStatement p S) ∧
        ∀ [CompactSpace X] [T2Space X] [CompactSpace ↥p.Y] (T : PairSetup p S),
          RelativeDualityStatement p S T) ∧
  (∀ (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
      (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R), VirtualInputStatement A R h O)

/-- Def. 5.4.2 (pp.45–46), (5.1.1) and Remark 5.4.1: the relative Steenrod virtual class and
its projection to the original functional. -/
def VirtualClassLiftStatement : Prop :=
  (∀ (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
      (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R) [CompactSpace ↥A.boundary],
      VirtualClassStatement A R h O ∧
        ∀ I : VirtualInput A R h O, ∀ W : VirtualResolution I, ProjectionStatement W) ∧
  Remark541Statement

/-- §5.2.1–5.2.6, lifted to the Steenrod virtual class. -/
def LiftedInvarianceStatement : Prop :=
  (∀ (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
      (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R) [CompactSpace ↥A.boundary]
      (I : VirtualInput A R h O), IndependenceStatement I ∧ LiftedSubatlasStatement A R h O ∧
      LiftedShrinkStatement A R h O) ∧
  (∀ (R : Type) [CommRing R] {X X' : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [TopologicalSpace X'] [CompactSpace X'] [T2Space X'] {ι ι' : Type} [DecidableEq ι]
      [Fintype ι] [DecidableEq ι'] [Fintype ι'] {d : ℤ} (A : GA.Atlas X ι d) (A' : GA.Atlas X' ι' d)
      (h : GA.UnitsAt A.lab R) (h' : GA.UnitsAt A'.lab R) (O : GA.OrientationSystem X R)
      (O' : GA.OrientationSystem X' R) [CompactSpace ↥A.boundary] [CompactSpace ↥A'.boundary]
      (I : VirtualInput A R h O) (I' : VirtualInput A' R h' O') (W : VirtualResolution I)
      (W' : VirtualResolution I'), ClassNaturalityStatement W W') ∧
  (∀ (R : Type) [CommRing R] {X X' X'' : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [TopologicalSpace X'] [CompactSpace X'] [T2Space X'] [TopologicalSpace X''] [CompactSpace X'']
      [T2Space X''] {ι ι' ι'' : Type} [DecidableEq ι] [Fintype ι] [DecidableEq ι'] [Fintype ι']
      [DecidableEq ι''] [Fintype ι''] {d : ℤ} (A : GA.Atlas X ι d) (A' : GA.Atlas X' ι' d)
      (A'' : GA.Atlas X'' ι'' d) (h : GA.UnitsAt A.lab R) (h' : GA.UnitsAt A'.lab R)
      (h'' : GA.UnitsAt A''.lab R) (O : GA.OrientationSystem X R) (O' : GA.OrientationSystem X' R)
      (O'' : GA.OrientationSystem X'' R) [CompactSpace ↥A.boundary] [CompactSpace ↥A'.boundary]
      [CompactSpace ↥A''.boundary] (I : VirtualInput A R h O) (I' : VirtualInput A' R h' O')
      (I'' : VirtualInput A'' R h'' O'') (W : VirtualResolution I) (W' : VirtualResolution I')
      (W'' : VirtualResolution I''), ClassAdditivityStatement W W' W'') ∧
  DisjointUnionVirtualStatement ℚ ∧
  (∀ (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
      (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R) (hb : GA.BoundaryRestrictionValid A)
      (Obd : GA.OrientationSystem ↥A.boundary R) (e : GA.OrientationIdentification A R O)
      (he : GA.CompatibleIdentification A R O e)
      (eb : GA.OrientationIdentification (GA.boundaryAtlas A hb) R Obd)
      (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb) R Obd eb)
      [CompactSpace ↥A.boundary] [CompactSpace ↥(GA.boundaryAtlas A hb).boundary],
      LiftedBoundaryStatement A R h O hb Obd e he eb heb) ∧
  (∀ (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
      (h : GA.UnitsAt A.lab R) (R' : Type) [CommRing R'] [Algebra R R'], CoefficientChangeStatement A R h R')

/-- §5.3.1–5.3.4 (pp.43–44): the canonical orientation, the smooth Euler classes, the Euler
data, the homotopy invariance (5.3.3) and Proposition 5.3.4.  `CanonicalOrientationStatement`
and `SmoothEulerClassStatement` are quantified over exactly their own parameters (the latter
over topological vector bundles, its metrizability hypothesis being internal to the SA06
statement); the Euler data and the homotopy invariance need the metrizable base manifold. -/
def SectionEulerSummary : Prop :=
  (∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] [T2Space B] (n r : ℕ)
      [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
      (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
      [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
      [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
      [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
      (ι : Type) [DecidableEq ι] (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)]
      (A : SectionDataAtlas s ι), CanonicalOrientationStatement R s A ∧
        ∀ [MetrizableSpace B], VirtualEulerDataStatement R s A ∧ VirtualHomotopyStatement R s A) ∧
  (∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] (r : ℕ) (E : B → Type)
      [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)]
      [∀ x, TopologicalSpace (E x)] [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E],
      SmoothEulerClassStatement (B := B) (r := r) (E := E) R) ∧
  VirtualEulerSignStatement

/-- SA08A: the comparison between Pardon's local Steenrod model of the section and the section
atlas model (§5.4.2, Prop. 5.3.4, roadmap §7), universally over the parameters of
`SectionComparisonStatement`: every compact Hausdorff base with its manifold and bundle data,
both orientations, every section atlas with finite index set, compact zero set and compact
atlas boundary.  The applicability hypotheses (oriented pair, compact zero set, perturbations)
and the quantifiers over the atlas data `l O' θ e` are part of the SA08A statement itself. -/
def SectionComparisonSummary : Prop :=
  ∀ (B : Type) [TopologicalSpace B] [T2Space B] (n r : ℕ) [ChartedSpace (VFC.Rn n) B]
    [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] (E : B → Type) [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)) (ι : Type) [DecidableEq ι] [Fintype ι]
    (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)] (A : SectionDataAtlas s ι)
    [CompactSpace ↥A.toGA.boundary], SectionComparisonStatement oB oE s A

/-- SA08A: the kernel-first sign convention of §5.3.1 and Prop. 5.3.4, universally over the
parameters of `KernelSignIdentification` (any commutative coefficient ring `R`, any degree `d`,
every Leibniz structure, orientation system, fibre comparison and orientation identification). -/
def KernelSignSummary : Prop :=
  ∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] [T2Space B] (n r : ℕ)
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] (E : B → Type)
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)) (ι : Type) [DecidableEq ι] (s : VFC.Sec n r E)
    [CompactSpace ↥(VFC.zeros s)] (A : SectionDataAtlas s ι) (d : ℕ) (l : HA.RelativeShuffleLeibniz R)
    (O : GA.OrientationSystem ↥(VFC.zeros s) R) (θ : FibreComparison R s O)
    (e : GA.OrientationIdentification A.toGA R O),
    KernelSignIdentification (R := R) (B := B) (n := n) (r := r) (E := E) (oB := oB) (oE := oE)
      (ι := ι) (s := s) (A := A) (d := d) (l := l) (O := O) (θ := θ) (e := e)

/-- SA07 (5.0.1)–(5.0.2), followed by the two SA08A statements.  The name is fixed by the locked
target of SA08B; the SA08A items are the right-nested last conjuncts. -/
def NeighborhoodShadowSummary : Prop :=
  NeighborhoodShadowStatement ∧ SectionComparisonSummary ∧ KernelSignSummary

/-- The summary statement of SA01–SA07 and SA08A. -/
def SteenrodAndComparison : Prop :=
  SteenrodModelStatement ∧ DerivedDualityStatement ∧ VirtualClassLiftStatement ∧
    LiftedInvarianceStatement ∧ SectionEulerSummary ∧ NeighborhoodShadowSummary

end ImplicitAtlas.Full.SA
end
