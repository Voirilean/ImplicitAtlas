import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement

/-!
# Projections of `SteenrodAndComparison`

Every conjunct of the SA08B summary statement, projected out of a hypothesis
`hs : SteenrodAndComparison`.  The leaves are stated with the same parameters as in
`ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement`, so that a downstream card
(XP03) can use them by name instead of navigating the right-nested conjunction.
-/

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct

noncomputable section
namespace ImplicitAtlas.Full.SA.SteenrodAndComparison

/-- SA03/SA04: the Steenrod model with rational coefficients. -/
theorem steenrodModel (hs : SteenrodAndComparison) : SteenrodModelStatement := hs.1

/-- SA05: Def. A.9.11 and Lemma A.9.12. -/
theorem derivedDuality (hs : SteenrodAndComparison) : DerivedDualityStatement := hs.2.1

/-- SA05: Def. 5.4.2, (5.1.1) and Remark 5.4.1. -/
theorem virtualClassLift (hs : SteenrodAndComparison) : VirtualClassLiftStatement := hs.2.2.1

/-- SA05: §5.2.1–5.2.6, lifted to the Steenrod virtual class. -/
theorem liftedInvariance (hs : SteenrodAndComparison) : LiftedInvarianceStatement := hs.2.2.2.1

/-- SA06: §5.3.1–5.3.4. -/
theorem sectionEuler (hs : SteenrodAndComparison) : SectionEulerSummary := hs.2.2.2.2.1

/-- SA07 and SA08A: (5.0.1)–(5.0.2), the section comparison and the sign convention. -/
theorem neighborhoodShadow (hs : SteenrodAndComparison) : NeighborhoodShadowSummary :=
  hs.2.2.2.2.2

/-- SA07: (5.0.1)–(5.0.2). -/
theorem neighborhoodShadowStatement (hs : SteenrodAndComparison) : NeighborhoodShadowStatement :=
  hs.2.2.2.2.2.1

/-- SA08A: the comparison of §5.4.2 and Prop. 5.3.4. -/
theorem sectionComparison (hs : SteenrodAndComparison) : SectionComparisonSummary :=
  hs.2.2.2.2.2.2.1

/-- SA08A: the kernel-first sign convention of (5.3.1). -/
theorem kernelSign (hs : SteenrodAndComparison) : KernelSignSummary := hs.2.2.2.2.2.2.2

/-! ### Leaves of `DerivedDualityStatement` -/

/-- Lemma A.9.12, part 1: the descent datum for the dual sheaf exists. -/
theorem dualSetupExists (hs : SteenrodAndComparison) (R : Type) [CommRing R] {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] (F : HA.CompactModule R X)
    (M : ModuleCat.{0} R) : DualSetupExistsStatement F M := hs.2.1.1 R F M

/-- Lemma A.9.12, part 2: the K-projective resolution (A.9.17) and the chain duality. -/
theorem lemmaA912 (hs : SteenrodAndComparison) (R : Type) [CommRing R] {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] (F : HA.CompactModule R X)
    (M : ModuleCat.{0} R)
    (S : DualSetup F M) : LemmaA912Statement S := hs.2.1.2.1 R F M S

/-- Lemma A.9.12, closed-pair version: the pair setup exists and gives the relative duality. -/
theorem pairSetupDuality (hs : SteenrodAndComparison) (R : Type) [CommRing R] {X : Type}
    [TopologicalSpace X] (F : HA.CompactModule R X) (M : ModuleCat.{0} R) (p : DR.ClosedPair F)
    (S : DualSetup F M) : (∀ [CompactSpace X] [T2Space X], PairSetupExistsStatement p S) ∧
      ∀ [CompactSpace X] [T2Space X] [CompactSpace ↥p.Y] (T : PairSetup p S),
        RelativeDualityStatement p S T := hs.2.1.2.2.1 R F M p S

/-- Def. 5.4.2: the virtual input attached to an atlas. -/
theorem virtualInput (hs : SteenrodAndComparison) (R : Type) [CommRing R] {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι]
    {d : ℤ} (A : GA.Atlas X ι d) (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R) :
    VirtualInputStatement A R h O := hs.2.1.2.2.2 R A h O

/-! ### Leaves of `VirtualClassLiftStatement` -/

/-- Def. 5.4.2 and (5.1.1): the relative Steenrod virtual class and its projection. -/
theorem virtualClass (hs : SteenrodAndComparison) (R : Type) [CommRing R] {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι]
    {d : ℤ} (A : GA.Atlas X ι d) (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R)
    [CompactSpace ↥A.boundary] : VirtualClassStatement A R h O ∧
      ∀ I : VirtualInput A R h O, ∀ W : VirtualResolution I, ProjectionStatement W :=
  hs.2.2.1.1 R A h O

/-- Remark 5.4.1. -/
theorem remark541 (hs : SteenrodAndComparison) : Remark541Statement := hs.2.2.1.2

/-! ### Leaves of `LiftedInvarianceStatement` -/

/-- §5.2.1: the lifted class does not depend on the virtual input. -/
theorem independence (hs : SteenrodAndComparison) (R : Type) [CommRing R] {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι]
    {d : ℤ} (A : GA.Atlas X ι d) (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R)
    [CompactSpace ↥A.boundary] (I : VirtualInput A R h O) : IndependenceStatement I :=
  (hs.2.2.2.1.1 R A h O I).1

/-- §5.2.2: invariance under passage to a lifted subatlas (independent of the virtual input I). -/
theorem liftedSubatlas (hs : SteenrodAndComparison) (R : Type) [CommRing R] {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι]
    {d : ℤ} (A : GA.Atlas X ι d) (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R)
    [CompactSpace ↥A.boundary] (I : VirtualInput A R h O) : LiftedSubatlasStatement A R h O :=
  (hs.2.2.2.1.1 R A h O I).2.1

/-- §5.2.3: invariance under shrinking (independent of the virtual input I). -/
theorem liftedShrink (hs : SteenrodAndComparison) (R : Type) [CommRing R] {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι]
    {d : ℤ} (A : GA.Atlas X ι d) (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R)
    [CompactSpace ↥A.boundary] (I : VirtualInput A R h O) : LiftedShrinkStatement A R h O :=
  (hs.2.2.2.1.1 R A h O I).2.2

/-- §5.2.4: naturality under a map of atlases. -/
theorem classNaturality (hs : SteenrodAndComparison) (R : Type) [CommRing R] {X X' : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace X'] [CompactSpace X']
    [T2Space X'] {ι ι' : Type} [DecidableEq ι] [Fintype ι] [DecidableEq ι'] [Fintype ι'] {d : ℤ}
    (A : GA.Atlas X ι d) (A' : GA.Atlas X' ι' d) (h : GA.UnitsAt A.lab R) (h' : GA.UnitsAt A'.lab R)
    (O : GA.OrientationSystem X R) (O' : GA.OrientationSystem X' R) [CompactSpace ↥A.boundary]
    [CompactSpace ↥A'.boundary] (I : VirtualInput A R h O) (I' : VirtualInput A' R h' O')
    (W : VirtualResolution I) (W' : VirtualResolution I') : ClassNaturalityStatement W W' :=
  hs.2.2.2.1.2.1 R A A' h h' O O' I I' W W'

/-- §5.2.5: additivity under disjoint union. -/
theorem classAdditivity (hs : SteenrodAndComparison) (R : Type) [CommRing R] {X X' X'' : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace X'] [CompactSpace X']
    [T2Space X'] [TopologicalSpace X''] [CompactSpace X''] [T2Space X''] {ι ι' ι'' : Type}
    [DecidableEq ι] [Fintype ι] [DecidableEq ι'] [Fintype ι'] [DecidableEq ι''] [Fintype ι'']
    {d : ℤ} (A : GA.Atlas X ι d) (A' : GA.Atlas X' ι' d) (A'' : GA.Atlas X'' ι'' d)
    (h : GA.UnitsAt A.lab R) (h' : GA.UnitsAt A'.lab R) (h'' : GA.UnitsAt A''.lab R)
    (O : GA.OrientationSystem X R) (O' : GA.OrientationSystem X' R)
    (O'' : GA.OrientationSystem X'' R) [CompactSpace ↥A.boundary] [CompactSpace ↥A'.boundary]
    [CompactSpace ↥A''.boundary] (I : VirtualInput A R h O) (I' : VirtualInput A' R h' O')
    (I'' : VirtualInput A'' R h'' O'') (W : VirtualResolution I) (W' : VirtualResolution I')
    (W'' : VirtualResolution I'') : ClassAdditivityStatement W W' W'' :=
  hs.2.2.2.1.2.2.1 R A A' A'' h h' h'' O O' O'' I I' I'' W W' W''

/-- §5.2.5: the disjoint-union statement over the rational coefficients. -/
theorem disjointUnionVirtual (hs : SteenrodAndComparison) : DisjointUnionVirtualStatement ℚ :=
  hs.2.2.2.1.2.2.2.1

/-- §5.2.6: the lifted boundary class. -/
theorem liftedBoundary (hs : SteenrodAndComparison) (R : Type) [CommRing R] {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι]
    {d : ℤ} (A : GA.Atlas X ι d) (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R)
    (hb : GA.BoundaryRestrictionValid A) (Obd : GA.OrientationSystem ↥A.boundary R)
    (e : GA.OrientationIdentification A R O) (he : GA.CompatibleIdentification A R O e)
    (eb : GA.OrientationIdentification (GA.boundaryAtlas A hb) R Obd)
    (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb) R Obd eb)
    [CompactSpace ↥A.boundary] [CompactSpace ↥(GA.boundaryAtlas A hb).boundary] :
    LiftedBoundaryStatement A R h O hb Obd e he eb heb :=
  hs.2.2.2.1.2.2.2.2.1 R A h O hb Obd e he eb heb

/-- §5.2.6: the change of coefficients. -/
theorem coefficientChange (hs : SteenrodAndComparison) (R : Type) [CommRing R] {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι]
    {d : ℤ} (A : GA.Atlas X ι d) (h : GA.UnitsAt A.lab R) (R' : Type) [CommRing R']
    [Algebra R R'] : CoefficientChangeStatement A R h R' := hs.2.2.2.1.2.2.2.2.2 R A h R'

/-! ### Leaves of `SectionEulerSummary` -/

/-- §5.3.1: the canonical orientation of the section atlas. -/
theorem canonicalOrientation (hs : SteenrodAndComparison) (R : Type) [CommRing R] (B : Type)
    [TopologicalSpace B] [T2Space B] (n r : ℕ) [ChartedSpace (VFC.Rn n) B]
    [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] (E : B → Type) [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)] (ι : Type) [DecidableEq ι]
    (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)] (A : SectionDataAtlas s ι) :
    CanonicalOrientationStatement R s A := (hs.2.2.2.2.1.1 R B n r E ι s A).1

/-- §5.3.2: the smooth Euler classes, over topological vector bundles. -/
theorem smoothEulerClass (hs : SteenrodAndComparison) (R : Type) [CommRing R] (B : Type)
    [TopologicalSpace B] (r : ℕ) (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E] :
    SmoothEulerClassStatement (B := B) (r := r) (E := E) R := hs.2.2.2.2.1.2.1 R B r E

/-- §5.3.4: the Euler data of a section atlas over a metrizable manifold. -/
theorem virtualEulerData (hs : SteenrodAndComparison) (R : Type) [CommRing R] (B : Type)
    [TopologicalSpace B] [T2Space B] [MetrizableSpace B] (n r : ℕ) [ChartedSpace (VFC.Rn n) B]
    [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] (E : B → Type) [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)] (ι : Type) [DecidableEq ι]
    (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)] (A : SectionDataAtlas s ι) :
    VirtualEulerDataStatement R s A := by
  have h2 := (hs.2.2.2.2.1.1 R B n r E ι s A).2
  exact h2.1

/-- §5.3.3: the homotopy invariance of the virtual Euler class over a metrizable manifold. -/
theorem virtualHomotopy (hs : SteenrodAndComparison) (R : Type) [CommRing R] (B : Type)
    [TopologicalSpace B] [T2Space B] [MetrizableSpace B] (n r : ℕ) [ChartedSpace (VFC.Rn n) B]
    [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] (E : B → Type) [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)] (ι : Type) [DecidableEq ι]
    (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)] (A : SectionDataAtlas s ι) :
    VirtualHomotopyStatement R s A := by
  have h2 := (hs.2.2.2.2.1.1 R B n r E ι s A).2
  exact h2.2

/-- Prop. 5.3.4: the virtual Euler sign. -/
theorem virtualEulerSign (hs : SteenrodAndComparison) : VirtualEulerSignStatement := hs.2.2.2.2.1.2.2

end ImplicitAtlas.Full.SA.SteenrodAndComparison
end
