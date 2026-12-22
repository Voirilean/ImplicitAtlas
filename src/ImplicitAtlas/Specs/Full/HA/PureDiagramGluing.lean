import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.HA.CompactCechComparison
import ImplicitAtlas.Specs.Full.HA.RelativeDuality
import ImplicitAtlas.Specs.Full.HA.HomotopyTensor
import ImplicitAtlas.Specs.Full.HA.IntervalTotalization
import ImplicitAtlas.Specs.Full.HA.PureGluingDescent

/-!
# Pure homotopy K-sheaves and Čech cohomology (Pardon, Appendix A, sink file for HA08)

Summary contract of the homological-algebra appendix A.0–A.8.  Everything in this file is a
*transparent, parameter-free conjunction of the open statements* produced by the cards
HA01–HA08; no hypothesis of any conjunct is a theorem of this appendix, every conjunct
quantifies the raw mathematical inputs (ring, space, map, sheaf, complex, cover, diagram).

- `pureComparisonClaim R X` : Prop A.5.4 (A.5.1) for every pure homotopy K-sheaf with
  coefficients in an arbitrary commutative ring.
- `HomologicalAlgebra : Prop` : the full conjunction, in order A.0–A.1 (HA01), A.5 (HA05),
  A.2 (HA04), A.3 (HA02), A.4 (HA03), A.6 (HA06), A.7 (HA07), A.8 (HA08A/HA08B).  The A.8
  conjuncts are Lemma A.8.1 (`HocolimHomotopyKStatement`, `IntervalTotalization.lean`) and
  Lemma A.8.2 (`PureGluingStatement`, `PureGluingDescent.lean`).
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace ImplicitAtlas.Full.HA

/-- Lemma A.5.4 for all pure homotopy K-sheaves with general coefficients:
the natural comparison map `Ȟ_c^•(X; F) → H^•(X; F)` is a quasi-isomorphism whenever `F`
is pure (concentrated sheaves, A.5.1). -/
def pureComparisonClaim (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] : Prop := ∀ F : KComplex R X, pureK F → comparison F

/-- The complete list of open statements of Appendix A.0–A.8.  Each conjunct quantifies the primitive inputs; the constructed objects and the
compatibility assertions appear on the conclusion side only. -/
def HomologicalAlgebra : Prop :=
  -- A.0–A.1: graded sign conventions and cone/acyclicity dictionary (HA01)
  (∀ (R : Type) [CommRing R],
      SuperFlipPureTensor R ∧
      (∀ {A B : ComplexOf R} (f : A ⟶ B), cone_exact f ∧ cone_acyclic_iff f) ∧
      (∀ C : ComplexOf R, acyclic_iff_homology_isZero C) ∧
      (∀ {X : Type} [TopologicalSpace X] {F G : KComplex R X} (u : KArrow F G),
          objectwiseIso_iff_cone u)) ∧
  -- A.5: pure homotopy K-sheaves versus Čech cohomology (HA05)
  (∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
      CompactCech.PureComparisonStatement R X ∧ CompactCech.PureColumnsComparisonStatement R X ∧
      CompactCech.OpenCompactComparisonStatement R X ∧ CompactCech.AcyclicStalksStatement R X ∧
      CompactCech.ConeSequenceStatement R X ∧ CompactCech.GermCocycleStatement R X ∧ CompactCech.HomotopySheafSelfStatement R X ∧
      CompactCech.LongExactSequenceStatement R X ∧ CompactCech.ModuleZeroStatement R X ∧ CompactCech.QuasiIsoInvarianceStatement R X ∧
      CompactCech.QuasiIsoOnStalksStatement R X ∧ CompactCech.StalksVanishStatement R X ∧ CompactCech.StalkwiseInvarianceStatement R X ∧
      CompactCech.HypercohomologySpectralSequenceStatement R X) ∧
  -- A.2: descent, filtration and restriction for homotopy K-sheaves (HA04)
  (∀ {R X : Type} [CommRing R] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X],
      (∀ {F G : KComplex R X} (u : KArrow F G), DescentStatement.quasiIso u) ∧
      (∀ {F G : KComplex R X} (u : KArrow F G), DescentStatement.coneClosed u) ∧
      (∀ {F : KComplex R X} {n : ℕ} (P : KFiltration F n), DescentStatement.extension P) ∧
      (∀ (F : KComplex R X) (i : ℤ), DescentStatement.lowest F i) ∧
      (∀ F : KComplex R X, DescentStatement.filteredIntersection F) ∧
      (∀ (F : KComplex R X) (S : Set X) [LocallyCompactSpace S], DescentStatement.restriction F S) ∧
      (∀ F : KComplex R X, DescentStatement.strongVanishing F) ∧
      (∀ F : KComplex R X, DescentStatement.openClosed F)) ∧
  -- A.3: direct and inverse image for proper maps (HA02)
  (∀ {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
      [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y],
      FilteredIntersectionStatement R X ∧ SheafEquivalenceStatement R X ∧
      PresheafAdjunctionStatement R X ∧ IntersectionNeighborhoodStatement X ∧
      (∀ (f : C(X, Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1)),
          ProperNeighborhoodStatement (f := f) (hf := hf)) ∧
      (∀ (f : C(X, Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1)) (F : OpenModule R X),
          ProperSheafComparisonStatement (f := f) (hf := hf) (F := F) ∧
          DirectOpenStatement (f := f) (F := F) ∧ PullbackStatement f F ∧
          CompactPullbackStatement (f := f) (hf := hf) (F := F) ∧
          FiniteFiberStatement (f := f) (hf := hf) (F := F)) ∧
      (∀ (f : C(X, Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1)) (G : CompactModule R X),
          DirectCompactStatement (f := f) (hf := hf) (G := G)) ∧
      (∀ (f : C(X, Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1)) (G : KComplex R X),
          DirectKStatement (f := f) (hf := hf) (G := G)) ∧
      (∀ (f : C(X, Y)) (hi : Function.Injective f) (G : KComplex R Y),
          InverseKStatement (f := f) (hi := hi) (G := G)) ∧
      (∀ (f : C(X, Y)) (F : OpenComplex R X), DirectHomOpenStatement f F)) ∧
  -- A.4: Čech complexes, compact supports, relative Čech and extension by zero (HA03)
  (∀ {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y],
      CoverDirectedStatement X ∧ (∀ [IsEmpty X], EmptyCoverFinalStatement X ∧ EmptySpaceStatement R X) ∧
      (∀ F : OpenModule R X, CechComplexStatement F ∧ RefinementIndependenceStatement F) ∧
      (∀ {F G : OpenModule R X} (u : F.Hom G) {V W : OpenCechCover X} (f : CoverRefinement V W) (p : ℕ),
          CechMapStatement u f p) ∧
      (∀ [CompactSpace X] (F : OpenModule R X),
          CompactRefinementStatement X ∧ FiniteCoversStatement F ∧ CompactSupportsStatement F) ∧
      (∀ {j : C(X, Y)} (hj : Topology.IsOpenEmbedding j) (F : OpenModule R X),
          ExtensionByZeroStatement (j := j) (hj := hj) (F := F))) ∧
  -- A.6: Poincaré–Lefschetz duality and relative cone duality (HA06)
  (∀ (R : Type) [CommRing R] (n : ℕ) [NeZero n] (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanHalfSpace n) M],
      OrientationConeComparison (R := R) (n := n) (M := M) ∧
      BoundaryTargetComparison (R := R) (n := n) (M := M) ∧
      OrientationBoundarySequence (R := R) (n := n) (M := M) ∧
      OrientationInteriorLocallyFree (R := R) (n := n) (M := M) ∧
      ReliefDuality (R := R) (n := n) (M := M) ∧ NoBoundaryRelief (R := R) (n := n) (M := M)) ∧
  -- (A.6.5) instantiated with the actual compactly supported Čech cohomology of the relief sheaf
  -- on the one-point compactification `X⁺` (HA03/HA05), connecting §4, §6 and A.9.
  (∀ (R : Type) [CommRing R] (n : ℕ) [NeZero n] (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanHalfSpace n) M] (X N : Set M) [T2Space ↥X] [LocallyCompactSpace ↥X],
      IsClosed X → IsTameBoundarySubmanifold n M N →
      ReliefGlobalComparison (R := R) (n := n) (M := M) (X := X) (N := N)
        (Hc := fun i => ModuleCat.of R
          (CompactCech.compactCechH (CompactCech.moduleKComplex (alphaToCompact (reliefSheaf R n X N))) i))) ∧
  -- A.7: homotopy colimits and tensor products of diagrams (HA07)
  (∀ (R : Type) [CommRing R] (S : Type) [PartialOrder S] [Fintype S],
      HocolimTerminalStatement R S ∧ HocolimQuasiIsoStatement R S) ∧
  (∀ (R : Type) [CommRing R] (S T : Type) [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T],
      EZCommutesStatement R S T ∧ EZQuasiIsoStatement R S T) ∧
  -- A.8.1: totalization of a homotopy K-diagram over a finite poset is a homotopy K-sheaf
  (∀ (R : Type) [CommRing R] (X S : Type) [TopologicalSpace X] [PartialOrder S] [Fintype S],
      HocolimHomotopyKStatement R X S) ∧
  -- A.8.2: gluing of pure homotopy K-diagrams along a gluing cover
  (∀ (R : Type) [CommRing R] (X ι : Type) [TopologicalSpace X] [T2Space X] [DecidableEq ι]
      [Fintype ι], PureGluingStatement R X ι)

end ImplicitAtlas.Full.HA
end
