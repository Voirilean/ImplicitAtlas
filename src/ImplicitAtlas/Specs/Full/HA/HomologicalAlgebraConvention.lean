import Mathlib
import ImplicitAtlas.Specs.Full.HA.PureDiagramGluing

/-!
# Project theorem under Pardon's Convention A.0.1 (locally compact Hausdorff spaces)

This file is the closed acceptance proposition of the project *as stated in the paper*.

Pardon, *Implicit atlases and virtual fundamental classes* (arXiv:1309.2370v6), Appendix A:

> **Convention A.0.1.** In this appendix, by space we mean locally compact Hausdorff space.

> **Convention A.6.1.** Throughout this paper, we make no second countability or paracompactness
> assumptions on manifolds (topological or smooth).

The locked sink `ImplicitAtlas.Full.HA.HomologicalAlgebra`
(`Specs/Full/HA/PureDiagramGluing.lean`) is the transparent conjunction A.0–A.8 of Appendix A, but
three of its quantifiers forgot the convention and range over *arbitrary* topological spaces:

* the A.6 block (Poincaré–Lefschetz / relief duality, `ReliefDuality`, `NoBoundaryRelief`, and the
  (A.6.5) instantiation) quantifies `M` over arbitrary `[TopologicalSpace M] [ChartedSpace _ M]`
  without `[T2Space M]`; it was machine-refuted on the two-origin line
  (`docs/shared/notes/PR_HA_DUALITY_RELIEF_SHEAF-counterexample.md`);
* the A.8.1 block (`HocolimHomotopyKStatement`) quantifies `X` over arbitrary topological spaces;
  it was machine-refuted on `X = ℚ` with the empty poset `S = Fin 0`
  (`docs/shared/notes/PR_HA_DR-target-refutation.md`).

`HomologicalAlgebraConvention` below (this file mirrors the import set of the sink, so that the
instance search for the (A.6.5) term behaves exactly as in the sink) is *verbatim* the same conjunction, with exactly the
hypotheses of Convention A.0.1 added to those three quantifiers (`[T2Space M] [LocallyCompactSpace M]`
for A.6, `[T2Space X] [LocallyCompactSpace X]` for A.8.1).  Every other block (A.0–A.1, A.5, A.2,
A.3, A.4, A.7, A.8.2) is copied unchanged; A.2 and A.3 already carried the convention, and A.5
assumes `X` compact Hausdorff.  `ProjectTheoremConvention` is the 23-fold project theorem with
its tenth conjunct replaced by this convention-corrected conjunction.  No other conjunct of the
project theorem is touched, and no hypothesis of the paper is dropped.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace ImplicitAtlas.Full.HA

/-- Appendix A.0–A.8 under Convention A.0.1: the locked `HomologicalAlgebra` conjunction with the
locally compact Hausdorff hypothesis restored on its A.6 and A.8.1 quantifiers. -/
def HomologicalAlgebraConvention : Prop :=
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
      [T2Space M] [LocallyCompactSpace M] [ChartedSpace (EuclideanHalfSpace n) M],
      OrientationConeComparison (R := R) (n := n) (M := M) ∧
      BoundaryTargetComparison (R := R) (n := n) (M := M) ∧
      OrientationBoundarySequence (R := R) (n := n) (M := M) ∧
      OrientationInteriorLocallyFree (R := R) (n := n) (M := M) ∧
      ReliefDuality (R := R) (n := n) (M := M) ∧ NoBoundaryRelief (R := R) (n := n) (M := M)) ∧
  -- (A.6.5) instantiated with the actual compactly supported Čech cohomology of the relief sheaf
  -- on the one-point compactification `X⁺` (HA03/HA05), connecting §4, §6 and A.9.
  (∀ (R : Type) [CommRing R] (n : ℕ) [NeZero n] (M : Type) [TopologicalSpace M]
      [T2Space M] [LocallyCompactSpace M] [ChartedSpace (EuclideanHalfSpace n) M] (X N : Set M) [T2Space ↥X] [LocallyCompactSpace ↥X],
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
  (∀ (R : Type) [CommRing R] (X S : Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
      [PartialOrder S] [Fintype S],
      HocolimHomotopyKStatement R X S) ∧
  -- A.8.2: gluing of pure homotopy K-diagrams along a gluing cover
  (∀ (R : Type) [CommRing R] (X ι : Type) [TopologicalSpace X] [T2Space X] [DecidableEq ι]
      [Fintype ι], PureGluingStatement R X ι)


/-- The unguarded conjunction (if ever provable after a maintenance fix of the locked sink)
implies the convention-guarded one: the guarded quantifiers are specialisations. -/
theorem HomologicalAlgebra.of_unguarded (h : HomologicalAlgebra) : HomologicalAlgebraConvention := by
  obtain ⟨a01, a5, a2, a3, a4, a6, a65, a7a, a7b, a81, a82⟩ := h
  refine ⟨a01, a5, a2, a3, a4, ?_, ?_, a7a, a7b, ?_, a82⟩
  · -- A.6: the guarded quantifier is a specialisation of the unguarded one.
    intro R _ n _ M _ _ _ _
    exact a6 R n M
  · -- (A.6.5) instantiation.
    intro R _ n _ M _ _ _ _ X N _ _
    exact a65 R n M X N
  · -- A.8.1.
    intro R _ X S _ _ _ _
    exact a81 R X S

end ImplicitAtlas.Full.HA
end
