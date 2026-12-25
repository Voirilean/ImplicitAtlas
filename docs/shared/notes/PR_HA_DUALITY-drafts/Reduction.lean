import Mathlib
import ImplicitAtlas.Specs.Full.HA.PureDiagramGluing
import ImplicitAtlas.Specs.Full.HA.RelativeDuality

/-!
# Reduction: the locked target `verify_pr_ha_duality` implies the refuted child goals.

No proof of the target and no `sorry` occur here.  This file records in Lean 4 the logical
step of the `INVALID_STATEMENT` report on card `PR_HA_DUALITY`: the first conjunct of the
locked target, once specialized to `n = 1`, `X = Set.univ`, `N = ∅` on a space `M` with
`ChartedSpace (EuclideanHalfSpace 1) M`, yields verbatim `ReliefHomotopyKSheaf` (A.6.7) and
`ReliefSheafComparison` (A.6.8) — exactly the locked child goals
`verify_pr_ha_duality_relief_homk` / `verify_pr_ha_duality_relief_sheaf`, both machine-refuted
on the line with two origins.  Combined with the hypothesis-side witness
`docs/shared/notes/PR_HA_DUALITY-drafts/TwoOriginCounterexample.lean` this pins down that the
refutation really does hit the parent target.  Since `FirstConjunct` is a verbatim conjunct
of `verify_pr_ha_duality`, `¬ ReliefSheafComparison …` on an admissible `M` gives
`¬ verify_pr_ha_duality`.
-/

open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas.Full.HA

namespace PR_HA_DUALITY_Reduction

/-- The first conjunct of the locked target `verify_pr_ha_duality`, verbatim. -/
def FirstConjunct : Prop :=
  ∀ (R : Type) [CommRing R] (n : ℕ) [NeZero n] (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanHalfSpace n) M],
      OrientationConeComparison (R := R) (n := n) (M := M) ∧
      BoundaryTargetComparison (R := R) (n := n) (M := M) ∧
      OrientationBoundarySequence (R := R) (n := n) (M := M) ∧
      OrientationInteriorLocallyFree (R := R) (n := n) (M := M) ∧
      ReliefDuality (R := R) (n := n) (M := M) ∧ NoBoundaryRelief (R := R) (n := n) (M := M)

/-- The two machine-refuted statements, in the shape of the child targets. -/
def RefutedChildren : Prop :=
  ∀ (R : Type) [CommRing R] (n : ℕ) [NeZero n] (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanHalfSpace n) M] (X N : Set M),
      IsClosed X → IsTameBoundarySubmanifold n M N →
        ReliefHomotopyKSheaf (R := R) (n := n) (M := M) (X := X) (N := N) ∧
        ReliefSheafComparison (R := R) (n := n) (M := M) (X := X) (N := N)

/-- **The locked target entails the refuted child goals** (forward direction; this is the
direction that matters for the refutation). -/
theorem firstConjunct_imp_refutedChildren (h : FirstConjunct) : RefutedChildren := by
  intro R _ n _ M _ _ X N hX hN
  exact ⟨((h R n M).2.2.2.2.1 X N hX hN).1, ((h R n M).2.2.2.2.1 X N hX hN).2.2.2⟩

/-- Consequently, a single admissible instance on which `ReliefSheafComparison` fails
disproves the whole locked target. -/
theorem not_target_of_not_reliefSheafComparison
    (h : FirstConjunct)
    (R : Type) [CommRing R] (n : ℕ) [NeZero n] (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] (X N : Set M)
    (hX : IsClosed X) (hN : IsTameBoundarySubmanifold n M N)
    (hfalse : ¬ ReliefSheafComparison (R := R) (n := n) (M := M) (X := X) (N := N)) : False :=
  hfalse ((firstConjunct_imp_refutedChildren h R n M X N hX hN).2)

end PR_HA_DUALITY_Reduction
