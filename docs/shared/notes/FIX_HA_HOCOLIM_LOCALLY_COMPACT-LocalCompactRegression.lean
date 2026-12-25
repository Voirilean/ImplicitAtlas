import Mathlib
import ImplicitAtlas.Specs.Full.HA.IntervalTotalization
import ImplicitAtlas.Impl.Full.HA.IntervalTotalization.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DiagramGluing.KSheaf.Proof

/-!
# Local compactness regression tests for Pardon Lemma A.8.1

This module verifies both sides of the Convention A.0.1 fix to `HocolimHomotopyKStatement`:

1. **Negative regression (old unguarded statement fails on `X = ℚ`, `S = Fin 0`)**:
   without `[T2Space X] [LocallyCompactSpace X]`, the empty homotopy diagram
   `emptyDiagram ℤ ℚ : KDiagram ℤ ℚ (Fin 0)` vacuously satisfies `homKDiagram`, yet
   `compactContinuity` fails on `K = {0}` for every `KComplex` on `ℚ` because no compact
   subset of `ℚ` contains `0` in its interior (`Rat.interior_compact_eq_empty`). Hence the old
   unguarded statement is false.
2. **Positive regression (locally compact Hausdorff spaces)**: with
   `[T2Space X] [LocallyCompactSpace X]` inside `HocolimHomotopyKStatement`, the empty poset
   `S = Fin 0` is retained (`lch_emptyDiagram_homK`), and the zero homotopy `K`-diagram over any
   finite poset `S` is a homotopy `K`-sheaf after totalization (`lch_zeroDiagram_homK`), without
   assuming the conclusion. Concrete instances are recorded on the one-point locally compact
   Hausdorff space `PUnit`.
-/

open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.XP

noncomputable section

namespace ImplicitAtlas.Full.XP.DiagramGluing.KSheaf.LocalCompactRegression

/-! ## Negative regression: the old unguarded statement is false on `X = ℚ`, `S = Fin 0` -/

/-- The pre-fix statement of Lemma A.8.1 without Convention A.0.1 (`[T2Space X] [LocallyCompactSpace X]`). -/
def OldUnguardedHocolimHomotopyKStatement : Prop :=
  ∀ (R : Type) [CommRing R] (X S : Type) [TopologicalSpace X] [PartialOrder S] [Fintype S]
    (F : KDiagram R X S), homKDiagram F → homK (totalKDiagram F)

/-- The unique homotopy `K`-diagram indexed by the empty poset `Fin 0`. -/
def emptyDiagram (R X : Type) [CommRing R] [TopologicalSpace X] : KDiagram R X (Fin 0) where
  obj a := Fin.elim0 a
  map {a} := Fin.elim0 a
  map_id _ {a} := Fin.elim0 a
  map_comp _ {a} := Fin.elim0 a

/-- Any diagram indexed by `Fin 0` vacuously satisfies `homKDiagram`. -/
theorem homKDiagram_emptyDiagram (R X : Type) [CommRing R] [TopologicalSpace X] :
    homKDiagram (emptyDiagram R X) :=
  fun a => Fin.elim0 a

/-- No compact subset of `ℚ` contains `0` in its interior (`Rat.interior_compact_eq_empty`). -/
theorem rat_zero_not_mem_interior_of_isCompact {L : Set ℚ} (hL : IsCompact L) :
    (0 : ℚ) ∉ interior L := by
  rw [Rat.interior_compact_eq_empty hL]
  simp

/-- Every `KComplex` on `ℚ` fails `compactContinuity` at `K = {0}` (already on the zero class). -/
theorem not_compactContinuity_rat {R : Type} [CommRing R] (F : KComplex R ℚ) :
    ¬ compactContinuity F := by
  intro hcont
  let K : KSet ℚ := ⟨{(0 : ℚ)}, isCompact_singleton⟩
  obtain ⟨L, hL, _, _, _⟩ := (hcont K 0).1 (0 : (F.obj K).homology 0)
  exact rat_zero_not_mem_interior_of_isCompact L.2 (hL (Set.mem_singleton (0 : ℚ)))

/-- The totalization of the empty diagram on `ℚ` fails `homK`. -/
theorem not_homK_totalKDiagram_empty_rat :
    ¬ homK (totalKDiagram (emptyDiagram ℤ ℚ)) :=
  fun h => not_compactContinuity_rat (totalKDiagram (emptyDiagram ℤ ℚ)) h.2.2

/-- Regression: the old unguarded statement of Lemma A.8.1 is provably false (`R = ℤ`, `X = ℚ`, `S = Fin 0`). -/
theorem not_oldUnguardedHocolimHomotopyKStatement :
    ¬ OldUnguardedHocolimHomotopyKStatement := by
  intro h
  exact not_homK_totalKDiagram_empty_rat
    (h ℤ ℚ (Fin 0) (emptyDiagram ℤ ℚ) (homKDiagram_emptyDiagram ℤ ℚ))

/-! ## Positive regression: locally compact Hausdorff spaces, empty poset `S = Fin 0` -/

/-- Positive regression (empty poset `S = Fin 0` is kept, not deleted): on any locally compact
Hausdorff space `X`, `totalKDiagram (emptyDiagram R X)` is a homotopy `K`-sheaf. -/
theorem lch_emptyDiagram_homK (R X : Type) [CommRing R] [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] :
    homK (totalKDiagram (emptyDiagram R X)) :=
  diagram_homotopy_ksheaf_proved R X (Fin 0) (emptyDiagram R X) (homKDiagram_emptyDiagram R X)

/-- Concrete positive regression on the one-point locally compact Hausdorff space `PUnit`. -/
theorem punit_emptyDiagram_homK :
    homK (totalKDiagram (emptyDiagram ℤ PUnit)) :=
  lch_emptyDiagram_homK ℤ PUnit

/-! ## Positive regression: zero homotopy `K`-diagrams -/

/-- The zero cochain complex of `R`-modules (every degree is `PUnit`). -/
def zeroComplex (R : Type) [CommRing R] : ComplexOf R where
  X _ := ModuleCat.of R PUnit
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

/-- Any two elements of the zero complex in degree `i` coincide. -/
theorem zeroComplex_ext (R : Type) [CommRing R] (i : ℤ)
    {x y : ↥((zeroComplex R).X i)} : x = y := by
  haveI : Subsingleton ↥((zeroComplex R).X i) := by
    show Subsingleton PUnit
    infer_instance
  exact Subsingleton.elim x y

/-- The zero `K`-complex on `X`: every compactum is assigned `zeroComplex R`. -/
def zeroKComplex (R X : Type) [CommRing R] [TopologicalSpace X] : KComplex R X where
  obj _ := zeroComplex R
  res _ _ _ := 0
  res_id _ := by
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact zeroComplex_ext R i
  res_comp _ _ _ _ _ := by
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact zeroComplex_ext R i

/-- On any locally compact Hausdorff space `X`, the zero `K`-complex is a homotopy `K`-sheaf. -/
theorem homK_zeroKComplex (R X : Type) [CommRing R] [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] :
    homK (zeroKComplex R X) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i z _
    exact ⟨0, zeroComplex_ext R i⟩
  · intro A B U I _ _ ha hb ia ib n z a b t _ _ _ _
    exact ⟨0, 0, 0, 0, zeroComplex_ext R n, zeroComplex_ext R (n - 1),
      zeroComplex_ext R (n - 1), zeroComplex_ext R (n - 2)⟩
  · intro K q
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, q = k + 1 := ⟨q - 1, by omega⟩
    obtain ⟨L, hLcomp, hKL⟩ := exists_compact_superset K.2
    let LK : KSet X := ⟨L, hLcomp⟩
    have hKsub : K.1 ⊆ LK.1 := hKL.trans interior_subset
    constructor
    · apply (class_surj_cycles (zeroKComplex R X) K _ k).mpr
      intro z _
      exact ⟨LK, hKL, hKsub, 0, zeroComplex_ext R (k + 1 + 1), 0,
        zeroComplex_ext R (k + 1)⟩
    · apply (class_inj_cycles (zeroKComplex R X) K _ k).mpr
      intro M hM _ _ _ _
      exact ⟨M, hM, Set.Subset.rfl, 0, zeroComplex_ext R (k + 1)⟩

/-- The zero homotopy `K`-diagram over any finite poset `S`. -/
def zeroDiagram (R X S : Type) [CommRing R] [TopologicalSpace X] [PartialOrder S] [Fintype S] :
    KDiagram R X S where
  obj _ _ _ := zeroKComplex R X
  map _ _ _ _ :=
    { app := fun _ => 0
      naturality := fun _ _ _ => by simp }
  map_id K _ _ _ := by
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact zeroComplex_ext R i
  map_comp _ _ _ _ _ _ _ _ := by simp

/-- On any locally compact Hausdorff space `X`, `zeroDiagram R X S` is a homotopy `K`-diagram. -/
theorem homKDiagram_zeroDiagram (R X S : Type) [CommRing R] [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [PartialOrder S] [Fintype S] :
    homKDiagram (zeroDiagram R X S) :=
  fun _ _ _ => homK_zeroKComplex R X

/-- Positive regression: on any locally compact Hausdorff space `X` and finite poset `S`, the
totalization of `zeroDiagram R X S` is a homotopy `K`-sheaf via `diagram_homotopy_ksheaf_proved`. -/
theorem lch_zeroDiagram_homK (R X S : Type) [CommRing R] [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [PartialOrder S] [Fintype S] :
    homK (totalKDiagram (zeroDiagram R X S)) :=
  diagram_homotopy_ksheaf_proved R X S (zeroDiagram R X S) (homKDiagram_zeroDiagram R X S)

/-- Concrete positive regression on the one-point locally compact Hausdorff space `PUnit` and the
nonempty finite poset `S = Fin 2`. -/
theorem punit_fin2_zeroDiagram_homK :
    homK (totalKDiagram (zeroDiagram ℤ PUnit (Fin 2))) :=
  lch_zeroDiagram_homK ℤ PUnit (Fin 2)

/-! ## The updated published statement -/

/-- The updated `hocolimHomotopyKStatement_iff` matches the guarded statement definitionally. -/
theorem fixed_statement_iff_regression (R X S : Type) [CommRing R] [TopologicalSpace X]
    [PartialOrder S] [Fintype S] :
    ∀ [T2Space X] [LocallyCompactSpace X] (F : KDiagram R X S),
      homKDiagram F → homK (totalKDiagram F) :=
  (hocolimHomotopyKStatement_iff (R := R) (X := X) (S := S)).mp
    (diagram_homotopy_ksheaf_proved R X S)

end ImplicitAtlas.Full.XP.DiagramGluing.KSheaf.LocalCompactRegression
end
